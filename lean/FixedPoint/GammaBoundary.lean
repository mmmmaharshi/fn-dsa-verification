/-
  FixedPoint/GammaBoundary.lean

  General target-scale gamma-overflow boundary: for integer target
  parameters n and gamma_FG, the scale-first and coefficient-domain
  product bounds fit in signed 32.64 exactly when n * gamma_FG <= 2^31 - 1
  (with the 1/2-ULP margin), while the multiply-first bound overflows once
  n * gamma_FG >= 2^31.
-/

import FixedPoint.Target
import FixedPoint.ShrRn96
import FixedPoint.FFTBound

namespace FixedPoint

theorem gamma_target_boundary_fits {n gamma : Nat}
    (h : n * gamma ≤ 2 ^ 31 - 1) :
    rawBound (n * gamma) + pow2 63 < pow2 95 := by
  have hpow : pow2 95 = pow2 31 * pow2 64 := by
    rw [← pow2_mul_pow2 31 64]
  have hcast : ((n * gamma : Nat) : Int) ≤ ((2 ^ 31 - 1 : Nat) : Int) :=
    Int.ofNat_le.2 h
  have h31 : ((2 ^ 31 : Nat) : Int) = pow2 31 := pow2_natCast 31
  have hpow64 : (0 : Int) < pow2 64 := pow2_pos 64
  have hpow63 : (0 : Int) < pow2 63 := pow2_pos 63
  have hpow64eq : pow2 64 = 2 * pow2 63 := pow2_succ_eq 64 (by decide)
  dsimp [rawBound]
  rw [hpow]
  have h31ge : ((2 ^ 31 - 1 : Nat) : Int) = pow2 31 - 1 := by
    have hpos : (1 : Nat) ≤ 2 ^ 31 := by decide
    rw [Int.natCast_sub hpos, h31, Int.natCast_one]
  rw [h31ge, Int.natCast_mul] at hcast
  have hmul := Int.mul_le_mul_of_nonneg_right hcast (Int.le_of_lt hpow64)
  have hbound : (pow2 31 - 1) * pow2 64 + pow2 63 <
      pow2 31 * pow2 64 := by
    have h1 : (pow2 31 - 1) * pow2 64 = pow2 31 * pow2 64 - pow2 64 := by
      rw [Int.sub_mul, Int.one_mul]
    have h2 : (0 : Int) < pow2 64 - pow2 63 := by omega
    omega
  omega

theorem gamma_target_boundary_representable {n gamma : Nat}
    (h : n * gamma ≤ 2 ^ 31 - 1) {x : Int}
    (hx : -(rawBound (n * gamma) + pow2 63) ≤ x ∧
      x ≤ rawBound (n * gamma) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le (B := rawBound (n * gamma) + pow2 63)
  · exact gamma_target_boundary_fits h
  · exact hx

theorem gamma_multiply_first_overflows {n gamma : Nat}
    (h : 2 ^ 31 ≤ n * gamma) :
    pow2 95 < rawBound (n * 12288 * gamma) := by
  have hpow : pow2 95 = pow2 31 * pow2 64 := by
    rw [← pow2_mul_pow2 31 64]
  have hcast : ((2 ^ 31 : Nat) : Int) ≤ ((n * gamma : Nat) : Int) :=
    Int.ofNat_le.2 h
  have h31 : ((2 ^ 31 : Nat) : Int) = pow2 31 := pow2_natCast 31
  rw [h31] at hcast
  have hprod : ((n * 12288 * gamma : Nat) : Int) =
      ((n * gamma : Nat) : Int) * 12288 := by
    have heq : n * 12288 * gamma = (n * gamma) * 12288 := by ac_rfl
    rw [heq, Int.natCast_mul]
    simp
  have hpow64 : (0 : Int) < pow2 64 := pow2_pos 64
  have hmul1 : pow2 31 ≤ ((n * gamma : Nat) : Int) := hcast
  have hmul2 := Int.mul_le_mul_of_nonneg_right hmul1 (Int.le_of_lt hpow64)
  have hmul3 : ((n * gamma : Nat) : Int) * 12288 * pow2 64 ≥
      pow2 31 * 12288 * pow2 64 := by
    have h := Int.mul_le_mul_of_nonneg_right hmul2 (by decide : (0 : Int) ≤ 12288)
    -- reorder
    have hcomm : ((n * gamma : Nat) : Int) * pow2 64 * 12288 =
        ((n * gamma : Nat) : Int) * 12288 * pow2 64 := by ac_rfl
    have hcomm2 : pow2 31 * pow2 64 * 12288 = pow2 31 * 12288 * pow2 64 := by
      ac_rfl
    rwa [hcomm, hcomm2] at h
  change pow2 95 < ((n * 12288 * gamma : Nat) : Int) * pow2 64
  rw [hpow, hprod]
  have hbig : pow2 31 * pow2 64 < pow2 31 * 12288 * pow2 64 := by
    have hp31 : (0 : Int) < pow2 31 := pow2_pos 31
    have h1 : pow2 31 < pow2 31 * 12288 := by
      have h2 : (1 : Int) < 12288 := by decide
      have := Int.mul_lt_mul_of_pos_left h2 hp31
      simpa using this
    exact Int.mul_lt_mul_of_pos_right h1 hpow64
  exact Int.lt_of_lt_of_le hbig hmul3


theorem rawBound_mono {a b : Nat} (h : a ≤ b) : rawBound a ≤ rawBound b := by
  dsimp [rawBound]
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h)
    (Int.le_of_lt (pow2_pos 64))

theorem rawBound_le_pow2_95_iff (B : Nat) :
    rawBound B ≤ pow2 95 ↔ B ≤ 2 ^ 31 := by
  have hpow : pow2 95 = pow2 31 * pow2 64 := by
    rw [← pow2_mul_pow2 31 64]
  have h64pos : (0 : Int) < pow2 64 := pow2_pos 64
  have hB : ((B : Nat) : Int) ≤ pow2 31 ↔ B ≤ 2 ^ 31 := by
    rw [← pow2_natCast 31]
    exact Int.ofNat_le
  dsimp [rawBound]
  rw [hpow]
  have hmul_iff : ((B : Nat) : Int) * pow2 64 ≤
      pow2 31 * pow2 64 ↔ ((B : Nat) : Int) ≤ pow2 31 := by
    constructor
    · intro h
      by_cases hle : ((B : Nat) : Int) ≤ pow2 31
      · exact hle
      · have hgt : pow2 31 < ((B : Nat) : Int) := by omega
        have hlt := Int.mul_lt_mul_of_pos_right hgt h64pos
        omega
    · intro h
      exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt h64pos)
  rw [hmul_iff, hB]

theorem gamma_target_boundary_not_fits {n gamma : Nat}
    (h : 2 ^ 31 ≤ n * gamma) :
    ¬ (rawBound (n * gamma) + pow2 63 < pow2 95) := by
  have hpow : pow2 95 = pow2 31 * pow2 64 := by
    rw [← pow2_mul_pow2 31 64]
  have hB : pow2 31 ≤ ((n * gamma : Nat) : Int) := by
    rw [← pow2_natCast 31]
    exact Int.ofNat_le.2 h
  have hmul := Int.mul_le_mul_of_nonneg_right hB (Int.le_of_lt (pow2_pos 64))
  have hraw : pow2 95 ≤ rawBound (n * gamma) := by
    dsimp [rawBound]
    rw [hpow]
    exact hmul
  have hp63 := pow2_pos 63
  omega

theorem gamma_target_boundary_fits_iff {n gamma : Nat} :
    rawBound (n * gamma) + pow2 63 < pow2 95 ↔
      n * gamma ≤ 2 ^ 31 - 1 := by
  constructor
  · intro h
    by_cases hle : n * gamma ≤ 2 ^ 31 - 1
    · exact hle
    · have hge : 2 ^ 31 ≤ n * gamma := by omega
      exact False.elim (gamma_target_boundary_not_fits hge h)
  · exact gamma_target_boundary_fits

theorem gamma_multiply_first_overflows_iff {n gamma : Nat} :
    pow2 95 < rawBound (n * 12288 * gamma) ↔
      2 ^ 31 < n * 12288 * gamma := by
  have hpow : pow2 95 = pow2 31 * pow2 64 := by
    rw [← pow2_mul_pow2 31 64]
  have h64pos : (0 : Int) < pow2 64 := pow2_pos 64
  have hcast : ((2 ^ 31 : Nat) : Int) = pow2 31 := pow2_natCast 31
  constructor
  · intro h
    by_cases hle : n * 12288 * gamma ≤ 2 ^ 31
    · have hleInt : ((n * 12288 * gamma : Nat) : Int) ≤ pow2 31 := by
        rw [← hcast]
        exact Int.ofNat_le.2 hle
      have hmul := Int.mul_le_mul_of_nonneg_right hleInt
        (Int.le_of_lt h64pos)
      have hraw : rawBound (n * 12288 * gamma) ≤ pow2 95 := by
        dsimp [rawBound]
        rw [hpow]
        exact hmul
      omega
    · omega
  · intro h
    have hltInt : pow2 31 < ((n * 12288 * gamma : Nat) : Int) := by
      rw [← hcast]
      exact Int.ofNat_lt.2 h
    have hmul := Int.mul_lt_mul_of_pos_right hltInt h64pos
    have hraw : pow2 95 < rawBound (n * 12288 * gamma) := by
      dsimp [rawBound]
      rw [hpow]
      exact hmul
    exact hraw

theorem natAbs_le_of_bounds {a : Int} {N : Nat}
    (h : -((N : Nat) : Int) ≤ a ∧ a ≤ ((N : Nat) : Int)) :
    a.natAbs ≤ N := by
  by_cases h0 : 0 ≤ a
  · have hEq : (a.natAbs : Int) = a := Int.natAbs_of_nonneg h0
    have hle : (a.natAbs : Int) ≤ (N : Int) := by omega
    exact Int.ofNat_le.1 hle
  · have hneg : a ≤ 0 := by omega
    have hEq : (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos hneg
    have hle : (a.natAbs : Int) ≤ (N : Int) := by omega
    exact Int.ofNat_le.1 hle

theorem validator_512_target_fits :
    512 * (512 * 127) ≤ 2 ^ 31 - 1 := by decide

theorem validator_1024_target_fits :
    1024 * (1024 * 127) ≤ 2 ^ 31 - 1 := by decide

theorem validator_Fhat_target_fits_512 {Fhat : Int}
    (hF : Fhat.natAbs ≤ 512 * 127) :
    rawBound (512 * Fhat.natAbs) + pow2 63 < pow2 95 := by
  have hnat : 512 * Fhat.natAbs ≤ 512 * (512 * 127) :=
    Nat.mul_le_mul_left 512 hF
  have hle : rawBound (512 * Fhat.natAbs) ≤
      rawBound (512 * (512 * 127)) := rawBound_mono hnat
  have hfits := gamma_target_boundary_fits (n := 512) (gamma := 512 * 127)
    validator_512_target_fits
  omega

theorem validator_Fhat_target_fits_1024 {Fhat : Int}
    (hF : Fhat.natAbs ≤ 1024 * 127) :
    rawBound (1024 * Fhat.natAbs) + pow2 63 < pow2 95 := by
  have hnat : 1024 * Fhat.natAbs ≤ 1024 * (1024 * 127) :=
    Nat.mul_le_mul_left 1024 hF
  have hle : rawBound (1024 * Fhat.natAbs) ≤
      rawBound (1024 * (1024 * 127)) := rawBound_mono hnat
  have hfits := gamma_target_boundary_fits (n := 1024) (gamma := 1024 * 127)
    validator_1024_target_fits
  omega

theorem validator_Fhat_target_representable_512 {Fhat x : Int}
    (hF : Fhat.natAbs ≤ 512 * 127)
    (hx : -(rawBound (512 * Fhat.natAbs) + pow2 63) ≤ x ∧
          x ≤ rawBound (512 * Fhat.natAbs) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le (B := rawBound (512 * Fhat.natAbs) + pow2 63)
  · exact validator_Fhat_target_fits_512 hF
  · exact hx

theorem validator_Fhat_target_representable_1024 {Fhat x : Int}
    (hF : Fhat.natAbs ≤ 1024 * 127)
    (hx : -(rawBound (1024 * Fhat.natAbs) + pow2 63) ≤ x ∧
          x ≤ rawBound (1024 * Fhat.natAbs) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le (B := rawBound (1024 * Fhat.natAbs) + pow2 63)
  · exact validator_Fhat_target_fits_1024 hF
  · exact hx

theorem validator_multiply_first_overflows_512 :
    pow2 95 < rawBound (512 * 12288 * (512 * 127)) :=
  (gamma_multiply_first_overflows_iff).2 (by decide)

theorem validator_multiply_first_overflows_1024 :
    pow2 95 < rawBound (1024 * 12288 * (1024 * 127)) :=
  (gamma_multiply_first_overflows_iff).2 (by decide)


theorem rawFhat_target_fits_512 {Fraw : Int}
    (hF : Fraw.natAbs ≤ 512 * 127 * 2 ^ 64) :
    ((512 * Fraw.natAbs : Nat) : Int) + pow2 63 < pow2 95 := by
  have hnat : 512 * Fraw.natAbs ≤ (512 * (512 * 127)) * 2 ^ 64 := by
    have h1 := Nat.mul_le_mul_left 512 hF
    have h2 : 512 * (512 * 127 * 2 ^ 64) =
        (512 * (512 * 127)) * 2 ^ 64 := by ac_rfl
    rwa [h2] at h1
  have hbound : ((512 * Fraw.natAbs : Nat) : Int) ≤
      rawBound (512 * (512 * 127)) := by
    have hcast : ((512 * Fraw.natAbs : Nat) : Int) ≤
        (((512 * (512 * 127)) * 2 ^ 64 : Nat) : Int) :=
      Int.ofNat_le.2 hnat
    have hEq : (((512 * (512 * 127)) * 2 ^ 64 : Nat) : Int) =
        rawBound (512 * (512 * 127)) := by
      dsimp [rawBound]
      decide
    rwa [hEq] at hcast
  have hfits := gamma_target_boundary_fits (n := 512)
    (gamma := 512 * 127) validator_512_target_fits
  omega

theorem rawFhat_target_fits_1024 {Fraw : Int}
    (hF : Fraw.natAbs ≤ 1024 * 127 * 2 ^ 64) :
    ((1024 * Fraw.natAbs : Nat) : Int) + pow2 63 < pow2 95 := by
  have hnat : 1024 * Fraw.natAbs ≤ (1024 * (1024 * 127)) * 2 ^ 64 := by
    have h1 := Nat.mul_le_mul_left 1024 hF
    have h2 : 1024 * (1024 * 127 * 2 ^ 64) =
        (1024 * (1024 * 127)) * 2 ^ 64 := by ac_rfl
    rwa [h2] at h1
  have hbound : ((1024 * Fraw.natAbs : Nat) : Int) ≤
      rawBound (1024 * (1024 * 127)) := by
    have hcast : ((1024 * Fraw.natAbs : Nat) : Int) ≤
        (((1024 * (1024 * 127)) * 2 ^ 64 : Nat) : Int) :=
      Int.ofNat_le.2 hnat
    have hEq : (((1024 * (1024 * 127)) * 2 ^ 64 : Nat) : Int) =
        rawBound (1024 * (1024 * 127)) := by
      dsimp [rawBound]
      decide
    rwa [hEq] at hcast
  have hfits := gamma_target_boundary_fits (n := 1024)
    (gamma := 1024 * 127) validator_1024_target_fits
  omega

theorem rawFhat_target_representable_512 {Fraw x : Int}
    (hF : Fraw.natAbs ≤ 512 * 127 * 2 ^ 64)
    (hx : -(((512 * Fraw.natAbs : Nat) : Int) + pow2 63) ≤ x ∧
          x ≤ ((512 * Fraw.natAbs : Nat) : Int) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le
    (B := ((512 * Fraw.natAbs : Nat) : Int) + pow2 63)
  · exact rawFhat_target_fits_512 hF
  · exact hx

theorem rawFhat_target_representable_1024 {Fraw x : Int}
    (hF : Fraw.natAbs ≤ 1024 * 127 * 2 ^ 64)
    (hx : -(((1024 * Fraw.natAbs : Nat) : Int) + pow2 63) ≤ x ∧
          x ≤ ((1024 * Fraw.natAbs : Nat) : Int) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le
    (B := ((1024 * Fraw.natAbs : Nat) : Int) + pow2 63)
  · exact rawFhat_target_fits_1024 hF
  · exact hx

theorem fft_Fhat_target_fits_512 {a re : List Int}
    (hlen : a.length = 512)
    (ha : ∀ v ∈ a, v.natAbs ≤ 127)
    (hre : ∀ v ∈ re, v.natAbs ≤ 2 ^ 64) :
    ((512 * (dotList a re).natAbs : Nat) : Int) + pow2 63 < pow2 95 := by
  have hF := fft_component_natAbs_le (n := 512) (M := 127) (S := 2 ^ 64)
    hlen ha hre
  exact rawFhat_target_fits_512 hF

theorem fft_Fhat_target_fits_1024 {a re : List Int}
    (hlen : a.length = 1024)
    (ha : ∀ v ∈ a, v.natAbs ≤ 127)
    (hre : ∀ v ∈ re, v.natAbs ≤ 2 ^ 64) :
    ((1024 * (dotList a re).natAbs : Nat) : Int) + pow2 63 < pow2 95 := by
  have hF := fft_component_natAbs_le (n := 1024) (M := 127) (S := 2 ^ 64)
    hlen ha hre
  exact rawFhat_target_fits_1024 hF

theorem fft_Fhat_target_representable_512 {a re : List Int} {x : Int}
    (hlen : a.length = 512)
    (ha : ∀ v ∈ a, v.natAbs ≤ 127)
    (hre : ∀ v ∈ re, v.natAbs ≤ 2 ^ 64)
    (hx : -(((512 * (dotList a re).natAbs : Nat) : Int) + pow2 63) ≤ x ∧
          x ≤ ((512 * (dotList a re).natAbs : Nat) : Int) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le
    (B := ((512 * (dotList a re).natAbs : Nat) : Int) + pow2 63)
  · exact fft_Fhat_target_fits_512 hlen ha hre
  · exact hx

theorem fft_Fhat_target_representable_1024 {a re : List Int} {x : Int}
    (hlen : a.length = 1024)
    (ha : ∀ v ∈ a, v.natAbs ≤ 127)
    (hre : ∀ v ∈ re, v.natAbs ≤ 2 ^ 64)
    (hx : -(((1024 * (dotList a re).natAbs : Nat) : Int) + pow2 63) ≤ x ∧
          x ≤ ((1024 * (dotList a re).natAbs : Nat) : Int) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le
    (B := ((1024 * (dotList a re).natAbs : Nat) : Int) + pow2 63)
  · exact fft_Fhat_target_fits_1024 hlen ha hre
  · exact hx

end FixedPoint
