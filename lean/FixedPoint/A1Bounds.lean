import FixedPoint.A1Bridge
import FixedPoint.CorrectionLoop

namespace FixedPoint

theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  have hb : pow2 b = pow2 a * pow2 (b - a) := by
    rw [pow2_mul_pow2 a (b - a), show a + (b - a) = b by omega]
  have hge1 : (1 : Int) ≤ pow2 (b - a) := by
    have := pow2_pos (b - a)
    omega
  calc
    pow2 a = pow2 a * 1 := by rw [Int.mul_one]
    _ ≤ pow2 a * pow2 (b - a) :=
      Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt (pow2_pos a))
    _ = pow2 b := hb.symm

theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : pow2 a < pow2 b := by
  have hb : pow2 b = pow2 a * pow2 (b - a) := by
    rw [pow2_mul_pow2 a (b - a), show a + (b - a) = b by omega]
  have hge2 : (2 : Int) ≤ pow2 (b - a) := by
    have hle := pow2_mono (by omega : 1 ≤ b - a)
    have hp1 : pow2 1 = 2 := by decide
    omega
  calc
    pow2 a = pow2 a * 1 := by rw [Int.mul_one]
    _ < pow2 a * pow2 (b - a) := by
      have := Int.mul_lt_mul_of_pos_left (by omega : (1 : Int) < pow2 (b - a))
        (pow2_pos a)
      exact this
    _ = pow2 b := hb.symm

theorem recipStageFinal_lower {d y : Int}
    (hdlo : pow2 95 ≤ d) (hdhi : d < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d * y - pow2 158 ∧
      d * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    pow2 125 < recipStageFinal d y := by
  let r := recipStageFinal d y
  have hrbound := recipStageFinal_bounds128 hdlo hdhi hy0 hy64 hE
  have hR := recipStageFinal_residual_below_252 hdlo hdhi hy0 hy64 hE
  have hdpos : 0 < d := by
    have := pow2_pos 95
    omega
  have hT : pow2 158 * pow2 158 = pow2 316 := by
    rw [pow2_mul_pow2 158 158]
  have hlow : pow2 315 < pow2 316 - pow2 252 := by
    have hp316 : pow2 316 = 2 * pow2 315 := pow2_succ_eq 316 (by decide)
    have hp315 : pow2 315 = pow2 252 * pow2 63 := by
      rw [← pow2_mul_pow2 252 63]
    have hp252_lt315 : pow2 252 < pow2 315 := by
      rw [hp315]
      have hone : (1 : Int) < pow2 63 := by decide
      have hm := Int.mul_lt_mul_of_pos_left hone (pow2_pos 252)
      calc
        pow2 252 = pow2 252 * 1 := by rw [Int.mul_one]
        _ < pow2 252 * pow2 63 := hm
    omega
  have hmul : pow2 316 - pow2 252 ≤ d * (r * pow2 94) := by
    have := hR.2
    have hT' := hT
    dsimp [r]
    omega
  have hd_le : d ≤ pow2 96 := by omega
  have hnonneg : 0 ≤ r * pow2 94 :=
    Int.mul_nonneg hrbound.1 (by decide : (0 : Int) ≤ pow2 94)
  have hmul2 : d * (r * pow2 94) ≤ pow2 96 * (r * pow2 94) :=
    Int.mul_le_mul_of_nonneg_right hd_le hnonneg
  have hmul3 : pow2 96 * (r * pow2 94) = r * pow2 190 := by
    have hp : pow2 96 * pow2 94 = pow2 190 := by
      rw [pow2_mul_pow2 96 94]
    calc
      pow2 96 * (r * pow2 94) = r * (pow2 96 * pow2 94) := by ac_rfl
      _ = r * pow2 190 := by rw [hp]
  have hbig : pow2 315 < r * pow2 190 := by
    omega
  by_cases hlt : pow2 125 < r
  · exact hlt
  · exfalso
    have hrle : r ≤ pow2 125 := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hrle
      (Int.le_of_lt (pow2_pos 190))
    have hp315eq : pow2 125 * pow2 190 = pow2 315 := by
      rw [pow2_mul_pow2 125 190]
    rw [hp315eq] at hm
    omega

theorem fprInvPre_bounds {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    1 ≤ fprInvPre x k d96 y ∧ fprInvPre x k d96 y < pow2 95 := by
  let r := recipStageFinal d96 y
  let n := 94 - k
  let D := fprInvPre x k d96 y
  have hrbound := recipStageFinal_bounds128 hdlo hdhi hy0 hy64 hE
  have hrlow := recipStageFinal_lower hdlo hdhi hy0 hy64 hE
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn93 : n ≤ 93 := by dsimp [n]; omega
  have hHle : pow2 (n - 1) ≤ pow2 92 := pow2_mono (by omega)
  have herr := roundShiftEven_error n hn1 r
  have hDdef : D = roundShiftEven n r := by dsimp [D, fprInvPre, n, r]
  have herrD : -(pow2 (n - 1)) ≤ r - D * pow2 n ∧
      r - D * pow2 n ≤ pow2 (n - 1) := by
    dsimp [D, fprInvPre, n]
    exact herr
  have h92lt125 : pow2 92 < pow2 125 := pow2_lt_pow2 (by decide)
  constructor
  · have hDpos : 0 < D := by
      by_cases hle : D ≤ 0
      · exfalso
        have hnonpos : D * pow2 n ≤ 0 := by
          rw [Int.mul_comm]
          exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (pow2_pos n)) hle
        omega
      · omega
    omega
  · by_cases hlt : D < pow2 95
    · exact hlt
    · exfalso
      have hDge : pow2 95 ≤ D := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hDge
        (Int.le_of_lt (pow2_pos n))
      have hmul' : pow2 95 * pow2 n = pow2 (95 + n) := pow2_mul_pow2 95 n
      rw [hmul'] at hmul
      have hmono : pow2 158 ≤ pow2 (95 + n) := pow2_mono (by omega)
      have h129lt158 : pow2 129 < pow2 158 := pow2_lt_pow2 (by decide)
      have hsumlt : r + pow2 (n - 1) < pow2 129 := by
        have h128eq : pow2 129 = 2 * pow2 128 := pow2_succ_eq 129 (by decide)
        have h92lt128 : pow2 92 < pow2 128 := pow2_lt_pow2 (by decide)
        omega
      have := herrD.1
      omega

theorem fprInv_corrRange_bounds {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    let X := Int.toNat x
    let D := Int.toNat (fprInvPre x k d96 y)
    0 < X ∧ X < 2 ^ 95 ∧ 1 ≤ D ∧ D < 2 ^ 95 ∧
      2 * (X * D) + X < limbBase ^ 6 ∧ X ≤ 2 * (X * D) := by
  let X := Int.toNat x
  let D := Int.toNat (fprInvPre x k d96 y)
  have hxpos : 0 < x := by
    have hp : (0 : Int) < pow2 64 := by decide
    omega
  have hxcast : ((X : Nat) : Int) = x := Int.toNat_of_nonneg (by omega)
  have hDcast : ((D : Nat) : Int) = fprInvPre x k d96 y :=
    Int.toNat_of_nonneg (by
      have hb := fprInvPre_bounds hxlo hk1 hk31 hdrel hdlo hdhi hy0 hy64 hE
      omega)
  have hDb := fprInvPre_bounds hxlo hk1 hk31 hdrel hdlo hdhi hy0 hy64 hE
  have hd96lo : (0 : Int) < d96 := by
    have := pow2_pos 95
    omega
  have hxhi : x < pow2 95 := by
    have hkpos : 0 < pow2 k := pow2_pos k
    have hdhi' := hdhi
    rw [hdrel] at hdhi'
    have hle : pow2 96 ≤ pow2 95 * pow2 k := by
      rw [pow2_mul_pow2 95 k]
      exact pow2_mono (by omega)
    have hm : x * pow2 k < pow2 95 * pow2 k :=
      Int.lt_of_lt_of_le hdhi' hle
    exact Int.lt_of_mul_lt_mul_right (by simpa [Int.mul_comm] using hm)
      (Int.le_of_lt hkpos)
  have hXpos : 0 < X := by omega
  have hXhi : X < 2 ^ 95 := by
    rw [show (2 : Nat) ^ 95 = (Int.toNat (pow2 95)) from by
      rw [show pow2 95 = ((2 ^ 95 : Nat) : Int) from by exact (Int.natCast_pow 2 95).symm]
      exact (Int.toNat_natCast _).symm] at *
    -- use int cast inequality
    have hlt : ((X : Nat) : Int) < pow2 95 := by rw [hxcast]; exact hxhi
    have hpowcast : pow2 95 = ((2 ^ 95 : Nat) : Int) := by
      dsimp [pow2]
    rw [hpowcast] at hlt
    exact Int.ofNat_lt.mp hlt
  have hDlo : 1 ≤ D := by
    have hcast : (1 : Int) ≤ ((D : Nat) : Int) := by rw [hDcast]; exact hDb.1
    exact Int.ofNat_le.mp hcast
  have hDhi : D < 2 ^ 95 := by
    have hlt : ((D : Nat) : Int) < pow2 95 := by rw [hDcast]; exact hDb.2
    have hpowcast : pow2 95 = ((2 ^ 95 : Nat) : Int) := by
      dsimp [pow2]
    rw [hpowcast] at hlt
    exact Int.ofNat_lt.mp hlt
  have hr := corrRange_of_bounds hXpos hXhi hDlo hDhi
  exact ⟨hXpos, hXhi, hDlo, hDhi, hr.1, hr.2⟩

end FixedPoint
