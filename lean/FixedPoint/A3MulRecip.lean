/-
  FixedPoint/A3MulRecip.lean

  Value model and contract proof for the compiled fused multiply-reciprocal
  `fxp_mul_recip` (fpr/fxp32.64/ops_c.c):
      out = round-to-nearest-even at bit 158 of a * R * 2^k,
  where R is the 96-bit reciprocal word and k the normalization shift.
-/

import FixedPoint.FprInvModel
import FixedPoint.A2ErrorBound
import FixedPoint.A2CompiledRsqrt

namespace FixedPoint

/-- Rounded fused multiply-reciprocal model. -/
def mulRecipModel (a R : Int) (k : Nat) : Int :=
  roundShiftEven 158 (a * R * pow2 k)

theorem int_natAbs_bounds (a : Int) :
    -((a.natAbs : Int)) ≤ a ∧ a ≤ (a.natAbs : Int) := by
  by_cases h : 0 ≤ a
  · have hna : (a.natAbs : Int) = a := Int.natAbs_of_nonneg h
    omega
  · have hpos : 0 ≤ -a := by omega
    have hna : ((-a).natAbs : Int) = -a := Int.natAbs_of_nonneg hpos
    have heq : a.natAbs = (-a).natAbs := (Int.natAbs_neg a).symm
    rw [heq, hna]
    omega

theorem int_natAbs_le_of_bounds {n B : Int} (hB : 0 ≤ B)
    (h : -B ≤ n ∧ n ≤ B) :
    (n.natAbs : Int) ≤ B := by
  by_cases hn : 0 ≤ n
  · rw [Int.natAbs_of_nonneg hn]
    exact h.2
  · have hpos : 0 ≤ -n := by omega
    have hna : ((-n).natAbs : Int) = -n := Int.natAbs_of_nonneg hpos
    have heq : n.natAbs = (-n).natAbs := (Int.natAbs_neg n).symm
    rw [heq, hna]
    omega

theorem int_bound_of_mul_pow2 {z B : Int} {n : Nat}
    (h : -(B * pow2 n) ≤ z * pow2 n ∧ z * pow2 n ≤ B * pow2 n) :
    -B ≤ z ∧ z ≤ B := by
  have hpos : 0 < pow2 n := pow2_pos n
  constructor
  · apply Int.le_of_mul_le_mul_right (a := pow2 n) (b := -B) (c := z)
    · simpa [Int.neg_mul] using h.1
    · exact hpos
  · apply Int.le_of_mul_le_mul_right (a := pow2 n) (b := z) (c := B)
    · exact h.2
    · exact hpos

theorem mulRecipModel_contract_pointwise (a x R : Int) (k : Nat)
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (hε : -(pow2 251) ≤ pow2 316 - (x * pow2 k) * (R * pow2 94) ∧
      pow2 316 - (x * pow2 k) * (R * pow2 94) ≤ pow2 251) :
    let out := mulRecipModel a R k
    let num := a * pow2 64
    if -x < a ∧ a < x then
      (out - 1) * x ≤ num ∧ num ≤ (out + 1) * x
    else
      ((out * x - num).natAbs : Int) * pow2 63 ≤
        x * pow2 63 + (a.natAbs : Int) * pow2 64 := by
  intro out num
  let ε := pow2 316 - (x * pow2 k) * (R * pow2 94)
  let p := a * R * pow2 k
  let e := p - out * pow2 158
  have hxpos : 0 < x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hxnonneg : 0 ≤ x := Int.le_of_lt hxpos
  have hout : out = roundShiftEven 158 p := rfl
  have hround := roundShiftEven_error 158 (by decide) p
  have he_bounds : -pow2 157 ≤ e ∧ e ≤ pow2 157 := by
    dsimp [e, p, out, mulRecipModel]
    exact hround
  -- exact residual identity: D * 2^94 = -(a * ε)
  have hD_id : (x * p - num * pow2 158) * pow2 94 = -(a * ε) := by
    dsimp [p, num, ε]
    have hpow : pow2 64 * pow2 158 * pow2 94 = pow2 316 := by
      rw [pow2_mul_pow2 64 158, pow2_mul_pow2 222 94]
    calc
      (x * (a * R * pow2 k) - a * pow2 64 * pow2 158) * pow2 94
          = x * (a * R * pow2 k) * pow2 94 -
              a * pow2 64 * pow2 158 * pow2 94 := by rw [Int.sub_mul]
      _ = a * ((x * pow2 k) * (R * pow2 94)) -
              a * (pow2 64 * pow2 158 * pow2 94) := by
            congr 1
            · ac_rfl
            · ac_rfl
      _ = a * ((x * pow2 k) * (R * pow2 94)) - a * pow2 316 := by rw [hpow]
      _ = -(a * (pow2 316 - (x * pow2 k) * (R * pow2 94))) := by
            rw [Int.mul_sub, Int.neg_sub]
  -- bound |a * ε| ≤ |a| * 2^251
  have hε_bounds : -pow2 251 ≤ ε ∧ ε ≤ pow2 251 := by dsimp [ε]; exact hε
  have hA0 : (0 : Int) ≤ (a.natAbs : Int) := Int.natCast_nonneg a.natAbs
  have hP0 : (0 : Int) ≤ pow2 251 := Int.le_of_lt (pow2_pos 251)
  have ha_bounds := int_natAbs_bounds a
  have hprod := int_mul_bounds hA0 hP0 ha_bounds hε_bounds
  -- D bounds: -(A * 2^157) ≤ D ≤ A * 2^157
  have hD_bounds : -((a.natAbs : Int) * pow2 157) ≤
      x * p - num * pow2 158 ∧
      x * p - num * pow2 158 ≤ (a.natAbs : Int) * pow2 157 := by
    have hpowA : (a.natAbs : Int) * pow2 251 =
        ((a.natAbs : Int) * pow2 157) * pow2 94 := by
      rw [Int.mul_assoc, pow2_mul_pow2 157 94]
    have hDmul : -(((a.natAbs : Int) * pow2 157) * pow2 94) ≤
        (x * p - num * pow2 158) * pow2 94 ∧
        (x * p - num * pow2 158) * pow2 94 ≤
          ((a.natAbs : Int) * pow2 157) * pow2 94 := by
      have hnegprod : -((a.natAbs : Int) * pow2 251) ≤ -(a * ε) ∧
          -(a * ε) ≤ (a.natAbs : Int) * pow2 251 := by omega
      rw [hD_id, ← hpowA]
      exact hnegprod
    exact int_bound_of_mul_pow2 hDmul
  -- identity linking out*x - num to D and x*e
  have hD_out : (out * x - num) * pow2 158 =
      (x * p - num * pow2 158) - x * e := by
    have hL : (out * x - num) * pow2 158 =
        (out * x) * pow2 158 - num * pow2 158 := by rw [Int.sub_mul]
    have hxe : x * e = x * p - x * (out * pow2 158) := by
      dsimp [e]
      rw [Int.mul_sub]
    have hxo : x * (out * pow2 158) = (out * x) * pow2 158 := by ac_rfl
    rw [hL, hxe, hxo]
    omega
  by_cases hsmall : -x < a ∧ a < x
  · rw [if_pos hsmall]
    have hAsmall : (a.natAbs : Int) ≤ x := by
      apply int_natAbs_le_of_bounds hxnonneg
      constructor <;> omega
    have hD_x : -((x) * pow2 157) ≤ x * p - num * pow2 158 ∧
        x * p - num * pow2 158 ≤ (x) * pow2 157 := by
      have hmul := Int.mul_le_mul_of_nonneg_right hAsmall
        (Int.le_of_lt (pow2_pos 157))
      have hmulneg := Int.mul_le_mul_of_nonneg_right hAsmall
        (Int.le_of_lt (pow2_pos 157))
      constructor <;> omega
    have he_x : -((x) * pow2 157) ≤ x * e ∧ x * e ≤ (x) * pow2 157 := by
      constructor
      · have h := Int.mul_le_mul_of_nonneg_left he_bounds.1 hxnonneg
        -- h : x * (-pow2 157) ≤ x * e
        have h' : x * (-pow2 157) = -((x) * pow2 157) := by
          rw [Int.mul_neg]
        rwa [h'] at h
      · exact Int.mul_le_mul_of_nonneg_left he_bounds.2 hxnonneg
    have hdiff_bounds : -((x) * pow2 158) ≤
        (x * p - num * pow2 158) - x * e ∧
        (x * p - num * pow2 158) - x * e ≤ (x) * pow2 158 := by
      have h2 : x * pow2 158 = x * pow2 157 + x * pow2 157 := by
        rw [pow2_succ_eq 158 (by decide)]
        rw [show (2 : Int) = 1 + 1 by decide, Int.add_mul, Int.one_mul,
          Int.mul_add]
      constructor <;> omega
    have hmul_bounds : -((x) * pow2 158) ≤
        (out * x - num) * pow2 158 ∧
        (out * x - num) * pow2 158 ≤ (x) * pow2 158 := by
      rwa [hD_out]
    have hout_bounds : -x ≤ out * x - num ∧ out * x - num ≤ x := by
      exact int_bound_of_mul_pow2 (n := 158) hmul_bounds
    constructor
    · have hsub : (out - 1) * x = out * x - x := by
        rw [Int.sub_mul, Int.one_mul]
      rw [hsub]
      omega
    · have hadd : (out + 1) * x = out * x + x := by
        rw [Int.add_mul, Int.one_mul]
      rw [hadd]
      omega
  · rw [if_neg hsmall]
    have hDxe : -(((a.natAbs : Int) + x) * pow2 157) ≤
        (x * p - num * pow2 158) - x * e ∧
        (x * p - num * pow2 158) - x * e ≤
          ((a.natAbs : Int) + x) * pow2 157 := by
      have he_x : -((x) * pow2 157) ≤ x * e ∧ x * e ≤ (x) * pow2 157 := by
        constructor
        · have h := Int.mul_le_mul_of_nonneg_left he_bounds.1 hxnonneg
          have h' : x * (-pow2 157) = -((x) * pow2 157) := by rw [Int.mul_neg]
          rwa [h'] at h
        · exact Int.mul_le_mul_of_nonneg_left he_bounds.2 hxnonneg
      have hsum : ((a.natAbs : Int) + x) * pow2 157 =
          (a.natAbs : Int) * pow2 157 + x * pow2 157 := by rw [Int.add_mul]
      constructor <;> omega
    -- multiply by 2^63 and convert to natAbs bound on n * 2^221
    let n := out * x - num
    have hn_mul : n * pow2 221 =
        ((x * p - num * pow2 158) - x * e) * pow2 63 := by
      dsimp [n]
      rw [← hD_out]
      have hpow : pow2 221 = pow2 158 * pow2 63 := by
        rw [pow2_mul_pow2 158 63]
      rw [hpow]
      ac_rfl
    have hDxe_scaled : -(((a.natAbs : Int) + x) * pow2 220) ≤
        ((x * p - num * pow2 158) - x * e) * pow2 63 ∧
        ((x * p - num * pow2 158) - x * e) * pow2 63 ≤
          ((a.natAbs : Int) + x) * pow2 220 := by
      have hpow : pow2 157 * pow2 63 = pow2 220 := by
        rw [pow2_mul_pow2 157 63]
      have hB0 : (0 : Int) ≤ ((a.natAbs : Int) + x) * pow2 157 := by
        have hA : 0 ≤ (a.natAbs : Int) := hA0
        exact Int.mul_nonneg (by omega) (Int.le_of_lt (pow2_pos 157))
      have hlo := Int.mul_le_mul_of_nonneg_right hDxe.1
        (Int.le_of_lt (pow2_pos 63))
      have hhi := Int.mul_le_mul_of_nonneg_right hDxe.2
        (Int.le_of_lt (pow2_pos 63))
      have hneg : -(((a.natAbs : Int) + x) * pow2 157) * pow2 63 =
          -(((a.natAbs : Int) + x) * pow2 220) := by
        rw [Int.neg_mul, Int.mul_assoc, hpow]
      have hpos : (((a.natAbs : Int) + x) * pow2 157) * pow2 63 =
          ((a.natAbs : Int) + x) * pow2 220 := by
        rw [Int.mul_assoc, hpow]
      constructor
      · rw [← hneg]
        exact hlo
      · rw [← hpos]
        exact hhi
    have hnat_bound : ((n * pow2 221).natAbs : Int) ≤
        ((a.natAbs : Int) + x) * pow2 220 := by
      apply int_natAbs_le_of_bounds
      · have hA : 0 ≤ (a.natAbs : Int) := hA0
        exact Int.mul_nonneg (by omega) (Int.le_of_lt (pow2_pos 220))
      · rw [hn_mul]
        exact hDxe_scaled
    have hnat_eq : (n * pow2 221).natAbs = n.natAbs * (2 ^ 221) := by
      rw [Int.natAbs_mul]
      simp [pow2]
    have hnat_pow : ((n * pow2 221).natAbs : Int) =
        (n.natAbs : Int) * pow2 221 := by
      have h : (n.natAbs * 2 ^ 221 : Nat) = n.natAbs * 2 ^ 221 := rfl
      rw [hnat_eq]
      simp [pow2]
    -- Now target by multiplying by 2^158
    have htarget_scaled : ((n.natAbs : Int) * pow2 63) * pow2 158 ≤
        (x * pow2 63 + (a.natAbs : Int) * pow2 64) * pow2 158 := by
      have hleft : ((n.natAbs : Int) * pow2 63) * pow2 158 =
          (n.natAbs : Int) * pow2 221 := by
        rw [Int.mul_assoc, pow2_mul_pow2 63 158]
      have hright : (x * pow2 63 + (a.natAbs : Int) * pow2 64) * pow2 158 =
          x * pow2 221 + (a.natAbs : Int) * pow2 222 := by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc,
          pow2_mul_pow2 63 158, pow2_mul_pow2 64 158]
      rw [hleft, hright]
      rw [← hnat_pow]
      have h1 := hnat_bound
      have hA : 0 ≤ (a.natAbs : Int) := hA0
      have hx2 : 0 ≤ x * pow2 221 :=
        Int.mul_nonneg hxnonneg (Int.le_of_lt (pow2_pos 221))
      have hA2 : 0 ≤ (a.natAbs : Int) * pow2 222 :=
        Int.mul_nonneg hA (Int.le_of_lt (pow2_pos 222))
      have hmono : ((a.natAbs : Int) + x) * pow2 220 ≤
          x * pow2 221 + (a.natAbs : Int) * pow2 222 := by
        have hpow1 : pow2 221 = 2 * pow2 220 := pow2_succ_eq 221 (by decide)
        have hpow2 : pow2 222 = 4 * pow2 220 := by
          rw [pow2_succ_eq 222 (by decide), pow2_succ_eq 221 (by decide)]
          decide
        have hx2' : x * pow2 221 = 2 * (x * pow2 220) := by
          rw [hpow1]
          ac_rfl
        have hA2' : (a.natAbs : Int) * pow2 222 = 4 * ((a.natAbs : Int) * pow2 220) := by
          rw [hpow2]
          ac_rfl
        rw [Int.add_mul]
        have hx220 : 0 ≤ x * pow2 220 :=
          Int.mul_nonneg hxnonneg (Int.le_of_lt (pow2_pos 220))
        have hA220 : 0 ≤ (a.natAbs : Int) * pow2 220 :=
          Int.mul_nonneg hA (Int.le_of_lt (pow2_pos 220))
        omega
      omega
    have htarget := Int.le_of_mul_le_mul_right (a := pow2 158)
      (b := (n.natAbs : Int) * pow2 63)
      (c := x * pow2 63 + (a.natAbs : Int) * pow2 64)
      htarget_scaled (pow2_pos 158)
    dsimp [n] at htarget
    exact htarget

theorem fxpMulRecip_normalized_contract (a x : Int) (k : Nat)
    (d32 d1 dlow : Int)
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32)
    (hxd : x * pow2 k = (d32 * pow2 32 + d1) * pow2 32 + dlow) :
    let R := fxpRecipFastR d32 (d32 * pow2 32 + d1)
      ((d32 * pow2 32 + d1) * pow2 32 + dlow)
    let out := mulRecipModel a R k
    let num := a * pow2 64
    if -x < a ∧ a < x then
      (out - 1) * x ≤ num ∧ num ≤ (out + 1) * x
    else
      ((out * x - num).natAbs : Int) * pow2 63 ≤
        x * pow2 63 + (a.natAbs : Int) * pow2 64 := by
  let d64 := d32 * pow2 32 + d1
  let d96 := d64 * pow2 32 + dlow
  let R := fxpRecipFastR d32 d64 d96
  have hres := recipStageFinal_residual_below_251 hd32lo hd32hi hd1lo hd1hi
    hdlowlo hdlowhi
  have hε : -(pow2 251) ≤ pow2 316 - (x * pow2 k) * (R * pow2 94) ∧
      pow2 316 - (x * pow2 k) * (R * pow2 94) ≤ pow2 251 := by
    have hres' := hres
    dsimp only at hres'
    have hpow : pow2 158 * pow2 158 = pow2 316 := by decide
    rw [hpow] at hres'
    have hres'' : -(pow2 251) ≤ pow2 316 - d96 * (R * pow2 94) ∧
        pow2 316 - d96 * (R * pow2 94) ≤ pow2 251 := by
      dsimp [d96, R, fxpRecipFastR, d64]
      exact hres'
    have hd96 : d96 = x * pow2 k := hxd.symm
    rw [hd96] at hres''
    exact hres''
  exact mulRecipModel_contract_pointwise a x R k hxlo hxhi hε

def fxpMulRecipCompiledModel (a x : Int) : Int :=
  let X := x.toNat
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let p := fxpBitlen96C sx0 sx1 sx2
  let k := 96 - p
  let d := tripleOfList (fxpShl96Lt96C sx0 sx1 sx2 k)
  let d0 := d.1
  let d1 := d.2.1
  let d2 := d.2.2
  let d64 := (d2 : Int) * pow2 32 + (d1 : Int)
  let d96 := d64 * pow2 32 + (d0 : Int)
  let R := fxpRecipFastR (d2 : Int) d64 d96
  mulRecipModel a R k

theorem fxpMulRecipCompiledModel_satisfies_A3 :
    FusedMulRecipContract fxpMulRecipCompiledModel := by
  intro a x hxlo hxhi
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  let X := x.toNat
  have hXlo : 2 ^ 64 ≤ X := by
    have hcast : ((2 ^ 64 : Nat) : Int) = pow2 64 := (pow2_natCast 64).symm
    have htmp : ((2 ^ 64 : Nat) : Int) ≤ x := by rwa [hcast]
    exact (Int.le_toNat (n := 2 ^ 64) hx0).2 htmp
  have hXhi : X < 2 ^ 95 := by
    have hcast : ((2 ^ 95 : Nat) : Int) = pow2 95 := (pow2_natCast 95).symm
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by rwa [hcast]
    exact (Int.toNat_lt hx0).2 htmp
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let p := fxpBitlen96C sx0 sx1 sx2
  let k := 96 - p
  let dList := fxpShl96Lt96C sx0 sx1 sx2 k
  let d := tripleOfList dList
  let d0 := d.1
  let d1 := d.2.1
  let d2 := d.2.2
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hX_lt_B3 : X < limbBase ^ 3 := by rw [hB3]; omega
  have hXne : X ≠ 0 := by omega
  let b := Nat.log2 X
  have hp_eq : p = b + 1 := by
    dsimp [p, b, sx0, sx1, sx2]
    exact fxpBitlen96C_eq_log2_of_top hXlo hXhi
  have hb_ge : 64 ≤ b := by
    exact (Nat.le_log2 (n := X) (k := 64) hXne).2 hXlo
  have hb_lt : b < 95 := by
    exact (Nat.log2_lt (n := X) (k := 95) hXne).2 hXhi
  have hk_eq : k = 95 - b := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hk31 : k ≤ 31 := by omega
  have hklt32 : k < 32 := by omega
  have hlowb : 2 ^ b ≤ X := Nat.log2_self_le hXne
  have hhighb : X < 2 ^ (b + 1) :=
    (Nat.log2_lt (n := X) (k := b + 1) hXne).1 (Nat.lt_succ_self b)
  have hDlo : 2 ^ 95 ≤ X * 2 ^ k := by
    rw [hk_eq]
    have hpow : 2 ^ b * 2 ^ (95 - b) = 2 ^ 95 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      2 ^ 95 = 2 ^ b * 2 ^ (95 - b) := hpow.symm
      _ ≤ X * 2 ^ (95 - b) := Nat.mul_le_mul_right (2 ^ (95 - b)) hlowb
  have hDhi : X * 2 ^ k < 2 ^ 96 := by
    rw [hk_eq]
    have hpow : 2 ^ (b + 1) * 2 ^ (95 - b) = 2 ^ 96 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      X * 2 ^ (95 - b) < 2 ^ (b + 1) * 2 ^ (95 - b) :=
        Nat.mul_lt_mul_of_pos_right hhighb (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ 96 := hpow
  have hdList_val : limbVal dList = X * 2 ^ k := by
    dsimp [dList, sx0, sx1, sx2]
    exact fxpShl96Lt96C_value (X := X) (n := k) hX_lt_B3 hklt32 (by rw [hB3]; exact hDhi)
  have hd_len : dList.length = 3 := rfl
  have hd_list_eq3 : dList = [d.1, d.2.1, d.2.2] := by
    dsimp [d]
    exact tripleOfList_eq_list_of_length3 hd_len
  have hd_val : d0 + d1 * limbBase + d2 * limbBase ^ 2 = X * 2 ^ k := by
    have htriple : d0 + d1 * limbBase + d2 * limbBase ^ 2 = limbVal dList := by
      dsimp [d0, d1, d2, d]
      exact tripleOfList_val_eq_limbVal hd_list_eq3
    rw [htriple, hdList_val]
  have hdList_bounds := fxpShl96Lt96C_bounds (a0 := sx0) (a1 := sx1) (a2 := sx2)
    (n := k)
    (by dsimp [sx0]; exact Nat.mod_lt X (by decide : 0 < limbBase))
    (by dsimp [sx1]; exact Nat.mod_lt _ (by decide : 0 < limbBase))
    (by dsimp [sx2]; exact Nat.mod_lt _ (by decide : 0 < limbBase)) hklt32
  have hd_bounds : d0 < limbBase ∧ d1 < limbBase ∧ d2 < limbBase := by
    dsimp [d0, d1, d2, d]
    exact tripleOfList_bounds hdList_bounds
  have hd0lt : d0 < limbBase := hd_bounds.1
  have hd1lt : d1 < limbBase := hd_bounds.2.1
  have hd2lt : d2 < limbBase := hd_bounds.2.2
  have hrem_lt : d0 + d1 * limbBase < limbBase ^ 2 := by
    rw [Nat.pow_two]
    have hx0 : d0 ≤ limbBase - 1 := by omega
    have hx1 : d1 ≤ limbBase - 1 := by omega
    have hmul : limbBase * d1 ≤ limbBase * (limbBase - 1) :=
      Nat.mul_le_mul_left limbBase hx1
    have hconst : limbBase * (limbBase - 1) + (limbBase - 1) + 1 = limbBase * limbBase := by
      have hB1 : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide)
      calc
        limbBase * (limbBase - 1) + (limbBase - 1) + 1 =
            limbBase * (limbBase - 1) + ((limbBase - 1) + 1) := by omega
        _ = limbBase * (limbBase - 1) + limbBase := by rw [hB1]
        _ = limbBase * (limbBase - 1) + limbBase * 1 := by rw [Nat.mul_one]
        _ = limbBase * ((limbBase - 1) + 1) := by rw [Nat.mul_add]
        _ = limbBase * limbBase := by rw [hB1]
    have hcomm : d1 * limbBase = limbBase * d1 := Nat.mul_comm d1 limbBase
    omega
  have hd2lo : 2 ^ 31 ≤ d2 := by
    by_cases h : d2 < 2 ^ 31
    · exfalso
      have hd2le : d2 + 1 ≤ 2 ^ 31 := by omega
      have hDlt : X * 2 ^ k < 2 ^ 95 := by
        rw [← hd_val]
        have hsplit : d0 + d1 * limbBase + d2 * limbBase ^ 2 =
            d2 * limbBase ^ 2 + (d0 + d1 * limbBase) := by ac_rfl
        rw [hsplit]
        have hlt : d2 * limbBase ^ 2 + (d0 + d1 * limbBase) <
            (d2 + 1) * limbBase ^ 2 := by
          have h1 : d0 + d1 * limbBase < limbBase ^ 2 := hrem_lt
          have h2 : (d2 + 1) * limbBase ^ 2 = d2 * limbBase ^ 2 + limbBase ^ 2 := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hle : (d2 + 1) * limbBase ^ 2 ≤ 2 ^ 31 * limbBase ^ 2 :=
          Nat.mul_le_mul_right (limbBase ^ 2) hd2le
        have hpow : 2 ^ 31 * limbBase ^ 2 = 2 ^ 95 := by
          rw [hB2, ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hlt (by rwa [hpow] at hle)
      omega
    · omega
  -- convert d limbs to Int for the normalized compiled theorem
  have hpow31 : pow2 31 = ((2 ^ 31 : Nat) : Int) := (pow2_natCast 31).symm
  have hpow32 : pow2 32 = ((2 ^ 32 : Nat) : Int) := (pow2_natCast 32).symm
  have hd32lo : pow2 31 ≤ (d2 : Int) := by
    rw [hpow31]
    exact Int.ofNat_le.2 hd2lo
  have hd32hi : (d2 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd2lt
  have hd1lo : 0 ≤ (d1 : Int) := Int.natCast_nonneg d1
  have hd1hi : (d1 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd1lt
  have hd0lo : 0 ≤ (d0 : Int) := Int.natCast_nonneg d0
  have hd0hi : (d0 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd0lt
  have hxX : (X : Int) = x := Int.toNat_of_nonneg hx0
  have hL : x * pow2 k = ((X * 2 ^ k : Nat) : Int) := by
    rw [← hxX]
    simp [pow2]
  have hRcast : ((d2 : Int) * pow2 32 + (d1 : Int)) * pow2 32 + (d0 : Int) =
      ((d0 + d1 * limbBase + d2 * limbBase ^ 2 : Nat) : Int) := by
    rw [hpow32]
    dsimp [limbBase]
    have hB : (18446744073709551616 : Int) = 4294967296 * 4294967296 := by decide
    rw [hB]
    rw [Int.add_mul, Int.mul_assoc]
    ac_rfl
  have hxd : x * pow2 k = ((d2 : Int) * pow2 32 + (d1 : Int)) * pow2 32 + (d0 : Int) := by
    rw [hL, ← hd_val]
    exact hRcast.symm
  have hcontract := fxpMulRecip_normalized_contract a x k (d2 : Int) (d1 : Int) (d0 : Int)
    hxlo hxhi hd32lo hd32hi hd1lo hd1hi hd0lo hd0hi hxd
  dsimp [fxpMulRecipCompiledModel]
  exact hcontract

end FixedPoint
