/-
  FixedPoint/NTRUSolveFxrMulDiv.lean

  Literal limb-level `fxr_mul` and bit-loop `inner_fxr_div` models.

  * `fxrMulLimbs` implements the 32-bit-limb fallback formula from
    `kgen_inner.h` (the same low-64-bit result as the __int128 path):
      z0 = (xl*yl) >> 32,
      z1 = xl*yh, z2 = xh*yl, z3 = (xh*yh) << 32,
    with signed high limbs.  `signedRaw_fxrMulLimbs` proves it computes
    `fdiv (x*y) 2^32` under the no-overflow bound.
  * `innerDivLoop` models the 64-step restoring division loop of
    `inner_fxr_div` in `kgen_fxp.c` with two's-complement signs and the
    final rounding comparison.  The invariant proof yields the rounded
    quotient and the sign application.
-/

import FixedPoint.NTRUSolveFxrLimbs

namespace FixedPoint

-- Signed high 32-bit limb of an `fxr`.
def hiSigned (x : Fxr) : Int :=
  if x.hi < 2147483648 then (x.hi : Int)
  else (x.hi : Int) - (B32 : Int)

theorem signedRaw_split (x : Fxr) :
    signedRaw x = (x.lo : Int) + hiSigned x * (B32 : Int) := by
  have hlo := x.lo_lt
  have hhi := x.hi_lt
  have hB32 : (B32 : Int) = 4294967296 := by decide
  have hB64 : (B64 : Int) = 18446744073709551616 := by decide
  unfold signedRaw hiSigned raw
  by_cases h : x.hi < 2147483648
  · have hrawlt : x.lo + x.hi * B32 < 9223372036854775808 := by
      have h1 : x.hi ≤ 2147483647 := by omega
      have hmul : x.hi * B32 ≤ 2147483647 * B32 :=
        Nat.mul_le_mul_right B32 h1
      have hconst : 2147483647 * B32 + B32 = 9223372036854775808 := by decide
      omega
    rw [if_pos hrawlt, if_pos h]
    rw [Int.natCast_add, Int.natCast_mul]
  · have hhi_ge : 2147483648 ≤ x.hi := by omega
    have hrawge : ¬ (x.lo + x.hi * B32 < 9223372036854775808) := by
      have hmul : 2147483648 * B32 ≤ x.hi * B32 :=
        Nat.mul_le_mul_right B32 hhi_ge
      have hconst : 2147483648 * B32 = 9223372036854775808 := by decide
      omega
    rw [if_neg hrawge, if_neg h]
    rw [Int.natCast_add, Int.natCast_mul]
    rw [hB32, hB64]
    have hsq : (4294967296 : Int) * 4294967296 = 18446744073709551616 := by decide
    rw [Int.sub_mul, hsq]
    grind

def fxrMulTerms (x y : Fxr) : Int :=
  let xh := hiSigned x
  let yh := hiSigned y
  let p := (B32 : Int)
  (((x.lo * y.lo) / B32 : Nat) : Int) +
    (x.lo : Int) * yh + xh * (y.lo : Int) + xh * yh * p

def fxrMulLimbs (x y : Fxr) : Fxr :=
  fxrOfNat (Int.toNat (fxrMulTerms x y % (B64 : Int)))

def fxrMulModel (x y : Fxr) : Int :=
  Int.fdiv (signedRaw x * signedRaw y) (B32 : Int)

theorem fdiv_nat_B32 (a : Nat) :
    Int.fdiv (a : Int) (B32 : Int) = ((a / B32 : Nat) : Int) := by
  rw [Int.fdiv_eq_ediv, Int.natCast_ediv]
  simp

theorem fxrMulModel_eq_terms (x y : Fxr) :
    fxrMulModel x y = fxrMulTerms x y := by
  unfold fxrMulModel fxrMulTerms
  rw [signedRaw_split x, signedRaw_split y]
  dsimp only
  let xh := hiSigned x
  let yh := hiSigned y
  let p := (B32 : Int)
  have hpne : p ≠ 0 := by decide
  have hprod : ((x.lo : Int) + xh * p) * ((y.lo : Int) + yh * p) =
      ((x.lo * y.lo : Nat) : Int) +
        ((x.lo : Int) * yh + xh * (y.lo : Int) + xh * yh * p) * p := by
    have hcast : ((x.lo * y.lo : Nat) : Int) = (x.lo : Int) * (y.lo : Int) := by
      simp
    rw [hcast]
    grind
  rw [hprod, Int.add_mul_fdiv_right _ _ hpne]
  have hrw : ((x.lo * y.lo : Nat) : Int).fdiv p =
      (((x.lo * y.lo) / B32 : Nat) : Int) := by
    dsimp [p]
    exact fdiv_nat_B32 (x.lo * y.lo)
  rw [hrw]
  dsimp [xh, yh, p]
  grind

theorem zMod_lt (z : Int) :
    Int.toNat (z % (B64 : Int)) < B64 := by
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))]
  exact Int.emod_lt_of_pos z (by decide)

theorem raw_fxrMulLimbs (x y : Fxr) :
    raw (fxrMulLimbs x y) = Int.toNat (fxrMulTerms x y % (B64 : Int)) := by
  unfold fxrMulLimbs
  rw [raw_fxrOfNat, Nat.mod_eq_of_lt (zMod_lt _)]

theorem zMod_sub_cong (z : Int) :
    (B64 : Int) ∣ (Int.toNat (z % (B64 : Int)) : Int) - z := by
  have hnonneg : 0 ≤ z % (B64 : Int) := Int.emod_nonneg z (by decide)
  rw [Int.toNat_of_nonneg hnonneg]
  have h := Int.mul_ediv_add_emod z (B64 : Int)
  refine ⟨-((z : Int) / (B64 : Int)), ?_⟩
  grind

theorem signedRaw_fxrMulLimbs (x y : Fxr)
    (hlo : -(2 ^ 63 : Int) ≤ fxrMulModel x y)
    (hhi : fxrMulModel x y < (2 ^ 63 : Int)) :
    signedRaw (fxrMulLimbs x y) = fxrMulModel x y := by
  apply signedRaw_eq_of_dvd hlo hhi
  rw [raw_fxrMulLimbs, fxrMulModel_eq_terms]
  exact zMod_sub_cong (fxrMulTerms x y)


-- Literal bit supplied by `mp_iNTT`/`inner_fxr_div`: `x >> (i-33)` for
-- `i >= 33`, otherwise zero.
def innerDivBit (x i : Nat) : Nat :=
  if 33 ≤ i then (x / 2 ^ (i - 33)) % 2 else 0

theorem innerDivBit_shift (x i : Nat) :
    innerDivBit x (i + 1) = (x * 2 ^ 32 / 2 ^ i) % 2 := by
  unfold innerDivBit
  by_cases hi : 33 ≤ i + 1
  · rw [if_pos hi]
    have hi' : 32 ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hcomm : x * 2 ^ 32 = 2 ^ 32 * x := Nat.mul_comm _ _
    rw [hpow, hcomm]
    rw [Nat.mul_div_mul_left x (2 ^ (i - 32)) (Nat.pow_pos (by decide))]
    have hexp : i + 1 - 33 = i - 32 := by omega
    rw [hexp]
  · rw [if_neg hi]
    have hi' : i ≤ 31 := by omega
    have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hdet : x * 2 ^ 32 = (x * 2 ^ (32 - i)) * 2 ^ i := by
      rw [hpow]
      ac_rfl
    rw [hdet]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    rw [Nat.mul_comm (x * 2 ^ (32 - i)) (2 ^ i)]
    rw [Nat.mul_div_right _ hpos]
    have hw : x * 2 ^ (32 - i) = 2 * (x * 2 ^ (31 - i)) := by
      have hstep : 2 ^ (32 - i) = 2 * 2 ^ (31 - i) := by
        rw [show 32 - i = (31 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hstep]
      ac_rfl
    rw [hw]
    have hm : (2 * (x * 2 ^ (31 - i))) % 2 = 0 := by
      rw [Nat.mul_mod]
      simp
    simpa [Nat.mul_comm] using hm

-- Prefix-quotient form of the 64-step restoring division loop.  The
-- quotient is accumulated bit by bit (`2*q + b`), which equals the C
-- shifted-bit quotient at the end.
def innerDivPrefixLoop (x y : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, q, num => (q, num)
  | remaining + 1, q, num =>
      let b := if y ≤ num then 1 else 0
      let bit := innerDivBit x remaining
      innerDivPrefixLoop x y remaining (2 * q + b)
        ((num - b * y) * 2 + bit)

theorem div_pow_step (D i : Nat) :
    D / 2 ^ i = 2 * (D / 2 ^ (i + 1)) + (D / 2 ^ i) % 2 := by
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have hdiv : D / 2 ^ (i + 1) = (D / 2 ^ i) / 2 := by
    rw [hpow, Nat.div_div_eq_div_mul]
  have h := Nat.div_add_mod (D / 2 ^ i) 2
  rw [← hdiv] at h
  exact h.symm

theorem innerDivPrefixLoop_spec (x y : Nat) (hy : 0 < y) :
    ∀ (i q num : Nat),
      (x * 2 ^ 32) / 2 ^ i = 2 * y * q + num → num < 2 * y →
      (innerDivPrefixLoop x y (i + 1) q num).1 = (x * 2 ^ 32) / y ∧
      (innerDivPrefixLoop x y (i + 1) q num).2 =
        2 * ((x * 2 ^ 32) % y) := by
  intro i
  induction i with
  | zero =>
      intro q num hrel hnum
      rw [Nat.pow_zero, Nat.div_one] at hrel
      have hbit0 : innerDivBit x 0 = 0 := by
        unfold innerDivBit
        simp
      let b := if y ≤ num then 1 else 0
      have hloop : innerDivPrefixLoop x y (0 + 1) q num =
          (2 * q + b, (num - b * y) * 2) := by
        dsimp only [innerDivPrefixLoop, b]
        rw [hbit0]
        rfl
      rw [hloop]
      dsimp only
      have hD : x * 2 ^ 32 = y * (2 * q + b) + (num - b * y) := by
        dsimp [b]
        split <;> rename_i hb <;> grind
      have hsub : num - b * y < y := by
        dsimp [b]
        split <;> rename_i hb <;> omega
      have hq : (2 * q + b) * y ≤ x * 2 ^ 32 := by
        rw [hD]
        rw [Nat.mul_comm (2 * q + b) y]
        exact Nat.le_add_right _ _
      have hhi : x * 2 ^ 32 < (2 * q + b + 1) * y := by
        rw [hD]; grind
      have hdiv : (x * 2 ^ 32) / y = 2 * q + b :=
        Nat.div_eq_of_lt_le hq hhi
      have hmod : (x * 2 ^ 32) % y = num - b * y := by
        have hcomm : x * 2 ^ 32 = (num - b * y) + y * (2 * q + b) := by
          rw [hD]; ac_rfl
        rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
      constructor
      · exact hdiv.symm
      · rw [hmod]
        dsimp [b]
        split <;> rename_i hb <;> grind
  | succ i ih =>
      intro q num hrel hnum
      let b := if y ≤ num then 1 else 0
      let bit := innerDivBit x (i + 1)
      have hloop : innerDivPrefixLoop x y (i + 1 + 1) q num =
          innerDivPrefixLoop x y (i + 1) (2 * q + b)
            ((num - b * y) * 2 + bit) := by
        dsimp only [innerDivPrefixLoop, b, bit]
      rw [hloop]
      have hbit_lt : bit < 2 := by
        dsimp [bit, innerDivBit]
        split
        · exact Nat.mod_lt _ (by decide)
        · decide
      have hnum' : (num - b * y) * 2 + bit < 2 * y := by
        dsimp [b]
        split <;> rename_i hb <;> omega
      have hbit_shift : (x * 2 ^ 32 / 2 ^ i) % 2 = bit := by
        dsimp [bit]
        rw [innerDivBit_shift]
      have hstep := div_pow_step (x * 2 ^ 32) i
      rw [hbit_shift] at hstep
      have hrel' : x * 2 ^ 32 / 2 ^ i = 2 * y * (2 * q + b) +
          ((num - b * y) * 2 + bit) := by
        dsimp [b]
        split <;> rename_i hb
        · rw [hrel] at hstep
          rw [hstep]
          grind
        · rw [hrel] at hstep
          rw [hstep]
          grind
      exact ih (2 * q + b) ((num - b * y) * 2 + bit) hrel' hnum'

theorem innerDivPrefixLoop_final (x y : Nat) (hy : 0 < y)
    (hinit : x / 2 ^ 31 < 2 * y) :
    (innerDivPrefixLoop x y 64 0 ((x * 2 ^ 32) / 2 ^ 63)).1 =
        (x * 2 ^ 32) / y ∧
      (innerDivPrefixLoop x y 64 0 ((x * 2 ^ 32) / 2 ^ 63)).2 =
        2 * ((x * 2 ^ 32) % y) := by
  have hnum : (x * 2 ^ 32) / 2 ^ 63 < 2 * y := by
    have hpow : 2 ^ 63 = 2 ^ 32 * 2 ^ 31 := by decide
    have hcomm : x * 2 ^ 32 = 2 ^ 32 * x := Nat.mul_comm _ _
    have hdiv : (x * 2 ^ 32) / 2 ^ 63 = x / 2 ^ 31 := by
      rw [hpow, hcomm]
      exact Nat.mul_div_mul_left x (2 ^ 31) (Nat.pow_pos (by decide))
    rw [hdiv]
    exact hinit
  have hrel : (x * 2 ^ 32) / 2 ^ 63 = 2 * y * 0 +
      (x * 2 ^ 32) / 2 ^ 63 := by rw [Nat.mul_zero, Nat.zero_add]
  simpa using innerDivPrefixLoop_spec x y hy 63 0 ((x * 2 ^ 32) / 2 ^ 63)
    hrel hnum


-- Literal C-style loop with quotient bits placed at their positions.
def innerDivRawLoop (x y : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, q, num => (q, num)
  | remaining + 1, q, num =>
      let b := if y ≤ num then 1 else 0
      let bit := innerDivBit x remaining
      innerDivRawLoop x y remaining (q + b * 2 ^ remaining)
        ((num - b * y) * 2 + bit)

theorem innerDivRawLoop_eq_prefix (x y : Nat) :
    ∀ (remaining qp num : Nat),
      innerDivRawLoop x y remaining (qp * 2 ^ remaining) num =
        innerDivPrefixLoop x y remaining qp num := by
  intro remaining
  induction remaining with
  | zero =>
      intro qp num
      simp [innerDivRawLoop, innerDivPrefixLoop]
  | succ remaining ih =>
      intro qp num
      dsimp [innerDivRawLoop, innerDivPrefixLoop]
      have harg : qp * 2 ^ (remaining + 1) +
          (if y ≤ num then 1 else 0) * 2 ^ remaining =
          (2 * qp + (if y ≤ num then 1 else 0)) * 2 ^ remaining := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ remaining) 2]
        grind
      rw [harg]
      exact ih (2 * qp + (if y ≤ num then 1 else 0)) _

theorem innerDivRawLoop_final (x y : Nat) (hy : 0 < y)
    (hinit : x / 2 ^ 31 < 2 * y) :
    (innerDivRawLoop x y 64 0 (x / 2 ^ 31)).1 = (x * 2 ^ 32) / y ∧
      (innerDivRawLoop x y 64 0 (x / 2 ^ 31)).2 =
        2 * ((x * 2 ^ 32) % y) := by
  have hpow : 2 ^ 63 = 2 ^ 32 * 2 ^ 31 := by decide
  have hcomm : x * 2 ^ 32 = 2 ^ 32 * x := Nat.mul_comm _ _
  have hdiv : (x * 2 ^ 32) / 2 ^ 63 = x / 2 ^ 31 := by
    rw [hpow, hcomm]
    exact Nat.mul_div_mul_left x (2 ^ 31) (Nat.pow_pos (by decide))
  have hpre := innerDivPrefixLoop_final x y hy hinit
  have hraw := innerDivRawLoop_eq_prefix x y 64 0 ((x * 2 ^ 32) / 2 ^ 63)
  rw [hdiv] at hraw
  rw [hraw]
  simpa [hdiv] using hpre

-- Signed mathematical model of the bit-loop division (no zero-divisor
-- path; half-away rounding on magnitudes, then sign).
def innerFxrDivModel (n d : Int) : Int :=
  if hd : d = 0 then 0 else
    let ad := d.natAbs
    let D := n.natAbs * 2 ^ 32
    let q0 := D / ad
    let r := D % ad
    let qr := if 2 * r ≥ ad then q0 + 1 else q0
    if (n < 0) = (d < 0) then (qr : Int) else -(qr : Int)

def innerFxrDivLoopSigned (n d : Int) : Int :=
  if hd : d = 0 then 0 else
    let ax := n.natAbs
    let ay := d.natAbs
    let st := innerDivRawLoop ax ay 64 0 (ax / 2 ^ 31)
    let qr := if ay ≤ st.2 then st.1 + 1 else st.1
    if (n < 0) = (d < 0) then (qr : Int) else -(qr : Int)

theorem innerFxrDivLoopSigned_eq_model (n d : Int)
    (hinit : n.natAbs / 2 ^ 31 < 2 * d.natAbs) :
    innerFxrDivLoopSigned n d = innerFxrDivModel n d := by
  unfold innerFxrDivLoopSigned innerFxrDivModel
  by_cases hd : d = 0
  · simp [hd]
  · have hay : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have hfinal := innerDivRawLoop_final n.natAbs d.natAbs hay hinit
    simp only [hd, dif_neg, not_false_eq_true]
    rw [hfinal.1, hfinal.2]


theorem nat_round_contract (N ad : Nat) (had : 0 < ad) :
    let q0 := N / ad
    let r := N % ad
    let qr := if 2 * r ≥ ad then q0 + 1 else q0
    ((qr : Int) * (ad : Int) - (N : Int)).natAbs ≤ (ad : Int).natAbs := by
  dsimp only
  have hdec0 := Nat.div_add_mod N ad
  have hdec : (N / ad) * ad + N % ad = N := by
    rw [Nat.mul_comm ad (N / ad)] at hdec0
    exact hdec0
  have hrlt := Nat.mod_lt N had
  by_cases hround : 2 * (N % ad) ≥ ad
  · rw [if_pos hround]
    have herr : ((N / ad + 1 : Nat) : Int) * (ad : Int) - (N : Int) =
        ((ad - N % ad : Nat) : Int) := by
      have hnat : (N / ad + 1) * ad = N + (ad - N % ad) := by
        rw [Nat.add_mul, Nat.one_mul]
        have hle : N % ad ≤ ad := Nat.le_of_lt hrlt
        omega
      have hcast : (((N / ad + 1) * ad : Nat) : Int) =
          (N : Int) + ((ad - N % ad : Nat) : Int) := by
        have := congrArg (fun k : Nat => (k : Int)) hnat
        simpa only [Int.natCast_add] using this
      rw [← Int.natCast_mul, hcast]
      grind
    rw [herr, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.sub_le ad (N % ad)
  · rw [if_neg hround]
    have herr : ((N / ad : Nat) : Int) * (ad : Int) - (N : Int) =
        -((N % ad : Nat) : Int) := by
      have hcast : (((N / ad) * ad : Nat) : Int) =
          (N : Int) - ((N % ad : Nat) : Int) := by
        have hsum := congrArg (fun k : Nat => (k : Int)) hdec
        have hcast' : (((N / ad) * ad : Nat) : Int) +
            ((N % ad : Nat) : Int) = (N : Int) := by
          simpa only [Int.natCast_add] using hsum
        omega
      rw [← Int.natCast_mul, hcast]
      grind
    rw [herr, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    omega

theorem innerFxrDivModel_contract (n d : Int) (hd : d ≠ 0) :
    ((innerFxrDivModel n d) * d - n * pow2 32).natAbs ≤ d.natAbs := by
  have hadpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  unfold innerFxrDivModel
  simp only [dif_neg hd]
  let ad := d.natAbs
  let N := n.natAbs * 2 ^ 32
  let q0 := N / ad
  let r := N % ad
  let qr := if 2 * r ≥ ad then q0 + 1 else q0
  have hround := nat_round_contract N ad hadpos
  have hD : (N : Int) = (n.natAbs : Int) * pow2 32 := by
    have hpow : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := by decide
    dsimp [N, pow2]
  let s : Int := if (n < 0) = (d < 0) then 1 else -1
  let sg : Int := if d < 0 then -1 else 1
  have hs : (if (n < 0) = (d < 0) then (qr : Int) else -(qr : Int)) =
      s * (qr : Int) := by
    dsimp [s]
    split <;> simp
  rw [hs]
  have hd_eq : d = ad * sg := by
    dsimp [ad, sg]
    split
    · rename_i hneg
      have hna : (d.natAbs : Int) = -d :=
        Int.ofNat_natAbs_of_nonpos (by omega)
      rw [hna]
      grind
    · rename_i hnonneg
      have hna : (d.natAbs : Int) = d :=
        Int.natAbs_of_nonneg (by omega)
      rw [hna]
      grind
  have hn_eq : n = s * sg * (n.natAbs : Int) := by
    dsimp [s, sg]
    by_cases hn : n < 0 <;> by_cases hdk : d < 0
    · have hna : (n.natAbs : Int) = -n :=
        Int.ofNat_natAbs_of_nonpos (by omega)
      simp [hn, hdk]
      rw [hna]
      grind
    · have hna : (n.natAbs : Int) = -n :=
        Int.ofNat_natAbs_of_nonpos (by omega)
      simp [hn, hdk]
      rw [hna]
      grind
    · have hna : (n.natAbs : Int) = n :=
        Int.natAbs_of_nonneg (by omega)
      simp [hn, hdk]
      rw [hna]
    · have hna : (n.natAbs : Int) = n :=
        Int.natAbs_of_nonneg (by omega)
      simp [hn, hdk]
      rw [hna]
  have hdiff : (s * (qr : Int)) * d - n * pow2 32 =
      (s * sg) * ((qr : Int) * (ad : Int) - (n.natAbs : Int) * pow2 32) := by
    rw [hd_eq, hn_eq]
    grind
  have hsgn : (s * sg).natAbs = 1 := by
    dsimp [s, sg]
    split <;> split <;> decide
  rw [hdiff, Int.natAbs_mul, hsgn, Nat.one_mul]
  rw [← hD]
  simpa [ad, N, q0, r, qr] using hround


theorem fxrRound_contract_of_div {n d q : Int}
    (hdiv' : (q * d - n * pow2 32).natAbs ≤ d.natAbs) :
    (((fxrRoundModel q * d - n) * pow2 32).natAbs) ≤
      d.natAbs * (2147483648 + 1) := by
  let k := fxrRoundModel q
  have h32 : pow2 32 = 4294967296 := by decide
  have hround := fxrRoundModel_error q
  have hround_abs : (k * pow2 32 - q).natAbs ≤ 2147483648 := by
    have h1 : -(2147483648 : Int) ≤ k * pow2 32 - q := by
      have hp : pow2 31 = 2147483648 := by decide
      rw [← hp]; exact hround.1
    have h2 : k * pow2 32 - q ≤ (2147483648 : Int) := by
      have hp : pow2 31 = 2147483648 := by decide
      rw [← hp]; exact hround.2
    by_cases hx : 0 ≤ k * pow2 32 - q
    · have habs : ((k * pow2 32 - q).natAbs : Int) = k * pow2 32 - q :=
        Int.natAbs_of_nonneg hx
      have hInt : ((k * pow2 32 - q).natAbs : Int) ≤ (2147483648 : Int) := by
        omega
      exact Int.ofNat_le.mp hInt
    · have hxneg : k * pow2 32 - q ≤ 0 := by omega
      have habs : ((k * pow2 32 - q).natAbs : Int) = -(k * pow2 32 - q) :=
        Int.ofNat_natAbs_of_nonpos hxneg
      have hInt : ((k * pow2 32 - q).natAbs : Int) ≤ (2147483648 : Int) := by
        omega
      exact Int.ofNat_le.mp hInt
  have hid : ((k * d - n) * pow2 32) =
      (k * pow2 32 - q) * d + (q * d - n * pow2 32) := by
    dsimp [k]
    rw [h32]
    grind
  rw [hid]
  have hsum := Int.natAbs_add_le ((k * pow2 32 - q) * d)
    (q * d - n * pow2 32)
  have hmul : ((k * pow2 32 - q) * d).natAbs =
      (k * pow2 32 - q).natAbs * d.natAbs := Int.natAbs_mul _ _
  rw [hmul] at hsum
  have hprod : (k * pow2 32 - q).natAbs * d.natAbs ≤
      2147483648 * d.natAbs := Nat.mul_le_mul_right d.natAbs hround_abs
  have hsum' : (k * pow2 32 - q).natAbs * d.natAbs +
      (q * d - n * pow2 32).natAbs ≤
      2147483648 * d.natAbs + d.natAbs := Nat.add_le_add hprod hdiv'
  have heq : 2147483648 * d.natAbs + d.natAbs =
      d.natAbs * (2147483648 + 1) := by
    rw [Nat.mul_comm d.natAbs (2147483648 + 1), Nat.add_mul,
      Nat.one_mul, Nat.mul_comm 2147483648 d.natAbs]
  have hle := Nat.le_trans hsum hsum'
  rwa [heq] at hle

theorem innerFxrRoundDivModel_contract (n d : Int) (hd : d ≠ 0) :
    (((fxrRoundModel (innerFxrDivModel n d) * d - n) * pow2 32).natAbs) ≤
      d.natAbs * (2147483648 + 1) :=
  fxrRound_contract_of_div (innerFxrDivModel_contract n d hd)

def innerFxrRoundDivList (num den : List Int) : List Int :=
  List.zipWith (fun n d => fxrRoundModel (innerFxrDivModel n d)) num den

def innerFxrRoundDivArray {n : Nat} (num den : Fin n → Int) : Fin n → Int :=
  fun i => fxrRoundModel (innerFxrDivModel (num i) (den i))

theorem arrayToList_innerRoundDiv {n : Nat} (num den : Fin n → Int) :
    arrayToList (innerFxrRoundDivArray num den) =
      innerFxrRoundDivList (arrayToList num) (arrayToList den) := by
  apply List.ext_getElem
  · simp [arrayToList, innerFxrRoundDivArray, innerFxrRoundDivList,
      List.length_zipWith]
  · intro i h1 h2
    simp [arrayToList, innerFxrRoundDivArray, innerFxrRoundDivList,
      List.getElem_ofFn, List.getElem_zipWith]

theorem innerFxrRoundDivArray_contract {n : Nat} (num den : Fin n → Int)
    (hd : ∀ i : Fin n, den i ≠ 0) (i : Fin n) :
    (((fxrRoundModel (innerFxrDivModel (num i) (den i)) * den i -
        num i) * pow2 32).natAbs) ≤
      (den i).natAbs * (2147483648 + 1) :=
  innerFxrRoundDivModel_contract (num i) (den i) (hd i)


-- C two's-complement absolute value on raw bits.
def fxrAbsRaw (x : Fxr) : Nat :=
  if raw x < 9223372036854775808 then raw x else B64 - raw x

theorem fxrAbsRaw_eq_natAbs (x : Fxr) : fxrAbsRaw x = (signedRaw x).natAbs := by
  have hraw := raw_lt x
  unfold fxrAbsRaw signedRaw
  by_cases h : raw x < 9223372036854775808
  · rw [if_pos h, if_pos h]
    have hna : (((raw x : Int)).natAbs) = raw x :=
      Int.natCast_inj.mp (Int.natAbs_of_nonneg (Int.natCast_nonneg (raw x)))
    exact hna.symm
  · rw [if_neg h, if_neg h]
    have hneg : (raw x : Int) - (B64 : Int) ≤ 0 := by
      have h64 : (B64 : Int) = 18446744073709551616 := by decide
      omega
    have hcast : (((raw x : Int) - (B64 : Int)).natAbs : Int) =
        (B64 : Int) - (raw x : Int) := by
      rw [Int.ofNat_natAbs_of_nonpos hneg]
      grind
    have hsub : ((B64 - raw x : Nat) : Int) =
        (B64 : Int) - (raw x : Int) := by
      rw [Int.natCast_sub (Nat.le_of_lt hraw)]
    apply Int.natCast_inj.mp
    rw [hsub]
    exact hcast.symm

def innerFxrDivFromFxr (x y : Fxr) : Int :=
  let sx := signedRaw x
  let sy := signedRaw y
  let ax := fxrAbsRaw x
  let ay := fxrAbsRaw y
  if sy = 0 then 0 else
    let st := innerDivRawLoop ax ay 64 0 (ax / 2 ^ 31)
    let qr := if ay ≤ st.2 then st.1 + 1 else st.1
    if (sx < 0) = (sy < 0) then (qr : Int) else -(qr : Int)

theorem innerFxrDivFromFxr_eq_model (x y : Fxr)
    (hfit : (signedRaw x).natAbs / 2 ^ 31 < 2 * (signedRaw y).natAbs) :
    innerFxrDivFromFxr x y = innerFxrDivModel (signedRaw x) (signedRaw y) := by
  unfold innerFxrDivFromFxr
  rw [fxrAbsRaw_eq_natAbs x, fxrAbsRaw_eq_natAbs y]
  exact innerFxrDivLoopSigned_eq_model (signedRaw x) (signedRaw y) hfit

end FixedPoint
