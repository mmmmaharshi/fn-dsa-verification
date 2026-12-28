/-
  FixedPoint/Contracts.lean

  Explicit formal statements of the Newton-kernel assumptions A1-A3 used by
  the fixed-point FN-DSA range certificate. These are Prop-valued contracts,
  not axioms. The complete-chain theorem remains unconditional given Safe5;
  linking concrete C kernels to these contracts is a separate proof task.
-/

import FixedPoint.Basic

namespace FixedPoint

/-- A1: universal reciprocal envelope.  For raw Q64 x in the documented
    `fpr_inv` domain [1, 2^31) (raw [2^64, 2^95)), the output is within one
    raw ULP of 2^128 / x,
    expressed with exact integer inequalities. -/
def ReciprocalContract (inv : Int → Int) : Prop :=
  ∀ x : Int, pow2 64 ≤ x → x < pow2 95 →
    (inv x - 1) * x ≤ pow2 128 ∧ pow2 128 ≤ (inv x + 1) * x

/-- A2: universal square-root envelope.  For raw Q64 x in [2^64, 2^95),
    the output is non-negative and within two raw ULPs of
    sqrt(x * 2^64), expressed by exact squared integer inequalities. -/
def SqrtContract (sqrt : Int → Int) : Prop :=
  ∀ x : Int, pow2 64 ≤ x → x < pow2 95 →
    let y := sqrt x
    0 ≤ y ∧ (y - 2) * (y - 2) ≤ x * pow2 64 ∧
      x * pow2 64 ≤ (y + 2) * (y + 2)

/-- A3: universal fused multiply-reciprocal envelope.  For raw x in
    [2^64, 2^95):
      * if |a| < x (quotient magnitude below 1), output is within 1 raw ULP
        of a*2^64/x;
      * otherwise output has relative error at most 2^-63 plus 1 raw ULP.
    The relative branch is written as the exact integer inequality
      |out*x - a*2^64| * 2^63 <= x*2^63 + |a|*2^64. -/
def FusedMulRecipContract (mr : Int → Int → Int) : Prop :=
  ∀ a x : Int, pow2 64 ≤ x → x < pow2 95 →
    let out := mr a x
    let num := a * pow2 64
    if -x < a ∧ a < x then
      (out - 1) * x ≤ num ∧ num ≤ (out + 1) * x
    else
      ((out * x - num).natAbs : Int) * pow2 63 ≤
        x * pow2 63 + (a.natAbs : Int) * pow2 64

theorem A1_reciprocal_universal (inv : Int → Int)
    (h : ReciprocalContract inv) :
    ∀ x : Int, pow2 64 ≤ x → x < pow2 95 →
      (inv x - 1) * x ≤ pow2 128 ∧ pow2 128 ≤ (inv x + 1) * x := h

theorem A2_sqrt_universal (sqrt : Int → Int)
    (h : SqrtContract sqrt) :
    ∀ x : Int, pow2 64 ≤ x → x < pow2 95 →
      let y := sqrt x
      0 ≤ y ∧ (y - 2) * (y - 2) ≤ x * pow2 64 ∧
        x * pow2 64 ≤ (y + 2) * (y + 2) := h

theorem A3_fused_mul_recip_universal (mr : Int → Int → Int)
    (h : FusedMulRecipContract mr) :
    ∀ a x : Int, pow2 64 ≤ x → x < pow2 95 →
      let out := mr a x
      let num := a * pow2 64
      if -x < a ∧ a < x then
        (out - 1) * x ≤ num ∧ num ≤ (out + 1) * x
      else
        ((out * x - num).natAbs : Int) * pow2 63 ≤
          x * pow2 63 + (a.natAbs : Int) * pow2 64 := h


/-- Ideal raw reciprocal: floor(2^128 / x).  This is a mathematical
    benchmark for A1; proving the concrete C kernel equals or stays within
    one ULP of this floor is the remaining kernel proof. -/
def idealRecip (x : Int) : Int :=
  Int.fdiv (pow2 128) x

/-- Universal proof that the ideal floor reciprocal satisfies the A1
    contract on the documented domain. -/
theorem idealRecip_satisfies_A1 : ReciprocalContract idealRecip := by
  intro x hxlo hxhi
  have hxpos : 0 < x := by
    have hpos : 0 < pow2 64 := pow2_pos 64
    omega
  have hdecomp : Int.fdiv (pow2 128) x * x + Int.fmod (pow2 128) x = pow2 128 :=
    Int.fdiv_mul_add_fmod (pow2 128) x
  have hr0 : 0 ≤ Int.fmod (pow2 128) x := Int.fmod_nonneg_of_pos _ hxpos
  have hr1 : Int.fmod (pow2 128) x < x := Int.fmod_lt_of_pos _ hxpos
  dsimp [ReciprocalContract, idealRecip] at *
  have hsub : (Int.fdiv (pow2 128) x - 1) * x =
      Int.fdiv (pow2 128) x * x - x := by
    rw [Int.sub_mul, Int.one_mul]
  have hadd : (Int.fdiv (pow2 128) x + 1) * x =
      Int.fdiv (pow2 128) x * x + x := by
    rw [Int.add_mul, Int.one_mul]
  constructor
  · rw [hsub]
    omega
  · rw [hadd]
    omega


/-- Ideal fused multiply-reciprocal: floor(a * 2^64 / x). -/
def idealMulRecip (a x : Int) : Int :=
  Int.fdiv (a * pow2 64) x

/-- Universal proof that the ideal floor multiply-reciprocal satisfies A3
    on the corrected domain. -/
theorem idealMulRecip_satisfies_A3 : FusedMulRecipContract idealMulRecip := by
  intro a x hxlo hxhi
  have hxpos : 0 < x := by
    have hpos : 0 < pow2 64 := pow2_pos 64
    omega
  have hdecomp :
      Int.fdiv (a * pow2 64) x * x + Int.fmod (a * pow2 64) x =
        a * pow2 64 :=
    Int.fdiv_mul_add_fmod (a * pow2 64) x
  have hr0 : 0 ≤ Int.fmod (a * pow2 64) x :=
    Int.fmod_nonneg_of_pos (a * pow2 64) hxpos
  have hr1 : Int.fmod (a * pow2 64) x < x :=
    Int.fmod_lt_of_pos (a * pow2 64) hxpos
  dsimp [FusedMulRecipContract, idealMulRecip]
  by_cases hsmall : -x < a ∧ a < x
  · rw [if_pos hsmall]
    constructor
    · -- (q - 1) * x <= num
      have hsub : (Int.fdiv (a * pow2 64) x - 1) * x =
          Int.fdiv (a * pow2 64) x * x - x := by
        rw [Int.sub_mul, Int.one_mul]
      rw [hsub]
      omega
    · -- num <= (q + 1) * x
      have hadd : (Int.fdiv (a * pow2 64) x + 1) * x =
          Int.fdiv (a * pow2 64) x * x + x := by
        rw [Int.add_mul, Int.one_mul]
      rw [hadd]
      omega
  · rw [if_neg hsmall]
    -- relative branch: |q*x - num| = r < x
    have hdiff : Int.fdiv (a * pow2 64) x * x - a * pow2 64 =
        -(Int.fmod (a * pow2 64) x) := by omega
    have hnat : ((Int.fdiv (a * pow2 64) x * x - a * pow2 64).natAbs : Int) =
        Int.fmod (a * pow2 64) x := by
      rw [hdiff]
      have hna : (-(Int.fmod (a * pow2 64) x)).natAbs =
          (Int.fmod (a * pow2 64) x).natAbs := Int.natAbs_neg _
      rw [hna]
      exact Int.natAbs_of_nonneg hr0
    rw [hnat]
    have hpowpos : 0 < pow2 63 := pow2_pos 63
    have hnatA : (0 : Int) ≤ (a.natAbs : Int) := by
      exact Int.natCast_nonneg a.natAbs
    have hrle : Int.fmod (a * pow2 64) x ≤ x := by omega
    have hpow63 : 0 ≤ pow2 63 := by omega
    have hpow64 : 0 ≤ pow2 64 := by have := pow2_pos 64; omega
    have hmul : Int.fmod (a * pow2 64) x * pow2 63 ≤ x * pow2 63 :=
      Int.mul_le_mul_of_nonneg_right hrle hpow63
    have hnonneg : 0 ≤ (a.natAbs : Int) * pow2 64 :=
      Int.mul_nonneg hnatA hpow64
    omega

end FixedPoint
