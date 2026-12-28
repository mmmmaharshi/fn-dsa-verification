/-
  FixedPoint/Basic.lean

  Core exact-integer model of Type 1 fixed-point arithmetic used in the
  fixed-point FN-DSA (FIPS 206) analysis.  Uses only core Lean (no Mathlib).
-/

import Init
import Init.Omega

namespace FixedPoint

/-- `pow2 k = 2^k` as an integer. -/
abbrev pow2 (k : Nat) : Int := (2 : Int) ^ k

/-- Ties-up rounding of an integer `n` by `2^f`:
    floor((n + 2^(f-1)) / 2^f).  `Int.fdiv` is floor division. -/
def roundTiesUp (f : Nat) (n : Int) : Int :=
  Int.fdiv (n + pow2 (f - 1)) (pow2 f)

/-- The exact result, in units of 2^-f, of multiplying two Q*.f values. -/
def mulQ (f : Nat) (x y : Int) : Int :=
  roundTiesUp f (x * y)

/-- `toSigned w x` reduces `x` modulo `2^w` and reads the result as a
    `w`-bit two's-complement signed integer. -/
def toSigned (w : Nat) (x : Int) : Int :=
  let m := pow2 w
  let r := x % m
  if r < pow2 (w - 1) then r else r - m

/-- A value is representable as a signed `w`-bit integer. -/
def Representable (w : Nat) (x : Int) : Prop :=
  -(pow2 (w - 1)) ≤ x ∧ x < pow2 (w - 1)

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  dsimp [pow2]
  exact Int.pow_pos (n := (2 : Int)) (m := k) (by decide)

theorem pow2_succ_eq (f : Nat) (hf : 1 ≤ f) :
    pow2 f = 2 * pow2 (f - 1) := by
  have hf' : f = (f - 1) + 1 := by omega
  rw [hf']
  dsimp [pow2]
  rw [Int.pow_succ]
  rw [Int.mul_comm]

/-! ### Rounding error -/

/-- Ties-up rounding of a product has absolute error at most 1/2 ULP in the
    scaled integer representation: `|round(n) * 2^f - n| ≤ 2^(f-1)`. -/
theorem roundTiesUp_error (f : Nat) (hf : 1 ≤ f) (n : Int) :
    -pow2 (f - 1) ≤ roundTiesUp f n * pow2 f - n ∧
      roundTiesUp f n * pow2 f - n ≤ pow2 (f - 1) := by
  have hdpos : 0 < pow2 f := pow2_pos f
  have hhpos : 0 < pow2 (f - 1) := pow2_pos (f - 1)
  have h2d : pow2 f = 2 * pow2 (f - 1) := pow2_succ_eq f hf
  have hdecomp :
      Int.fdiv (n + pow2 (f - 1)) (pow2 f) * pow2 f +
        Int.fmod (n + pow2 (f - 1)) (pow2 f) = n + pow2 (f - 1) :=
    Int.fdiv_mul_add_fmod (n + pow2 (f - 1)) (pow2 f)
  have hr0 : 0 ≤ Int.fmod (n + pow2 (f - 1)) (pow2 f) :=
    Int.fmod_nonneg_of_pos (n + pow2 (f - 1)) hdpos
  have hr1 : Int.fmod (n + pow2 (f - 1)) (pow2 f) < 2 * pow2 (f - 1) := by
    calc Int.fmod (n + pow2 (f - 1)) (pow2 f)
        < pow2 f := Int.fmod_lt_of_pos (n + pow2 (f - 1)) hdpos
      _ = 2 * pow2 (f - 1) := h2d
  have heq :
      roundTiesUp f n * pow2 f - n =
        pow2 (f - 1) - Int.fmod (n + pow2 (f - 1)) (pow2 f) := by
    dsimp [roundTiesUp]
    omega
  rw [heq]
  omega

/-- Multiplication rounding error in real units (for f = 64):
    the difference between the rounded result and the exact product X*Y/2^64
    is at most 2^-65. -/
theorem mulQ_error_64 (x y : Int) :
    -(pow2 63) ≤ mulQ 64 x y * pow2 64 - x * y ∧
      mulQ 64 x y * pow2 64 - x * y ≤ pow2 63 := by
  simpa [mulQ, pow2] using roundTiesUp_error 64 (by decide) (x * y)

/-! ### Width independence -/

/-- Any integer in the signed `w`-bit range survives the `toSigned w` read. -/
theorem toSigned_of_representable {w : Nat} {x : Int} (hx : Representable w x)
    (hw : 1 ≤ w) :
    toSigned w x = x := by
  dsimp [Representable] at hx
  unfold toSigned
  have hw' : w = (w - 1) + 1 := by omega
  have h2 : pow2 w = 2 * pow2 (w - 1) := pow2_succ_eq w hw
  have hhalfpos : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  by_cases hsign : 0 ≤ x
  · -- x >= 0: its residue is x itself and x < 2^(w-1)
    have hxmod : x % pow2 w = x := by
      apply Int.emod_eq_of_lt
      · exact hsign
      · rw [h2]
        omega
    dsimp only
    rw [hxmod]
    have hlt : x < pow2 (w - 1) := hx.2
    simp [hlt]
  · -- x < 0: residue is x + 2^w, which is >= 2^(w-1)
    have hxlt0 : x < 0 := by omega
    have hxmod : x % pow2 w = x + pow2 w := by
      have hy0 : 0 ≤ x + pow2 w := by
        have hlow := hx.1
        omega
      have hylt : x + pow2 w < pow2 w := by omega
      have hymod : (x + pow2 w) % pow2 w = x + pow2 w :=
        Int.emod_eq_of_lt hy0 hylt
      have hcongr : x % pow2 w = (x + pow2 w) % pow2 w := by
        have hyeq : x + pow2 w = x + 1 * pow2 w := by omega
        rw [hyeq, Int.add_mul_emod_self_right]
      rw [hcongr, hymod]
    dsimp only
    rw [hxmod]
    have hnot : ¬ (x + pow2 w < pow2 (w - 1)) := by
      rw [h2]
      omega
    simp [hnot]

/-- If the correctly rounded product lies in both signed `w`-bit ranges, then
    computing the product with each wrapping representation returns the same
    integer as unbounded arithmetic. -/
theorem mulQ_agree_width {f w1 w2 : Nat} {x y : Int}
    (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (hrep : Representable w1 (mulQ f x y))
    (hrep2 : Representable w2 (mulQ f x y)) :
    toSigned w1 (mulQ f x y) = toSigned w2 (mulQ f x y) ∧
      toSigned w1 (mulQ f x y) = mulQ f x y := by
  have e1 := toSigned_of_representable hrep h1
  have e2 := toSigned_of_representable hrep2 h2
  exact ⟨by rw [e1, e2], e1⟩

/-- The concrete 32.64 vs 64.64 statement: both formats store the same integer
    for a Q*.64 value. If the rounded product fits in 32 integer bits (and
    therefore in 64), the 32.64 and 64.64 kernels return the identical integer.
    32.64 has w = 96 bits (31 integer + sign + 64 fraction);
    64.64 has w = 128 bits (63 integer + sign + 64 fraction). -/
theorem fn_dsa_32_64_vs_64_64 (x y : Int)
    (hrep32 : Representable 96 (mulQ 64 x y))
    (hrep64 : Representable 128 (mulQ 64 x y)) :
    toSigned 96 (mulQ 64 x y) = toSigned 128 (mulQ 64 x y) := by
  exact (mulQ_agree_width (by decide) (by decide) hrep32 hrep64).1


/-- Same exact integer, representable in two signed widths, reads identically. -/
theorem toSigned_width_independent {w1 w2 : Nat} {x : Int}
    (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (hrep1 : Representable w1 x) (hrep2 : Representable w2 x) :
    toSigned w1 x = toSigned w2 x := by
  rw [toSigned_of_representable hrep1 h1,
    toSigned_of_representable hrep2 h2]

end FixedPoint
