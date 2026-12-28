/-
  FixedPoint/NTRUSolveWordArith.lean

  Literal 31-bit modular word arithmetic from kgen_inner.h:
  mp_set, mp_add, and mp_sub, with range and congruence proofs modulo p.
-/

import FixedPoint.NTRUSolveNTTArray

namespace FixedPoint

def mpSetModel (v p : Int) : Int :=
  if v < 0 then v + p else v

def mpAddModel (a b p : Int) : Int :=
  if a + b < p then a + b else a + b - p

def mpSubModel (a b p : Int) : Int :=
  if a < b then a - b + p else a - b

theorem mpSet_range {v p : Int} (hp0 : 0 < p) (hlo : -p < v) (hhi : v < p) :
    0 ≤ mpSetModel v p ∧ mpSetModel v p < p := by
  unfold mpSetModel
  split <;> omega

theorem mpSet_congruence (v p : Int) : p ∣ mpSetModel v p - v := by
  unfold mpSetModel
  split
  · refine ⟨1, ?_⟩; grind
  · refine ⟨0, ?_⟩; grind

theorem mpAdd_range {a b p : Int} (ha0 : 0 ≤ a) (hab : a < p)
    (hb0 : 0 ≤ b) (hbb : b < p) :
    0 ≤ mpAddModel a b p ∧ mpAddModel a b p < p := by
  unfold mpAddModel
  split <;> omega

theorem mpAdd_congruence (a b p : Int) : p ∣ mpAddModel a b p - (a + b) := by
  unfold mpAddModel
  split
  · refine ⟨0, ?_⟩; grind
  · refine ⟨-1, ?_⟩; grind

theorem mpSub_range {a b p : Int} (ha0 : 0 ≤ a) (hab : a < p)
    (hb0 : 0 ≤ b) (hbb : b < p) :
    0 ≤ mpSubModel a b p ∧ mpSubModel a b p < p := by
  unfold mpSubModel
  split <;> omega

theorem mpSub_congruence (a b p : Int) : p ∣ mpSubModel a b p - (a - b) := by
  unfold mpSubModel
  split
  · refine ⟨1, ?_⟩; grind
  · refine ⟨0, ?_⟩; grind


def mpHalfModel (a p : Int) : Int :=
  Int.fdiv (a + (if a % 2 = 1 then p else 0)) 2

theorem mpHalf_range {a p : Int} (ha0 : 0 ≤ a) (hap : a < p) (hp : 0 < p) :
    0 ≤ mpHalfModel a p ∧ mpHalfModel a p < p := by
  unfold mpHalfModel
  by_cases h : a % 2 = 1
  · rw [if_pos h]
    have hdec := Int.fdiv_mul_add_fmod (a + p) 2
    have hr0 : 0 ≤ Int.fmod (a + p) 2 := Int.fmod_nonneg_of_pos _ (by decide)
    have hrlt : Int.fmod (a + p) 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
    constructor <;> omega
  · rw [if_neg h]
    rw [show a + 0 = a by omega]
    have hdec := Int.fdiv_mul_add_fmod a 2
    have hr0 : 0 ≤ Int.fmod a 2 := Int.fmod_nonneg_of_pos _ (by decide)
    have hrlt : Int.fmod a 2 < 2 := Int.fmod_lt_of_pos _ (by decide)
    constructor <;> omega

theorem mpHalf_congruence {a p : Int} (ha0 : 0 ≤ a) (hap : a < p) (hp : 0 < p)
    (hpodd : p % 2 = 1) : p ∣ 2 * mpHalfModel a p - a := by
  unfold mpHalfModel
  have h2 : (0 : Int) ≤ 2 := by decide
  by_cases h : a % 2 = 1
  · rw [if_pos h]
    have hrem : Int.fmod (a + p) 2 = 0 := by
      rw [Int.fmod_eq_emod_of_nonneg (a + p) h2]
      rw [Int.add_emod a p 2, h, hpodd]
      decide
    have hdec := Int.fdiv_mul_add_fmod (a + p) 2
    rw [hrem] at hdec
    refine ⟨1, ?_⟩
    omega
  · rw [if_neg h]
    rw [show a + 0 = a by omega]
    have hnonneg : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
    have hlt : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
    have hpar0 : a % 2 = 0 := by omega
    have hrem : Int.fmod a 2 = 0 := by
      rw [Int.fmod_eq_emod_of_nonneg a h2]
      exact hpar0
    have hdec := Int.fdiv_mul_add_fmod a 2
    rw [hrem] at hdec
    refine ⟨0, ?_⟩
    omega


def low32 (x : Int) : Int := Int.fmod x 4294967296

def mpMmulModel (a b p p0i : Int) : Int :=
  let z := a * b
  let r := low32 z
  let w := low32 (r * p0i)
  let t := Int.fdiv (z + w * p) 4294967296
  if t < p then t else t - p

theorem mpMmul_range {a b p p0i : Int}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hp : 0 < p)
    (hab : a * b ≤ p + (p - 1) * 4294967296) :
    0 ≤ mpMmulModel a b p p0i ∧ mpMmulModel a b p p0i < p := by
  have hm : (0 : Int) < 4294967296 := by decide
  have hz0 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  unfold mpMmulModel low32
  let z := a * b
  let r := Int.fmod z 4294967296
  let w := Int.fmod (r * p0i) 4294967296
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos z hm
  have hrlt : r < 4294967296 := Int.fmod_lt_of_pos z hm
  have hw0 : 0 ≤ w := Int.fmod_nonneg_of_pos (r * p0i) hm
  have hwlt : w < 4294967296 := Int.fmod_lt_of_pos (r * p0i) hm
  let t := Int.fdiv (z + w * p) 4294967296
  have hwp0 : 0 ≤ w * p := Int.mul_nonneg hw0 (Int.le_of_lt hp)
  have hN0 : 0 ≤ z + w * p := by omega
  have hwp_le : w * p ≤ (4294967296 - 1) * p := by
    have hwle : w ≤ 4294967296 - 1 := by omega
    exact Int.mul_le_mul_of_nonneg_right hwle (Int.le_of_lt hp)
  have hN_ub : z + w * p < 2 * p * 4294967296 := by
    have hcalc : (4294967296 - 1) * p + p + (p - 1) * 4294967296 =
        2 * p * 4294967296 - 4294967296 := by grind
    have hzle : z ≤ p + (p - 1) * 4294967296 := hab
    omega
  have ht0 : 0 ≤ t := Int.fdiv_nonneg hN0 (Int.le_of_lt hm)
  have hdec := Int.fdiv_mul_add_fmod (z + w * p) 4294967296
  have hrem0 : 0 ≤ Int.fmod (z + w * p) 4294967296 :=
    Int.fmod_nonneg_of_pos _ hm
  have htlt : t < 2 * p := by
    have hmul : t * 4294967296 ≤ z + w * p := by omega
    by_cases h : t < 2 * p
    · exact h
    · have hge : 2 * p ≤ t := by omega
      have hge2 : (2 * p) * 4294967296 ≤ t * 4294967296 :=
        Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hm)
      omega
  change 0 ≤ (if t < p then t else t - p) ∧
    (if t < p then t else t - p) < p
  split <;> omega

theorem mpMmul_congruence {a b p p0i : Int}
    (hp0i : 4294967296 ∣ p * p0i + 1) (hp : 0 < p) :
    p ∣ 4294967296 * mpMmulModel a b p p0i - a * b := by
  have hm : (0 : Int) < 4294967296 := by decide
  have hmne : (4294967296 : Int) ≠ 0 := by decide
  unfold mpMmulModel low32
  let z := a * b
  let A := Int.fdiv z 4294967296
  let r := Int.fmod z 4294967296
  let C := Int.fdiv (r * p0i) 4294967296
  let w := Int.fmod (r * p0i) 4294967296
  change p ∣ 4294967296 *
      (if Int.fdiv (z + w * p) 4294967296 < p then
        Int.fdiv (z + w * p) 4294967296
      else Int.fdiv (z + w * p) 4294967296 - p) - a * b
  have hz : z = A * 4294967296 + r := (Int.fdiv_mul_add_fmod z 4294967296).symm
  have hw : r * p0i = C * 4294967296 + w :=
    (Int.fdiv_mul_add_fmod (r * p0i) 4294967296).symm
  rcases hp0i with ⟨D, hD⟩
  have hN : z + w * p = (A - C * p + r * D) * 4294967296 := by
    grind
  have ht : Int.fdiv (z + w * p) 4294967296 =
      A - C * p + r * D := by
    rw [hN, Int.mul_fdiv_cancel _ hmne]
  rw [ht]
  let t := A - C * p + r * D
  change p ∣ 4294967296 * (if t < p then t else t - p) - a * b
  have hmt : 4294967296 * t = z + w * p := by
    have := congrArg (fun x => x * 4294967296) hN
    grind
  by_cases hcase : t < p
  · rw [if_pos hcase]
    refine ⟨w, ?_⟩
    rw [hmt]
    grind
  · rw [if_neg hcase]
    refine ⟨w - 4294967296, ?_⟩
    have hsplit : 4294967296 * (t - p) - a * b =
        4294967296 * t - a * b - 4294967296 * p := by grind
    rw [hsplit, hmt]
    grind

end FixedPoint
