/-
  FixedPoint/ValidatorDjjGS.lean

  Validator Gram-Schmidt norm bound implies Djj range safety without
  any reducedness assumption.  The validator computes, at each of the n
  complex roots, the term q^2 / ||(f,g)||^2, and accepts when the average
  over the n roots is at most 16823 (the rounded 1.17^2*q threshold).
  If the sum of the n nonnegative terms is at most n*16823, then every
  single term is at most n*16823.  Scaling by 2^64 gives the raw Djj
  diagonal bound n*16823*2^64, which is below 2^95 at both FIPS degrees.

  This module formalizes the exact ordered-field implication over `Rat`
  terms (the same algebra holds over the real root sum) and its integer
  scaled Djj corollaries.
-/

import FixedPoint.ValidatorRootBound

namespace FixedPoint

theorem rat_sum_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.sum_cons]
      exact Rat.add_nonneg (h a (by simp))
        (ih (fun x hx => h x (by simp [hx])))

theorem rat_le_sum_of_mem {l : List Rat} {x : Rat}
    (hnn : ∀ y ∈ l, 0 ≤ y) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have htail := rat_sum_nonneg as (fun y hy => hnn y (by simp [hy]))
        have hle : x + 0 ≤ x + as.sum := (Rat.add_le_add_left).mpr htail
        simpa [Rat.add_zero] using hle
      · have hmemle := ih (fun y hy => hnn y (by simp [hy])) hmem
        have ha0 : (0 : Rat) ≤ a := hnn a (by simp)
        have hle : as.sum + 0 ≤ as.sum + a := (Rat.add_le_add_left).mpr ha0
        have htail_le : as.sum ≤ a + as.sum := by
          have h' : as.sum ≤ as.sum + a := by simpa [Rat.add_zero] using hle
          rw [Rat.add_comm] at h'
          exact h'
        exact Rat.le_trans hmemle htail_le

theorem rat_le_of_sum_le {l : List Rat} {C x : Rat}
    (hnn : ∀ y ∈ l, 0 ≤ y) (hsum : l.sum ≤ C) (hx : x ∈ l) : x ≤ C :=
  Rat.le_trans (rat_le_sum_of_mem hnn hx) hsum

/-- Per-frequency validator term q^2 S^2 / rt3. -/
def gsTerm (num rt3 : Rat) : Rat := num / rt3

theorem gsTerm_le_to_num_le {num rt3 C : Rat} (hrt3 : 0 < rt3)
    (hterm : gsTerm num rt3 ≤ C) : num ≤ C * rt3 := by
  dsimp [gsTerm] at hterm
  have hm := Rat.mul_le_mul_of_nonneg_right hterm (Rat.le_of_lt hrt3)
  have hcancel : num / rt3 * rt3 = num :=
    Rat.div_mul_cancel (Rat.ne_of_gt hrt3)
  rwa [hcancel] at hm

/-- Passing the validator's average Gram-Schmidt check bounds every root
    term by n*B. -/
theorem validator_gs_terms_each_le {n B : Nat} {terms : List Rat}
    (_hlen : terms.length = n)
    (hnn : ∀ x ∈ terms, 0 ≤ x)
    (hsum : terms.sum ≤ ((n * B : Nat) : Rat)) :
    ∀ x ∈ terms, x ≤ ((n * B : Nat) : Rat) := by
  intro x hx
  exact rat_le_of_sum_le hnn hsum hx

theorem validator_gs_each_512 {terms : List Rat}
    (_hlen : terms.length = 512)
    (hnn : ∀ x ∈ terms, 0 ≤ x)
    (hsum : terms.sum ≤ ((512 * 16823 : Nat) : Rat)) :
    ∀ x ∈ terms, x ≤ ((512 * 16823 : Nat) : Rat) :=
  validator_gs_terms_each_le (n := 512) (B := 16823) _hlen hnn hsum

theorem validator_gs_each_1024 {terms : List Rat}
    (_hlen : terms.length = 1024)
    (hnn : ∀ x ∈ terms, 0 ≤ x)
    (hsum : terms.sum ≤ ((1024 * 16823 : Nat) : Rat)) :
    ∀ x ∈ terms, x ≤ ((1024 * 16823 : Nat) : Rat) :=
  validator_gs_terms_each_le (n := 1024) (B := 16823) _hlen hnn hsum

theorem gs_512_constant_fits :
    ((512 * 16823 : Int) * pow2 64) < pow2 95 := by decide

theorem gs_1024_constant_fits :
    ((1024 * 16823 : Int) * pow2 64) < pow2 95 := by decide

theorem gs_512_constant_fits_rat :
    (((512 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) <
      ((pow2 95 : Int) : Rat) := by
  rw [← Rat.intCast_mul]
  exact Rat.intCast_lt_intCast.mpr gs_512_constant_fits

theorem gs_1024_constant_fits_rat :
    (((1024 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) <
      ((pow2 95 : Int) : Rat) := by
  rw [← Rat.intCast_mul]
  exact Rat.intCast_lt_intCast.mpr gs_1024_constant_fits

/-- Scaled integer Djj bound from a per-root Gram-Schmidt term bound
    `q^2 S^2 <= (n*16823) rt3`. -/
theorem validator_djj_fits_from_gs_512 {rt3 : Int}
    (hgs : 12289 ^ 2 * (pow2 64) ^ 2 ≤ (512 * 16823) * rt3) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤
        (512 * 16823 * pow2 64) * rt3 ∧
      (512 * 16823 : Int) * pow2 64 < pow2 95 := by
  constructor
  · have hS : (0 : Int) < pow2 64 := pow2_pos 64
    have hm := Int.mul_le_mul_of_nonneg_right hgs (Int.le_of_lt hS)
    have hL : (12289 ^ 2 * (pow2 64) ^ 2) * pow2 64 =
        12289 ^ 2 * (pow2 64) ^ 3 := by grind
    have hR : ((512 * 16823) * rt3) * pow2 64 =
        (512 * 16823 * pow2 64) * rt3 := by grind
    rwa [hL, hR] at hm
  · exact gs_512_constant_fits

theorem validator_djj_fits_from_gs_1024 {rt3 : Int}
    (hgs : 12289 ^ 2 * (pow2 64) ^ 2 ≤ (1024 * 16823) * rt3) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤
        (1024 * 16823 * pow2 64) * rt3 ∧
      (1024 * 16823 : Int) * pow2 64 < pow2 95 := by
  constructor
  · have hS : (0 : Int) < pow2 64 := pow2_pos 64
    have hm := Int.mul_le_mul_of_nonneg_right hgs (Int.le_of_lt hS)
    have hL : (12289 ^ 2 * (pow2 64) ^ 2) * pow2 64 =
        12289 ^ 2 * (pow2 64) ^ 3 := by grind
    have hR : ((1024 * 16823) * rt3) * pow2 64 =
        (1024 * 16823 * pow2 64) * rt3 := by grind
    rwa [hL, hR] at hm
  · exact gs_1024_constant_fits

/-- Rational-field version: a single validator root term at most n*16823
    yields the scaled Djj bound in the same arithmetic. -/
theorem validator_gs_term_to_num_512 {rt3 : Rat} (hrt3 : 0 < rt3)
    (hterm : gsTerm (((12289 : Int) : Rat) ^ 2 *
      (((pow2 64 : Int) : Rat) ^ 2)) rt3 ≤
        ((512 * 16823 : Nat) : Rat)) :
    ((12289 : Int) : Rat) ^ 2 * (((pow2 64 : Int) : Rat) ^ 3) ≤
        (((512 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) * rt3 := by
  have hgs := gsTerm_le_to_num_le hrt3 hterm
  have hS : (0 : Rat) < ((pow2 64 : Int) : Rat) :=
    Rat.intCast_pos.mpr (pow2_pos 64)
  have hm := Rat.mul_le_mul_of_nonneg_right hgs (Rat.le_of_lt hS)
  have hC : ((512 * 16823 : Nat) : Rat) = ((512 * 16823 : Int) : Rat) := by
    simp
  rw [hC] at hm
  have hL : ((12289 : Int) : Rat) ^ 2 * ((pow2 64 : Int) : Rat) ^ 2 *
      ((pow2 64 : Int) : Rat) =
      ((12289 : Int) : Rat) ^ 2 * ((pow2 64 : Int) : Rat) ^ 3 := by grind
  have hR : ((512 * 16823 : Int) : Rat) * rt3 * ((pow2 64 : Int) : Rat) =
      (((512 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) * rt3 := by grind
  rwa [hL, hR] at hm

/-- End-to-end ordered-field form at Falcon-512: if the validator's list
    of n nonnegative Gram-Schmidt root terms has sum at most n*16823 and
    contains the designated root term q^2 S^2 / rt3, then that root obeys
    the scaled Djj bound and the bound constant fits below 2^95. -/
theorem validator_gs_512_implies_djj {terms : List Rat} {rt3 : Rat}
    (_hlen : terms.length = 512)
    (hnn : ∀ x ∈ terms, 0 ≤ x)
    (hsum : terms.sum ≤ ((512 * 16823 : Nat) : Rat))
    (hrt3 : 0 < rt3)
    (hmem : gsTerm (((12289 : Int) : Rat) ^ 2 *
      (((pow2 64 : Int) : Rat) ^ 2)) rt3 ∈ terms) :
    ((12289 : Int) : Rat) ^ 2 * (((pow2 64 : Int) : Rat) ^ 3) ≤
        (((512 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) * rt3 ∧
      (((512 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) <
        ((pow2 95 : Int) : Rat) := by
  have hterm := validator_gs_each_512 _hlen hnn hsum
    (gsTerm (((12289 : Int) : Rat) ^ 2 *
      (((pow2 64 : Int) : Rat) ^ 2)) rt3) hmem
  exact ⟨validator_gs_term_to_num_512 hrt3 hterm, gs_512_constant_fits_rat⟩

theorem validator_gs_term_to_num_1024 {rt3 : Rat} (hrt3 : 0 < rt3)
    (hterm : gsTerm (((12289 : Int) : Rat) ^ 2 *
      (((pow2 64 : Int) : Rat) ^ 2)) rt3 ≤
        ((1024 * 16823 : Nat) : Rat)) :
    ((12289 : Int) : Rat) ^ 2 * (((pow2 64 : Int) : Rat) ^ 3) ≤
        (((1024 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) * rt3 := by
  have hgs := gsTerm_le_to_num_le hrt3 hterm
  have hS : (0 : Rat) < ((pow2 64 : Int) : Rat) :=
    Rat.intCast_pos.mpr (pow2_pos 64)
  have hm := Rat.mul_le_mul_of_nonneg_right hgs (Rat.le_of_lt hS)
  have hC : ((1024 * 16823 : Nat) : Rat) = ((1024 * 16823 : Int) : Rat) := by
    simp
  rw [hC] at hm
  have hL : ((12289 : Int) : Rat) ^ 2 * ((pow2 64 : Int) : Rat) ^ 2 *
      ((pow2 64 : Int) : Rat) =
      ((12289 : Int) : Rat) ^ 2 * ((pow2 64 : Int) : Rat) ^ 3 := by grind
  have hR : ((1024 * 16823 : Int) : Rat) * rt3 * ((pow2 64 : Int) : Rat) =
      (((1024 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) * rt3 := by grind
  rwa [hL, hR] at hm

theorem validator_gs_1024_implies_djj {terms : List Rat} {rt3 : Rat}
    (_hlen : terms.length = 1024)
    (hnn : ∀ x ∈ terms, 0 ≤ x)
    (hsum : terms.sum ≤ ((1024 * 16823 : Nat) : Rat))
    (hrt3 : 0 < rt3)
    (hmem : gsTerm (((12289 : Int) : Rat) ^ 2 *
      (((pow2 64 : Int) : Rat) ^ 2)) rt3 ∈ terms) :
    ((12289 : Int) : Rat) ^ 2 * (((pow2 64 : Int) : Rat) ^ 3) ≤
        (((1024 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) * rt3 ∧
      (((1024 * 16823 : Int) : Rat) * ((pow2 64 : Int) : Rat)) <
        ((pow2 95 : Int) : Rat) := by
  have hterm := validator_gs_each_1024 _hlen hnn hsum
    (gsTerm (((12289 : Int) : Rat) ^ 2 *
      (((pow2 64 : Int) : Rat) ^ 2)) rt3) hmem
  exact ⟨validator_gs_term_to_num_1024 hrt3 hterm, gs_1024_constant_fits_rat⟩

end FixedPoint
