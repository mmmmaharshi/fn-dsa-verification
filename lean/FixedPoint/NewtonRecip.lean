/-
  FixedPoint/NewtonRecip.lean

  Algebraic model of one Newton reciprocal iteration as used by
  fxp_recip_fast (y' = y*(2 - x*y)), with exact quadratic residual
  identity and a one-step error-reduction corollary for normalized
  residual magnitude <= 1.
-/

import FixedPoint.Recip

namespace FixedPoint

/-- One Newton reciprocal iteration on exact integer-scaled quantities. -/
def recipNewtonStep (x y : Int) : Int :=
  y * (2 - x * y)

theorem one_sub_t_mul_two_sub_t (t : Int) :
    1 - t * (2 - t) = (1 - t) * (1 - t) := by
  rw [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_sub]
  rw [Int.mul_comm t 2, Int.mul_one]
  omega

/-- Exact residual-squaring identity for one Newton reciprocal step:
    the new error is the square of the old error. -/
theorem recipNewtonStep_error_sq (x y : Int) :
    1 - x * recipNewtonStep x y = (1 - x * y) * (1 - x * y) := by
  dsimp [recipNewtonStep]
  rw [← Int.mul_assoc x y (2 - x * y)]
  exact one_sub_t_mul_two_sub_t (x * y)

/-- For normalized integer residual with |e| <= 1, one Newton step does
    not increase the residual magnitude (and squares it). -/
theorem recipNewtonStep_error_reduction {x y : Int}
    (hlo : -(1 : Int) ≤ 1 - x * y) (hhi : 1 - x * y ≤ 1) :
    (1 - x * recipNewtonStep x y).natAbs ≤ (1 - x * y).natAbs := by
  have hs := recipNewtonStep_error_sq x y
  have hcases : 1 - x * y = -1 ∨ 1 - x * y = 0 ∨ 1 - x * y = 1 := by
    omega
  rcases hcases with h | h | h
  · rw [h] at hs ⊢
    -- goal with residual after step; use hs to rewrite
    rw [hs]
    decide
  · rw [h] at hs ⊢
    rw [hs]
    decide
  · rw [h] at hs ⊢
    rw [hs]
    decide


/-- `n` exact Newton reciprocal iterations. -/
def recipNewtonIter : Nat → Int → Int → Int
  | 0, _, y => y
  | n + 1, x, y => recipNewtonStep x (recipNewtonIter n x y)

/-- Repeated squaring of a normalized residual. -/
def sqIter : Nat → Int → Int
  | 0, e => e
  | n + 1, e => sqIter n e * sqIter n e

/-- After `n` exact Newton steps, the normalized residual is the `n`-fold
    square of the initial residual. -/
theorem recipNewtonIter_residual (n : Nat) (x y : Int) :
    1 - x * recipNewtonIter n x y = sqIter n (1 - x * y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    dsimp [recipNewtonIter, sqIter]
    rw [recipNewtonStep_error_sq (x := x) (y := recipNewtonIter n x y)]
    rw [ih]

theorem sqIter_zero (n : Nat) : sqIter n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [sqIter]; rw [ih]; decide

theorem sqIter_one (n : Nat) : sqIter n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [sqIter]; rw [ih]; decide

theorem sqIter_bounds {n : Nat} {e : Int}
    (hlo : -(1 : Int) ≤ e) (hhi : e ≤ 1) :
    -(1 : Int) ≤ sqIter n e ∧ sqIter n e ≤ 1 := by
  have hcases : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  rcases hcases with h | h | h
  · subst h
    induction n with
    | zero => decide
    | succ n ih =>
      dsimp [sqIter]
      have hsq : sqIter n (-1) = -1 ∨ sqIter n (-1) = 0 ∨
          sqIter n (-1) = 1 := by
        have := ih
        omega
      rcases hsq with hsq | hsq | hsq <;> rw [hsq] <;> decide
  · subst h
    rw [sqIter_zero]
    decide
  · subst h
    rw [sqIter_one]
    decide

/-- If the normalized initial residual has magnitude at most 1, every
    further exact Newton iterate stays within that bound. -/
theorem recipNewtonIter_residual_stays {n : Nat} {x y : Int}
    (hlo : -(1 : Int) ≤ 1 - x * y) (hhi : 1 - x * y ≤ 1) :
    -(1 : Int) ≤ 1 - x * recipNewtonIter n x y ∧
      1 - x * recipNewtonIter n x y ≤ 1 := by
  rw [recipNewtonIter_residual]
  have hb := sqIter_bounds (n := n) hlo hhi
  exact hb


/-! ### Rounded fixed-point Newton step -/

theorem mulQ64_error_bound (x y : Int) :
    -pow2 63 ≤ mulQ 64 x y * pow2 64 - x * y ∧
      mulQ 64 x y * pow2 64 - x * y ≤ pow2 63 := by
  have h := roundTiesUp_error 64 (by decide : 1 ≤ 64) (x * y)
  simpa [mulQ] using h

/-- First rounding error of the fixed-point Newton reciprocal step. -/
def recipRoundR1 (x y : Int) : Int :=
  mulQ 64 x y * pow2 64 - x * y

/-- Second rounding error of the fixed-point Newton reciprocal step. -/
def recipRoundR2 (x y : Int) : Int :=
  newtonRecipStep x y * pow2 64 - y * (twoRaw - mulQ 64 x y)

/-- Exact decomposition of one rounded fixed-point Newton step.
    With `P = 2^64`, `u = mulQ 64 x y` and `w = newtonRecipStep x y`,
    the rounding errors `r1 = u*P - x*y` and `r2 = w*P - y*(2P - u)`
    satisfy `|r1|, |r2| ≤ 2^63`, and the scaled residual obeys
    `P^2 * (P^2 - x*w) = (P^2 - x*y)^2 + x*y*r1 - x*P*r2`. -/
theorem newtonRecipStep_round_decomp (x y : Int) :
    -pow2 63 ≤ recipRoundR1 x y ∧ recipRoundR1 x y ≤ pow2 63 ∧
      -pow2 63 ≤ recipRoundR2 x y ∧ recipRoundR2 x y ≤ pow2 63 ∧
      pow2 64 * pow2 64 * (pow2 64 * pow2 64 - x * newtonRecipStep x y) =
        (pow2 64 * pow2 64 - x * y) * (pow2 64 * pow2 64 - x * y) +
          x * y * recipRoundR1 x y -
            x * pow2 64 * recipRoundR2 x y := by
  have h1 := mulQ64_error_bound x y
  have h2 := mulQ64_error_bound y (twoRaw - mulQ 64 x y)
  have htwo : twoRaw = pow2 64 + pow2 64 := by
    dsimp [twoRaw]
    omega
  refine ⟨h1.1, h1.2, h2.1, h2.2, ?_⟩
  dsimp [recipRoundR1, recipRoundR2, newtonRecipStep]
  rw [htwo]
  simp [Int.mul_sub, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega


/-- One-sided residual bounds for the rounded fixed-point Newton step on
    non-negative inputs, obtained from the exact decomposition and the
    two `2^63` rounding bounds. -/
theorem newtonRecipStep_residual_bounds {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let P := pow2 64
    let e := P * P - x * y
    let E := P * P - x * newtonRecipStep x y
    let M := x * y * pow2 63 + x * P * pow2 63
    P * P * E ≤ e * e + M ∧ e * e - M ≤ P * P * E := by
  rcases newtonRecipStep_round_decomp x y with ⟨h1lo, h1hi, h2lo, h2hi, hId⟩
  have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
  have hxP : 0 ≤ x * pow2 64 := Int.mul_nonneg hx (by decide)
  have hterm1u : x * y * recipRoundR1 x y ≤ x * y * pow2 63 :=
    Int.mul_le_mul_of_nonneg_left h1hi hxy
  have hterm1l : -(x * y * pow2 63) ≤ x * y * recipRoundR1 x y := by
    have h := Int.mul_le_mul_of_nonneg_left h1lo hxy
    rw [Int.mul_neg] at h
    exact h
  have hterm2u : -(x * pow2 64 * recipRoundR2 x y) ≤ x * pow2 64 * pow2 63 := by
    have hneg : -(recipRoundR2 x y) ≤ pow2 63 := by omega
    have h := Int.mul_le_mul_of_nonneg_left hneg hxP
    have heq : x * pow2 64 * -(recipRoundR2 x y) =
        -(x * pow2 64 * recipRoundR2 x y) := by
      rw [Int.mul_neg]
    rwa [heq] at h
  have hterm2l : -(x * pow2 64 * pow2 63) ≤
      -(x * pow2 64 * recipRoundR2 x y) := by
    have hneg : -(pow2 63) ≤ recipRoundR2 x y := by omega
    have h := Int.mul_le_mul_of_nonneg_left h2hi hxP
    have heq : x * pow2 64 * recipRoundR2 x y ≤
        x * pow2 64 * pow2 63 := h
    omega
  have hupper := Int.add_le_add (Int.add_le_add_left hterm1u
    ((pow2 64 * pow2 64 - x * y) * (pow2 64 * pow2 64 - x * y))) hterm2u
  have hlower := Int.add_le_add (Int.add_le_add_left hterm1l
    ((pow2 64 * pow2 64 - x * y) * (pow2 64 * pow2 64 - x * y))) hterm2l
  constructor
  · rw [hId]
    omega
  · rw [hId]
    omega

/-! ### Rounded multi-step contraction -/


theorem sq_le_bound {e Q : Int} (hlo : -Q ≤ e) (hhi : e ≤ Q) (hQ : 0 ≤ Q) :
    e * e ≤ Q * Q := by
  by_cases he : 0 ≤ e
  · exact Int.mul_le_mul hhi hhi he hQ
  · have hneg0 : 0 ≤ -e := by omega
    have hnegQ : -e ≤ Q := by omega
    have h := Int.mul_le_mul hnegQ hnegQ hneg0 hQ
    rwa [Int.neg_mul_neg] at h

theorem recipM_bound {x y : Int} (hx0 : 0 ≤ x) (hxhi : x < pow2 95)
    (hxy_lo : 0 ≤ y)
    (helo : -pow2 127 ≤ pow2 128 - x*y)
    (hehi : pow2 128 - x*y ≤ pow2 127) :
    x*y*pow2 63 + x*pow2 64*pow2 63 ≤ pow2 224 := by
  have hpow128 : pow2 128 = 2*pow2 127 := by decide
  have hxy : x*y ≤ 3*pow2 127 := by omega
  have hxle : x ≤ pow2 95 := by omega
  have hQ : (0:Int) ≤ pow2 63 := by decide
  have h1 : x*y*pow2 63 ≤ 3*pow2 127*pow2 63 :=
    Int.mul_le_mul_of_nonneg_right hxy hQ
  have h1b : 3*pow2 127*pow2 63 ≤ pow2 192 := by decide
  have hP : (0:Int) ≤ pow2 64 := by decide
  have h2 : x*pow2 64*pow2 63 ≤ pow2 95 * pow2 64 * pow2 63 := by
    have h := Int.mul_le_mul_of_nonneg_right hxle hP
    exact Int.mul_le_mul_of_nonneg_right h hQ
  have h2b : pow2 95 * pow2 64 * pow2 63 ≤ pow2 222 := by decide
  have hconst : pow2 192 + pow2 222 ≤ pow2 224 := by decide
  omega

theorem newtonRecipStep_contracts_pos {x y : Int} (hx0 : 0 ≤ x) (hxhi : x < pow2 95)
    (hy0 : 0 ≤ y)
    (helo : -pow2 127 ≤ pow2 128 - x*y)
    (hehi : pow2 128 - x*y ≤ pow2 127)
    (hfloor : pow2 97 ≤ pow2 128 - x*y) :
    (pow2 128 - x*newtonRecipStep x y ≤ pow2 128 - x*y) ∧
    (-(pow2 128 - x*y) ≤ pow2 128 - x*newtonRecipStep x y) := by
  have hP2eq : pow2 64 * pow2 64 = pow2 128 := by decide
  have hP2pos : 0 < pow2 128 := by decide
  have hbounds := newtonRecipStep_residual_bounds hx0 hy0
  dsimp only at hbounds
  rw [hP2eq] at hbounds
  have hM224 := recipM_bound hx0 hxhi hy0 helo hehi
  have hUpRaw : pow2 128 * (pow2 128 - x*newtonRecipStep x y) ≤
      (pow2 128 - x*y)*(pow2 128 - x*y) + (x*y*pow2 63 + x*pow2 64*pow2 63) := hbounds.1
  have hLowRaw : (pow2 128 - x*y)*(pow2 128 - x*y) -
      (x*y*pow2 63 + x*pow2 64*pow2 63) ≤
      pow2 128 * (pow2 128 - x*newtonRecipStep x y) := hbounds.2
  have hP2e_ge : pow2 127 ≤ pow2 128 - (pow2 128 - x*y) := by
    have h2 : pow2 128 - pow2 127 = pow2 127 := by decide
    omega
  have hpow127le : pow2 127 ≤ pow2 128 := by decide
  have hxy_nonneg : 0 ≤ x*y := by
    have hH : pow2 128 - pow2 127 = pow2 127 := by decide
    omega
  have hp97 : (0:Int) ≤ pow2 97 := by decide
  have hprod_hi : pow2 97 * pow2 127 ≤ (pow2 128 - x*y) * (pow2 128 - (pow2 128 - x*y)) :=
    Int.mul_le_mul hfloor hP2e_ge (by decide) (by omega)
  have hprod_hi_eq : (pow2 128 - x*y) * (pow2 128 - (pow2 128 - x*y)) =
      pow2 128 * (pow2 128 - x*y) - (pow2 128 - x*y)*(pow2 128 - x*y) := by
    have h : pow2 128 - (pow2 128 - x*y) = x*y := by omega
    rw [h]
    simp [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hprod_const : pow2 97 * pow2 127 = pow2 128 * pow2 96 := by decide
  have hP2B : pow2 128 * pow2 96 = pow2 224 := by decide
  have hS_up : (pow2 128 - x*y)*(pow2 128 - x*y) + pow2 128 * pow2 96 ≤
      pow2 128 * (pow2 128 - x*y) := by
    rw [hprod_hi_eq, hprod_const] at hprod_hi
    omega
  have hP2e_lo : pow2 127 ≤ (pow2 128 - x*y) + pow2 128 := by
    have hconst : pow2 127 ≤ pow2 128 + pow2 97 := by decide
    omega
  have hprod_lo : pow2 97 * pow2 127 ≤ (pow2 128 - x*y) * ((pow2 128 - x*y) + pow2 128) :=
    Int.mul_le_mul hfloor hP2e_lo (by decide) (by omega)
  have hprod_lo_eq : (pow2 128 - x*y) * ((pow2 128 - x*y) + pow2 128) =
      (pow2 128 - x*y)*(pow2 128 - x*y) + pow2 128 * (pow2 128 - x*y) := by
    rw [Int.mul_add]
    simp [Int.mul_comm]
  have hS_lo : pow2 128 * pow2 96 ≤
      (pow2 128 - x*y)*(pow2 128 - x*y) + pow2 128 * (pow2 128 - x*y) := by
    rw [hprod_lo_eq, hprod_const] at hprod_lo
    omega
  have hUp : pow2 128 * (pow2 128 - x*newtonRecipStep x y) ≤
      pow2 128 * (pow2 128 - x*y) := by
    have hM : x*y*pow2 63 + x*pow2 64*pow2 63 ≤ pow2 128 * pow2 96 := by
      rw [hP2B]
      exact hM224
    omega
  have hLow : pow2 128 * (-(pow2 128 - x*y)) ≤
      pow2 128 * (pow2 128 - x*newtonRecipStep x y) := by
    have hneg : pow2 128 * (-(pow2 128 - x*y)) = -(pow2 128 * (pow2 128 - x*y)) := by
      rw [Int.mul_neg]
    rw [hneg]
    have hM : x*y*pow2 63 + x*pow2 64*pow2 63 ≤ pow2 128 * pow2 96 := by
      rw [hP2B]
      exact hM224
    omega
  constructor
  · exact Int.le_of_mul_le_mul_left hUp hP2pos
  · exact Int.le_of_mul_le_mul_left hLow hP2pos


theorem newtonRecipStep_contracts_neg {x y : Int} (hx0 : 0 ≤ x) (hxhi : x < pow2 95)
    (hy0 : 0 ≤ y)
    (helo : -pow2 127 ≤ pow2 128 - x*y)
    (hehi : pow2 128 - x*y ≤ pow2 127)
    (hfloor : pow2 97 ≤ x*y - pow2 128) :
    (pow2 128 - x*newtonRecipStep x y ≤ x*y - pow2 128) ∧
    (-(x*y - pow2 128) ≤ pow2 128 - x*newtonRecipStep x y) := by
  have hP2eq : pow2 64 * pow2 64 = pow2 128 := by decide
  have hP2pos : 0 < pow2 128 := by decide
  have hbounds := newtonRecipStep_residual_bounds hx0 hy0
  dsimp only at hbounds
  rw [hP2eq] at hbounds
  have hM224 := recipM_bound hx0 hxhi hy0 helo hehi
  have hP2B : pow2 128 * pow2 96 = pow2 224 := by decide
  have hM : x*y*pow2 63 + x*pow2 64*pow2 63 ≤ pow2 128 * pow2 96 := by
    rw [hP2B]; exact hM224
  have hUpRaw : pow2 128 * (pow2 128 - x*newtonRecipStep x y) ≤
      (pow2 128 - x*y)*(pow2 128 - x*y) + (x*y*pow2 63 + x*pow2 64*pow2 63) := hbounds.1
  have hLowRaw : (pow2 128 - x*y)*(pow2 128 - x*y) -
      (x*y*pow2 63 + x*pow2 64*pow2 63) ≤
      pow2 128 * (pow2 128 - x*newtonRecipStep x y) := hbounds.2
  have hteq : pow2 128 - x*y = -(x*y - pow2 128) := by omega
  have hsqeq : (pow2 128 - x*y)*(pow2 128 - x*y) =
      (x*y - pow2 128)*(x*y - pow2 128) := by
    rw [hteq, Int.neg_mul_neg]
  have ht_nonneg : 0 ≤ x*y - pow2 128 := by
    have h1 : pow2 97 ≤ x*y - pow2 128 := hfloor
    have h2 : (0:Int) ≤ pow2 97 := by decide
    omega
  have hd_ge : pow2 127 ≤ pow2 128 - (x*y - pow2 128) := by
    have h2 : pow2 128 - pow2 127 = pow2 127 := by decide
    omega
  have hprod_hi : pow2 97 * pow2 127 ≤
      (x*y - pow2 128) * (pow2 128 - (x*y - pow2 128)) :=
    Int.mul_le_mul hfloor hd_ge (by decide) (by omega)
  have hprod_const : pow2 97 * pow2 127 = pow2 128 * pow2 96 := by decide
  have hdecomp : (x*y - pow2 128) * (pow2 128 - (x*y - pow2 128)) =
      pow2 128 * (x*y - pow2 128) - (x*y - pow2 128)*(x*y - pow2 128) := by
    rw [Int.mul_sub, Int.mul_comm (x*y - pow2 128) (pow2 128)]
  have hS_up : (x*y - pow2 128)*(x*y - pow2 128) + pow2 128 * pow2 96 ≤
      pow2 128 * (x*y - pow2 128) := by
    rw [hprod_const] at hprod_hi
    rw [hdecomp] at hprod_hi
    omega
  have htB : pow2 96 ≤ x*y - pow2 128 := by
    have h : pow2 96 ≤ pow2 97 := by decide
    omega
  have hP2B_le : pow2 128 * pow2 96 ≤ pow2 128 * (x*y - pow2 128) :=
    Int.mul_le_mul (by decide : pow2 128 ≤ pow2 128) htB (by decide) (by decide)
  have htsq_nonneg : 0 ≤ (x*y - pow2 128)*(x*y - pow2 128) :=
    Int.mul_nonneg ht_nonneg ht_nonneg
  have hS_lo : - (pow2 128 * (x*y - pow2 128)) ≤
      (x*y - pow2 128)*(x*y - pow2 128) - pow2 128 * pow2 96 := by
    omega
  have hUp : pow2 128 * (pow2 128 - x*newtonRecipStep x y) ≤
      pow2 128 * (x*y - pow2 128) := by
    rw [hsqeq] at hUpRaw
    omega
  have hLow : pow2 128 * (-(x*y - pow2 128)) ≤
      pow2 128 * (pow2 128 - x*newtonRecipStep x y) := by
    have hneg : pow2 128 * (-(x*y - pow2 128)) = -(pow2 128 * (x*y - pow2 128)) := by
      rw [Int.mul_neg]
    rw [hneg]
    rw [hsqeq] at hLowRaw
    omega
  constructor
  · exact Int.le_of_mul_le_mul_left hUp hP2pos
  · exact Int.le_of_mul_le_mul_left hLow hP2pos


theorem newtonRecipStep_small {x y : Int} (hx0 : 0 ≤ x) (hxhi : x < pow2 95)
    (hy0 : 0 ≤ y)
    (helo : -pow2 97 ≤ pow2 128 - x*y)
    (hehi : pow2 128 - x*y ≤ pow2 97) :
    -pow2 97 ≤ pow2 128 - x*newtonRecipStep x y ∧
      pow2 128 - x*newtonRecipStep x y ≤ pow2 97 := by
  have hP2eq : pow2 64 * pow2 64 = pow2 128 := by decide
  have hP2pos : 0 < pow2 128 := by decide
  have hbounds := newtonRecipStep_residual_bounds hx0 hy0
  dsimp only at hbounds
  rw [hP2eq] at hbounds
  have hbig : pow2 127 ≤ pow2 128 := by decide
  have hc : pow2 97 ≤ pow2 127 := by decide
  have heloH : -pow2 127 ≤ pow2 128 - x*y := by omega
  have hehiH : pow2 128 - x*y ≤ pow2 127 := by omega
  have hM224 := recipM_bound hx0 hxhi hy0 heloH hehiH
  have hP2B : pow2 128 * pow2 96 = pow2 224 := by decide
  have hM : x*y*pow2 63 + x*pow2 64*pow2 63 ≤ pow2 128 * pow2 96 := by
    rw [hP2B]; exact hM224
  have hUpRaw : pow2 128 * (pow2 128 - x*newtonRecipStep x y) ≤
      (pow2 128 - x*y)*(pow2 128 - x*y) + (x*y*pow2 63 + x*pow2 64*pow2 63) := hbounds.1
  have hLowRaw : (pow2 128 - x*y)*(pow2 128 - x*y) -
      (x*y*pow2 63 + x*pow2 64*pow2 63) ≤
      pow2 128 * (pow2 128 - x*newtonRecipStep x y) := hbounds.2
  have hsq : (pow2 128 - x*y)*(pow2 128 - x*y) ≤ pow2 194 := by
    have h := sq_le_bound helo hehi (by decide : (0:Int) ≤ pow2 97)
    have hq : pow2 97 * pow2 97 = pow2 194 := by decide
    rwa [hq] at h
  have hUp : pow2 128 * (pow2 128 - x*newtonRecipStep x y) ≤ pow2 128 * pow2 97 := by
    have hsum : (pow2 128 - x*y)*(pow2 128 - x*y) +
        (x*y*pow2 63 + x*pow2 64*pow2 63) ≤ pow2 194 + pow2 128 * pow2 96 :=
      Int.add_le_add hsq hM
    have hconst : pow2 194 + pow2 128 * pow2 96 ≤ pow2 128 * pow2 97 := by decide
    omega
  have hLow : pow2 128 * (-pow2 97) ≤ pow2 128 * (pow2 128 - x*newtonRecipStep x y) := by
    have hsq0 : 0 ≤ (pow2 128 - x*y)*(pow2 128 - x*y) := by
      rcases Int.le_total 0 (pow2 128 - x*y) with h | h
      · exact Int.mul_nonneg h h
      · have h2 : (pow2 128 - x*y)*(pow2 128 - x*y) =
            (-(pow2 128 - x*y))*(-(pow2 128 - x*y)) := by rw [Int.neg_mul_neg]
        rw [h2]
        exact Int.mul_nonneg (by omega) (by omega)
    have hneg : pow2 128 * (-pow2 97) = -(pow2 128 * pow2 97) := by rw [Int.mul_neg]
    rw [hneg]
    have hconst : pow2 128 * pow2 96 ≤ pow2 128 * pow2 97 := by decide
    omega
  constructor
  · exact Int.le_of_mul_le_mul_left hLow hP2pos
  · exact Int.le_of_mul_le_mul_left hUp hP2pos

/-- One step preserves any scaled residual bound `m >= 2^97`, preserves
    the invariant interval `[-2^127, 2^127]`, and keeps the iterate
    non-negative. -/
theorem newtonRecipStep_bound_strong {x y : Int} (hxlo : pow2 64 ≤ x)
    (hxhi : x < pow2 95) (hy0 : 0 ≤ y)
    (heHlo : -pow2 127 ≤ pow2 128 - x*y)
    (heHhi : pow2 128 - x*y ≤ pow2 127)
    {m : Int} (hm : pow2 97 ≤ m)
    (hemlo : -m ≤ pow2 128 - x*y)
    (hemhi : pow2 128 - x*y ≤ m) :
    -m ≤ pow2 128 - x*newtonRecipStep x y ∧
      pow2 128 - x*newtonRecipStep x y ≤ m ∧
      -pow2 127 ≤ pow2 128 - x*newtonRecipStep x y ∧
      pow2 128 - x*newtonRecipStep x y ≤ pow2 127 ∧
      0 ≤ newtonRecipStep x y := by
  have hx0 : 0 ≤ x := by
    have hp64 : (0:Int) ≤ pow2 64 := by decide
    omega
  have hres : -pow2 127 ≤ pow2 128 - x*newtonRecipStep x y ∧
      pow2 128 - x*newtonRecipStep x y ≤ pow2 127 := by
    by_cases hge : pow2 97 ≤ pow2 128 - x*y
    · have hc := newtonRecipStep_contracts_pos hx0 hxhi hy0 heHlo heHhi hge
      have hHle : pow2 97 ≤ pow2 127 := by decide
      -- derive E bound at H by scaling contract: |E| <= e <= H
      have hee : pow2 128 - x*y ≤ pow2 127 := heHhi
      omega
    · by_cases hneg : pow2 128 - x*y ≤ -pow2 97
      · have hflo : pow2 97 ≤ x*y - pow2 128 := by omega
        have hc := newtonRecipStep_contracts_neg hx0 hxhi hy0 heHlo heHhi hflo
        omega
      · have hsmall : -pow2 97 ≤ pow2 128 - x*y ∧ pow2 128 - x*y ≤ pow2 97 := by omega
        have hc := newtonRecipStep_small hx0 hxhi hy0 hsmall.1 hsmall.2
        have hFle : pow2 97 ≤ pow2 127 := by decide
        omega
  have hmres : -m ≤ pow2 128 - x*newtonRecipStep x y ∧
      pow2 128 - x*newtonRecipStep x y ≤ m := by
    by_cases hge : pow2 97 ≤ pow2 128 - x*y
    · have hc := newtonRecipStep_contracts_pos hx0 hxhi hy0 heHlo heHhi hge
      omega
    · by_cases hneg : pow2 128 - x*y ≤ -pow2 97
      · have hflo : pow2 97 ≤ x*y - pow2 128 := by omega
        have hc := newtonRecipStep_contracts_neg hx0 hxhi hy0 heHlo heHhi hflo
        omega
      · have hsmall : -pow2 97 ≤ pow2 128 - x*y ∧ pow2 128 - x*y ≤ pow2 97 := by omega
        have hc := newtonRecipStep_small hx0 hxhi hy0 hsmall.1 hsmall.2
        omega
  have hwnonneg : 0 ≤ newtonRecipStep x y := by
    have hxpos : 0 < x := by
      have hp : (0:Int) < pow2 64 := by decide
      omega
    have hprod : 0 < x * newtonRecipStep x y := by
      have h1 : x * newtonRecipStep x y = pow2 128 - (pow2 128 - x*newtonRecipStep x y) := by
        rw [Int.mul_comm]
        omega
      have h2 : 0 < pow2 128 - (pow2 128 - x*newtonRecipStep x y) := by
        have hpow : pow2 128 - pow2 127 = pow2 127 := by decide
        have hp127 : 0 < pow2 127 := by decide
        omega
      rwa [h1]
    have hpos := Int.pos_of_mul_pos_right hprod hxpos
    omega
  exact ⟨hmres.1, hmres.2, hres.1, hres.2, hwnonneg⟩

/-- Iterated rounded fixed-point Newton reciprocal map (the model of
    repeated `fxp_recip_fast` Newton corrections). -/
def newtonRecipIter : Nat → Int → Int → Int
  | 0, _, y => y
  | n + 1, x, y => newtonRecipStep x (newtonRecipIter n x y)

/-- Multi-step residual contraction/invariance for the rounded Newton map.
    On `x in [2^64, 2^95)` and non-negative starting `y`, if the initial
    scaled residual `e0 = 2^128 - x*y` lies in `[-2^127, 2^127]`, then all
    iterates stay in that interval, stay non-negative, and obey every
    enclosing bound `[-m, m]` with `m >= 2^97`. -/
theorem newtonRecipIter_residual_bound (n : Nat) {x y : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) (hy0 : 0 ≤ y)
    (he0lo : -pow2 127 ≤ pow2 128 - x*y)
    (he0hi : pow2 128 - x*y ≤ pow2 127)
    {m : Int} (hm : pow2 97 ≤ m)
    (hemlo : -m ≤ pow2 128 - x*y)
    (hemhi : pow2 128 - x*y ≤ m) :
    -m ≤ pow2 128 - x*newtonRecipIter n x y ∧
      pow2 128 - x*newtonRecipIter n x y ≤ m ∧
      -pow2 127 ≤ pow2 128 - x*newtonRecipIter n x y ∧
      pow2 128 - x*newtonRecipIter n x y ≤ pow2 127 ∧
      0 ≤ newtonRecipIter n x y := by
  induction n with
  | zero =>
    exact ⟨hemlo, hemhi, he0lo, he0hi, hy0⟩
  | succ n ih =>
    have hstep := newtonRecipStep_bound_strong hxlo hxhi ih.2.2.2.2
      ih.2.2.1 ih.2.2.2.1 hm ih.1 ih.2.1
    have hstepH := newtonRecipStep_bound_strong hxlo hxhi ih.2.2.2.2
      ih.2.2.1 ih.2.2.2.1 (by decide : pow2 97 ≤ pow2 127)
      ih.2.2.1 ih.2.2.2.1
    exact ⟨hstep.1, hstep.2.1, hstepH.2.2.1, hstepH.2.2.2.1, hstep.2.2.2.2⟩


end FixedPoint
