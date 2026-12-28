/-
  FixedPoint/RecipSchedule.lean

  Formal model of the variable-precision rounding schedule in
  Falcon-FxP-M4 `fxp_recip_fast` (fpr/fxp32.64/ops_c.c):

    32-bit seed and two 32-bit steps (mod 2^32 words)
    one 64-bit step
    one full-width 96-bit final Newton step

  The 64-bit and 96-bit stages are expressed as exact integer truncating
  divisions.  The final stage has an explicit residual decomposition that
  reduces to the scaled form of the proved Newton residual-square identity.
-/

import FixedPoint.NewtonRecip

namespace FixedPoint

/-! ### Word helpers and 32-bit seed steps -/

def u32 (n : Int) : Int := n % pow2 32
def u64 (n : Int) : Int := n % pow2 64

theorem u32_bounds (n : Int) : 0 ≤ u32 n ∧ u32 n < pow2 32 := by
  have hp : 0 < pow2 32 := by decide
  exact ⟨Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n hp⟩

theorem u64_bounds (n : Int) : 0 ≤ u64 n ∧ u64 n < pow2 64 := by
  have hp : 0 < pow2 64 := by decide
  exact ⟨Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n hp⟩

theorem fdiv_bounds_aux {n P : Int} (hP : 0 < P) (hn0 : 0 ≤ n)
    (hnP : n < P * P) :
    0 ≤ Int.fdiv n P ∧ Int.fdiv n P < P := by
  have hdec := Int.fdiv_mul_add_fmod n P
  have hf0 := Int.fmod_nonneg_of_pos n hP
  have hfP := Int.fmod_lt_of_pos n hP
  constructor
  · exact Int.fdiv_nonneg hn0 (by omega)
  · by_cases h : Int.fdiv n P < P
    · exact h
    · have hge : P ≤ Int.fdiv n P := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hge (by omega : (0:Int) ≤ P)
      omega

/-- High 32 bits of a non-negative 64-bit product, then reduced to 32 bits. -/
def mulhi32 (a b : Int) : Int := u32 (Int.fdiv (a * b) (pow2 32))

def neg32 (a : Int) : Int := u32 (-a)
def sub32 (a b : Int) : Int := u32 (a - b)

/-- First Q31 seed word from the compiled `RECIP31` constants. -/
def recipSeed31 (d32 : Int) : Int :=
  sub32 0x69696969 (mulhi32 0xF0F0F0F0 d32)

/-- 32-bit seed plus two Newton update steps against `d[2]`, shifted back
    to Q31 as in the compiled code. -/
def recipStage32 (d32 : Int) : Int :=
  let z := recipSeed31 d32
  let w := mulhi32 z (neg32 (mulhi32 d32 z))
  let t := mulhi32 d32 w
  u32 ((mulhi32 w (sub32 0x80000000 t)) * 8)

theorem recipStage32_bounds (d32 : Int) :
    0 ≤ recipStage32 d32 ∧ recipStage32 d32 < pow2 32 :=
  u32_bounds _

theorem recipStage32_y64_bounds (d32 : Int) :
    0 ≤ recipStage32 d32 * pow2 32 ∧
      recipStage32 d32 * pow2 32 < pow2 64 := by
  have hz := recipStage32_bounds d32
  constructor
  · exact Int.mul_nonneg hz.1 (by decide)
  · have hlt := Int.mul_lt_mul_of_pos_right hz.2 (by decide : (0:Int) < pow2 32)
    have heq : pow2 32 * pow2 32 = pow2 64 := by decide
    rwa [heq] at hlt

/-! ### 64-bit stage -/

/-- C-faithful 64-bit `umul64_shr(...,64)` and `0 - t` wrappers. -/
def recipStage64C (d64 y64 : Int) : Int :=
  let t := u64 (Int.fdiv (d64 * y64) (pow2 64))
  let e := u64 (-t)
  u64 (Int.fdiv (y64 * e) (pow2 64))

/-- Non-wrapping mathematical form of the same 64-bit stage. -/
def recipStage64 (d64 y64 : Int) : Int :=
  let t := Int.fdiv (d64 * y64) (pow2 64)
  let e := pow2 64 - t
  Int.fdiv (y64 * e) (pow2 64)

theorem recipStage64_bounds {d y : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 64) (hy0 : 0 ≤ y) (hyP : y < pow2 64) :
    0 ≤ recipStage64 d y ∧ recipStage64 d y < pow2 64 := by
  have hP : (0:Int) < pow2 64 := by decide
  have hPP : pow2 64 * pow2 64 = pow2 128 := by decide
  have hdyn0 : 0 ≤ d * y := Int.mul_nonneg hd0 hy0
  have hdyP : d * y < pow2 64 * pow2 64 := by
    have h1 : d * y ≤ d * pow2 64 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * pow2 64 < pow2 64 * pow2 64 :=
      Int.mul_lt_mul_of_pos_right hdP hP
    exact Int.lt_of_le_of_lt h1 h2
  rw [hPP] at hdyP
  have ht := fdiv_bounds_aux (P := pow2 64) hP hdyn0 hdyP
  have he0 : 0 ≤ pow2 64 - Int.fdiv (d * y) (pow2 64) := by omega
  have heP : pow2 64 - Int.fdiv (d * y) (pow2 64) ≤ pow2 64 := by omega
  have hye0 : 0 ≤ y * (pow2 64 - Int.fdiv (d * y) (pow2 64)) :=
    Int.mul_nonneg hy0 he0
  have hyeP : y * (pow2 64 - Int.fdiv (d * y) (pow2 64)) <
      pow2 64 * pow2 64 := by
    have h1 : y * (pow2 64 - Int.fdiv (d * y) (pow2 64)) ≤ y * pow2 64 :=
      Int.mul_le_mul_of_nonneg_left heP hy0
    have h2 : y * pow2 64 < pow2 64 * pow2 64 :=
      Int.mul_lt_mul_of_pos_right hyP hP
    exact Int.lt_of_le_of_lt h1 h2
  rw [hPP] at hyeP
  dsimp [recipStage64]
  exact fdiv_bounds_aux hP hye0 hyeP

def recip64RemA (d y : Int) : Int :=
  d * y - Int.fdiv (d * y) (pow2 64) * pow2 64

def recip64RemB (d y : Int) : Int :=
  y * (pow2 64 - Int.fdiv (d * y) (pow2 64)) -
    Int.fdiv (y * (pow2 64 - Int.fdiv (d * y) (pow2 64))) (pow2 64) * pow2 64

theorem recipStage64_decomp (d y : Int) :
    recipStage64 d y * pow2 128 =
      y * (pow2 128 - d * y) + y * recip64RemA d y -
        recip64RemB d y * pow2 64 := by
  let P := pow2 64
  let t := Int.fdiv (d * y) P
  let e := P - t
  let r := Int.fdiv (y * e) P
  have h1 := Int.fdiv_mul_add_fmod (d * y) P
  have h2 := Int.fdiv_mul_add_fmod (y * e) P
  have hP : P * P = pow2 128 := by dsimp [P]; decide
  have ht : t * P = d * y - recip64RemA d y := by
    dsimp [t, recip64RemA, P]; omega
  have hr : r * P = y * e - recip64RemB d y := by
    dsimp [r, e, t, recip64RemB, P]; omega
  have hmul : (r * P) * P = r * pow2 128 := by
    rw [Int.mul_assoc, hP]
  have hstage : recipStage64 d y = r := rfl
  rw [hstage, ← hmul, hr]
  have he : y * (P - t) * P = y * (P * P - d * y) + y * recip64RemA d y := by
    have hsub : (P - t) * P = P * P - t * P := by rw [Int.sub_mul]
    rw [Int.mul_assoc, hsub, ht]
    simp [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [Int.sub_mul, he, hP]

/-- The C-wrapped 64-bit stage agrees with the non-wrapping model when its
    intermediate high word and quotient stay within the word range. -/
theorem recipStage64C_eq {d y : Int}
    (ht0 : 0 ≤ Int.fdiv (d * y) (pow2 64))
    (htpos : 0 < Int.fdiv (d * y) (pow2 64))
    (htP : Int.fdiv (d * y) (pow2 64) < pow2 64)
    (hr0 : 0 ≤ Int.fdiv
      (y * (pow2 64 - Int.fdiv (d * y) (pow2 64))) (pow2 64))
    (hrP : Int.fdiv
      (y * (pow2 64 - Int.fdiv (d * y) (pow2 64))) (pow2 64) < pow2 64) :
    recipStage64C d y = recipStage64 d y := by
  have htmod : u64 (Int.fdiv (d * y) (pow2 64)) =
      Int.fdiv (d * y) (pow2 64) :=
    Int.emod_eq_of_lt ht0 htP
  have hneg : u64 (-(Int.fdiv (d * y) (pow2 64))) =
      pow2 64 - Int.fdiv (d * y) (pow2 64) := by
    dsimp [u64]
    have hrew : -(Int.fdiv (d * y) (pow2 64)) =
        (pow2 64 - Int.fdiv (d * y) (pow2 64)) + (-1) * pow2 64 := by omega
    rw [hrew, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  dsimp [recipStage64C, recipStage64]
  rw [htmod, hneg]
  exact Int.emod_eq_of_lt hr0 hrP

/-! ### Final full-width 96-bit stage -/

/-- E = (2^159 - d*y) >> 32, the compiled 96-bit residual term. -/
def recipEn (d y : Int) : Int := Int.fdiv (pow2 159 - d * y) (pow2 32)

/-- Truncation remainder of the final-stage residual. -/
def recipRem1 (d y : Int) : Int :=
  (pow2 159 - d * y) - recipEn d y * pow2 32


/-- Final unrounded Q126 reciprocal from the compiled final stage. -/
def recipFinalR (d y : Int) : Int :=
  Int.fdiv (y * recipEn d y) (pow2 62)

def recipRem2 (d y : Int) : Int :=
  y * recipEn d y - recipFinalR d y * pow2 62

theorem recipRem1_eq_fmod (d y : Int) :
    recipRem1 d y = (pow2 159 - d * y).fmod (pow2 32) := by
  have h := Int.fdiv_mul_add_fmod (pow2 159 - d * y) (pow2 32)
  dsimp [recipRem1, recipEn]
  omega

theorem recipRem1_bounds (d y : Int) :
    0 ≤ recipRem1 d y ∧ recipRem1 d y < pow2 32 := by
  rw [recipRem1_eq_fmod]
  have hp : 0 < pow2 32 := by decide
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

theorem recipRem2_eq_fmod (d y : Int) :
    recipRem2 d y = (y * recipEn d y).fmod (pow2 62) := by
  have h := Int.fdiv_mul_add_fmod (y * recipEn d y) (pow2 62)
  dsimp [recipRem2, recipFinalR]
  omega

theorem recipRem2_bounds (d y : Int) :
    0 ≤ recipRem2 d y ∧ recipRem2 d y < pow2 62 := by
  rw [recipRem2_eq_fmod]
  have hp : 0 < pow2 62 := by decide
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

/-- Explicit truncation-error bound for the final 96-bit stage on a
    non-negative 63-bit `y` (the compiled Q62 range). -/
theorem recipStageFinal_error_bounds {d y : Int} (hy0 : 0 ≤ y)
    (hy63 : y ≤ pow2 63) :
    0 ≤ y * recipRem1 d y + recipRem2 d y * pow2 32 ∧
      y * recipRem1 d y + recipRem2 d y * pow2 32 ≤
        pow2 95 + pow2 94 := by
  have h1 := recipRem1_bounds d y
  have h2 := recipRem2_bounds d y
  have h1le : recipRem1 d y ≤ pow2 32 := by omega
  have h2le : recipRem2 d y ≤ pow2 62 := by omega
  have hpow32 : (0:Int) ≤ pow2 32 := by decide
  have hpow63 : (0:Int) ≤ pow2 63 := by decide
  have ht1a : y * recipRem1 d y ≤ pow2 63 * recipRem1 d y :=
    Int.mul_le_mul_of_nonneg_right hy63 h1.1
  have ht1b : pow2 63 * recipRem1 d y ≤ pow2 63 * pow2 32 :=
    Int.mul_le_mul_of_nonneg_left h1le hpow63
  have ht1 : y * recipRem1 d y ≤ pow2 95 := by
    have hc : pow2 63 * pow2 32 = pow2 95 := by decide
    have := Int.le_trans ht1a ht1b
    rwa [hc] at this
  have ht2 : recipRem2 d y * pow2 32 ≤ pow2 94 := by
    have ha := Int.mul_le_mul_of_nonneg_right h2le hpow32
    have hc : pow2 62 * pow2 32 = pow2 94 := by decide
    rwa [hc] at ha
  constructor
  · have hn1 : 0 ≤ y * recipRem1 d y := Int.mul_nonneg hy0 h1.1
    have hn2 : 0 ≤ recipRem2 d y * pow2 32 := Int.mul_nonneg h2.1 hpow32
    omega
  · have hsum := Int.add_le_add ht1 ht2
    exact hsum


def recipStageFinal (d y : Int) : Int := recipFinalR d y

/-- Full variable-precision schedule: 32-bit seed and steps, 64-bit step,
    then 96-bit final step. -/
def fxpRecipFastR (d32 d64 d96 : Int) : Int :=
  let y64 := recipStage32 d32 * pow2 32
  let y3 := recipStage64 d64 y64
  recipStageFinal d96 y3

/-- Exact truncation decomposition of the final 96-bit stage. -/
theorem recipStageFinal_decomp (d y : Int) :
    recipFinalR d y * pow2 94 =
      y * (pow2 159 - d * y) -
        (y * recipRem1 d y + recipRem2 d y * pow2 32) := by
  have h2 := Int.fdiv_mul_add_fmod (y * recipEn d y) (pow2 62)
  have hr : recipFinalR d y * pow2 62 = y * recipEn d y - recipRem2 d y := by
    dsimp [recipFinalR, recipRem2]; omega
  have he : recipEn d y * pow2 32 = pow2 159 - d * y - recipRem1 d y := by
    dsimp [recipEn, recipRem1]; omega
  have hmul : (recipFinalR d y * pow2 62) * pow2 32 = recipFinalR d y * pow2 94 := by
    have hp : pow2 62 * pow2 32 = pow2 94 := by decide
    rw [Int.mul_assoc, hp]
  rw [← hmul, hr, Int.sub_mul, Int.mul_assoc y (recipEn d y) (pow2 32), he]
  simp [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The general scaled Newton residual-square identity, with target scale
    `2*T`: `T^2 - x*(y*(2T - x*y)) = (T - x*y)^2`. -/
theorem recipNewtonScaled_residual (T x y : Int) :
    T*T - x * (y * (T + T - x*y)) = (T - x*y)*(T - x*y) := by
  simp [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The proved `recipNewtonStep_error_sq` identity is the `T=1` instance
    of `recipNewtonScaled_residual`. -/
theorem recipNewtonStep_error_sq_scaled (x y : Int) :
    1 - x * recipNewtonStep x y = (1 - x * y)*(1 - x * y) := by
  simpa [recipNewtonStep] using recipNewtonScaled_residual 1 x y

/-- Bridge theorem: the compiled final 96-bit stage satisfies a scaled
    Newton residual-square identity plus the explicit truncation error
    `d * (y*rem1 + rem2*2^32)`. -/
theorem recipStageFinal_residual (d y : Int) :
    let T := pow2 158
    T * T - d * (recipStageFinal d y * pow2 94) =
      (T - d * y) * (T - d * y) +
        d * (y * recipRem1 d y + recipRem2 d y * pow2 32) := by
  intro T
  have hdec := recipStageFinal_decomp d y
  have h2T : pow2 159 = T + T := by dsimp [T]; decide
  rw [h2T] at hdec
  have hscaled := recipNewtonScaled_residual T d y
  dsimp [recipStageFinal] at hdec ⊢
  rw [hdec, Int.mul_sub]
  omega


/-- Coarser final-stage error bound using only `y <= 2^64`. -/
theorem recipStageFinal_error_bounds64 {d y : Int} (hy0 : 0 ≤ y)
    (hy64 : y ≤ pow2 64) :
    0 ≤ y * recipRem1 d y + recipRem2 d y * pow2 32 ∧
      y * recipRem1 d y + recipRem2 d y * pow2 32 ≤
        pow2 96 + pow2 94 := by
  have h1 := recipRem1_bounds d y
  have h2 := recipRem2_bounds d y
  have h1le : recipRem1 d y ≤ pow2 32 := by omega
  have h2le : recipRem2 d y ≤ pow2 62 := by omega
  have hpow32 : (0:Int) ≤ pow2 32 := by decide
  have hpow64 : (0:Int) ≤ pow2 64 := by decide
  have ht1a : y * recipRem1 d y ≤ pow2 64 * recipRem1 d y :=
    Int.mul_le_mul_of_nonneg_right hy64 h1.1
  have ht1b : pow2 64 * recipRem1 d y ≤ pow2 64 * pow2 32 :=
    Int.mul_le_mul_of_nonneg_left h1le hpow64
  have ht1 : y * recipRem1 d y ≤ pow2 96 := by
    have hc : pow2 64 * pow2 32 = pow2 96 := by decide
    have := Int.le_trans ht1a ht1b
    rwa [hc] at this
  have ht2 : recipRem2 d y * pow2 32 ≤ pow2 94 := by
    have ha := Int.mul_le_mul_of_nonneg_right h2le hpow32
    have hc : pow2 62 * pow2 32 = pow2 94 := by decide
    rwa [hc] at ha
  constructor
  · have hn1 : 0 ≤ y * recipRem1 d y := Int.mul_nonneg hy0 h1.1
    have hn2 : 0 ≤ recipRem2 d y * pow2 32 := Int.mul_nonneg h2.1 hpow32
    omega
  · exact Int.add_le_add ht1 ht2

/-- Full-schedule bridge: once the 64-bit stage output lies in the compiled
    non-negative 63-bit range, the complete `fxpRecipFastR` output satisfies
    the final scaled residual identity with the explicit truncation error
    and its bound. -/
theorem fxpRecipFastR_residual_bounds {d32 d64 d96 : Int}
    (hy0 : 0 ≤ recipStage64 d64 (recipStage32 d32 * pow2 32))
    (hy63 : recipStage64 d64 (recipStage32 d32 * pow2 32) ≤ pow2 63) :
    let y := recipStage64 d64 (recipStage32 d32 * pow2 32)
    let T := pow2 158
    T * T - d96 * (fxpRecipFastR d32 d64 d96 * pow2 94) =
      (T - d96 * y) * (T - d96 * y) +
        d96 * (y * recipRem1 d96 y + recipRem2 d96 y * pow2 32) ∧
    0 ≤ y * recipRem1 d96 y + recipRem2 d96 y * pow2 32 ∧
      y * recipRem1 d96 y + recipRem2 d96 y * pow2 32 ≤
        pow2 95 + pow2 94 := by
  intro y T
  have hres := recipStageFinal_residual d96 y
  have herr := recipStageFinal_error_bounds (d := d96) (y := y) hy0 hy63
  have hfx : fxpRecipFastR d32 d64 d96 = recipStageFinal d96 y := rfl
  refine ⟨?_, herr.1, herr.2⟩
  rw [hfx]
  simpa [T] using hres


/-- Full-schedule residual theorem with only the normalized 64-bit input
    bound `0 <= d64 < 2^64`.  The 32-bit stage automatically stays in a
    32-bit word and produces a 64-bit `y`; the 64-bit stage then stays in a
    64-bit word and the final truncation error is bounded by `2^96 + 2^94`. -/
theorem fxpRecipFastR_residual_bounds64 {d32 d64 d96 : Int}
    (hd0 : 0 ≤ d64) (hd64 : d64 < pow2 64) :
    let y := recipStage64 d64 (recipStage32 d32 * pow2 32)
    let T := pow2 158
    T * T - d96 * (fxpRecipFastR d32 d64 d96 * pow2 94) =
      (T - d96 * y) * (T - d96 * y) +
        d96 * (y * recipRem1 d96 y + recipRem2 d96 y * pow2 32) ∧
    0 ≤ y * recipRem1 d96 y + recipRem2 d96 y * pow2 32 ∧
      y * recipRem1 d96 y + recipRem2 d96 y * pow2 32 ≤
        pow2 96 + pow2 94 := by
  intro y T
  have hy := recipStage64_bounds hd0 hd64
    (recipStage32_y64_bounds d32).1 (recipStage32_y64_bounds d32).2
  have hres := recipStageFinal_residual d96 y
  have herr := recipStageFinal_error_bounds64 (d := d96) (y := y)
    hy.1 (by omega)
  have hfx : fxpRecipFastR d32 d64 d96 = recipStageFinal d96 y := rfl
  refine ⟨?_, herr.1, herr.2⟩
  rw [hfx]
  simpa [T] using hres

end FixedPoint
