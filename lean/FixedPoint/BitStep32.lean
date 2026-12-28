/-
  FixedPoint/BitStep32.lean

  First compiled 32-bit Newton update model:
      t = floor(d*z / 2^32)
      w = floor(z*(2^32 - t) / 2^32)
  matching the first high-word update in `recipStage32`.  The exact
  residual decomposition isolates the squared residual and both
  truncation remainders.
-/

import FixedPoint.SeedBound

namespace FixedPoint

def step32T (d z : Int) : Int := Int.fdiv (d * z) (pow2 32)

def step32R1 (d z : Int) : Int :=
  d * z - step32T d z * pow2 32

def step32W (d z : Int) : Int :=
  Int.fdiv (z * (pow2 32 - step32T d z)) (pow2 32)

def step32R2 (d z : Int) : Int :=
  z * (pow2 32 - step32T d z) - step32W d z * pow2 32

theorem step32T_decomp (d z : Int) :
    step32T d z * pow2 32 + step32R1 d z = d * z := by
  have h := Int.fdiv_mul_add_fmod (d * z) (pow2 32)
  dsimp [step32T, step32R1]
  omega

theorem step32W_decomp (d z : Int) :
    step32W d z * pow2 32 + step32R2 d z =
      z * (pow2 32 - step32T d z) := by
  have h := Int.fdiv_mul_add_fmod (z * (pow2 32 - step32T d z)) (pow2 32)
  dsimp [step32W, step32R2]
  omega

theorem step32W_residual_decomp (d z : Int) :
    pow2 32 * pow2 32 * (d * step32W d z - pow2 62) =
      -(d * z - pow2 63) * (d * z - pow2 63) +
        d * z * step32R1 d z - d * step32R2 d z * pow2 32 := by
  let P := pow2 32
  let u := d * z
  let t := step32T d z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  have hT := step32T_decomp d z
  have hW := step32W_decomp d z
  have ht : t * P = u - r1 := by dsimp [t, P, u, r1]; omega
  have hw : w * P = z * (P - t) - r2 := by dsimp [w, P, t, r2]; omega
  have hdw : d * w * (P * P) = u * (P * P) - u * (u - r1) - d * r2 * P := by
    have hmul := congrArg (fun x => d * P * x) hw
    have hleft : d * P * (w * P) = d * w * (P * P) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hleft] at hmul
    rw [hmul]
    -- RHS d*P*(z*(P-t)-r2)
    have hsplit : d * P * (z * (P - t) - r2) =
        d * P * (z * (P - t)) - d * P * r2 := by rw [Int.mul_sub]
    rw [hsplit]
    have hze : d * P * (z * (P - t)) = u * (P * P) - u * (t * P) := by
      have hsub : z * (P - t) = z * P - z * t := by rw [Int.mul_sub]
      rw [hsub]
      -- d*P*(z*P - z*t) = d*P*(z*P)-d*P*(z*t)
      rw [Int.mul_sub]
      have h1 : d * P * (z * P) = u * (P * P) := by
        dsimp [u]
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have h2 : d * P * (z * t) = u * (t * P) := by
        dsimp [u]
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [h1, h2]
    rw [hze]
    -- replace t*P and commute r2
    have hPcomm : d * P * r2 = d * r2 * P := by
      rw [Int.mul_assoc d P r2, Int.mul_comm P r2, ← Int.mul_assoc d r2 P]
    rw [ht, hPcomm]
  have hL : P * P * (d * w - pow2 62) = d * w * (P * P) - P * P * pow2 62 := by
    rw [Int.mul_sub]
    rw [Int.mul_comm (P * P) (d * w)]
  have hc1 : 2 * pow2 63 = P * P := by dsimp [P]; decide
  have hc2 : pow2 63 * pow2 63 = P * P * pow2 62 := by dsimp [P]; decide
  rw [hL, hdw]
  have hsq := int_sq_sub_expand u (pow2 63)
  have hc1' : 2 * (u * pow2 63) = u * (P * P) := by
    rw [← Int.mul_assoc 2 u (pow2 63), Int.mul_comm 2 u,
      Int.mul_assoc u 2 (pow2 63), hc1]
  change u * (P * P) - u * (u - r1) - d * r2 * P - P * P * pow2 62 =
    -(u - pow2 63) * (u - pow2 63) + u * r1 - d * r2 * P
  rw [Int.neg_mul, hsq, hc1', hc2]
  rw [Int.mul_sub u u r1]
  have hneg : -(u*u - u*(P*P) + P*P*pow2 62) =
      -(u*u) + u*(P*P) - P*P*pow2 62 := by omega
  rw [hneg]
  omega


theorem step32R1_bounds (d z : Int) :
    0 ≤ step32R1 d z ∧ step32R1 d z < pow2 32 := by
  have hp : 0 < pow2 32 := by decide
  have heq : step32R1 d z = Int.fmod (d * z) (pow2 32) := by
    have h := Int.fdiv_mul_add_fmod (d * z) (pow2 32)
    dsimp [step32R1, step32T]
    omega
  rw [heq]
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

theorem step32R2_bounds (d z : Int) :
    0 ≤ step32R2 d z ∧ step32R2 d z < pow2 32 := by
  have hp : 0 < pow2 32 := by decide
  have heq : step32R2 d z =
      Int.fmod (z * (pow2 32 - step32T d z)) (pow2 32) := by
    have h := Int.fdiv_mul_add_fmod (z * (pow2 32 - step32T d z)) (pow2 32)
    dsimp [step32R2, step32W]
    omega
  rw [heq]
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

theorem recipSeed31_bounds (d : Int) :
    0 ≤ recipSeed31 d ∧ recipSeed31 d < pow2 32 := by
  dsimp [recipSeed31, sub32]
  exact u32_bounds _

/-- One compiled 32-bit Newton update contracts the proven seed residual:
    starting from `recipSeed31 d`, the updated word `step32W d (recipSeed31 d)`
    satisfies `|d*w - 2^62| <= 2^55`. -/
theorem step32W_self_contract {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 55) ≤ d * step32W d (recipSeed31 d) - pow2 62 ∧
      d * step32W d (recipSeed31 d) - pow2 62 ≤ pow2 55 := by
  let P := pow2 32
  let z := recipSeed31 d
  let u := d * z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  let E := u - pow2 63
  let X := d * w - pow2 62
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < P := by dsimp [P]; exact hdhi
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hE := recipSeed31_residual_bound hdlo hdhi
  have hEbound : -pow2 59 ≤ E ∧ E ≤ pow2 59 := by dsimp [E, u, z]; exact hE
  have hEsq_nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hEsq : E * E ≤ pow2 118 := by
    have h := sq_le_bound hEbound.1 hEbound.2 (by decide : (0:Int) ≤ pow2 59)
    have hq : pow2 59 * pow2 59 = pow2 118 := by decide
    rwa [hq] at h
  have hEq : E * E = (E) * (E) := rfl
  have hEsq_nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hr1 := step32R1_bounds d z
  have hr2 := step32R2_bounds d z
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hz0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hupper1 : u * r1 ≤ u * P :=
    Int.mul_le_mul_of_nonneg_left (by omega) hu0
  have hupper1' : u * P < P * P * P :=
    Int.mul_lt_mul_of_pos_right huP hPpos
  have hterm1_lo : 0 ≤ u * r1 := Int.mul_nonneg hu0 hr1.1
  have hterm1_hi : u * r1 < pow2 96 := by
    have h1 := Int.lt_of_le_of_lt hupper1 hupper1'
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdr2_lo : 0 ≤ d * r2 := Int.mul_nonneg hd0 hr2.1
  have hdr2_hi : d * r2 < P * P := by
    have h1 : d * r2 ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hterm2_lo : 0 ≤ d * r2 * P :=
    Int.mul_nonneg hdr2_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r2 * P < pow2 96 := by
    have h1 := Int.mul_lt_mul_of_pos_right hdr2_hi hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdec := step32W_residual_decomp d z
  -- rewrite decomposition in local variables
  have hdec' : P * P * X = -(E * E) + u * r1 - d * r2 * P := by
    dsimp [P, X, E, u, r1, r2, z, w] at hdec ⊢
    -- hdec has -(...) * (...) form; convert
    have hneg : -(d * z - pow2 63) * (d * z - pow2 63) =
        -((d * z - pow2 63) * (d * z - pow2 63)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -pow2 119 ≤ -(E * E) + u * r1 - d * r2 * P := by
    have hc : pow2 118 + pow2 96 ≤ pow2 119 := by decide
    omega
  have hRHS_hi : -(E * E) + u * r1 - d * r2 * P ≤ pow2 119 := by
    have hc : pow2 96 ≤ pow2 119 := by decide
    omega
  have hPlow : -(pow2 119) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 119 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP55 : P * P * (-(pow2 55)) = -pow2 119 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(pow2 55)) = -((pow2 32 * pow2 32) * pow2 55) := by
        rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(pow2 55)) ≤ P * P * X := by
      rw [hP55]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP55 : P * P * pow2 55 = pow2 119 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * pow2 55 := by
      rw [hP55]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos


/-- Tightened first 32-bit update bound using `|E| <= 31*2^54`:
    `|d*w - 2^62| <= 2^54`. -/
theorem step32W_self_contract_tight {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 54) ≤ d * step32W d (recipSeed31 d) - pow2 62 ∧
      d * step32W d (recipSeed31 d) - pow2 62 ≤ pow2 54 := by
  let P := pow2 32
  let z := recipSeed31 d
  let u := d * z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  let E := u - pow2 63
  let X := d * w - pow2 62
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < P := by dsimp [P]; exact hdhi
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hE := recipSeed31_residual_bound_tight hdlo hdhi
  have hEbound : -(31 * pow2 54) ≤ E ∧ E ≤ 31 * pow2 54 := by
    have hc : (1928 : Int) * pow2 48 ≤ 31 * pow2 54 := by decide
    dsimp [E, u, z]
    constructor <;> omega
  have hEsq : E * E ≤ 961 * pow2 108 := by
    have h := sq_le_bound hEbound.1 hEbound.2 (by decide : (0:Int) ≤ 31 * pow2 54)
    have hq : (31 * pow2 54) * (31 * pow2 54) = 961 * pow2 108 := by decide
    rwa [hq] at h
  have hEsq_nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hr1 := step32R1_bounds d z
  have hr2 := step32R2_bounds d z
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hz0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hupper1 : u * r1 ≤ u * P :=
    Int.mul_le_mul_of_nonneg_left (by omega) hu0
  have hupper1' : u * P < P * P * P :=
    Int.mul_lt_mul_of_pos_right huP hPpos
  have hterm1_lo : 0 ≤ u * r1 := Int.mul_nonneg hu0 hr1.1
  have hterm1_hi : u * r1 < pow2 96 := by
    have h1 := Int.lt_of_le_of_lt hupper1 hupper1'
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdr2_lo : 0 ≤ d * r2 := Int.mul_nonneg hd0 hr2.1
  have hdr2_hi : d * r2 < P * P := by
    have h1 : d * r2 ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hterm2_lo : 0 ≤ d * r2 * P :=
    Int.mul_nonneg hdr2_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r2 * P < pow2 96 := by
    have h1 := Int.mul_lt_mul_of_pos_right hdr2_hi hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdec := step32W_residual_decomp d z
  have hdec' : P * P * X = -(E * E) + u * r1 - d * r2 * P := by
    dsimp [P, X, E, u, r1, r2, z, w] at hdec ⊢
    have hneg : -(d * z - pow2 63) * (d * z - pow2 63) =
        -((d * z - pow2 63) * (d * z - pow2 63)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(pow2 118) ≤ -(E * E) + u * r1 - d * r2 * P := by
    have hc : 961 * pow2 108 + pow2 96 ≤ pow2 118 := by decide
    omega
  have hRHS_hi : -(E * E) + u * r1 - d * r2 * P ≤ pow2 118 := by
    have hc : pow2 96 ≤ pow2 118 := by decide
    omega
  have hPlow : -(pow2 118) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 118 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP54 : P * P * (-(pow2 54)) = -pow2 118 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(pow2 54)) =
          -((pow2 32 * pow2 32) * pow2 54) := by rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(pow2 54)) ≤ P * P * X := by
      rw [hP54]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP54 : P * P * pow2 54 = pow2 118 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * pow2 54 := by
      rw [hP54]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem step32W_self_contract_1000 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(1000 * pow2 44) ≤ d * step32W d (recipSeed31 d) - pow2 62 ∧
      d * step32W d (recipSeed31 d) - pow2 62 ≤ 1000 * pow2 44 := by
  let P := pow2 32
  let z := recipSeed31 d
  let u := d * z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  let E := u - pow2 63
  let X := d * w - pow2 62
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < P := by dsimp [P]; exact hdhi
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hE := recipSeed31_residual_bound_tight hdlo hdhi
  have hEbound : -(31 * pow2 54) ≤ E ∧ E ≤ 31 * pow2 54 := by
    have hc : (1928 : Int) * pow2 48 ≤ 31 * pow2 54 := by decide
    dsimp [E, u, z]
    constructor <;> omega
  have hEsq : E * E ≤ 961 * pow2 108 := by
    have h := sq_le_bound hEbound.1 hEbound.2 (by decide : (0:Int) ≤ 31 * pow2 54)
    have hq : (31 * pow2 54) * (31 * pow2 54) = 961 * pow2 108 := by decide
    rwa [hq] at h
  have hEsq_nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hr1 := step32R1_bounds d z
  have hr2 := step32R2_bounds d z
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hz0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hupper1 : u * r1 ≤ u * P :=
    Int.mul_le_mul_of_nonneg_left (by omega) hu0
  have hupper1' : u * P < P * P * P :=
    Int.mul_lt_mul_of_pos_right huP hPpos
  have hterm1_lo : 0 ≤ u * r1 := Int.mul_nonneg hu0 hr1.1
  have hterm1_hi : u * r1 < pow2 96 := by
    have h1 := Int.lt_of_le_of_lt hupper1 hupper1'
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdr2_lo : 0 ≤ d * r2 := Int.mul_nonneg hd0 hr2.1
  have hdr2_hi : d * r2 < P * P := by
    have h1 : d * r2 ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hterm2_lo : 0 ≤ d * r2 * P :=
    Int.mul_nonneg hdr2_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r2 * P < pow2 96 := by
    have h1 := Int.mul_lt_mul_of_pos_right hdr2_hi hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdec := step32W_residual_decomp d z
  have hdec' : P * P * X = -(E * E) + u * r1 - d * r2 * P := by
    dsimp [P, X, E, u, r1, r2, z, w] at hdec ⊢
    have hneg : -(d * z - pow2 63) * (d * z - pow2 63) =
        -((d * z - pow2 63) * (d * z - pow2 63)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(1000 * pow2 108) ≤ -(E * E) + u * r1 - d * r2 * P := by
    have hc : 961 * pow2 108 + pow2 96 ≤ 1000 * pow2 108 := by decide
    omega
  have hRHS_hi : -(E * E) + u * r1 - d * r2 * P ≤ pow2 96 := by
    omega
  have hPlow : -(1000 * pow2 108) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 96 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP54 : P * P * (-(1000 * pow2 44)) = -(1000 * pow2 108) := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(1000 * pow2 44)) =
          -((pow2 32 * pow2 32) * (1000 * pow2 44)) := by rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(1000 * pow2 44)) ≤ P * P * X := by
      rw [hP54]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP54 : P * P * (1000 * pow2 44) = 1000 * pow2 108 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * (1000 * pow2 44) := by
      rw [hP54]
      have hc : pow2 96 ≤ 1000 * pow2 108 := by decide
      omega
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem step32W_self_contract_970 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(970 * pow2 44) ≤ d * step32W d (recipSeed31 d) - pow2 62 ∧
      d * step32W d (recipSeed31 d) - pow2 62 ≤ 970 * pow2 44 := by
  let P := pow2 32
  let z := recipSeed31 d
  let u := d * z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  let E := u - pow2 63
  let X := d * w - pow2 62
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < P := by dsimp [P]; exact hdhi
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hE := recipSeed31_residual_bound_tight hdlo hdhi
  have hEbound : -(31 * pow2 54) ≤ E ∧ E ≤ 31 * pow2 54 := by
    have hc : (1928 : Int) * pow2 48 ≤ 31 * pow2 54 := by decide
    dsimp [E, u, z]
    constructor <;> omega
  have hEsq : E * E ≤ 961 * pow2 108 := by
    have h := sq_le_bound hEbound.1 hEbound.2 (by decide : (0:Int) ≤ 31 * pow2 54)
    have hq : (31 * pow2 54) * (31 * pow2 54) = 961 * pow2 108 := by decide
    rwa [hq] at h
  have hEsq_nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hr1 := step32R1_bounds d z
  have hr2 := step32R2_bounds d z
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hz0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hupper1 : u * r1 ≤ u * P :=
    Int.mul_le_mul_of_nonneg_left (by omega) hu0
  have hupper1' : u * P < P * P * P :=
    Int.mul_lt_mul_of_pos_right huP hPpos
  have hterm1_lo : 0 ≤ u * r1 := Int.mul_nonneg hu0 hr1.1
  have hterm1_hi : u * r1 < pow2 96 := by
    have h1 := Int.lt_of_le_of_lt hupper1 hupper1'
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdr2_lo : 0 ≤ d * r2 := Int.mul_nonneg hd0 hr2.1
  have hdr2_hi : d * r2 < P * P := by
    have h1 : d * r2 ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hterm2_lo : 0 ≤ d * r2 * P :=
    Int.mul_nonneg hdr2_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r2 * P < pow2 96 := by
    have h1 := Int.mul_lt_mul_of_pos_right hdr2_hi hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdec := step32W_residual_decomp d z
  have hdec' : P * P * X = -(E * E) + u * r1 - d * r2 * P := by
    dsimp [P, X, E, u, r1, r2, z, w] at hdec ⊢
    have hneg : -(d * z - pow2 63) * (d * z - pow2 63) =
        -((d * z - pow2 63) * (d * z - pow2 63)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(970 * pow2 108) ≤ -(E * E) + u * r1 - d * r2 * P := by
    have hc : 961 * pow2 108 + pow2 96 ≤ 970 * pow2 108 := by decide
    omega
  have hRHS_hi : -(E * E) + u * r1 - d * r2 * P ≤ pow2 96 := by
    omega
  have hPlow : -(970 * pow2 108) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 96 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP54 : P * P * (-(970 * pow2 44)) = -(970 * pow2 108) := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(970 * pow2 44)) =
          -((pow2 32 * pow2 32) * (970 * pow2 44)) := by rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(970 * pow2 44)) ≤ P * P * X := by
      rw [hP54]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP54 : P * P * (970 * pow2 44) = 970 * pow2 108 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * (970 * pow2 44) := by
      rw [hP54]
      have hc : pow2 96 ≤ 970 * pow2 108 := by decide
      omega
    exact Int.le_of_mul_le_mul_left hm hP2pos


theorem step32W_self_contract_908 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(908 * pow2 44) ≤ d * step32W d (recipSeed31 d) - pow2 62 ∧
      d * step32W d (recipSeed31 d) - pow2 62 ≤ 908 * pow2 44 := by
  let P := pow2 32
  let z := recipSeed31 d
  let u := d * z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  let E := u - pow2 63
  let X := d * w - pow2 62
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < P := by dsimp [P]; exact hdhi
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hE := recipSeed31_residual_bound_tight hdlo hdhi
  have hEbound : -(1928 * pow2 48) ≤ E ∧ E ≤ 1928 * pow2 48 := by
    dsimp [E, u, z]; exact hE
  have hEsq : E * E ≤ 908 * pow2 108 - pow2 96 := by
    have h := sq_le_bound hEbound.1 hEbound.2 (by decide : (0:Int) ≤ 1928 * pow2 48)
    have hq : (1928 * pow2 48) * (1928 * pow2 48) ≤ 908 * pow2 108 - pow2 96 := by decide
    exact Int.le_trans h hq
  have hEsq_nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hr1 := step32R1_bounds d z
  have hr2 := step32R2_bounds d z
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hz0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hupper1 : u * r1 ≤ u * P :=
    Int.mul_le_mul_of_nonneg_left (by omega) hu0
  have hupper1' : u * P < P * P * P :=
    Int.mul_lt_mul_of_pos_right huP hPpos
  have hterm1_lo : 0 ≤ u * r1 := Int.mul_nonneg hu0 hr1.1
  have hterm1_hi : u * r1 < pow2 96 := by
    have h1 := Int.lt_of_le_of_lt hupper1 hupper1'
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdr2_lo : 0 ≤ d * r2 := Int.mul_nonneg hd0 hr2.1
  have hdr2_hi : d * r2 < P * P := by
    have h1 : d * r2 ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hterm2_lo : 0 ≤ d * r2 * P :=
    Int.mul_nonneg hdr2_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r2 * P < pow2 96 := by
    have h1 := Int.mul_lt_mul_of_pos_right hdr2_hi hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h1
  have hdec := step32W_residual_decomp d z
  have hdec' : P * P * X = -(E * E) + u * r1 - d * r2 * P := by
    dsimp [P, X, E, u, r1, r2, z, w] at hdec ⊢
    have hneg : -(d * z - pow2 63) * (d * z - pow2 63) =
        -((d * z - pow2 63) * (d * z - pow2 63)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(908 * pow2 108) ≤ -(E * E) + u * r1 - d * r2 * P := by
    have hd := hterm2_hi
    omega
  have hRHS_hi : -(E * E) + u * r1 - d * r2 * P ≤ pow2 96 := by
    omega
  have hPlow : -(908 * pow2 108) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 96 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP54 : P * P * (-(908 * pow2 44)) = -(908 * pow2 108) := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(908 * pow2 44)) =
          -((pow2 32 * pow2 32) * (908 * pow2 44)) := by rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(908 * pow2 44)) ≤ P * P * X := by
      rw [hP54]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP54 : P * P * (908 * pow2 44) = 908 * pow2 108 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * (908 * pow2 44) := by
      rw [hP54]
      have hc : pow2 96 ≤ 908 * pow2 108 := by decide
      omega
    exact Int.le_of_mul_le_mul_left hm hP2pos


end FixedPoint
