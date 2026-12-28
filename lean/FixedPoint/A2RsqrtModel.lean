import FixedPoint.SqrtCore
import FixedPoint.A2Scaling
import FixedPoint.RecipSchedule

namespace FixedPoint

/-- Exact raw reciprocal-square-root Newton numerator `y*(3 - m*y^2)`. -/
def rsqrtNewtonRaw (m y : Int) : Int := y * (3 - m * y * y)

theorem rsqrtNewtonRaw_residual (m y : Int) :
    4 - m * (rsqrtNewtonRaw m y) * (rsqrtNewtonRaw m y) =
      (1 - m * y * y) * (1 - m * y * y) * (4 - m * y * y) := by
  dsimp [rsqrtNewtonRaw]
  exact rsqrtNewton_residual_identity m y

/-- Q94 fixed-point Newton step model: given a normalized 96-bit `M` and
    a Q94 reciprocal-square-root approximation `Y`, compute
    `floor(Y*(3*T - M*Y^2) / (2*T))` with `T = 2^284`. -/
def rsqrtStepQ94 (M Y : Int) : Int :=
  let T := pow2 284
  Int.fdiv (Y * (3 * T - M * Y * Y)) (2 * T)

theorem rsqrtStepQ94_decomp (M Y : Int) :
    let T := pow2 284
    let N := Y * (3 * T - M * Y * Y)
    let q := rsqrtStepQ94 M Y
    q * (2 * T) + Int.fmod N (2 * T) = N ∧
      0 ≤ Int.fmod N (2 * T) ∧
      Int.fmod N (2 * T) < 2 * T := by
  intro T N q
  have hP : (0 : Int) < 2 * T := by
    have hp : (0 : Int) < T := by dsimp [T]; exact pow2_pos 284
    omega
  have h := Int.fdiv_mul_add_fmod N (2 * T)
  refine ⟨?_, Int.fmod_nonneg_of_pos N hP, Int.fmod_lt_of_pos N hP⟩
  dsimp [q, rsqrtStepQ94, N, T] at h ⊢
  omega


/-! ### Compiled 32-bit seed and 64-bit Newton stage -/

/-- High 64 bits of a product, reduced modulo `2^64`. -/
def mulhi64 (a b : Int) : Int :=
  u64 (Int.fdiv (a * b) (pow2 64))

/-- First Q31 reciprocal-square-root seed word `C3 - hi(C4*m)`. -/
def rsqrtSeed31 (m32 : Int) : Int :=
  sub32 0x1B1B1B1B (mulhi32 0xAAAAAAAA m32)

/-- Three 32-bit reciprocal-square-root Newton steps as in
    `fxp_rsqrt_fast`, returning Q31. -/
def rsqrtStage32 (m32 : Int) : Int :=
  let z0 := rsqrtSeed31 m32
  let a1 := mulhi32 m32 z0
  let b1 := mulhi32 a1 z0
  let z1 := mulhi32 z0 (sub32 0xC0000000 b1)
  let a2 := mulhi32 m32 z1
  let b2 := mulhi32 a2 z1
  let z2 := u32 (mulhi32 z1 (sub32 0x30000000 b2) * 16)
  let a3 := mulhi32 m32 z2
  let b3 := mulhi32 a3 z2
  u32 (mulhi32 z2 (sub32 0xC0000000 b3) * 2)

theorem rsqrtStage32_bounds (m32 : Int) :
    0 ≤ rsqrtStage32 m32 ∧ rsqrtStage32 m32 < pow2 32 :=
  u32_bounds _

/-- Compiled 64-bit reciprocal-square-root Newton stage. -/
def rsqrtStage64 (m64 y64 : Int) : Int :=
  let a := mulhi64 m64 y64
  let b := mulhi64 a y64
  let e := u64 (0xC000000000000000 - b)
  mulhi64 y64 e

theorem rsqrtStage64_bounds (m64 y64 : Int) :
    0 ≤ rsqrtStage64 m64 y64 ∧ rsqrtStage64 m64 y64 < pow2 64 :=
  u64_bounds _

/-- Combined compiled pre-96-bit schedule: the Q31 word is placed in the
    high half of a Q63 value and fed through the 64-bit stage. -/
def rsqrtAfter64 (m64 : Int) : Int :=
  let m32 := Int.fdiv m64 (pow2 32)
  rsqrtStage64 m64 (rsqrtStage32 m32 * pow2 32)

theorem rsqrtAfter64_bounds (m64 : Int) :
    0 ≤ rsqrtAfter64 m64 ∧ rsqrtAfter64 m64 < pow2 64 := by
  dsimp [rsqrtAfter64]
  exact rsqrtStage64_bounds _ _

/-- Final full-width 96-bit step model:
    `a = floor(m*y / 2^64)`, `b = floor(a*y / 2^62)`,
    `e = 3*2^94 - b`, `r = floor(e*y / 2^63)`. -/
def rsqrtFinal96 (m y : Int) : Int :=
  let a := Int.fdiv (m * y) (pow2 64)
  let b := Int.fdiv (a * y) (pow2 62)
  let e := 3 * pow2 94 - b
  Int.fdiv (e * y) (pow2 63)

end FixedPoint

namespace FixedPoint

theorem rsqrtFinal96_decomp (m y : Int) :
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let r := rsqrtFinal96 m y
    let fr := Int.fmod (e * y) (pow2 63)
    a * pow2 64 + fa = m * y ∧
      0 ≤ fa ∧ fa < pow2 64 ∧
      b * pow2 62 + fb = a * y ∧
      0 ≤ fb ∧ fb < pow2 62 ∧
      r * pow2 63 + fr = e * y ∧
      0 ≤ fr ∧ fr < pow2 63 := by
  intro a fa b fb e r fr
  have h64 : 0 < pow2 64 := by decide
  have h62 : 0 < pow2 62 := by decide
  have h63 : 0 < pow2 63 := by decide
  have h1 := Int.fdiv_mul_add_fmod (m * y) (pow2 64)
  have h2 := Int.fdiv_mul_add_fmod (a * y) (pow2 62)
  have h3 := Int.fdiv_mul_add_fmod (e * y) (pow2 63)
  refine ⟨?_, Int.fmod_nonneg_of_pos _ h64, Int.fmod_lt_of_pos _ h64,
    ?_, Int.fmod_nonneg_of_pos _ h62, Int.fmod_lt_of_pos _ h62,
    ?_, Int.fmod_nonneg_of_pos _ h63, Int.fmod_lt_of_pos _ h63⟩
  · dsimp [a, fa] at h1 ⊢; omega
  · dsimp [b, fb] at h2 ⊢; omega
  · dsimp [r, rsqrtFinal96, e, fr] at h3 ⊢; omega

end FixedPoint

namespace FixedPoint


theorem rsqrtSeed31_bounds (m32 : Int) :
    0 ≤ rsqrtSeed31 m32 ∧ rsqrtSeed31 m32 < pow2 32 :=
  u32_bounds _

theorem rsqrtFinal96_remainder_bounds (m y : Int) :
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let fr := Int.fmod (e * y) (pow2 63)
    0 ≤ fa ∧ fa < pow2 64 ∧ 0 ≤ fb ∧ fb < pow2 62 ∧
      0 ≤ fr ∧ fr < pow2 63 := by
  intro a fa b fb e fr
  have h := rsqrtFinal96_decomp m y
  dsimp only at h ⊢
  rcases h with ⟨_, hfa0, hfalt, _, hfb0, hfblt, _, hfr0, hfrlt⟩
  exact ⟨hfa0, hfalt, hfb0, hfblt, hfr0, hfrlt⟩

end FixedPoint

namespace FixedPoint

theorem rsqrtFinal96_remainder_eqs (m y : Int) :
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let r := rsqrtFinal96 m y
    let fr := Int.fmod (e * y) (pow2 63)
    a * pow2 64 + fa = m * y ∧
      b * pow2 62 + fb = a * y ∧
      r * pow2 63 + fr = e * y := by
  intro a fa b fb e r fr
  have h := rsqrtFinal96_decomp m y
  dsimp only at h ⊢
  rcases h with ⟨h1, _, _, h2, _, _, h3, _, _⟩
  exact ⟨h1, h2, h3⟩

theorem rsqrtFinal96_scaled_eq (m y : Int) :
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let r := rsqrtFinal96 m y
    let fr := Int.fmod (e * y) (pow2 63)
    r * pow2 189 =
      y * (3 * pow2 220 - m * y * y) + fa * y * y +
        fb * pow2 64 * y - fr * pow2 126 := by
  intro a fa b fb e r fr
  have hs := rsqrtFinal96_remainder_eqs m y
  dsimp only at hs ⊢
  rcases hs with ⟨h1, h2, h3⟩
  have he : e = 3 * pow2 94 - b := rfl
  have p1 : pow2 63 * pow2 126 = pow2 189 := by
    rw [pow2_mul_pow2 63 126]
  have p2 : pow2 62 * pow2 64 = pow2 126 := by
    rw [pow2_mul_pow2 62 64]
  have p3 : pow2 94 * pow2 126 = pow2 220 := by
    rw [pow2_mul_pow2 94 126]
  have h1m : a * y * y * pow2 64 + fa * y * y = m * y * y * y := by
    calc
      a * y * y * pow2 64 + fa * y * y =
          (a * pow2 64) * (y * y) + fa * (y * y) := by ac_rfl
      _ = (a * pow2 64 + fa) * (y * y) := by rw [Int.add_mul]
      _ = (m * y) * (y * y) := by rw [h1]
      _ = m * y * y * y := by ac_rfl
  have h2m : b * y * pow2 126 + fb * pow2 64 * y = a * y * y * pow2 64 := by
    calc
      b * y * pow2 126 + fb * pow2 64 * y =
          (b * pow2 126 + fb * pow2 64) * y := by rw [Int.add_mul]; ac_rfl
      _ = ((b * pow2 62 + fb) * pow2 64) * y := by
            congr 1
            rw [show b * pow2 126 = b * pow2 62 * pow2 64 by
              rw [← p2]; ac_rfl]
            rw [Int.add_mul]
      _ = ((a * y) * pow2 64) * y := by rw [h2]
      _ = a * y * y * pow2 64 := by ac_rfl
  have h3m : r * pow2 189 + fr * pow2 126 = e * y * pow2 126 := by
    calc
      r * pow2 189 + fr * pow2 126 =
          r * (pow2 63 * pow2 126) + fr * pow2 126 := by rw [p1]
      _ = (r * pow2 63 + fr) * pow2 126 := by rw [Int.add_mul]; ac_rfl
      _ = (e * y) * pow2 126 := by rw [h3]
  have hem : e * y * pow2 126 = 3 * y * pow2 220 - b * y * pow2 126 := by
    rw [he]
    calc
      (3 * pow2 94 - b) * y * pow2 126 =
          (3 * pow2 94 * y - b * y) * pow2 126 := by rw [Int.sub_mul]
      _ = 3 * pow2 94 * y * pow2 126 - b * y * pow2 126 := by
            rw [Int.sub_mul]
      _ = 3 * y * pow2 220 - b * y * pow2 126 := by
            have : 3 * pow2 94 * y * pow2 126 = 3 * y * pow2 220 := by
              calc
                3 * pow2 94 * y * pow2 126 = 3 * y * (pow2 94 * pow2 126) := by ac_rfl
                _ = 3 * y * pow2 220 := by rw [p3]
            rw [this]
  have hexp : y * (3 * pow2 220 - m * y * y) + fa * y * y +
      fb * pow2 64 * y - fr * pow2 126 =
      3 * y * pow2 220 - m * y * y * y + fa * y * y +
        fb * pow2 64 * y - fr * pow2 126 := by
    rw [Int.mul_sub]; ac_rfl
  rw [hexp]
  omega


theorem rsqrtHomogeneous_residual (T X : Int) :
    4 * T * T * T - X * (3 * T - X) * (3 * T - X) =
      (T - X) * (T - X) * (4 * T - X) := by
  let P := T*T
  let Q := T*X
  let R := X*X
  have hP : P = T*T := rfl
  have hQ : Q = T*X := rfl
  have hR : R = X*X := rfl
  have hA : (3*T-X)*(3*T-X) = 9*P - 6*Q + R := by
    have h1 : (3*T-X)*(3*T-X) = (3*T)*(3*T) - (3*T)*X - ((X*(3*T)) - X*X) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : (3*T)*(3*T) = 9*P := by
      dsimp [P]
      calc
        (3*T)*(3*T) = 3*(T*(3*T)) := by rw [Int.mul_assoc]
        _ = 3*(3*(T*T)) := by
          have : T*(3*T) = 3*(T*T) := by ac_rfl
          rw [this]
        _ = (3*3)*(T*T) := by rw [← Int.mul_assoc]
        _ = 9*(T*T) := by rw [show (3:Int)*3 = 9 by decide]
    have h3 : (3*T)*X = 3*Q := by dsimp [Q]; rw [Int.mul_assoc]
    have h4 : X*(3*T) = 3*Q := by
      dsimp [Q]
      rw [Int.mul_comm X (3*T), Int.mul_assoc]
    rw [h1, h2, h3, h4]
    omega
  have hB : (T-X)*(T-X) = P - 2*Q + R := by
    have h1 : (T-X)*(T-X) = T*T - T*X - (X*T - X*X) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h3 : X*T = Q := by dsimp [Q]; exact (Int.mul_comm X T) ▸ rfl
    rw [h1, hP, hQ, h3, hR]
    omega
  rw [Int.mul_assoc X (3*T-X) (3*T-X), hA, hB]
  -- RHS (T-X)*(T-X)*(4T-X) = (P -2Q+R)*(4T-X)
  have hC : (4*T-X) = 4*T - X := rfl
  -- expand products with T/X and P/Q/R
  dsimp [P,Q,R] at hA hB ⊢
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
  let P := T*T*T
  let Q := T*T*X
  let R := T*X*X
  let S := X*X*X
  have ha : T*T*(4*T) = 4*P := by dsimp [P]; ac_rfl
  have hb : 2*(T*X)*(4*T) = 8*Q := by
    calc
      2*(T*X)*(4*T) = 8*T*X*T := by ac_rfl
      _ = 8*Q := by dsimp [Q]; ac_rfl
  have hc : X*X*(4*T) = 4*R := by dsimp [R]; ac_rfl
  have hd : T*T*X = Q := rfl
  have he : 2*(T*X)*X = 2*R := by dsimp [R]; ac_rfl
  have hf : X*X*X = S := rfl
  have hg : 4*T*T*T = 4*P := by dsimp [P]; ac_rfl
  have hh : X*(9*(T*T)) = 9*Q := by dsimp [Q]; ac_rfl
  have hi : X*(6*(T*X)) = 6*R := by dsimp [R]; ac_rfl
  have hj : X*(X*X) = S := by dsimp [S]; ac_rfl
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj]
  omega

end FixedPoint

namespace FixedPoint

theorem rsqrtFinal96_residual_decomp (m y : Int) :
    let T := pow2 220
    let X := m * y * y
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let r := rsqrtFinal96 m y
    let fr := Int.fmod (e * y) (pow2 63)
    let N := y * (3 * T - X)
    let E := fa * y * y + fb * pow2 64 * y - fr * pow2 126
    4 * T * T * T - m * (r * pow2 189) * (r * pow2 189) =
      (T - X) * (T - X) * (4 * T - X) - m * E * (2 * N + E) := by
  intro T X a fa b fb e r fr N E
  have hs := rsqrtFinal96_scaled_eq m y
  have hNE : r * pow2 189 = N + E := by
    have hs' := hs
    dsimp [T, X, N, E, a, fa, b, fb, e, r, fr] at hs' ⊢
    omega
  have hhom := rsqrtHomogeneous_residual T X
  have hN : m * N * N = X * (3 * T - X) * (3 * T - X) := by
    dsimp [N, X]
    ac_rfl
  have hhom' : 4 * T * T * T - m * N * N =
      (T - X) * (T - X) * (4 * T - X) := by
    rw [hN]
    exact hhom
  have hexp : m * (N + E) * (N + E) =
      m * N * N + m * E * (2 * N + E) := by
    have hNEcomm : E * N = N * E := by ac_rfl
    have htwo : N * E + N * E = 2 * (N * E) := by omega
    have hmid : (N + E) * (N + E) = N * N + 2 * (N * E) + E * E := by
      simp only [Int.add_mul, Int.mul_add]
      rw [hNEcomm, ← htwo]
      omega
    have hL : m * (N + E) * (N + E) =
        m * N * N + 2 * (m * (N * E)) + m * E * E := by
      rw [Int.mul_assoc, hmid, Int.mul_add, Int.mul_add]
      have hc : m * (2 * (N * E)) = 2 * (m * (N * E)) := by ac_rfl
      have hd : m * (E * E) = m * E * E := by ac_rfl
      rw [hc, hd]
      ac_rfl
    have hR : m * N * N + m * E * (2 * N + E) =
        m * N * N + 2 * (m * (N * E)) + m * E * E := by
      rw [Int.mul_add]
      have h1 : m * E * (2 * N) = 2 * (m * (N * E)) := by ac_rfl
      have h2 : m * E * E = m * E * E := rfl
      rw [h1]
      ac_rfl
    rw [hL, hR]
  rw [hNE, hexp]
  omega

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

def rsqrtFinalE (m y : Int) : Int :=
  let a := Int.fdiv (m * y) (pow2 64)
  let fa := Int.fmod (m * y) (pow2 64)
  let b := Int.fdiv (a * y) (pow2 62)
  let fb := Int.fmod (a * y) (pow2 62)
  let e := 3 * pow2 94 - b
  let fr := Int.fmod (e * y) (pow2 63)
  fa * y * y + fb * pow2 64 * y - fr * pow2 126

theorem rsqrtFinal96_E_bounds (m y : Int) (hy0 : 0 ≤ y) (hy64 : y < pow2 64) :
    -(pow2 193) ≤ rsqrtFinalE m y ∧ rsqrtFinalE m y ≤ pow2 193 := by
  let a := Int.fdiv (m * y) (pow2 64)
  let fa := Int.fmod (m * y) (pow2 64)
  let b := Int.fdiv (a * y) (pow2 62)
  let fb := Int.fmod (a * y) (pow2 62)
  let e := 3 * pow2 94 - b
  let fr := Int.fmod (e * y) (pow2 63)
  have hb := rsqrtFinal96_remainder_bounds m y
  dsimp only at hb
  change 0 ≤ fa ∧ fa < pow2 64 ∧ 0 ≤ fb ∧ fb < pow2 62 ∧
    0 ≤ fr ∧ fr < pow2 63 at hb
  rcases hb with ⟨hfa0, hfalt, hfb0, hfblt, hfr0, hfrlt⟩
  change -(pow2 193) ≤
      fa * y * y + fb * pow2 64 * y - fr * pow2 126 ∧
    fa * y * y + fb * pow2 64 * y - fr * pow2 126 ≤ pow2 193
  have hyy0 : 0 ≤ y * y := Int.mul_nonneg hy0 hy0
  have hyy_lt : y * y < pow2 128 := by
    have hle : y ≤ pow2 64 := by omega
    have h1 : y * y ≤ y * pow2 64 := Int.mul_le_mul_of_nonneg_left hle hy0
    have h2 : y * pow2 64 < pow2 64 * pow2 64 :=
      Int.mul_lt_mul_of_pos_right hy64 (pow2_pos 64)
    have h3 : pow2 64 * pow2 64 = pow2 128 := by rw [pow2_mul_pow2 64 64]
    omega
  have hfa_le : fa ≤ pow2 64 := by omega
  have hfb_le : fb ≤ pow2 62 := by omega
  have hfr_le : fr ≤ pow2 63 := by omega
  have h1 : fa * y * y ≤ pow2 192 := by
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hyy_lt) hfa0
    have h' : fa * (y * y) ≤ fa * pow2 128 := h
    have h2 : fa * pow2 128 ≤ pow2 64 * pow2 128 :=
      Int.mul_le_mul_of_nonneg_right hfa_le (Int.le_of_lt (pow2_pos 128))
    have h3 : pow2 64 * pow2 128 = pow2 192 := by rw [pow2_mul_pow2 64 128]
    have hassoc : fa * y * y = fa * (y * y) := by rw [Int.mul_assoc]
    omega
  have h2 : fb * pow2 64 * y ≤ pow2 190 := by
    have hy_le : y ≤ pow2 64 := by omega
    have h1 : fb * pow2 64 * y ≤ fb * pow2 64 * pow2 64 := by
      have hfb64_nonneg : 0 ≤ fb * pow2 64 :=
        Int.mul_nonneg hfb0 (Int.le_of_lt (pow2_pos 64))
      exact Int.mul_le_mul_of_nonneg_left hy_le hfb64_nonneg
    have h2 : fb * pow2 64 ≤ pow2 62 * pow2 64 :=
      Int.mul_le_mul_of_nonneg_right hfb_le (Int.le_of_lt (pow2_pos 64))
    have h3 : fb * pow2 64 * pow2 64 ≤ (pow2 62 * pow2 64) * pow2 64 :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos 64))
    have h4 : (pow2 62 * pow2 64) * pow2 64 = pow2 190 := by
      rw [pow2_mul_pow2 62 64, pow2_mul_pow2 126 64]
    omega
  have h3 : fr * pow2 126 ≤ pow2 189 := by
    have h := Int.mul_le_mul_of_nonneg_right hfr_le (Int.le_of_lt (pow2_pos 126))
    have h4 : pow2 63 * pow2 126 = pow2 189 := by rw [pow2_mul_pow2 63 126]
    omega
  have h3nonneg : 0 ≤ fr * pow2 126 :=
    Int.mul_nonneg hfr0 (Int.le_of_lt (pow2_pos 126))
  have h1nonneg : 0 ≤ fa * y * y := by
    have : fa * y * y = fa * (y * y) := by rw [Int.mul_assoc]
    rw [this]
    exact Int.mul_nonneg hfa0 hyy0
  have h2nonneg : 0 ≤ fb * pow2 64 * y := by
    have hfb64 : 0 ≤ fb * pow2 64 :=
      Int.mul_nonneg hfb0 (Int.le_of_lt (pow2_pos 64))
    exact Int.mul_nonneg hfb64 hy0
  have hbig : pow2 192 + pow2 190 < pow2 193 := by decide
  have hsmall : pow2 189 < pow2 193 := by decide
  constructor <;> omega

end FixedPoint

namespace FixedPoint

theorem rsqrtFinal96_scaled_residual (m y : Int) :
    let T := pow2 220
    let X := m * y * y
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let r := rsqrtFinal96 m y
    let fr := Int.fmod (e * y) (pow2 63)
    let N := y * (3 * T - X)
    let E := fa * y * y + fb * pow2 64 * y - fr * pow2 126
    m * (r * pow2 189) * (r * pow2 189) - pow2 662 =
      -((T - X) * (T - X) * (4 * T - X)) + m * E * (2 * N + E) := by
  intro T X a fa b fb e r fr N E
  have hres := rsqrtFinal96_residual_decomp m y
  have hT3 : T * T * T = pow2 660 := by
    dsimp [T]
    calc
      pow2 220 * pow2 220 * pow2 220 =
          pow2 440 * pow2 220 := by rw [pow2_mul_pow2 220 220]
      _ = pow2 660 := by rw [pow2_mul_pow2 440 220]
  have h4 : 4 * T * T * T = pow2 662 := by
    rw [show 4 * T * T * T = 4 * (T * T * T) by ac_rfl, hT3]
    have hp2 : pow2 2 = 4 := by decide
    rw [← hp2, pow2_mul_pow2 2 660]
  have hres' : 4 * T * T * T - m * (r * pow2 189) * (r * pow2 189) =
      (T - X) * (T - X) * (4 * T - X) - m * E * (2 * N + E) := by
    simpa [T, X, N, E, a, fa, b, fb, e, r, fr] using hres
  omega

end FixedPoint

namespace FixedPoint

/-- Pre-stage residual contract for the 64-bit rsqrt output before the
    final 96-bit Newton step. -/
def RsqrtPreBound (m y : Int) : Prop :=
  (-(pow2 181 + pow2 160)) ≤ m * y * y - pow2 220 ∧
    m * y * y - pow2 220 ≤ pow2 181 + pow2 160

theorem rsqrtFinal96_N_bound {m y : Int}
    (hy0 : 0 ≤ y) (hy64 : y < pow2 64) (hpre : RsqrtPreBound m y) :
    let T := pow2 220
    let X := m * y * y
    let N := y * (3 * T - X)
    (-(pow2 286)) ≤ N ∧ N ≤ pow2 286 := by
  intro T X N
  have hd := hpre
  dsimp [RsqrtPreBound] at hd
  let B := pow2 181 + pow2 160
  have hBlt : B < pow2 221 := by
    dsimp [B]
    decide
  have hbig1 : pow2 221 + B < pow2 222 := by
    have h2 : pow2 222 = 2 * pow2 221 := pow2_succ_eq 222 (by decide)
    omega
  have hbig2 : B < pow2 221 := hBlt
  have hT2 : 2 * pow2 220 = pow2 221 := by
    rw [pow2_succ_eq 221 (by decide)]
  have hline : -(pow2 222) ≤ 3 * T - X ∧ 3 * T - X ≤ pow2 222 := by
    dsimp [T, X, B] at hd ⊢
    omega
  have hNdef : N = y * (3 * T - X) := rfl
  have hle_mul : y * (3 * T - X) ≤ y * pow2 222 := by
    exact Int.mul_le_mul_of_nonneg_left hline.2 hy0
  have hge_mul : y * (-(pow2 222)) ≤ y * (3 * T - X) := by
    exact Int.mul_le_mul_of_nonneg_left hline.1 hy0
  have hy_le : y ≤ pow2 64 := by omega
  have hpow : pow2 222 * pow2 64 = pow2 286 := by
    rw [pow2_mul_pow2 222 64]
  have hup : y * pow2 222 ≤ pow2 286 := by
    have h1 : y * pow2 222 ≤ pow2 64 * pow2 222 :=
      Int.mul_le_mul_of_nonneg_right hy_le (Int.le_of_lt (pow2_pos 222))
    have h2 : pow2 64 * pow2 222 = pow2 286 := by
      rw [pow2_mul_pow2 64 222]
    omega
  have hlow : -(pow2 286) ≤ y * (-(pow2 222)) := by
    rw [Int.mul_neg]
    omega
  rw [hNdef]
  omega

end FixedPoint

namespace FixedPoint

theorem mulhi64_decomp (a b : Int)
    (ha0 : 0 ≤ a) (ha : a < pow2 64)
    (hb0 : 0 ≤ b) (hb : b < pow2 64) :
    let q := mulhi64 a b
    let r := Int.fmod (a * b) (pow2 64)
    q * pow2 64 + r = a * b ∧ 0 ≤ r ∧ r < pow2 64 := by
  intro q r
  have hP : 0 < pow2 64 := pow2_pos 64
  have h1 : a * b ≤ a * pow2 64 :=
    Int.mul_le_mul_of_nonneg_left (by omega) ha0
  have h2 : a * pow2 64 < pow2 64 * pow2 64 :=
    Int.mul_lt_mul_of_pos_right ha hP
  have hprodlt : a * b < pow2 64 * pow2 64 := Int.lt_of_le_of_lt h1 h2
  have hq := fdiv_bounds_aux (n := a * b) (P := pow2 64) hP
    (Int.mul_nonneg ha0 hb0) hprodlt
  have hqeq : u64 (Int.fdiv (a * b) (pow2 64)) =
      Int.fdiv (a * b) (pow2 64) := Int.emod_eq_of_lt hq.1 hq.2
  have hqdef : q = Int.fdiv (a * b) (pow2 64) := by
    dsimp [q, mulhi64]
    exact hqeq
  have hmod := Int.fdiv_mul_add_fmod (a * b) (pow2 64)
  have hr0 := Int.fmod_nonneg_of_pos (a * b) hP
  have hrP := Int.fmod_lt_of_pos (a * b) hP
  refine ⟨?_, hr0, hrP⟩
  rw [hqdef]
  dsimp [r]
  omega

end FixedPoint

namespace FixedPoint

def rsqrt64A (m y : Int) : Int := mulhi64 m y
def rsqrt64B (m y : Int) : Int := mulhi64 (rsqrt64A m y) y
def rsqrt64E (m y : Int) : Int := u64 (3 * pow2 62 - rsqrt64B m y)
def rsqrt64Y (m y : Int) : Int := mulhi64 y (rsqrt64E m y)

theorem rsqrtStage64_decomp (m64 y64 : Int)
    (hm0 : 0 ≤ m64) (hm64 : m64 < pow2 64)
    (hy0 : 0 ≤ y64) (hy64 : y64 < pow2 64)
    (hb_le : rsqrt64B m64 y64 ≤ 3 * pow2 62) :
    rsqrt64A m64 y64 * pow2 64 +
        Int.fmod (m64 * y64) (pow2 64) = m64 * y64 ∧
      0 ≤ Int.fmod (m64 * y64) (pow2 64) ∧
      Int.fmod (m64 * y64) (pow2 64) < pow2 64 ∧
      rsqrt64B m64 y64 * pow2 64 +
        Int.fmod (rsqrt64A m64 y64 * y64) (pow2 64) =
          rsqrt64A m64 y64 * y64 ∧
      0 ≤ Int.fmod (rsqrt64A m64 y64 * y64) (pow2 64) ∧
      Int.fmod (rsqrt64A m64 y64 * y64) (pow2 64) < pow2 64 ∧
      rsqrt64E m64 y64 = 3 * pow2 62 - rsqrt64B m64 y64 ∧
      rsqrt64Y m64 y64 * pow2 64 +
        Int.fmod (y64 * rsqrt64E m64 y64) (pow2 64) =
          y64 * rsqrt64E m64 y64 ∧
      0 ≤ Int.fmod (y64 * rsqrt64E m64 y64) (pow2 64) ∧
      Int.fmod (y64 * rsqrt64E m64 y64) (pow2 64) < pow2 64 := by
  have ha := mulhi64_decomp m64 y64 hm0 hm64 hy0 hy64
  dsimp [rsqrt64A] at ha ⊢
  have ha0 : 0 ≤ rsqrt64A m64 y64 ∧ rsqrt64A m64 y64 < pow2 64 :=
    u64_bounds (Int.fdiv (m64 * y64) (pow2 64))
  have hb := mulhi64_decomp (rsqrt64A m64 y64) y64 ha0.1 ha0.2 hy0 hy64
  dsimp [rsqrt64B] at hb ⊢
  have hb0 : 0 ≤ rsqrt64B m64 y64 ∧ rsqrt64B m64 y64 < pow2 64 :=
    u64_bounds (Int.fdiv (rsqrt64A m64 y64 * y64) (pow2 64))
  have he0 : 0 ≤ rsqrt64E m64 y64 ∧ rsqrt64E m64 y64 < pow2 64 :=
    u64_bounds (3 * pow2 62 - rsqrt64B m64 y64)
  have he_eq : rsqrt64E m64 y64 = 3 * pow2 62 - rsqrt64B m64 y64 := by
    dsimp [rsqrt64E]
    apply Int.emod_eq_of_lt
    · have hp : (0 : Int) < pow2 62 := pow2_pos 62
      omega
    · have hp : (0 : Int) < pow2 62 := pow2_pos 62
      have h3 : 3 * pow2 62 < pow2 64 := by decide
      omega
  have hy := mulhi64_decomp y64 (rsqrt64E m64 y64) hy0 hy64 he0.1 he0.2
  dsimp [rsqrt64Y] at hy ⊢
  exact ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
    he_eq, hy.1, hy.2.1, hy.2.2⟩

theorem rsqrtStage64_scaled_eq (M Y : Int)
    (hm0 : 0 ≤ M) (hm64 : M < pow2 64)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (hb_le : rsqrt64B M Y ≤ 3 * pow2 62) :
    let T := pow2 190
    let X := M * Y * Y
    let ra := Int.fmod (M * Y) (pow2 64)
    let rb := Int.fmod (rsqrt64A M Y * Y) (pow2 64)
    let e := rsqrt64E M Y
    let y' := rsqrt64Y M Y
    let ry := Int.fmod (Y * e) (pow2 64)
    y' * pow2 192 =
      Y * (3 * T - X) + ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128 := by
  intro T X ra rb e y' ry
  have hs := rsqrtStage64_decomp M Y hm0 hm64 hy0 hy64 hb_le
  rcases hs with ⟨h1, _, _, h2, _, _, h3, h4, _, _⟩
  have he : e = 3 * pow2 62 - rsqrt64B M Y := h3
  have p0 : pow2 64 * pow2 64 = pow2 128 := by rw [pow2_mul_pow2 64 64]
  have p1 : pow2 64 * pow2 128 = pow2 192 := by rw [pow2_mul_pow2 64 128]
  have p2 : pow2 62 * pow2 128 = pow2 190 := by rw [pow2_mul_pow2 62 128]
  have h1m : rsqrt64A M Y * Y * Y * pow2 64 + ra * Y * Y = M * Y * Y * Y := by
    calc
      rsqrt64A M Y * Y * Y * pow2 64 + ra * Y * Y =
          (rsqrt64A M Y * pow2 64) * (Y * Y) + ra * (Y * Y) := by ac_rfl
      _ = (rsqrt64A M Y * pow2 64 + ra) * (Y * Y) := by rw [Int.add_mul]
      _ = (M * Y) * (Y * Y) := by rw [h1]
      _ = M * Y * Y * Y := by ac_rfl
  have h2m : rsqrt64B M Y * Y * pow2 128 + rb * pow2 64 * Y =
      rsqrt64A M Y * Y * Y * pow2 64 := by
    calc
      rsqrt64B M Y * Y * pow2 128 + rb * pow2 64 * Y =
          (rsqrt64B M Y * pow2 128 + rb * pow2 64) * Y := by rw [Int.add_mul]; ac_rfl
      _ = ((rsqrt64B M Y * pow2 64 + rb) * pow2 64) * Y := by
            congr 1
            rw [show rsqrt64B M Y * pow2 128 =
              rsqrt64B M Y * pow2 64 * pow2 64 by
                rw [← p0]; ac_rfl]
            rw [Int.add_mul]
      _ = ((rsqrt64A M Y * Y) * pow2 64) * Y := by rw [h2]
      _ = rsqrt64A M Y * Y * Y * pow2 64 := by ac_rfl
  have h4m : y' * pow2 192 + ry * pow2 128 = e * Y * pow2 128 := by
    calc
      y' * pow2 192 + ry * pow2 128 =
          y' * (pow2 64 * pow2 128) + ry * pow2 128 := by rw [p1]
      _ = (y' * pow2 64 + ry) * pow2 128 := by rw [Int.add_mul]; ac_rfl
      _ = (Y * e) * pow2 128 := by rw [h4]
      _ = e * Y * pow2 128 := by ac_rfl
  have hem : e * Y * pow2 128 = 3 * Y * pow2 190 - rsqrt64B M Y * Y * pow2 128 := by
    rw [he]
    calc
      (3 * pow2 62 - rsqrt64B M Y) * Y * pow2 128 =
          (3 * pow2 62 * Y - rsqrt64B M Y * Y) * pow2 128 := by rw [Int.sub_mul]
      _ = 3 * pow2 62 * Y * pow2 128 - rsqrt64B M Y * Y * pow2 128 := by
            rw [Int.sub_mul]
      _ = 3 * Y * pow2 190 - rsqrt64B M Y * Y * pow2 128 := by
            have : 3 * pow2 62 * Y * pow2 128 = 3 * Y * pow2 190 := by
              calc
                3 * pow2 62 * Y * pow2 128 = 3 * Y * (pow2 62 * pow2 128) := by ac_rfl
                _ = 3 * Y * pow2 190 := by rw [p2]
            rw [this]
  have hexp : Y * (3 * T - X) + ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128 =
      3 * Y * pow2 190 - M * Y * Y * Y + ra * Y * Y +
        rb * pow2 64 * Y - ry * pow2 128 := by
    dsimp [T, X]
    rw [Int.mul_sub]; ac_rfl
  rw [hexp]
  omega

end FixedPoint

namespace FixedPoint

theorem rsqrtStage64_residual_decomp (M Y : Int)
    (hm0 : 0 ≤ M) (hm64 : M < pow2 64)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (hb_le : rsqrt64B M Y ≤ 3 * pow2 62) :
    let T := pow2 190
    let X := M * Y * Y
    let ra := Int.fmod (M * Y) (pow2 64)
    let rb := Int.fmod (rsqrt64A M Y * Y) (pow2 64)
    let e := rsqrt64E M Y
    let y' := rsqrt64Y M Y
    let ry := Int.fmod (Y * e) (pow2 64)
    let N := Y * (3 * T - X)
    let E := ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128
    4 * T * T * T - M * (y' * pow2 192) * (y' * pow2 192) =
      (T - X) * (T - X) * (4 * T - X) - M * E * (2 * N + E) := by
  intro T X ra rb e y' ry N E
  have hs := rsqrtStage64_scaled_eq M Y hm0 hm64 hy0 hy64 hb_le
  have hNE : y' * pow2 192 = N + E := by
    have hs' := hs
    dsimp [T, X, N, E, ra, rb, e, y', ry] at hs' ⊢
    omega
  have hhom := rsqrtHomogeneous_residual T X
  have hN : M * N * N = X * (3 * T - X) * (3 * T - X) := by
    dsimp [N, X]
    ac_rfl
  have hhom' : 4 * T * T * T - M * N * N =
      (T - X) * (T - X) * (4 * T - X) := by
    rw [hN]
    exact hhom
  have hexp : M * (N + E) * (N + E) =
      M * N * N + M * E * (2 * N + E) := by
    have hNEcomm : E * N = N * E := by ac_rfl
    have htwo : N * E + N * E = 2 * (N * E) := by omega
    have hmid : (N + E) * (N + E) = N * N + 2 * (N * E) + E * E := by
      simp only [Int.add_mul, Int.mul_add]
      rw [hNEcomm, ← htwo]
      omega
    have hL : M * (N + E) * (N + E) =
        M * N * N + 2 * (M * (N * E)) + M * E * E := by
      rw [Int.mul_assoc, hmid, Int.mul_add, Int.mul_add]
      have hc : M * (2 * (N * E)) = 2 * (M * (N * E)) := by ac_rfl
      have hd : M * (E * E) = M * E * E := by ac_rfl
      rw [hc, hd]
      ac_rfl
    have hR : M * N * N + M * E * (2 * N + E) =
        M * N * N + 2 * (M * (N * E)) + M * E * E := by
      rw [Int.mul_add]
      have h1 : M * E * (2 * N) = 2 * (M * (N * E)) := by ac_rfl
      rw [h1]
      ac_rfl
    rw [hL, hR]
  rw [hNE, hexp]
  omega

theorem rsqrtStage64_scaled_residual (M Y : Int)
    (hm0 : 0 ≤ M) (hm64 : M < pow2 64)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (hb_le : rsqrt64B M Y ≤ 3 * pow2 62) :
    let T := pow2 190
    let X := M * Y * Y
    let ra := Int.fmod (M * Y) (pow2 64)
    let rb := Int.fmod (rsqrt64A M Y * Y) (pow2 64)
    let e := rsqrt64E M Y
    let y' := rsqrt64Y M Y
    let ry := Int.fmod (Y * e) (pow2 64)
    let N := Y * (3 * T - X)
    let E := ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128
    M * (y' * pow2 192) * (y' * pow2 192) - pow2 572 =
      -((T - X) * (T - X) * (4 * T - X)) + M * E * (2 * N + E) := by
  intro T X ra rb e y' ry N E
  have hres := rsqrtStage64_residual_decomp M Y hm0 hm64 hy0 hy64 hb_le
  have hT3 : T * T * T = pow2 570 := by
    dsimp [T]
    calc
      pow2 190 * pow2 190 * pow2 190 =
          pow2 380 * pow2 190 := by rw [pow2_mul_pow2 190 190]
      _ = pow2 570 := by rw [pow2_mul_pow2 380 190]
  have h4 : 4 * T * T * T = pow2 572 := by
    rw [show 4 * T * T * T = 4 * (T * T * T) by ac_rfl, hT3]
    have hp2 : pow2 2 = 4 := by decide
    rw [← hp2, pow2_mul_pow2 2 570]
  have hres' : 4 * T * T * T - M * (y' * pow2 192) * (y' * pow2 192) =
      (T - X) * (T - X) * (4 * T - X) - M * E * (2 * N + E) := by
    simpa [T, X, N, E, ra, rb, e, y', ry] using hres
  omega

end FixedPoint

namespace FixedPoint

def rsqrtStage64Corr (M Y : Int) : Int :=
  let ra := Int.fmod (M * Y) (pow2 64)
  let rb := Int.fmod (rsqrt64A M Y * Y) (pow2 64)
  let e := rsqrt64E M Y
  let ry := Int.fmod (Y * e) (pow2 64)
  ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128

theorem rsqrtStage64_E_bounds (M Y : Int)
    (hm0 : 0 ≤ M) (hm64 : M < pow2 64)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (hb_le : rsqrt64B M Y ≤ 3 * pow2 62) :
    -(pow2 194) ≤ rsqrtStage64Corr M Y ∧
      rsqrtStage64Corr M Y ≤ pow2 194 := by
  let ra := Int.fmod (M * Y) (pow2 64)
  let rb := Int.fmod (rsqrt64A M Y * Y) (pow2 64)
  let e := rsqrt64E M Y
  let ry := Int.fmod (Y * e) (pow2 64)
  have hd := rsqrtStage64_decomp M Y hm0 hm64 hy0 hy64 hb_le
  change rsqrt64A M Y * pow2 64 + Int.fmod (M * Y) (pow2 64) = M * Y ∧
      0 ≤ ra ∧ ra < pow2 64 ∧
      rsqrt64B M Y * pow2 64 + rb = rsqrt64A M Y * Y ∧
      0 ≤ rb ∧ rb < pow2 64 ∧
      e = 3 * pow2 62 - rsqrt64B M Y ∧
      rsqrt64Y M Y * pow2 64 + ry = Y * e ∧
      0 ≤ ry ∧ ry < pow2 64 at hd
  rcases hd with ⟨_, hra0, hralt, _, hrb0, hrblt, _, _, hry0, hrylt⟩
  change -(pow2 194) ≤ ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128 ∧
    ra * Y * Y + rb * pow2 64 * Y - ry * pow2 128 ≤ pow2 194
  have hYY0 : 0 ≤ Y * Y := Int.mul_nonneg hy0 hy0
  have hYYlt : Y * Y < pow2 128 := by
    have hle : Y ≤ pow2 64 := by omega
    have h1 : Y * Y ≤ Y * pow2 64 := Int.mul_le_mul_of_nonneg_left hle hy0
    have h2 : Y * pow2 64 < pow2 64 * pow2 64 :=
      Int.mul_lt_mul_of_pos_right hy64 (pow2_pos 64)
    have h3 : pow2 64 * pow2 64 = pow2 128 := by rw [pow2_mul_pow2 64 64]
    omega
  have hra_le : ra ≤ pow2 64 := by omega
  have hrb_le : rb ≤ pow2 64 := by omega
  have hry_le : ry ≤ pow2 64 := by omega
  have h1 : ra * Y * Y ≤ pow2 192 := by
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hYYlt) hra0
    have h' : ra * (Y * Y) ≤ ra * pow2 128 := h
    have h2 : ra * pow2 128 ≤ pow2 64 * pow2 128 :=
      Int.mul_le_mul_of_nonneg_right hra_le (Int.le_of_lt (pow2_pos 128))
    have h3 : pow2 64 * pow2 128 = pow2 192 := by rw [pow2_mul_pow2 64 128]
    have hassoc : ra * Y * Y = ra * (Y * Y) := by rw [Int.mul_assoc]
    omega
  have h2 : rb * pow2 64 * Y ≤ pow2 192 := by
    have hYle : Y ≤ pow2 64 := by omega
    have h1 : rb * pow2 64 * Y ≤ rb * pow2 64 * pow2 64 := by
      have hrb64_nonneg : 0 ≤ rb * pow2 64 :=
        Int.mul_nonneg hrb0 (Int.le_of_lt (pow2_pos 64))
      exact Int.mul_le_mul_of_nonneg_left hYle hrb64_nonneg
    have h2 : rb * pow2 64 ≤ pow2 64 * pow2 64 :=
      Int.mul_le_mul_of_nonneg_right hrb_le (Int.le_of_lt (pow2_pos 64))
    have h3 : rb * pow2 64 * pow2 64 ≤ (pow2 64 * pow2 64) * pow2 64 :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos 64))
    have h4 : (pow2 64 * pow2 64) * pow2 64 = pow2 192 := by
      rw [pow2_mul_pow2 64 64, pow2_mul_pow2 128 64]
    omega
  have h3 : ry * pow2 128 ≤ pow2 192 := by
    have h := Int.mul_le_mul_of_nonneg_right hry_le (Int.le_of_lt (pow2_pos 128))
    have h4 : pow2 64 * pow2 128 = pow2 192 := by rw [pow2_mul_pow2 64 128]
    omega
  have h1nonneg : 0 ≤ ra * Y * Y := by
    have : ra * Y * Y = ra * (Y * Y) := by rw [Int.mul_assoc]
    rw [this]
    exact Int.mul_nonneg hra0 hYY0
  have h2nonneg : 0 ≤ rb * pow2 64 * Y := by
    have hrb64 : 0 ≤ rb * pow2 64 :=
      Int.mul_nonneg hrb0 (Int.le_of_lt (pow2_pos 64))
    exact Int.mul_nonneg hrb64 hy0
  have h3nonneg : 0 ≤ ry * pow2 128 :=
    Int.mul_nonneg hry0 (Int.le_of_lt (pow2_pos 128))
  have hbig : pow2 192 + pow2 192 < pow2 194 := by decide
  have hsmall : pow2 192 < pow2 194 := by decide
  constructor <;> omega

end FixedPoint
