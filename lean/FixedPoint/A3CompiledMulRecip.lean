/-
  FixedPoint/A3CompiledMulRecip.lean

  Limb-level model of the compiled `mul_recip_prod` and `fxp_mul_recip`
  paths in `fpr/fxp32.64/ops_c.c`: signed 128x128 product with sign
  correction, followed by rounding at bit 158 to a 96-bit word.
-/

import FixedPoint.A3MulRecip

namespace FixedPoint

structure Row4Out where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  carry : Nat

def row4 (a b0 b1 b2 b3 p0 p1 p2 p3 : Nat) : Row4Out :=
  let s0 := limbCarryStep 0 a b0 p0
  let s1 := limbCarryStep s0.2 a b1 p1
  let s2 := limbCarryStep s1.2 a b2 p2
  let s3 := limbCarryStep s2.2 a b3 p3
  { q0 := s0.1, q1 := s1.1, q2 := s2.1, q3 := s3.1, carry := s3.2 }

theorem row4_value (a b0 b1 b2 b3 p0 p1 p2 p3 : Nat) :
    let r := row4 a b0 b1 b2 b3 p0 p1 p2 p3
    r.q0 + r.q1 * limbBase + r.q2 * limbBase ^ 2 +
        r.q3 * limbBase ^ 3 + r.carry * limbBase ^ 4 =
      a * (b0 + b1 * limbBase + b2 * limbBase ^ 2 + b3 * limbBase ^ 3) +
        (p0 + p1 * limbBase + p2 * limbBase ^ 2 + p3 * limbBase ^ 3) := by
  intro r
  have hstep : rowStep a 0 [(b0, p0), (b1, p1), (b2, p2), (b3, p3)] =
      ([r.q0, r.q1, r.q2, r.q3], r.carry) := by
    dsimp [rowStep, row4, r]
    rfl
  have hv := rowStep_value a 0 [(b0, p0), (b1, p1), (b2, p2), (b3, p3)]
  dsimp [rowStepValue] at hv
  rw [hstep] at hv
  simp [limbVal] at hv
  grind


def mul128Model (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : List Nat :=
  let r0 := row4 a0 b0 b1 b2 b3 0 0 0 0
  let r1 := row4 a1 b0 b1 b2 b3 r0.q1 r0.q2 r0.q3 r0.carry
  let r2 := row4 a2 b0 b1 b2 b3 r1.q1 r1.q2 r1.q3 r1.carry
  let r3 := row4 a3 b0 b1 b2 b3 r2.q1 r2.q2 r2.q3 r2.carry
  [r0.q0, r1.q0, r2.q0, r3.q0, r3.q1, r3.q2, r3.q3, r3.carry]

theorem row4_bounds (a b0 b1 b2 b3 p0 p1 p2 p3 : Nat)
    (ha : a < limbBase) (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (hb2 : b2 < limbBase) (hb3 : b3 < limbBase)
    (hp0 : p0 < limbBase) (hp1 : p1 < limbBase) (hp2 : p2 < limbBase)
    (hp3 : p3 < limbBase) :
    (row4 a b0 b1 b2 b3 p0 p1 p2 p3).q0 < limbBase ∧
      (row4 a b0 b1 b2 b3 p0 p1 p2 p3).q1 < limbBase ∧
      (row4 a b0 b1 b2 b3 p0 p1 p2 p3).q2 < limbBase ∧
      (row4 a b0 b1 b2 b3 p0 p1 p2 p3).q3 < limbBase ∧
      (row4 a b0 b1 b2 b3 p0 p1 p2 p3).carry < limbBase := by
  dsimp [row4]
  have h0 := limbCarryStep_lt 0 a b0 p0 (by decide) ha hb0 hp0
  have h1 := limbCarryStep_lt (limbCarryStep 0 a b0 p0).2 a b1 p1
    h0.2 ha hb1 hp1
  have h2 := limbCarryStep_lt (limbCarryStep (limbCarryStep 0 a b0 p0).2 a b1 p1).2 a b2 p2
    h1.2 ha hb2 hp2
  have h3 := limbCarryStep_lt
    (limbCarryStep (limbCarryStep (limbCarryStep 0 a b0 p0).2 a b1 p1).2 a b2 p2).2 a b3 p3
    h2.2 ha hb3 hp3
  exact ⟨h0.1, h1.1, h2.1, h3.1, h3.2⟩

theorem mul128Model_bounds (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (hb2 : b2 < limbBase) (hb3 : b3 < limbBase) :
    ∀ x ∈ mul128Model a0 a1 a2 a3 b0 b1 b2 b3, x < limbBase := by
  have h0 := row4_bounds a0 b0 b1 b2 b3 0 0 0 0
    ha0 hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide)
  have h1 := row4_bounds a1 b0 b1 b2 b3
    (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
    (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
    (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
    (row4 a0 b0 b1 b2 b3 0 0 0 0).carry
    ha1 hb0 hb1 hb2 hb3 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2
  have h2 := row4_bounds a2 b0 b1 b2 b3
    (row4 a1 b0 b1 b2 b3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q1
    (row4 a1 b0 b1 b2 b3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q2
    (row4 a1 b0 b1 b2 b3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q3
    (row4 a1 b0 b1 b2 b3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
      (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
      (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).carry
    ha2 hb0 hb1 hb2 hb3 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2
  have h3 := row4_bounds a3 b0 b1 b2 b3
    (row4 a2 b0 b1 b2 b3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q1
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q2
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).carry).q1
    (row4 a2 b0 b1 b2 b3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q1
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q2
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).carry).q2
    (row4 a2 b0 b1 b2 b3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q1
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q2
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).carry).q3
    (row4 a2 b0 b1 b2 b3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q1
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q2
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).q3
      (row4 a1 b0 b1 b2 b3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q1
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q2
        (row4 a0 b0 b1 b2 b3 0 0 0 0).q3
        (row4 a0 b0 b1 b2 b3 0 0 0 0).carry).carry).carry
    ha3 hb0 hb1 hb2 hb3 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
  intro x hx
  dsimp [mul128Model] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0.1
  · exact h1.1
  · exact h2.1
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2.1
  · exact h3.2.2.2.1
  · exact h3.2.2.2.2

theorem mul128Model_value (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    limbVal (mul128Model a0 a1 a2 a3 b0 b1 b2 b3) =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2 + a3 * limbBase ^ 3) *
        (b0 + b1 * limbBase + b2 * limbBase ^ 2 + b3 * limbBase ^ 3) := by
  let B := limbBase
  let r0 := row4 a0 b0 b1 b2 b3 0 0 0 0
  let r1 := row4 a1 b0 b1 b2 b3 r0.q1 r0.q2 r0.q3 r0.carry
  let r2 := row4 a2 b0 b1 b2 b3 r1.q1 r1.q2 r1.q3 r1.carry
  let r3 := row4 a3 b0 b1 b2 b3 r2.q1 r2.q2 r2.q3 r2.carry
  have h0 := row4_value a0 b0 b1 b2 b3 0 0 0 0
  have h1 := row4_value a1 b0 b1 b2 b3 r0.q1 r0.q2 r0.q3 r0.carry
  have h2 := row4_value a2 b0 b1 b2 b3 r1.q1 r1.q2 r1.q3 r1.carry
  have h3 := row4_value a3 b0 b1 b2 b3 r2.q1 r2.q2 r2.q3 r2.carry
  have hval : limbVal (mul128Model a0 a1 a2 a3 b0 b1 b2 b3) =
      r0.q0 + r1.q0 * B + r2.q0 * B ^ 2 + r3.q0 * B ^ 3 +
        r3.q1 * B ^ 4 + r3.q2 * B ^ 5 + r3.q3 * B ^ 6 +
        r3.carry * B ^ 7 := by
    change limbVal [r0.q0, r1.q0, r2.q0, r3.q0, r3.q1, r3.q2, r3.q3, r3.carry] = _
    dsimp [limbVal]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    ac_rfl
  have hr0 : r0.q0 + B * (r0.q1 + B * (r0.q2 + B * (r0.q3 + B * r0.carry))) =
      a0 * (b0 + B * (b1 + B * (b2 + B * b3))) := by
    have h := h0
    dsimp [r0] at h ⊢
    grind
  have hr1 : r1.q0 + B * (r1.q1 + B * (r1.q2 + B * (r1.q3 + B * r1.carry))) =
      a1 * (b0 + B * (b1 + B * (b2 + B * b3))) +
        (r0.q1 + B * (r0.q2 + B * (r0.q3 + B * r0.carry))) := by
    have h := h1
    dsimp [r1] at h ⊢
    grind
  have hr2 : r2.q0 + B * (r2.q1 + B * (r2.q2 + B * (r2.q3 + B * r2.carry))) =
      a2 * (b0 + B * (b1 + B * (b2 + B * b3))) +
        (r1.q1 + B * (r1.q2 + B * (r1.q3 + B * r1.carry))) := by
    have h := h2
    dsimp [r2] at h ⊢
    grind
  have hr3 : r3.q0 + B * (r3.q1 + B * (r3.q2 + B * (r3.q3 + B * r3.carry))) =
      a3 * (b0 + B * (b1 + B * (b2 + B * b3))) +
        (r2.q1 + B * (r2.q2 + B * (r2.q3 + B * r2.carry))) := by
    have h := h3
    dsimp [r3] at h ⊢
    grind
  have hav : a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 =
      a0 + B * (a1 + B * (a2 + B * a3)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    ac_rfl
  have hbv : b0 + b1 * B + b2 * B ^ 2 + b3 * B ^ 3 =
      b0 + B * (b1 + B * (b2 + B * b3)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    ac_rfl
  have hfin : r0.q0 + r1.q0 * B + r2.q0 * B ^ 2 + r3.q0 * B ^ 3 +
      r3.q1 * B ^ 4 + r3.q2 * B ^ 5 + r3.q3 * B ^ 6 +
      r3.carry * B ^ 7 =
      r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (r3.q0 +
        B * (r3.q1 + B * (r3.q2 + B * (r3.q3 + B * r3.carry)))))) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    ac_rfl
  rw [hval, hav, hbv, hfin]
  let V := b0 + B * (b1 + B * (b2 + B * b3))
  let t0 := r0.q1 + B * (r0.q2 + B * (r0.q3 + B * r0.carry))
  let t1 := r1.q1 + B * (r1.q2 + B * (r1.q3 + B * r1.carry))
  let t2 := r2.q1 + B * (r2.q2 + B * (r2.q3 + B * r2.carry))
  let t3 := r3.q1 + B * (r3.q2 + B * (r3.q3 + B * r3.carry))
  have h0' : r0.q0 + B * t0 = a0 * V := hr0
  have h1' : r1.q0 + B * t1 = a1 * V + t0 := hr1
  have h2' : r2.q0 + B * t2 = a2 * V + t1 := hr2
  have h3' : r3.q0 + B * t3 = a3 * V + t2 := hr3
  have step3 : r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (r3.q0 + B * t3)))
      = r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (a3 * V + t2))) := by rw [h3']
  have step2 : r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (a3 * V + t2)))
      = r0.q0 + B * (r1.q0 + B * ((a2 * V + t1) + B * (a3 * V))) := by
    rw [Nat.mul_add B (a3 * V) t2]
    rw [Nat.add_comm (B * (a3 * V)) (B * t2)]
    rw [← Nat.add_assoc r2.q0 (B * t2) (B * (a3 * V))]
    rw [h2']
  have step1 : r0.q0 + B * (r1.q0 + B * ((a2 * V + t1) + B * (a3 * V)))
      = r0.q0 + B * ((a1 * V + t0) + B * (a2 * V) + B * (B * (a3 * V))) := by
    have hinner : r1.q0 + B * ((a2 * V + t1) + B * (a3 * V))
        = (r1.q0 + B * t1) + B * (a2 * V) + B * (B * (a3 * V)) := by
      rw [Nat.mul_add B (a2 * V + t1) (B * (a3 * V))]
      rw [Nat.mul_add B (a2 * V) t1]
      ac_rfl
    rw [hinner, h1']
  have step0 : r0.q0 + B * ((a1 * V + t0) + B * (a2 * V) + B * (B * (a3 * V)))
      = a0 * V + B * (a1 * V) + B * (B * (a2 * V)) + B * (B * (B * (a3 * V))) := by
    rw [Nat.mul_add B ((a1 * V + t0) + B * (a2 * V)) (B * (B * (a3 * V)))]
    rw [Nat.mul_add B (a1 * V + t0) (B * (a2 * V))]
    rw [Nat.mul_add B (a1 * V) t0]
    rw [← h0']
    ac_rfl
  have hfinal : a0 * V + B * (a1 * V) + B * (B * (a2 * V)) + B * (B * (B * (a3 * V)))
      = (a0 + B * (a1 + B * (a2 + B * a3))) * V := by
    grind
  calc
    r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (r3.q0 + B * (r3.q1 + B * (r3.q2 + B * (r3.q3 + B * r3.carry))))))
        = r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (r3.q0 + B * t3))) := rfl
    _ = r0.q0 + B * (r1.q0 + B * (r2.q0 + B * (a3 * V + t2))) := step3
    _ = r0.q0 + B * (r1.q0 + B * ((a2 * V + t1) + B * (a3 * V))) := step2
    _ = r0.q0 + B * ((a1 * V + t0) + B * (a2 * V) + B * (B * (a3 * V))) := step1
    _ = a0 * V + B * (a1 * V) + B * (B * (a2 * V)) + B * (B * (B * (a3 * V))) := step0
    _ = (a0 + B * (a1 + B * (a2 + B * a3))) * V := hfinal

def signMask32 (a2 : Nat) : Nat :=
  if 2 ^ 31 ≤ a2 then u32All else 0

def amLimbsC (a0 a1 a2 k : Nat) : List Nat :=
  let ms := signMask32 a2
  let am0 := cShl a0 k
  let am1 := cOr (cShl a1 k) (cShr a0 (32 - k))
  let am2 := cOr (cShl a2 k) (cShr a1 (32 - k))
  let am3 := cOr (cShl ms k) (cShr a2 (32 - k))
  [am0, am1, am2, am3]

theorem amLimbsC_bounds {a0 a1 a2 k : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∀ x ∈ amLimbsC a0 a1 a2 k, x < limbBase := by
  intro x hx
  have hk32 : k < 32 := by omega
  dsimp [amLimbsC] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact cShl_lt a0 k
  · apply cOr_lt (cShl_lt a1 k)
    exact cShr_lt ha0 (32 - k)
  · apply cOr_lt (cShl_lt a2 k)
    exact cShr_lt ha1 (32 - k)
  · apply cOr_lt (cShl_lt _ k)
    exact cShr_lt ha2 (32 - k)

theorem amAssembly (B H D q0 r0 q1 r1 q2 r2 s : Nat)
    (hHD : H * D = B) (hDpos : 0 < D) :
    H * r0 + B * (H * r1 + q0) + B ^ 2 * (H * r2 + q1) +
        B ^ 3 * (q2 + s * (B - H)) =
      (D * (q0 + q1 * B + q2 * B ^ 2) + (r0 + r1 * B + r2 * B ^ 2)) * H +
        s * (B ^ 4 - H * B ^ 3) := by
  have hB2 : B ^ 2 = B * B := by rw [Nat.pow_two]
  have hB3 : B ^ 3 = B * B * B := by
    rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, hB2, Nat.pow_one]
  have hB4 : B ^ 4 = B * B * B * B := by
    rw [show (4:Nat) = 2 + 2 by decide, Nat.pow_add, hB2]
    ac_rfl
  have hHB : H ≤ B := by
    have h1 : H * 1 ≤ H * D := Nat.mul_le_mul_left H (by omega)
    rw [Nat.mul_one, hHD] at h1
    exact h1
  have hsub : B ^ 4 - H * B ^ 3 = B ^ 3 * (B - H) := by
    rw [hB4, hB3]
    rw [show B * B * B * B = (B * B * B) * B by ac_rfl]
    rw [Nat.mul_comm H (B * B * B)]
    rw [← Nat.mul_sub_left_distrib]
  rw [hsub]
  rw [← hHD] at *
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem amLimbsC_value {a0 a1 a2 k : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31) :
    let s := if 2 ^ 31 ≤ a2 then 1 else 0
    limbVal (amLimbsC a0 a1 a2 k) =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) * 2 ^ k +
        s * (limbBase ^ 4 - 2 ^ k * limbBase ^ 3) := by
  intro s
  have hk32 : k < 32 := by omega
  let H := 2 ^ k
  let D := 2 ^ (32 - k)
  let B := limbBase
  have hHD : H * D = B := by
    dsimp [H, D, B, limbBase]
    rw [← Nat.pow_add]
    have hs : k + (32 - k) = 32 := by omega
    rw [hs]
  have hDpos : 0 < D := Nat.pow_pos (by decide : 0 < 2)
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  let q0 := a0 / D
  let r0 := a0 % D
  let q1 := a1 / D
  let r1 := a1 % D
  let q2 := a2 / D
  let r2 := a2 % D
  have ha0d : D * q0 + r0 = a0 := Nat.div_add_mod a0 D
  have ha1d : D * q1 + r1 = a1 := Nat.div_add_mod a1 D
  have ha2d : D * q2 + r2 = a2 := Nat.div_add_mod a2 D
  have hr0lt : r0 < D := Nat.mod_lt a0 hDpos
  have hr1lt : r1 < D := Nat.mod_lt a1 hDpos
  have hr2lt : r2 < D := Nat.mod_lt a2 hDpos
  have hq0lt : q0 < H := by
    dsimp [q0, H, D]
    rw [Nat.div_lt_iff_lt_mul hDpos]
    have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
      rw [← Nat.pow_add]
      have hs : k + (32 - k) = 32 := by omega
      rw [hs]
    rw [hpow]
    simpa [limbBase] using ha0
  have hq1lt : q1 < H := by
    dsimp [q1, H, D]
    rw [Nat.div_lt_iff_lt_mul hDpos]
    have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
      rw [← Nat.pow_add]
      have hs : k + (32 - k) = 32 := by omega
      rw [hs]
    rw [hpow]
    simpa [limbBase] using ha1
  have hq2lt : q2 < H := by
    dsimp [q2, H, D]
    rw [Nat.div_lt_iff_lt_mul hDpos]
    have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
      rw [← Nat.pow_add]
      have hs : k + (32 - k) = 32 := by omega
      rw [hs]
    rw [hpow]
    simpa [limbBase] using ha2
  have ham0 : cShl a0 k = H * r0 := by
    dsimp [H, r0, D]
    exact cShl_eq_pow_mul_mod a0 k hk32
  have ham1 : cOr (cShl a1 k) (cShr a0 (32 - k)) = H * r1 + q0 := by
    have h1 : cShr a0 (32 - k) = cShr (cShr a0 1) (31 - k) := by
      rw [cShr_cShr_one a0 k hk32]
    rw [h1]
    have h := leftPair_eq a0 a1 k ha0 ha1 hk32
    dsimp [H, D, r1, q0] at h ⊢
    rw [h]
  have ham2 : cOr (cShl a2 k) (cShr a1 (32 - k)) = H * r2 + q1 := by
    have h1 : cShr a1 (32 - k) = cShr (cShr a1 1) (31 - k) := by
      rw [cShr_cShr_one a1 k hk32]
    rw [h1]
    have h := leftPair_eq a1 a2 k ha1 ha2 hk32
    dsimp [H, D, r2, q1] at h ⊢
    rw [h]
  have ham3 : cOr (cShl (signMask32 a2) k) (cShr a2 (32 - k)) =
      q2 + s * (B - H) := by
    have hshr : cShr a2 (32 - k) = q2 := by
      dsimp [q2, D]; rw [cShr_eq]
    have hms : signMask32 a2 = if 2 ^ 31 ≤ a2 then u32All else 0 := rfl
    by_cases hs : 2 ^ 31 ≤ a2
    · have hsv : s = 1 := by dsimp [s]; rw [if_pos hs]
      rw [hsv, hms, if_pos hs]
      have hshl : cShl u32All k = B - H := by
        have hmod : u32All % 2 ^ (32 - k) = 2 ^ (32 - k) - 1 := by
          have hu32 : u32All = 2 ^ 32 - 1 := rfl
          rw [hu32]
          have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          have hDpos' : 0 < 2 ^ (32 - k) := Nat.pow_pos (by decide : 0 < 2)
          have hdecomp : 2 ^ k * 2 ^ (32 - k) - 1 =
              (2 ^ k - 1) * 2 ^ (32 - k) + (2 ^ (32 - k) - 1) := by
            have h2 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (by omega)
            calc
              2 ^ k * 2 ^ (32 - k) - 1 =
                  (2 ^ k - 1 + 1) * 2 ^ (32 - k) - 1 := by rw [h2]
              _ = ((2 ^ k - 1) * 2 ^ (32 - k) + 2 ^ (32 - k)) - 1 := by
                    rw [Nat.add_mul, Nat.one_mul]
              _ = (2 ^ k - 1) * 2 ^ (32 - k) + (2 ^ (32 - k) - 1) := by omega
          rw [hpow, hdecomp, Nat.mul_comm (2 ^ k - 1) (2 ^ (32 - k)),
            Nat.add_comm (2 ^ (32 - k) * (2 ^ k - 1)) (2 ^ (32 - k) - 1)]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [cShl_eq_pow_mul_mod u32All k hk32, hmod]
        have hDH : 2 ^ k * (2 ^ (32 - k) - 1) = 2 ^ 32 - 2 ^ k := by
          have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          have hsub : 2 ^ (32 - k) - 1 + 1 = 2 ^ (32 - k) := Nat.sub_add_cancel (by omega)
          calc
            2 ^ k * (2 ^ (32 - k) - 1) =
                2 ^ k * (2 ^ (32 - k) - 1) + 2 ^ k - 2 ^ k := by omega
            _ = 2 ^ k * (2 ^ (32 - k) - 1 + 1) - 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
            _ = 2 ^ k * 2 ^ (32 - k) - 2 ^ k := by rw [hsub]
            _ = 2 ^ 32 - 2 ^ k := by rw [hpow]
        exact hDH
      rw [hshr, hshl]
      have hsum : (B - H) + q2 = (B - H) ||| q2 := by
        have hBH : B - H = H * (D - 1) := by
          have h1 : H * D = B := hHD
          have hDsub : D - 1 + 1 = D := Nat.sub_add_cancel (by omega)
          calc
            B - H = H * D - H := by rw [h1]
            _ = H * (D - 1) := by
              have hD : H * D = H * (D - 1) + H := by
                calc
                  H * D = H * (D - 1 + 1) := by rw [hDsub]
                  _ = H * (D - 1) + H * 1 := by rw [Nat.mul_add]
                  _ = H * (D - 1) + H := by rw [Nat.mul_one]
              omega
        have h2 : H * (D - 1) + q2 = H * (D - 1) ||| q2 :=
          Nat.two_pow_add_eq_or_of_lt (i := k) hq2lt (D - 1)
        rw [hBH]
        exact h2
      have hsum' : cOr (B - H) q2 = (B - H) + q2 := by
        dsimp [cOr]
        exact hsum.symm
      rw [hsum', Nat.one_mul, Nat.add_comm]
    · have hsv : s = 0 := by dsimp [s]; rw [if_neg hs]
      rw [hsv, hms, if_neg hs]
      have hshl0 : cShl 0 k = 0 := by dsimp [cShl]; rw [Nat.zero_shiftLeft, Nat.zero_mod]
      rw [hshr, hshl0]
      have hor : cOr 0 q2 = q2 := by dsimp [cOr]; exact Nat.zero_or q2
      rw [hor, Nat.zero_mul, Nat.add_zero]
  have hval : limbVal (amLimbsC a0 a1 a2 k) =
      H * r0 + B * (H * r1 + q0) + B ^ 2 * (H * r2 + q1) +
        B ^ 3 * (q2 + s * (B - H)) := by
    dsimp [amLimbsC]
    rw [ham0, ham1, ham2, ham3]
    dsimp [limbVal]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    grind
  rw [hval]
  have hraw : a0 + a1 * B + a2 * B ^ 2 =
      D * (q0 + q1 * B + q2 * B ^ 2) + (r0 + r1 * B + r2 * B ^ 2) := by
    rw [← ha0d, ← ha1d, ← ha2d]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    ac_rfl
  have hB4 : B ^ 4 = B * B * B * B := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hB3 : B ^ 3 = B * B * B := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hraw]
  have hsub : B ^ 4 - H * B ^ 3 = B ^ 3 * (B - H) := by
    rw [hB4, hB3]
    rw [show B * B * B * B = (B * B * B) * B by ac_rfl]
    rw [Nat.mul_comm H (B * B * B)]
    rw [← Nat.mul_sub_left_distrib]
  rw [hsub, hB3]
  rw [← hHD] at *
  dsimp only [H] at *
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  ac_rfl

def corrHighC (ms p4 p5 p6 p7 r0 r1 r2 r3 : Nat) : List Nat :=
  let c0 := 1 + p4 + cNot (cAnd r0 ms)
  let q4 := cU32 c0
  let c1 := c0 / limbBase + p5 + cNot (cAnd r1 ms)
  let q5 := cU32 c1
  let c2 := c1 / limbBase + p6 + cNot (cAnd r2 ms)
  let q6 := cU32 c2
  let c3 := c2 / limbBase + p7 + cNot (cAnd r3 ms)
  let q7 := cU32 c3
  [q4, q5, q6, q7]

theorem corrHighC_bounds (ms p4 p5 p6 p7 r0 r1 r2 r3 : Nat) :
    ∀ x ∈ corrHighC ms p4 p5 p6 p7 r0 r1 r2 r3, x < limbBase := by
  intro x hx
  dsimp [corrHighC] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (dsimp [cU32, u32Mod]; exact Nat.mod_lt _ (by decide : 0 < limbBase))

theorem corrHighC_zero (p4 p5 p6 p7 r0 r1 r2 r3 : Nat)
    (hp4 : p4 < limbBase) (hp5 : p5 < limbBase) (hp6 : p6 < limbBase)
    (hp7 : p7 < limbBase) :
    corrHighC 0 p4 p5 p6 p7 r0 r1 r2 r3 = [p4, p5, p6, p7] := by
  have hBpos : 0 < limbBase := by decide
  have hand0 : ∀ x, cAnd x 0 = 0 := by intro x; dsimp [cAnd]; exact Nat.and_zero x
  have hnot : cNot 0 = limbBase - 1 := by decide
  have hc0 : 1 + p4 + cNot (cAnd r0 0) = p4 + limbBase := by
    rw [hand0, hnot]; omega
  have hc1 : (1 + p4 + cNot (cAnd r0 0)) / limbBase + p5 + cNot (cAnd r1 0) =
      p5 + limbBase := by
    rw [hc0]
    have hdiv : (p4 + limbBase) / limbBase = 1 := by
      change (p4 + limbBase * 1) / limbBase = 1
      rw [Nat.add_mul_div_left p4 1 hBpos]
      have hd0 : p4 / limbBase = 0 := Nat.div_eq_of_lt hp4
      rw [hd0, Nat.zero_add]
    rw [hdiv, hand0 r1, hnot]; omega
  have hc2 : ((1 + p4 + cNot (cAnd r0 0)) / limbBase + p5 +
      cNot (cAnd r1 0)) / limbBase + p6 + cNot (cAnd r2 0) =
      p6 + limbBase := by
    rw [hc1]
    have hdiv : (p5 + limbBase) / limbBase = 1 := by
      change (p5 + limbBase * 1) / limbBase = 1
      rw [Nat.add_mul_div_left p5 1 hBpos]
      have hd0 : p5 / limbBase = 0 := Nat.div_eq_of_lt hp5
      rw [hd0, Nat.zero_add]
    rw [hdiv, hand0 r2, hnot]; omega
  have hc3 : (((1 + p4 + cNot (cAnd r0 0)) / limbBase + p5 +
      cNot (cAnd r1 0)) / limbBase + p6 + cNot (cAnd r2 0)) / limbBase +
      p7 + cNot (cAnd r3 0) = p7 + limbBase := by
    rw [hc2]
    have hdiv : (p6 + limbBase) / limbBase = 1 := by
      change (p6 + limbBase * 1) / limbBase = 1
      rw [Nat.add_mul_div_left p6 1 hBpos]
      have hd0 : p6 / limbBase = 0 := Nat.div_eq_of_lt hp6
      rw [hd0, Nat.zero_add]
    rw [hdiv, hand0 r3, hnot]; omega
  have hq4 : cU32 (1 + p4 + cNot (cAnd r0 0)) = p4 := by
    rw [hc0]
    change (p4 + limbBase) % limbBase = p4
    rw [show p4 + limbBase = p4 + limbBase * 1 by rw [Nat.mul_one]]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp4]
  have hq5 : cU32 ((1 + p4 + cNot (cAnd r0 0)) / limbBase + p5 +
      cNot (cAnd r1 0)) = p5 := by
    rw [hc1]
    change (p5 + limbBase) % limbBase = p5
    rw [show p5 + limbBase = p5 + limbBase * 1 by rw [Nat.mul_one]]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp5]
  have hq6 : cU32 (((1 + p4 + cNot (cAnd r0 0)) / limbBase + p5 +
      cNot (cAnd r1 0)) / limbBase + p6 + cNot (cAnd r2 0)) = p6 := by
    rw [hc2]
    change (p6 + limbBase) % limbBase = p6
    rw [show p6 + limbBase = p6 + limbBase * 1 by rw [Nat.mul_one]]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp6]
  have hq7 : cU32 ((((1 + p4 + cNot (cAnd r0 0)) / limbBase + p5 +
      cNot (cAnd r1 0)) / limbBase + p6 + cNot (cAnd r2 0)) / limbBase +
      p7 + cNot (cAnd r3 0)) = p7 := by
    rw [hc3]
    change (p7 + limbBase) % limbBase = p7
    rw [show p7 + limbBase = p7 + limbBase * 1 by rw [Nat.mul_one]]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp7]
  dsimp [corrHighC]
  rw [hq4, hq5, hq6, hq7]

theorem corrHighC_all_value {p4 p5 p6 p7 r0 r1 r2 r3 : Nat}
    (hp4 : p4 < limbBase) (hp5 : p5 < limbBase) (hp6 : p6 < limbBase)
    (hp7 : p7 < limbBase) (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    limbVal (corrHighC u32All p4 p5 p6 p7 r0 r1 r2 r3) =
      (limbVal [p4, p5, p6, p7] + limbBase ^ 4 -
        limbVal [r0, r1, r2, r3]) % limbBase ^ 4 := by
  let B := limbBase
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB2 : B ^ 2 = B * B := by rw [Nat.pow_two]
  have hB3 : B ^ 3 = B * B * B := by
    rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, hB2, Nat.pow_one]
  have hB4 : B ^ 4 = B * B * B * B := by
    rw [show (4:Nat) = 2 + 2 by decide, Nat.pow_add, hB2]
    ac_rfl
  have hand0 : cAnd r0 u32All = r0 := by
    apply cAnd_all_right
    simpa [B, limbBase] using hr0
  have hand1 : cAnd r1 u32All = r1 := by
    apply cAnd_all_right
    simpa [B, limbBase] using hr1
  have hand2 : cAnd r2 u32All = r2 := by
    apply cAnd_all_right
    simpa [B, limbBase] using hr2
  have hand3 : cAnd r3 u32All = r3 := by
    apply cAnd_all_right
    simpa [B, limbBase] using hr3
  have hnot0 : cNot r0 = B - 1 - r0 := by
    dsimp [B]; exact cNot_eq_sub hr0
  have hnot1 : cNot r1 = B - 1 - r1 := by
    dsimp [B]; exact cNot_eq_sub hr1
  have hnot2 : cNot r2 = B - 1 - r2 := by
    dsimp [B]; exact cNot_eq_sub hr2
  have hnot3 : cNot r3 = B - 1 - r3 := by
    dsimp [B]; exact cNot_eq_sub hr3
  let c0 := 1 + p4 + cNot (cAnd r0 u32All)
  let c1 := c0 / limbBase + p5 + cNot (cAnd r1 u32All)
  let c2 := c1 / limbBase + p6 + cNot (cAnd r2 u32All)
  let c3 := c2 / limbBase + p7 + cNot (cAnd r3 u32All)
  let k0 := c0 / limbBase
  let k1 := c1 / limbBase
  let k2 := c2 / limbBase
  let k3 := c3 / limbBase
  let q4 := cU32 c0
  let q5 := cU32 c1
  let q6 := cU32 c2
  let q7 := cU32 c3
  have hr0B : r0 < B := by simpa [B] using hr0
  have hr1B : r1 < B := by simpa [B] using hr1
  have hr2B : r2 < B := by simpa [B] using hr2
  have hr3B : r3 < B := by simpa [B] using hr3
  have hc0 : c0 = p4 + B - r0 := by
    dsimp [c0, B] at hnot0 ⊢
    rw [hand0, hnot0]
    grind
  have hc1 : c1 = k0 + p5 + B - 1 - r1 := by
    dsimp [c1, k0, B] at hnot1 ⊢
    rw [hand1, hnot1]
    grind
  have hc2 : c2 = k1 + p6 + B - 1 - r2 := by
    dsimp [c2, k1, B] at hnot2 ⊢
    rw [hand2, hnot2]
    grind
  have hc3 : c3 = k2 + p7 + B - 1 - r3 := by
    dsimp [c3, k2, B] at hnot3 ⊢
    rw [hand3, hnot3]
    grind
  have hq4 : q4 + B * k0 = p4 + B - r0 := by
    have h := Nat.div_add_mod c0 limbBase
    dsimp [q4, k0]
    change c0 % limbBase + B * (c0 / limbBase) = p4 + B - r0
    rw [hc0] at h ⊢
    rw [Nat.add_comm]
    exact h
  have hq5 : q5 + B * k1 = k0 + p5 + B - 1 - r1 := by
    have h := Nat.div_add_mod c1 limbBase
    dsimp [q5, k1]
    change c1 % limbBase + B * (c1 / limbBase) = k0 + p5 + B - 1 - r1
    rw [hc1] at h ⊢
    rw [Nat.add_comm]
    exact h
  have hq6 : q6 + B * k2 = k1 + p6 + B - 1 - r2 := by
    have h := Nat.div_add_mod c2 limbBase
    dsimp [q6, k2]
    change c2 % limbBase + B * (c2 / limbBase) = k1 + p6 + B - 1 - r2
    rw [hc2] at h ⊢
    rw [Nat.add_comm]
    exact h
  have hq7 : q7 + B * k3 = k2 + p7 + B - 1 - r3 := by
    have h := Nat.div_add_mod c3 limbBase
    dsimp [q7, k3]
    change c3 % limbBase + B * (c3 / limbBase) = k2 + p7 + B - 1 - r3
    rw [hc3] at h ⊢
    rw [Nat.add_comm]
    exact h
  have hH : limbVal [p4, p5, p6, p7] = p4 + B * p5 + B ^ 2 * p6 + B ^ 3 * p7 := by
    dsimp [limbVal, B]
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    simp only [Nat.mul_add]
    ac_rfl
  have hR : limbVal [r0, r1, r2, r3] = r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3 := by
    dsimp [limbVal, B]
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    simp only [Nat.mul_add]
    ac_rfl
  have hout : corrHighC u32All p4 p5 p6 p7 r0 r1 r2 r3 = [q4, q5, q6, q7] := rfl
  rw [hout]
  have hLval : limbVal [q4, q5, q6, q7] = q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7 := by
    dsimp [limbVal, B]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    ac_rfl
  rw [hLval, hH, hR]
  -- positive carry equations
  have m0 : q4 + B * k0 + r0 = p4 + B := by omega
  have hq5p : q5 + B * k1 + (1 + r1) = k0 + p5 + B := by
    have hleB : 1 + r1 ≤ B := by
      have := Nat.succ_le_of_lt hr1B
      omega
    have hle : 1 + r1 ≤ k0 + p5 + B := Nat.le_trans hleB (Nat.le_add_left B (k0 + p5))
    rw [hq5, Nat.sub_sub]
    exact Nat.sub_add_cancel hle
  have m1 : B * q5 + B ^ 2 * k1 + B + B * r1 = B * k0 + B * p5 + B ^ 2 := by
    have h := congrArg (fun x => B * x) hq5p
    simp only [Nat.mul_add] at h
    rw [hB2]
    rw [← h]
    ac_rfl
  have hq6p : q6 + B * k2 + (1 + r2) = k1 + p6 + B := by
    have hleB : 1 + r2 ≤ B := by
      have := Nat.succ_le_of_lt hr2B
      omega
    have hle : 1 + r2 ≤ k1 + p6 + B := Nat.le_trans hleB (Nat.le_add_left B (k1 + p6))
    rw [hq6, Nat.sub_sub]
    exact Nat.sub_add_cancel hle
  have m2 : B ^ 2 * q6 + B ^ 3 * k2 + B ^ 2 + B ^ 2 * r2 =
      B ^ 2 * k1 + B ^ 2 * p6 + B ^ 3 := by
    have h := congrArg (fun x => B ^ 2 * x) hq6p
    simp only [Nat.mul_add] at h
    have h3a : B ^ 2 * (B * k2) = B ^ 3 * k2 := by
      rw [show B ^ 3 = B ^ 2 * B by rw [hB3, hB2]]; ac_rfl
    have h3b : B ^ 2 * B = B ^ 3 := by rw [show B ^ 3 = B ^ 2 * B by rw [hB3, hB2]]
    rw [h3a, h3b] at h
    rw [← h]
    ac_rfl
  have hq7p : q7 + B * k3 + (1 + r3) = k2 + p7 + B := by
    have hleB : 1 + r3 ≤ B := by
      have := Nat.succ_le_of_lt hr3B
      omega
    have hle : 1 + r3 ≤ k2 + p7 + B := Nat.le_trans hleB (Nat.le_add_left B (k2 + p7))
    rw [hq7, Nat.sub_sub]
    exact Nat.sub_add_cancel hle
  have m3 : B ^ 3 * q7 + B ^ 4 * k3 + B ^ 3 + B ^ 3 * r3 =
      B ^ 3 * k2 + B ^ 3 * p7 + B ^ 4 := by
    have h := congrArg (fun x => B ^ 3 * x) hq7p
    simp only [Nat.mul_add] at h
    have h4a : B ^ 3 * (B * k3) = B ^ 4 * k3 := by
      rw [show B ^ 4 = B ^ 3 * B by rw [hB4, hB3]]; ac_rfl
    have h4b : B ^ 3 * B = B ^ 4 := by rw [show B ^ 4 = B ^ 3 * B by rw [hB4, hB3]]
    rw [h4a, h4b] at h
    rw [← h]
    ac_rfl
  have hsum_pos : q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7 + B ^ 4 * k3 +
      (r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3) =
      p4 + B * p5 + B ^ 2 * p6 + B ^ 3 * p7 + B ^ 4 := by
    omega
  have hsum : q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7 + B ^ 4 * k3 =
      p4 + B * p5 + B ^ 2 * p6 + B ^ 3 * p7 + B ^ 4 -
        (r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3) := by
    omega
  -- convert to mod B^4
  have hLlt : q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7 < B ^ 4 := by
    have hdigits := corrHighC_bounds u32All p4 p5 p6 p7 r0 r1 r2 r3
    have hout' : corrHighC u32All p4 p5 p6 p7 r0 r1 r2 r3 = [q4, q5, q6, q7] := rfl
    have hmem : ∀ x ∈ [q4, q5, q6, q7], x < B := by
      intro x hx
      rw [← hout'] at hx
      simpa [B] using hdigits x hx
    have hval := limbVal_lt_pow [q4, q5, q6, q7] hmem
    rw [hLval] at hval
    simpa [B] using hval
  have hT : p4 + B * p5 + B ^ 2 * p6 + B ^ 3 * p7 + B ^ 4 -
      (r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3) =
      (q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7) + B ^ 4 * k3 := by
    omega
  rw [hT]
  have hmod : (q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7 + B ^ 4 * k3) % limbBase ^ 4 =
      q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7 := by
    have hBL : limbBase ^ 4 = B ^ 4 := rfl
    rw [hBL]
    rw [Nat.add_mul_mod_self_left
      (q4 + B * q5 + B ^ 2 * q6 + B ^ 3 * q7) (B ^ 4) k3]
    exact Nat.mod_eq_of_lt hLlt
  rw [hmod]
structure Mul128Out where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat

def mul128Out (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Mul128Out :=
  let r0 := row4 a0 b0 b1 b2 b3 0 0 0 0
  let r1 := row4 a1 b0 b1 b2 b3 r0.q1 r0.q2 r0.q3 r0.carry
  let r2 := row4 a2 b0 b1 b2 b3 r1.q1 r1.q2 r1.q3 r1.carry
  let r3 := row4 a3 b0 b1 b2 b3 r2.q1 r2.q2 r2.q3 r2.carry
  { p0 := r0.q0, p1 := r1.q0, p2 := r2.q0, p3 := r3.q0,
    p4 := r3.q1, p5 := r3.q2, p6 := r3.q3, p7 := r3.carry }

theorem mul128Model_eq_out (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    mul128Model a0 a1 a2 a3 b0 b1 b2 b3 =
      let o := mul128Out a0 a1 a2 a3 b0 b1 b2 b3
      [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7] := rfl

theorem mul128Out_value (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    let o := mul128Out a0 a1 a2 a3 b0 b1 b2 b3
    limbVal [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7] =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2 + a3 * limbBase ^ 3) *
        (b0 + b1 * limbBase + b2 * limbBase ^ 2 + b3 * limbBase ^ 3) := by
  intro o
  have h := mul128Model_value a0 a1 a2 a3 b0 b1 b2 b3
  have heq : mul128Model a0 a1 a2 a3 b0 b1 b2 b3 =
      [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7] := by
    dsimp [o]; rfl
  rwa [heq] at h

theorem mul128Out_bounds (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (hb2 : b2 < limbBase) (hb3 : b3 < limbBase) :
    let o := mul128Out a0 a1 a2 a3 b0 b1 b2 b3
    o.p0 < limbBase ∧ o.p1 < limbBase ∧ o.p2 < limbBase ∧ o.p3 < limbBase ∧
      o.p4 < limbBase ∧ o.p5 < limbBase ∧ o.p6 < limbBase ∧ o.p7 < limbBase := by
  intro o
  have h := mul128Model_bounds a0 a1 a2 a3 b0 b1 b2 b3
    ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  have heq : mul128Model a0 a1 a2 a3 b0 b1 b2 b3 =
      [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7] := by
    dsimp [o]; rfl
  have h0 : o.p0 < limbBase := by apply h; rw [heq]; simp
  have h1 : o.p1 < limbBase := by apply h; rw [heq]; simp
  have h2 : o.p2 < limbBase := by apply h; rw [heq]; simp
  have h3 : o.p3 < limbBase := by apply h; rw [heq]; simp
  have h4 : o.p4 < limbBase := by apply h; rw [heq]; simp
  have h5 : o.p5 < limbBase := by apply h; rw [heq]; simp
  have h6 : o.p6 < limbBase := by apply h; rw [heq]; simp
  have h7 : o.p7 < limbBase := by apply h; rw [heq]; simp
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

structure Corr4 where
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat

def corrHighOut (ms p4 p5 p6 p7 r0 r1 r2 r3 : Nat) : Corr4 :=
  let c0 := 1 + p4 + cNot (cAnd r0 ms)
  let c1 := c0 / limbBase + p5 + cNot (cAnd r1 ms)
  let c2 := c1 / limbBase + p6 + cNot (cAnd r2 ms)
  let c3 := c2 / limbBase + p7 + cNot (cAnd r3 ms)
  { q4 := cU32 c0, q5 := cU32 c1, q6 := cU32 c2, q7 := cU32 c3 }

theorem corrHighC_eq_out (ms p4 p5 p6 p7 r0 r1 r2 r3 : Nat) :
    corrHighC ms p4 p5 p6 p7 r0 r1 r2 r3 =
      let c := corrHighOut ms p4 p5 p6 p7 r0 r1 r2 r3
      [c.q4, c.q5, c.q6, c.q7] := rfl

structure Prod8 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat

def mulRecipProdOut (a0 a1 a2 k r0 r1 r2 r3 : Nat) : Prod8 :=
  let ms := signMask32 a2
  let am0 := cShl a0 k
  let am1 := cOr (cShl a1 k) (cShr a0 (32 - k))
  let am2 := cOr (cShl a2 k) (cShr a1 (32 - k))
  let am3 := cOr (cShl ms k) (cShr a2 (32 - k))
  let q := mul128Out am0 am1 am2 am3 r0 r1 r2 r3
  let c := corrHighOut ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
  { p0 := q.p0, p1 := q.p1, p2 := q.p2, p3 := q.p3,
    p4 := c.q4, p5 := c.q5, p6 := c.q6, p7 := c.q7 }

def mulRecipProdC (a0 a1 a2 k r0 r1 r2 r3 : Nat) : List Nat :=
  let o := mulRecipProdOut a0 a1 a2 k r0 r1 r2 r3
  [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7]

theorem limbVal_append (xs ys : List Nat) :
    limbVal (xs ++ ys) = limbVal xs + limbBase ^ xs.length * limbVal ys := by
  induction xs with
  | nil => simp [limbVal]
  | cons x rest ih =>
    simp only [List.cons_append, limbVal, List.length_cons, ih, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_assoc]
    ac_rfl

theorem limbVal4 (a b c d : Nat) :
    limbVal [a, b, c, d] =
      a + b * limbBase + c * limbBase ^ 2 + d * limbBase ^ 3 := by
  dsimp [limbVal]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  simp only [Nat.mul_add]
  ac_rfl

theorem limbVal8_split (a b c d e f g h : Nat) :
    limbVal [a, b, c, d, e, f, g, h] =
      limbVal [a, b, c, d] + limbBase ^ 4 * limbVal [e, f, g, h] := by
  have h := limbVal_append [a, b, c, d] [e, f, g, h]
  simpa using h

theorem add_mul_mod_pow (B low u : Nat) (hB : 0 < B)
    (hlow : low < B ^ 4) :
    low + B ^ 4 * (u % B ^ 4) = (low + B ^ 4 * u) % B ^ 8 := by
  let q := u / B ^ 4
  let r := u % B ^ 4
  have hdecomp : B ^ 4 * q + r = u := Nat.div_add_mod u (B ^ 4)
  have hrlt : r < B ^ 4 := Nat.mod_lt u (Nat.pow_pos hB)
  have hB8eq : B ^ 8 = (B ^ 4) * (B ^ 4) := by
    rw [← Nat.pow_add]
  have hu : B ^ 4 * u = B ^ 4 * (B ^ 4 * q + r) := by rw [hdecomp]
  have hdist : B ^ 4 * (B ^ 4 * q + r) =
      (B ^ 4 * (B ^ 4 * q)) + B ^ 4 * r := by rw [Nat.mul_add]
  have hqterm : B ^ 4 * (B ^ 4 * q) = B ^ 8 * q := by
    rw [hB8eq]
    ac_rfl
  have hEq : low + B ^ 4 * u = (low + B ^ 4 * r) + B ^ 8 * q := by
    rw [hu, hdist, hqterm]
    ac_rfl
  have hrle : r + 1 ≤ B ^ 4 := by omega
  have hmul : B ^ 4 * (r + 1) ≤ B ^ 8 := by
    rw [hB8eq]
    exact Nat.mul_le_mul_left (B ^ 4) hrle
  have hdist2 : B ^ 4 * (r + 1) = B ^ 4 * r + B ^ 4 := by
    rw [Nat.mul_add, Nat.mul_one]
  have hres_lt : low + B ^ 4 * r < B ^ 8 := by omega
  rw [hEq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hres_lt]

theorem mulRecipProdC_value {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    let s := if 2 ^ 31 ≤ a2 then 1 else 0
    let B := limbBase
    let H := 2 ^ k
    let A := a0 + a1 * B + a2 * B ^ 2
    let R := r0 + r1 * B + r2 * B ^ 2 + r3 * B ^ 3
    limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) =
      ((A * H * R + s * B ^ 8) - s * (B ^ 3 * H * R)) % B ^ 8 := by
  intro s B H A R
  let ms := signMask32 a2
  let am0 := cShl a0 k
  let am1 := cOr (cShl a1 k) (cShr a0 (32 - k))
  let am2 := cOr (cShl a2 k) (cShr a1 (32 - k))
  let am3 := cOr (cShl ms k) (cShr a2 (32 - k))
  let q := mul128Out am0 am1 am2 am3 r0 r1 r2 r3
  let c := corrHighOut ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
  have hBpos : 0 < B := by decide
  have hBdef : B = limbBase := rfl
  have ham_list : amLimbsC a0 a1 a2 k = [am0, am1, am2, am3] := rfl
  have ham_bounds := amLimbsC_bounds (a0 := a0) (a1 := a1) (a2 := a2)
    (k := k) ha0 ha1 ha2 hk0 hk31
  have ham0 : am0 < limbBase := ham_bounds am0 (by rw [ham_list]; simp)
  have ham1 : am1 < limbBase := ham_bounds am1 (by rw [ham_list]; simp)
  have ham2 : am2 < limbBase := ham_bounds am2 (by rw [ham_list]; simp)
  have ham3 : am3 < limbBase := ham_bounds am3 (by rw [ham_list]; simp)
  have hq_b := mul128Out_bounds am0 am1 am2 am3 r0 r1 r2 r3
    ham0 ham1 ham2 ham3 hr0 hr1 hr2 hr3
  have hq_b' : q.p0 < limbBase ∧ q.p1 < limbBase ∧ q.p2 < limbBase ∧
      q.p3 < limbBase ∧ q.p4 < limbBase ∧ q.p5 < limbBase ∧
      q.p6 < limbBase ∧ q.p7 < limbBase := by
    dsimp [q]
    exact hq_b
  rcases hq_b' with ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩
  have hq_val : limbVal [q.p0, q.p1, q.p2, q.p3, q.p4, q.p5, q.p6, q.p7] =
      (am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3) * R := by
    have h := mul128Out_value am0 am1 am2 am3 r0 r1 r2 r3
    dsimp [q, B, R] at h ⊢
    exact h
  have ham_val : limbVal [am0, am1, am2, am3] =
      A * H + s * (B ^ 4 - H * B ^ 3) := by
    have h := amLimbsC_value (a0 := a0) (a1 := a1) (a2 := a2)
      (k := k) ha0 ha1 ha2 hk0 hk31
    dsimp [amLimbsC, A, H, B, s] at h ⊢
    exact h
  have hR_eq : R = limbVal [r0, r1, r2, r3] := by
    dsimp [R, B]
    exact (limbVal4 r0 r1 r2 r3).symm
  have hR_lt : R < B ^ 4 := by
    have hmem : ∀ x ∈ [r0, r1, r2, r3], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [r0, r1, r2, r3] hmem
    rw [hR_eq]
    simpa [B] using h
  have hlow_lt : limbVal [q.p0, q.p1, q.p2, q.p3] < B ^ 4 := by
    have hmem : ∀ x ∈ [q.p0, q.p1, q.p2, q.p3], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [q.p0, q.p1, q.p2, q.p3] hmem
    simpa [B] using h
  have hhigh_lt : limbVal [q.p4, q.p5, q.p6, q.p7] < B ^ 4 := by
    have hmem : ∀ x ∈ [q.p4, q.p5, q.p6, q.p7], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [q.p4, q.p5, q.p6, q.p7] hmem
    simpa [B] using h
  have hsplit := limbVal8_split q.p0 q.p1 q.p2 q.p3 q.p4 q.p5 q.p6 q.p7
  have hprod_eq : mulRecipProdC a0 a1 a2 k r0 r1 r2 r3 =
      [q.p0, q.p1, q.p2, q.p3] ++
        corrHighC ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3 := by
    have hc := corrHighC_eq_out ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
    dsimp [mulRecipProdC, mulRecipProdOut, q, c, am0, am1, am2, am3, ms]
    rw [hc]
  have hresult_append : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) =
      limbVal [q.p0, q.p1, q.p2, q.p3] +
        limbBase ^ 4 * limbVal
          (corrHighC ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3) := by
    rw [hprod_eq, limbVal_append]
    rfl
  have hlimbs_val : limbVal [q.p0, q.p1, q.p2, q.p3] +
        B ^ 4 * limbVal [q.p4, q.p5, q.p6, q.p7] =
      (am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3) * R := by
    have hb4 : B ^ 4 = limbBase ^ 4 := rfl
    rw [← hsplit]
    rw [hq_val]
  have ham_limbs : limbVal [am0, am1, am2, am3] =
      am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3 := by
    dsimp [B]
    exact limbVal4 am0 am1 am2 am3
  have hB8eq : B ^ 8 = (B ^ 4) * (B ^ 4) := by
    rw [← Nat.pow_add]
  have hHleB : H ≤ B := by
    dsimp [H, B, limbBase]
    have h1 : 2 ^ k ≤ 2 ^ 31 :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk31
    have h2 : (2 ^ 31 : Nat) ≤ 2 ^ 32 :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide)
    exact Nat.le_trans h1 h2
  have hHB3_le : B ^ 3 * H ≤ B ^ 4 := by
    have h1 : B ^ 3 * H ≤ B ^ 3 * B :=
      Nat.mul_le_mul_left (B ^ 3) hHleB
    have h2 : B ^ 3 * B = B ^ 4 := by
      rw [show B ^ 4 = B ^ 3 * B by rw [Nat.pow_succ]]
    rwa [h2] at h1
  have hHB3R_le_B8 : B ^ 3 * H * R ≤ B ^ 8 := by
    have h1 : B ^ 3 * H * R ≤ B ^ 4 * R :=
      Nat.mul_le_mul_right R hHB3_le
    have h2 : B ^ 4 * R < B ^ 8 := by
      rw [hB8eq]
      exact Nat.mul_lt_mul_of_pos_left hR_lt (Nat.pow_pos hBpos)
    omega
  by_cases hsign : 2 ^ 31 ≤ a2
  · -- negative branch
    have hs : s = 1 := by dsimp [s]; rw [if_pos hsign]
    have hms : ms = u32All := by
      dsimp [ms, signMask32]; rw [if_pos hsign]
    have hcorr := corrHighC_all_value
      (p4 := q.p4) (p5 := q.p5) (p6 := q.p6) (p7 := q.p7)
      (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
      hq4 hq5 hq6 hq7 hr0 hr1 hr2 hr3
    have hcorr' : limbVal
          (corrHighC ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3) =
        (limbVal [q.p4, q.p5, q.p6, q.p7] + B ^ 4 - R) % B ^ 4 := by
      rw [hms]
      have hc := hcorr
      rw [← hR_eq] at hc
      simpa [B] using hc
    have hres : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) =
        limbVal [q.p0, q.p1, q.p2, q.p3] +
          B ^ 4 * ((limbVal [q.p4, q.p5, q.p6, q.p7] + B ^ 4 - R) % B ^ 4) := by
      rw [hresult_append, hcorr']
    rw [hres]
    have hmod := add_mul_mod_pow B (limbVal [q.p0, q.p1, q.p2, q.p3])
      (limbVal [q.p4, q.p5, q.p6, q.p7] + B ^ 4 - R) hBpos hlow_lt
    rw [hmod]
    -- show the argument equals A*H*R + B^8 - B^3*H*R
    have hU_eq : limbVal [q.p0, q.p1, q.p2, q.p3] +
        B ^ 4 * (limbVal [q.p4, q.p5, q.p6, q.p7] + B ^ 4 - R) =
        A * H * R + B ^ 8 - B ^ 3 * H * R := by
      have hRleB4 : R ≤ B ^ 4 := by omega
      have hhighR : limbVal [q.p4, q.p5, q.p6, q.p7] + B ^ 4 - R =
          limbVal [q.p4, q.p5, q.p6, q.p7] + (B ^ 4 - R) := by omega
      have hB4sub : B ^ 4 * (B ^ 4 - R) = B ^ 8 - B ^ 4 * R := by
        rw [Nat.mul_sub_left_distrib]
        have hB8 : B ^ 4 * B ^ 4 = B ^ 8 := hB8eq.symm
        rw [hB8]
      have hRleB8 : B ^ 4 * R ≤ B ^ 8 := by
        rw [hB8eq]
        exact Nat.mul_le_mul_left (B ^ 4) (by omega)
      have hP_eq : limbVal [q.p0, q.p1, q.p2, q.p3] +
            B ^ 4 * limbVal [q.p4, q.p5, q.p6, q.p7] =
          (am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3) * R := by
        have h := hlimbs_val
        simpa [B] using h
      have hamP : am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3 =
          A * H + (B ^ 4 - B ^ 3 * H) := by
        rw [← ham_limbs, ham_val, hs]
        rw [Nat.mul_comm H (B ^ 3)]
        simp
      have hP2 : (am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3) * R =
          A * H * R + (B ^ 4 * R - B ^ 3 * H * R) := by
        rw [hamP, Nat.add_mul, Nat.sub_mul]
      have hTle : B ^ 3 * H * R ≤ B ^ 4 * R :=
        Nat.mul_le_mul_right R hHB3_le
      rw [hhighR, Nat.mul_add, hB4sub]
      have hP3 : limbVal [q.p0, q.p1, q.p2, q.p3] +
          B ^ 4 * limbVal [q.p4, q.p5, q.p6, q.p7] =
          A * H * R + (B ^ 4 * R - B ^ 3 * H * R) := by
        rw [hP_eq, hP2]
      rw [← Nat.add_assoc, hP3]
      omega
    rw [hU_eq, hs]
    simp
  · -- nonnegative branch
    have hs : s = 0 := by dsimp [s]; rw [if_neg hsign]
    have hms : ms = 0 := by
      dsimp [ms, signMask32]; rw [if_neg hsign]
    have hcorr0 := corrHighC_zero q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
      hq4 hq5 hq6 hq7
    have hcorr' : corrHighC ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3 =
        [q.p4, q.p5, q.p6, q.p7] := by
      rw [hms, hcorr0]
    have hres : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) =
        limbVal [q.p0, q.p1, q.p2, q.p3] +
          B ^ 4 * limbVal [q.p4, q.p5, q.p6, q.p7] := by
      rw [hresult_append, hcorr']
    have hres_val : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) =
        A * H * R := by
      rw [hres]
      have h := hlimbs_val
      have hamP : am0 + am1 * B + am2 * B ^ 2 + am3 * B ^ 3 = A * H := by
        rw [← ham_limbs, ham_val, hs]
        simp
      rw [h, hamP]
    have hres_lt : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) < B ^ 8 := by
      rw [hprod_eq, hcorr']
      have hmem : ∀ x ∈ [q.p0, q.p1, q.p2, q.p3, q.p4, q.p5, q.p6, q.p7],
          x < limbBase := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          assumption
      have h := limbVal_lt_pow
        [q.p0, q.p1, q.p2, q.p3, q.p4, q.p5, q.p6, q.p7] hmem
      simpa [B] using h
    rw [hs]
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
    have hlt : A * H * R < B ^ 8 := hres_val.symm ▸ hres_lt
    exact hres_val.trans (Nat.mod_eq_of_lt hlt).symm

def round158C (p0 p1 p2 p3 p4 p5 p6 p7 : Nat) : List Nat :=
  let rb := cAnd (cShr p4 29) 1
  let stRaw := cOr (cOr (cOr p0 p1) (cOr p2 p3)) (cAnd p4 0x1FFFFFFF)
  let st := cShr (cOr stRaw (cNeg stRaw)) 31
  let q0 := cOr (cShr p4 30) (cShl p5 2)
  let q1 := cOr (cShr p5 30) (cShl p6 2)
  let q2 := cOr (cShr p6 30) (cShl p7 2)
  let inc := cAnd rb (cOr st (cAnd q0 1))
  let cc0 := q0 + inc
  let cc1 := q1 + cShr cc0 32
  [cU32 cc0, cU32 cc1, cU32 (q2 + cShr cc1 32)]

def fxpMulRecipC (a0 a1 a2 k r0 r1 r2 r3 : Nat) : List Nat :=
  let o := mulRecipProdOut a0 a1 a2 k r0 r1 r2 r3
  round158C o.p0 o.p1 o.p2 o.p3 o.p4 o.p5 o.p6 o.p7

theorem q0C_eq_qTerm (p4 p5 : Nat) :
    cOr (cShr p4 30) (cShl p5 2) = qTerm p4 p5 30 := by
  dsimp [qTerm]
  rw [cShl_cShl p5 1 1]

theorem q1C_eq_qTerm (p5 p6 : Nat) :
    cOr (cShr p5 30) (cShl p6 2) = qTerm p5 p6 30 := by
  dsimp [qTerm]
  rw [cShl_cShl p6 1 1]

theorem q2C_eq_qTerm (p6 p7 : Nat) :
    cOr (cShr p6 30) (cShl p7 2) = qTerm p6 p7 30 := by
  dsimp [qTerm]
  rw [cShl_cShl p7 1 1]

theorem cAnd_mask29_eq (x : Nat) :
    cAnd x 0x1FFFFFFF = x % 2 ^ 29 := by
  have hmask : (0x1FFFFFFF : Nat) = 2 ^ 29 - 1 := by decide
  rw [hmask]
  dsimp [cAnd]
  exact Nat.and_two_pow_sub_one_eq_mod x 29

theorem stickyRawC_zero_iff (p0 p1 p2 p3 p4 : Nat) :
    cOr (cOr (cOr p0 p1) (cOr p2 p3)) (cAnd p4 0x1FFFFFFF) = 0 ↔
      p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 % 2 ^ 29 = 0 := by
  rw [cAnd_mask29_eq]
  dsimp [cOr]
  rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff,
    Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, h4⟩

theorem limbVal4_eq_zero {a b c d : Nat}
    (ha : a < limbBase) (hb : b < limbBase)
    (hc : c < limbBase) (hd : d < limbBase) :
    limbVal [a, b, c, d] = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hBpos : 0 < limbBase := by decide
  have hval : limbVal [a, b, c, d] =
      a + limbBase * (b + limbBase * (c + limbBase * d)) := rfl
  rw [hval]
  constructor
  · intro h
    have ha0 : a = 0 := by omega
    have hrest : limbBase * (b + limbBase * (c + limbBase * d)) = 0 := by omega
    have hinner : b + limbBase * (c + limbBase * d) = 0 := by
      rcases Nat.mul_eq_zero.mp hrest with hB | hI
      · omega
      · exact hI
    have hb0 : b = 0 := by omega
    have hrest2 : limbBase * (c + limbBase * d) = 0 := by omega
    have hinner2 : c + limbBase * d = 0 := by
      rcases Nat.mul_eq_zero.mp hrest2 with hB | hI
      · omega
      · exact hI
    have hc0 : c = 0 := by omega
    have hrest3 : limbBase * d = 0 := by omega
    have hd0 : d = 0 := by
      rcases Nat.mul_eq_zero.mp hrest3 with hB | hD
      · omega
      · exact hD
    exact ⟨ha0, hb0, hc0, hd0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem limbVal_mod29_cons (p4 : Nat) (rest : List Nat) :
    limbVal (p4 :: rest) % 2 ^ 29 = p4 % 2 ^ 29 := by
  have hB : limbBase = 8 * 2 ^ 29 := by decide
  have hval : limbVal (p4 :: rest) = p4 + limbBase * limbVal rest := rfl
  have hcomm : 8 * 2 ^ 29 * limbVal rest = 2 ^ 29 * (8 * limbVal rest) := by
    ac_rfl
  rw [hval, hB, hcomm, Nat.add_mul_mod_self_left]

theorem mod157_zero_iff (p0 p1 p2 p3 p4 p5 p6 p7 : Nat)
    (hp0 : p0 < limbBase) (hp1 : p1 < limbBase) (hp2 : p2 < limbBase)
    (hp3 : p3 < limbBase) (hp4 : p4 < limbBase) (hp5 : p5 < limbBase)
    (hp6 : p6 < limbBase) (hp7 : p7 < limbBase) :
    limbVal [p0, p1, p2, p3, p4, p5, p6, p7] % 2 ^ 157 = 0 ↔
      p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 % 2 ^ 29 = 0 := by
  let B := limbBase
  let L := limbVal [p0, p1, p2, p3]
  let H := limbVal [p4, p5, p6, p7]
  have hsplit := limbVal8_split p0 p1 p2 p3 p4 p5 p6 p7
  have hA : limbVal [p0, p1, p2, p3, p4, p5, p6, p7] = L + B ^ 4 * H := by
    have h := hsplit
    dsimp [L, H, B] at h ⊢
    exact h
  have hB4 : B ^ 4 = 2 ^ 128 := by
    change (2 ^ 32) ^ 4 = 2 ^ 128
    rw [← Nat.pow_mul]
  have h157 : (2 : Nat) ^ 157 = B ^ 4 * 2 ^ 29 := by
    rw [hB4, ← Nat.pow_add]
  have hL_lt : L < B ^ 4 := by
    have hmem : ∀ x ∈ [p0, p1, p2, p3], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [p0, p1, p2, p3] hmem
    simpa [B] using h
  have hH_mod : H % 2 ^ 29 = p4 % 2 ^ 29 := by
    dsimp [H]
    exact limbVal_mod29_cons p4 [p5, p6, p7]
  have hH_decomp : 2 ^ 29 * (H / 2 ^ 29) + H % 2 ^ 29 = H :=
    Nat.div_add_mod H (2 ^ 29)
  let r := H % 2 ^ 29
  let q := H / 2 ^ 29
  have hrlt : r < 2 ^ 29 := Nat.mod_lt H (by decide)
  have hR_lt : L + B ^ 4 * r < 2 ^ 157 := by
    rw [h157]
    have h1 : B ^ 4 * r ≤ B ^ 4 * (2 ^ 29 - 1) :=
      Nat.mul_le_mul_left (B ^ 4) (by omega)
    have h2 : B ^ 4 * (2 ^ 29 - 1) + B ^ 4 = B ^ 4 * 2 ^ 29 := by
      calc
        B ^ 4 * (2 ^ 29 - 1) + B ^ 4 =
            B ^ 4 * (2 ^ 29 - 1) + B ^ 4 * 1 := by rw [Nat.mul_one]
        _ = B ^ 4 * ((2 ^ 29 - 1) + 1) := by rw [← Nat.mul_add]
        _ = B ^ 4 * 2 ^ 29 := by rw [Nat.sub_add_cancel (by decide)]
    omega
  have hA_decomp : limbVal [p0, p1, p2, p3, p4, p5, p6, p7] =
      (L + B ^ 4 * r) + 2 ^ 157 * q := by
    have hH'' : H = r + 2 ^ 29 * q := by
      dsimp [r, q]
      rw [Nat.add_comm]
      exact hH_decomp.symm
    calc
      limbVal [p0, p1, p2, p3, p4, p5, p6, p7] = L + B ^ 4 * H := hA
      _ = L + B ^ 4 * (r + 2 ^ 29 * q) := by rw [hH'']
      _ = L + (B ^ 4 * r + B ^ 4 * (2 ^ 29 * q)) := by rw [Nat.mul_add]
      _ = (L + B ^ 4 * r) + (B ^ 4 * 2 ^ 29) * q := by ac_rfl
      _ = (L + B ^ 4 * r) + 2 ^ 157 * q := by rw [h157]
  have hmod_eq : limbVal [p0, p1, p2, p3, p4, p5, p6, p7] % 2 ^ 157 =
      L + B ^ 4 * r := by
    rw [hA_decomp]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hR_lt
  rw [hmod_eq]
  have hL_eq_zero_iff : L = 0 ↔ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 := by
    dsimp [L]
    exact limbVal4_eq_zero hp0 hp1 hp2 hp3
  constructor
  · intro h0
    have hprod : B ^ 4 * r = 0 := by omega
    have hL0 : L = 0 := by omega
    have hLparts := hL_eq_zero_iff.mp hL0
    have hr0 : r = 0 := by
      have hB4pos : 0 < B ^ 4 := Nat.pow_pos (by decide : 0 < B)
      have hprod : B ^ 4 * r = 0 := by
        rcases hLparts with ⟨_, _, _, _⟩
        omega
      rcases Nat.mul_eq_zero.mp hprod with h | h
      · omega
      · exact h
    have hp4mod : p4 % 2 ^ 29 = 0 := by
      rw [← hH_mod]
      dsimp [r] at hr0
      exact hr0
    exact ⟨hLparts.1, hLparts.2.1, hLparts.2.2.1, hLparts.2.2.2, hp4mod⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have hL0 : L = 0 := hL_eq_zero_iff.mpr ⟨h0, h1, h2, h3⟩
    have hr0 : r = 0 := by
      change H % 2 ^ 29 = 0
      rw [hH_mod]
      exact h4
    rw [hL0, hr0, Nat.mul_zero, Nat.add_zero]

theorem round158C_value {p0 p1 p2 p3 p4 p5 p6 p7 : Nat}
    (hp0 : p0 < limbBase) (hp1 : p1 < limbBase) (hp2 : p2 < limbBase)
    (hp3 : p3 < limbBase) (hp4 : p4 < limbBase) (hp5 : p5 < limbBase)
    (hp6 : p6 < limbBase) (hp7 : p7 < limbBase) :
    let A := limbVal [p0, p1, p2, p3, p4, p5, p6, p7]
    limbVal (round158C p0 p1 p2 p3 p4 p5 p6 p7) =
      ((A / 2 ^ 158) + cRoundIncrement 158 A) % 2 ^ 96 := by
  intro A
  let rb := cAnd (cShr p4 29) 1
  let stRaw := cOr (cOr (cOr p0 p1) (cOr p2 p3)) (cAnd p4 0x1FFFFFFF)
  let st := cShr (cOr stRaw (cNeg stRaw)) 31
  let q0 := cOr (cShr p4 30) (cShl p5 2)
  let q1 := cOr (cShr p5 30) (cShl p6 2)
  let q2 := cOr (cShr p6 30) (cShl p7 2)
  let inc := cAnd rb (cOr st (cAnd q0 1))
  have hall8 : ∀ x ∈ [p0, p1, p2, p3, p4, p5, p6, p7],
      x < limbBase := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  have hall4 : ∀ x ∈ [p4, p5, p6, p7], x < limbBase := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let V := limbVal [p4, p5, p6, p7]
  have hA158 : A / 2 ^ 158 = V / 2 ^ 30 := by
    have h := limbVal_shift_div [p0, p1, p2, p3, p4, p5, p6, p7] 4 30 hall8
    have he : 32 * 4 + 30 = 158 := by decide
    rw [he] at h
    simpa [A, V] using h
  have hq0v : q0 = (V / 2 ^ 30) % limbBase := by
    dsimp [q0]
    rw [q0C_eq_qTerm]
    exact qTerm_eq_shift_mod p4 p5 30 [p6, p7] hp4 (by decide)
  have hq1v : q1 = ((V / 2 ^ 30) / limbBase) % limbBase := by
    dsimp [q1]
    rw [q1C_eq_qTerm]
    rw [qTerm_eq_shift_mod p5 p6 30 [p7] hp5 (by decide)]
    have hdiv : (V / 2 ^ 30) / limbBase = V / 2 ^ (32 * 1 + 30) := by
      rw [show limbBase = 2 ^ 32 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h := limbVal_shift_div [p4, p5, p6, p7] 1 30 hall4
    rw [hdiv]
    dsimp [V] at h ⊢
    simpa using (congrArg (fun x => x % limbBase) h).symm
  have hq2v : q2 = ((V / 2 ^ 30) / limbBase ^ 2) % limbBase := by
    dsimp [q2]
    rw [q2C_eq_qTerm]
    rw [qTerm_eq_shift_mod p6 p7 30 [] hp6 (by decide)]
    have hlb : limbBase ^ 2 = 2 ^ 64 := by
      change (2 ^ 32) ^ 2 = 2 ^ 64
      rw [← Nat.pow_mul]
    have hdiv : (V / 2 ^ 30) / limbBase ^ 2 = V / 2 ^ (32 * 2 + 30) := by
      rw [hlb, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h := limbVal_shift_div [p4, p5, p6, p7] 2 30 hall4
    rw [hdiv]
    dsimp [V] at h ⊢
    simpa using (congrArg (fun x => x % limbBase) h).symm
  have hQlist : [q0, q1, q2] = splitLow96 (A / 2 ^ 158) := by
    rw [hA158]
    dsimp [splitLow96]
    rw [hq0v, hq1v, hq2v]
  have hrb : rb = (A / 2 ^ 157) % 2 := by
    dsimp [rb]
    rw [cAnd_one_eval, cShr_eq]
    have hbit := limbVal_shift_mod2 p4 [p5, p6, p7] 29 (by decide)
    have hA157 : A / 2 ^ 157 = V / 2 ^ 29 := by
      have h := limbVal_shift_div [p0, p1, p2, p3, p4, p5, p6, p7] 4 29 hall8
      have he : 32 * 4 + 29 = 157 := by decide
      rw [he] at h
      simpa [A, V] using h
    rw [hA157]
    exact hbit.symm
  have hstRaw_lt : stRaw < 2 ^ 32 := by
    dsimp [stRaw]
    rw [cAnd_mask29_eq]
    apply cOr_lt
    · apply cOr_lt
      · apply cOr_lt
        · simpa [u32Mod, limbBase] using hp0
        · simpa [u32Mod, limbBase] using hp1
      · apply cOr_lt
        · simpa [u32Mod, limbBase] using hp2
        · simpa [u32Mod, limbBase] using hp3
    · exact Nat.lt_trans (Nat.mod_lt p4 (by decide)) (by decide)
  have hst : st = if A % 2 ^ 157 = 0 then 0 else 1 := by
    dsimp [st]
    rw [stickyNormalize_eq stRaw (by simpa [u32Mod] using hstRaw_lt)]
    have hzero : stRaw = 0 ↔ A % 2 ^ 157 = 0 := by
      dsimp [stRaw]
      rw [stickyRawC_zero_iff]
      exact (mod157_zero_iff p0 p1 p2 p3 p4 p5 p6 p7
        hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7).symm
    by_cases h : stRaw = 0
    · have hA0 : A % 2 ^ 157 = 0 := hzero.mp h
      rw [if_pos h, if_pos hA0]
    · have hA0 : A % 2 ^ 157 ≠ 0 := fun hh => h (hzero.mpr hh)
      rw [if_neg h, if_neg hA0]
  have hodd : cAnd q0 1 = (A / 2 ^ 158) % 2 := by
    rw [cAnd_one_eval, hq0v, hA158]
    exact mod32_mod2 (V / 2 ^ 30)
  have hinc : inc = cRoundIncrement 158 A := by
    dsimp [inc]
    have hrb_lt : rb < 2 := by rw [hrb]; exact Nat.mod_lt _ (by decide)
    have hst_lt : st < 2 := by
      rw [hst]
      by_cases h : A % 2 ^ 157 = 0 <;> simp [h]
    have hodd_lt : cAnd q0 1 < 2 := cAnd_one_lt2 q0
    rw [bit_and_or rb st (cAnd q0 1) hrb_lt hst_lt hodd_lt]
    rw [hrb, hst, hodd]
    unfold cRoundIncrement
    by_cases hz : A % 2 ^ 157 = 0 <;> simp [hz]
  have hq0lt : q0 < limbBase := by
    dsimp [q0]
    apply cOr_lt (cShr_lt hp4 30) (cShl_lt _ 2)
  have hq1lt : q1 < limbBase := by
    dsimp [q1]
    apply cOr_lt (cShr_lt hp5 30) (cShl_lt _ 2)
  have hq2lt : q2 < limbBase := by
    dsimp [q2]
    apply cOr_lt (cShr_lt hp6 30) (cShl_lt _ 2)
  have hround_eq : round158C p0 p1 p2 p3 p4 p5 p6 p7 =
      cRoundCarry q0 q1 q2 inc := rfl
  have hcrc := cRoundCarry_eq_splitLow96 q0 q1 q2 inc hq0lt hq1lt hq2lt
  have hqlv : limbVal [q0, q1, q2] = (A / 2 ^ 158) % limbBase ^ 3 := by
    rw [hQlist]
    exact splitLow96_value (A / 2 ^ 158)
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  rw [hround_eq, hcrc]
  rw [splitLow96_value]
  rw [hqlv, hB3]
  rw [hinc]
  rw [Nat.mod_add_mod (A / 2 ^ 158) (2 ^ 96) (cRoundIncrement 158 A)]



end FixedPoint
