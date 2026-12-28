/-
  FixedPoint/LimbOps.lean

  Mathematical model of the 32-bit limb multiply-add carry loop used by
  `u192_mul96` (fpr/fxp32.64/ops_c.c).  A single step computes
      t = carry + a*b + p
      new_limb = t mod 2^32
      new_carry = t / 2^32
  and one full row of the C inner loop is `rowStep`.
-/

import FixedPoint.Basic

namespace FixedPoint

def limbBase : Nat := 2 ^ 32

/-- Single 32-bit limb multiply-add carry step. -/
def limbCarryStep (carry a b p : Nat) : Nat × Nat :=
  let t := carry + a * b + p
  (t % limbBase, t / limbBase)

theorem limbCarryStep_value (carry a b p : Nat) :
    let q := limbCarryStep carry a b p
    q.1 + q.2 * limbBase = carry + a * b + p := by
  intro q
  have h := Nat.mod_add_div (carry + a * b + p) limbBase
  dsimp [limbCarryStep, q]
  have hm : (carry + a * b + p) / limbBase * limbBase =
      limbBase * ((carry + a * b + p) / limbBase) := by
    rw [Nat.mul_comm]
  rw [hm]
  exact h

theorem limbCarryStep_lt (carry a b p : Nat)
    (hc : carry < limbBase) (ha : a < limbBase) (hb : b < limbBase)
    (hp : p < limbBase) :
    (limbCarryStep carry a b p).1 < limbBase ∧
      (limbCarryStep carry a b p).2 < limbBase := by
  have hB : 0 < limbBase := by decide
  have hmod : (limbCarryStep carry a b p).1 < limbBase := by
    dsimp [limbCarryStep]
    exact Nat.mod_lt _ hB
  have hsum : carry + a * b + p < limbBase * limbBase := by
    have ha' : a ≤ limbBase - 1 := by omega
    have hb' : b ≤ limbBase - 1 := by omega
    have hmul : a * b ≤ (limbBase - 1) * (limbBase - 1) :=
      Nat.mul_le_mul ha' hb'
    have hconst : (limbBase - 1) * (limbBase - 1) + (limbBase - 1) +
        (limbBase - 1) + 1 = limbBase * limbBase := by decide
    omega
  have hdiv : (limbCarryStep carry a b p).2 < limbBase := by
    dsimp [limbCarryStep]
    rw [Nat.div_lt_iff_lt_mul hB]
    exact hsum
  exact ⟨hmod, hdiv⟩

/-- Valuation of little-endian base-2^32 limbs. -/
def limbVal : List Nat → Nat
  | [] => 0
  | x :: xs => x + limbBase * limbVal xs

/-- One row of the C inner loop: process parallel `(b_j, p_j)` pairs with
    multiplier limb `a` and initial carry `carry`. -/
def rowStep (a : Nat) : Nat → List (Nat × Nat) → List Nat × Nat
  | carry, [] => ([], carry)
  | carry, (b, p) :: rest =>
    let t := carry + a * b + p
    let q := t % limbBase
    let c := t / limbBase
    let r := rowStep a c rest
    (q :: r.1, r.2)

/-- The full row accumulator including the final carry limb. -/
def rowStepValue (a carry : Nat) (pairs : List (Nat × Nat)) : Nat :=
  let r := rowStep a carry pairs
  limbVal r.1 + r.2 * limbBase ^ pairs.length

/-- One complete row preserves the weighted sum: the updated accumulator
    equals the old accumulator plus `a` times the weighted b limbs. -/
theorem rowStep_value (a carry : Nat) (pairs : List (Nat × Nat)) :
    rowStepValue a carry pairs =
      carry + a * limbVal (pairs.map Prod.fst) +
        limbVal (pairs.map Prod.snd) := by
  induction pairs generalizing carry with
  | nil =>
    simp [rowStepValue, rowStep, limbVal]
  | cons pair rest ih =>
    rcases pair with ⟨b, p⟩
    simp only [rowStepValue, rowStep, List.length_cons, List.map_cons,
      limbVal]
    have hstep := Nat.mod_add_div (carry + a * b + p) limbBase
    have ihv := ih ((carry + a * b + p) / limbBase)
    rw [show limbBase ^ (rest.length + 1) =
        limbBase ^ rest.length * limbBase by rw [Nat.pow_succ]]
    -- unfold recursive let using r
    let t := carry + a * b + p
    let q := t % limbBase
    let c := t / limbBase
    let r := rowStep a c rest
    have hq : q + limbBase * c = carry + a * b + p := by
      dsimp [q, c, t]
      exact hstep
    -- value of new list
    change q + limbBase * limbVal r.1 +
        r.2 * (limbBase ^ rest.length * limbBase) =
      carry + a * (b + limbBase * limbVal (rest.map Prod.fst)) +
        (p + limbBase * limbVal (rest.map Prod.snd))
    have hrow : limbVal r.1 + r.2 * limbBase ^ rest.length =
        c + a * limbVal (rest.map Prod.fst) +
          limbVal (rest.map Prod.snd) := by
      dsimp [r]; exact ihv
    calc
      q + limbBase * limbVal r.1 +
          r.2 * (limbBase ^ rest.length * limbBase)
          = q + limbBase * (limbVal r.1 +
              r.2 * limbBase ^ rest.length) := by
            rw [Nat.mul_add]
            have hcomm : r.2 * (limbBase ^ rest.length * limbBase) =
                limbBase * (r.2 * limbBase ^ rest.length) := by
              rw [← Nat.mul_assoc r.2 (limbBase ^ rest.length) limbBase,
                Nat.mul_comm (r.2 * limbBase ^ rest.length) limbBase]
            rw [hcomm]
            have hms : limbBase * limbVal r.1 +
                limbBase * (r.2 * limbBase ^ rest.length) =
                limbBase * (limbVal r.1 + r.2 * limbBase ^ rest.length) := by
              rw [Nat.mul_add]
            omega
      _ = q + limbBase * (c + a * limbVal (rest.map Prod.fst) +
              limbVal (rest.map Prod.snd)) := by rw [hrow]
      _ = carry + a * (b + limbBase * limbVal (rest.map Prod.fst)) +
            (p + limbBase * limbVal (rest.map Prod.snd)) := by
            simp only [Nat.mul_add]
            have hdist : limbBase * (a * limbVal (rest.map Prod.fst)) =
                a * (limbBase * limbVal (rest.map Prod.fst)) := by
              rw [← Nat.mul_assoc limbBase a (limbVal (rest.map Prod.fst)),
                Nat.mul_comm limbBase a, Nat.mul_assoc]
            rw [hdist]
            omega


/-- Output of one 3-limb multiply-accumulate row. -/
structure RowOut where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  carry : Nat

def row3 (a b0 b1 b2 p0 p1 p2 : Nat) : RowOut :=
  let s0 := limbCarryStep 0 a b0 p0
  let s1 := limbCarryStep s0.2 a b1 p1
  let s2 := limbCarryStep s1.2 a b2 p2
  { q0 := s0.1, q1 := s1.1, q2 := s2.1, carry := s2.2 }

theorem row3_value (a b0 b1 b2 p0 p1 p2 : Nat) :
    let r := row3 a b0 b1 b2 p0 p1 p2
    r.q0 + r.q1 * limbBase + r.q2 * limbBase ^ 2 +
        r.carry * limbBase ^ 3 =
      a * (b0 + b1 * limbBase + b2 * limbBase ^ 2) +
        (p0 + p1 * limbBase + p2 * limbBase ^ 2) := by
  intro r
  have hstep : rowStep a 0 [(b0, p0), (b1, p1), (b2, p2)] =
      ([r.q0, r.q1, r.q2], r.carry) := by
    dsimp [rowStep, row3, r]
    rfl
  have hv := rowStep_value a 0 [(b0, p0), (b1, p1), (b2, p2)]
  dsimp [rowStepValue] at hv
  rw [hstep] at hv
  simp [limbVal] at hv
  have hB2 : limbBase ^ 2 = limbBase * limbBase := by decide
  have hB3 : limbBase ^ 3 = limbBase * limbBase * limbBase := by decide
  rw [hB2, hB3]
  rw [hB3] at hv
  simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at hv ⊢
  omega

theorem base4_nested (B x0 x1 x2 x3 : Nat) :
    x0 + x1 * B + x2 * (B * B) + x3 * (B * B * B) =
      x0 + B * (x1 + B * (x2 + B * x3)) := by
  simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem base3_nested (B b0 b1 b2 : Nat) :
    b0 + b1 * B + b2 * (B * B) = b0 + B * (b1 + B * b2) := by
  simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem row3_value' (a b0 b1 b2 p0 p1 p2 : Nat) :
    (row3 a b0 b1 b2 p0 p1 p2).q0 +
      (row3 a b0 b1 b2 p0 p1 p2).q1 * limbBase +
      (row3 a b0 b1 b2 p0 p1 p2).q2 * limbBase ^ 2 +
      (row3 a b0 b1 b2 p0 p1 p2).carry * limbBase ^ 3 =
    a * (b0 + b1 * limbBase + b2 * limbBase ^ 2) +
      (p0 + p1 * limbBase + p2 * limbBase ^ 2) := by
  have h := row3_value a b0 b1 b2 p0 p1 p2
  dsimp only at h
  exact h

def val3 (b0 b1 b2 : Nat) : Nat :=
  b0 + b1 * limbBase + b2 * limbBase ^ 2

def row0Of (a0 b0 b1 b2 : Nat) : RowOut :=
  row3 a0 b0 b1 b2 0 0 0

def row1Of (a0 a1 b0 b1 b2 : Nat) : RowOut :=
  row3 a1 b0 b1 b2 (row0Of a0 b0 b1 b2).q1
    (row0Of a0 b0 b1 b2).q2 (row0Of a0 b0 b1 b2).carry

def row2Of (a0 a1 a2 b0 b1 b2 : Nat) : RowOut :=
  row3 a2 b0 b1 b2 (row1Of a0 a1 b0 b1 b2).q1
    (row1Of a0 a1 b0 b1 b2).q2 (row1Of a0 a1 b0 b1 b2).carry

def mul96Model (a0 a1 a2 b0 b1 b2 : Nat) : List Nat :=
  [(row0Of a0 b0 b1 b2).q0, (row1Of a0 a1 b0 b1 b2).q0,
    (row2Of a0 a1 a2 b0 b1 b2).q0, (row2Of a0 a1 a2 b0 b1 b2).q1,
    (row2Of a0 a1 a2 b0 b1 b2).q2, (row2Of a0 a1 a2 b0 b1 b2).carry]

theorem zero_p3 (B : Nat) : (0:Nat) + 0 * B + 0 * B ^ 2 = 0 := by
  rw [Nat.zero_mul, Nat.zero_mul]

theorem row0Of_value (a0 b0 b1 b2 : Nat) :
    (row3 a0 b0 b1 b2 0 0 0).q0 +
      (row3 a0 b0 b1 b2 0 0 0).q1 * limbBase +
      (row3 a0 b0 b1 b2 0 0 0).q2 * limbBase ^ 2 +
      (row3 a0 b0 b1 b2 0 0 0).carry * limbBase ^ 3 =
    a0 * val3 b0 b1 b2 := by
  calc
    (row3 a0 b0 b1 b2 0 0 0).q0 +
      (row3 a0 b0 b1 b2 0 0 0).q1 * limbBase +
      (row3 a0 b0 b1 b2 0 0 0).q2 * limbBase ^ 2 +
      (row3 a0 b0 b1 b2 0 0 0).carry * limbBase ^ 3 =
        a0 * val3 b0 b1 b2 +
          (0 + 0 * limbBase + 0 * limbBase ^ 2) := by
      dsimp [val3]
      exact row3_value' a0 b0 b1 b2 0 0 0
    _ = a0 * val3 b0 b1 b2 := by
      rw [zero_p3, Nat.add_zero]

theorem row1Of_value (a0 a1 b0 b1 b2 : Nat) :
    (row3 a1 b0 b1 b2 (row0Of a0 b0 b1 b2).q1
      (row0Of a0 b0 b1 b2).q2 (row0Of a0 b0 b1 b2).carry).q0 +
      (row3 a1 b0 b1 b2 (row0Of a0 b0 b1 b2).q1
        (row0Of a0 b0 b1 b2).q2 (row0Of a0 b0 b1 b2).carry).q1 * limbBase +
      (row3 a1 b0 b1 b2 (row0Of a0 b0 b1 b2).q1
        (row0Of a0 b0 b1 b2).q2 (row0Of a0 b0 b1 b2).carry).q2 * limbBase ^ 2 +
      (row3 a1 b0 b1 b2 (row0Of a0 b0 b1 b2).q1
        (row0Of a0 b0 b1 b2).q2 (row0Of a0 b0 b1 b2).carry).carry * limbBase ^ 3 =
    a1 * val3 b0 b1 b2 +
      ((row0Of a0 b0 b1 b2).q1 + (row0Of a0 b0 b1 b2).q2 * limbBase +
        (row0Of a0 b0 b1 b2).carry * limbBase ^ 2) := by
  exact row3_value' a1 b0 b1 b2
    (row0Of a0 b0 b1 b2).q1 (row0Of a0 b0 b1 b2).q2
    (row0Of a0 b0 b1 b2).carry

theorem row2Of_value (a0 a1 a2 b0 b1 b2 : Nat) :
    (row3 a2 b0 b1 b2 (row1Of a0 a1 b0 b1 b2).q1
      (row1Of a0 a1 b0 b1 b2).q2 (row1Of a0 a1 b0 b1 b2).carry).q0 +
      (row3 a2 b0 b1 b2 (row1Of a0 a1 b0 b1 b2).q1
        (row1Of a0 a1 b0 b1 b2).q2 (row1Of a0 a1 b0 b1 b2).carry).q1 * limbBase +
      (row3 a2 b0 b1 b2 (row1Of a0 a1 b0 b1 b2).q1
        (row1Of a0 a1 b0 b1 b2).q2 (row1Of a0 a1 b0 b1 b2).carry).q2 * limbBase ^ 2 +
      (row3 a2 b0 b1 b2 (row1Of a0 a1 b0 b1 b2).q1
        (row1Of a0 a1 b0 b1 b2).q2 (row1Of a0 a1 b0 b1 b2).carry).carry * limbBase ^ 3 =
    a2 * val3 b0 b1 b2 +
      ((row1Of a0 a1 b0 b1 b2).q1 + (row1Of a0 a1 b0 b1 b2).q2 * limbBase +
        (row1Of a0 a1 b0 b1 b2).carry * limbBase ^ 2) := by
  exact row3_value' a2 b0 b1 b2
    (row1Of a0 a1 b0 b1 b2).q1 (row1Of a0 a1 b0 b1 b2).q2
    (row1Of a0 a1 b0 b1 b2).carry


theorem mul96_value (a0 a1 a2 b0 b1 b2 : Nat) :
    limbVal (mul96Model a0 a1 a2 b0 b1 b2) =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) * val3 b0 b1 b2 := by
  have h0 := row0Of_value a0 b0 b1 b2
  have h1 := row1Of_value a0 a1 b0 b1 b2
  have h2 := row2Of_value a0 a1 a2 b0 b1 b2
  have hB2 : limbBase ^ 2 = limbBase * limbBase := by decide
  have hB3 : limbBase ^ 3 = limbBase * limbBase * limbBase := by decide
  let D0 := (row0Of a0 b0 b1 b2).q1 + limbBase *
    ((row0Of a0 b0 b1 b2).q2 + limbBase * (row0Of a0 b0 b1 b2).carry)
  let D1 := (row1Of a0 a1 b0 b1 b2).q1 + limbBase *
    ((row1Of a0 a1 b0 b1 b2).q2 + limbBase * (row1Of a0 a1 b0 b1 b2).carry)
  let D2 := (row2Of a0 a1 a2 b0 b1 b2).q1 + limbBase *
    ((row2Of a0 a1 a2 b0 b1 b2).q2 + limbBase * (row2Of a0 a1 a2 b0 b1 b2).carry)
  have k0 : (row0Of a0 b0 b1 b2).q0 + limbBase * D0 = a0 * val3 b0 b1 b2 := by
    rw [← base4_nested limbBase (row0Of a0 b0 b1 b2).q0
      (row0Of a0 b0 b1 b2).q1 (row0Of a0 b0 b1 b2).q2
      (row0Of a0 b0 b1 b2).carry]
    rw [hB2, hB3] at h0
    exact h0
  have k1 : (row1Of a0 a1 b0 b1 b2).q0 + limbBase * D1 =
      a1 * val3 b0 b1 b2 + D0 := by
    rw [← base4_nested limbBase (row1Of a0 a1 b0 b1 b2).q0
      (row1Of a0 a1 b0 b1 b2).q1 (row1Of a0 a1 b0 b1 b2).q2
      (row1Of a0 a1 b0 b1 b2).carry]
    have hD0 : D0 = (row0Of a0 b0 b1 b2).q1 +
        (row0Of a0 b0 b1 b2).q2 * limbBase +
        (row0Of a0 b0 b1 b2).carry * (limbBase * limbBase) := by
      dsimp [D0]
      exact (base3_nested limbBase _ _ _).symm
    rw [hD0]
    rw [hB2, hB3] at h1
    exact h1
  have k2 : (row2Of a0 a1 a2 b0 b1 b2).q0 + limbBase * D2 =
      a2 * val3 b0 b1 b2 + D1 := by
    rw [← base4_nested limbBase (row2Of a0 a1 a2 b0 b1 b2).q0
      (row2Of a0 a1 a2 b0 b1 b2).q1 (row2Of a0 a1 a2 b0 b1 b2).q2
      (row2Of a0 a1 a2 b0 b1 b2).carry]
    have hD1 : D1 = (row1Of a0 a1 b0 b1 b2).q1 +
        (row1Of a0 a1 b0 b1 b2).q2 * limbBase +
        (row1Of a0 a1 b0 b1 b2).carry * (limbBase * limbBase) := by
      dsimp [D1]
      exact (base3_nested limbBase _ _ _).symm
    rw [hD1]
    rw [hB2, hB3] at h2
    exact h2
  have hval : limbVal (mul96Model a0 a1 a2 b0 b1 b2) =
      (row0Of a0 b0 b1 b2).q0 + limbBase * ((row1Of a0 a1 b0 b1 b2).q0 +
        limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q0 +
          limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q1 +
            limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q2 +
              limbBase * (row2Of a0 a1 a2 b0 b1 b2).carry)))) := by
    dsimp [mul96Model, limbVal]
  rw [hval]
  -- rewrite inner row2 nested via k2 (D2 unfolds to q1..)
  have hD2 : (row2Of a0 a1 a2 b0 b1 b2).q0 +
      limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q1 +
        limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q2 +
          limbBase * (row2Of a0 a1 a2 b0 b1 b2).carry)) =
      a2 * val3 b0 b1 b2 + D1 := k2
  rw [show (row2Of a0 a1 a2 b0 b1 b2).q0 +
      limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q1 +
        limbBase * ((row2Of a0 a1 a2 b0 b1 b2).q2 +
          limbBase * (row2Of a0 a1 a2 b0 b1 b2).carry)) =
      a2 * val3 b0 b1 b2 + D1 from hD2]
  have hsplit : limbBase * ((row1Of a0 a1 b0 b1 b2).q0 +
      limbBase * (a2 * val3 b0 b1 b2 + D1)) =
      limbBase * ((row1Of a0 a1 b0 b1 b2).q0 + limbBase * D1) +
        limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by
    have hinner : limbBase * (a2 * val3 b0 b1 b2 + D1) =
        limbBase * (a2 * val3 b0 b1 b2) + limbBase * D1 := by
      rw [Nat.mul_add]
    have hA : limbBase * (limbBase * (a2 * val3 b0 b1 b2 + D1)) =
        limbBase * (limbBase * (a2 * val3 b0 b1 b2)) +
          limbBase * (limbBase * D1) := by
      rw [hinner, Nat.mul_add]
    calc
      limbBase * ((row1Of a0 a1 b0 b1 b2).q0 +
          limbBase * (a2 * val3 b0 b1 b2 + D1)) =
          limbBase * (row1Of a0 a1 b0 b1 b2).q0 +
            limbBase * (limbBase * (a2 * val3 b0 b1 b2 + D1)) := by
        rw [Nat.mul_add]
      _ = limbBase * (row1Of a0 a1 b0 b1 b2).q0 +
          (limbBase * (limbBase * (a2 * val3 b0 b1 b2)) +
            limbBase * (limbBase * D1)) := by rw [hA]
      _ = (limbBase * (row1Of a0 a1 b0 b1 b2).q0 +
            limbBase * (limbBase * D1)) +
            limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by omega
      _ = limbBase * ((row1Of a0 a1 b0 b1 b2).q0 + limbBase * D1) +
            limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by
        rw [← Nat.mul_add]
  rw [hsplit]
  have houter : (row0Of a0 b0 b1 b2).q0 +
      (limbBase * ((row1Of a0 a1 b0 b1 b2).q0 + limbBase * D1) +
        limbBase * (limbBase * (a2 * val3 b0 b1 b2))) =
      ((row0Of a0 b0 b1 b2).q0 +
        limbBase * ((row1Of a0 a1 b0 b1 b2).q0 + limbBase * D1)) +
        limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by omega
  rw [houter, k1]
  have hsplit2 : limbBase * (a1 * val3 b0 b1 b2 + D0) =
      limbBase * D0 + limbBase * (a1 * val3 b0 b1 b2) := by
    rw [Nat.mul_add, Nat.add_comm]
  rw [hsplit2]
  have hrearr : (row0Of a0 b0 b1 b2).q0 +
      (limbBase * D0 + limbBase * (a1 * val3 b0 b1 b2)) +
      limbBase * (limbBase * (a2 * val3 b0 b1 b2)) =
      ((row0Of a0 b0 b1 b2).q0 + limbBase * D0) +
        limbBase * (a1 * val3 b0 b1 b2) +
        limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by omega
  rw [hrearr, k0]
  have hprod : (a0 + a1 * limbBase + a2 * limbBase ^ 2) * val3 b0 b1 b2 =
      a0 * val3 b0 b1 b2 + limbBase * (a1 * val3 b0 b1 b2) +
        limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by
    have h1p : (a0 + a1 * limbBase + a2 * limbBase ^ 2) * val3 b0 b1 b2 =
        a0 * val3 b0 b1 b2 + (a1 * limbBase) * val3 b0 b1 b2 +
          (a2 * limbBase ^ 2) * val3 b0 b1 b2 := by
      rw [Nat.add_mul, Nat.add_mul]
    have h2p : (a1 * limbBase) * val3 b0 b1 b2 =
        limbBase * (a1 * val3 b0 b1 b2) := by
      calc
        (a1 * limbBase) * val3 b0 b1 b2 =
            a1 * (limbBase * val3 b0 b1 b2) := by
          rw [Nat.mul_assoc a1 limbBase (val3 b0 b1 b2)]
        _ = a1 * (val3 b0 b1 b2 * limbBase) := by
          rw [Nat.mul_comm limbBase (val3 b0 b1 b2)]
        _ = (a1 * val3 b0 b1 b2) * limbBase := by
          rw [Nat.mul_assoc]
        _ = limbBase * (a1 * val3 b0 b1 b2) := by
          rw [Nat.mul_comm (a1 * val3 b0 b1 b2) limbBase]
    have h3p : (a2 * limbBase ^ 2) * val3 b0 b1 b2 =
        limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by
      rw [hB2]
      calc
        (a2 * (limbBase * limbBase)) * val3 b0 b1 b2 =
            a2 * ((limbBase * limbBase) * val3 b0 b1 b2) := by rw [Nat.mul_assoc]
        _ = limbBase * (limbBase * (a2 * val3 b0 b1 b2)) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [h1p, h2p, h3p]
  rw [hprod]


theorem mul96_value_explicit (a0 a1 a2 b0 b1 b2 : Nat) :
    limbVal (mul96Model a0 a1 a2 b0 b1 b2) =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase + b2 * limbBase ^ 2) := by
  simpa [val3] using mul96_value a0 a1 a2 b0 b1 b2

theorem row3_bounds (a b0 b1 b2 p0 p1 p2 : Nat)
    (ha : a < limbBase) (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (hb2 : b2 < limbBase) (hp0 : p0 < limbBase) (hp1 : p1 < limbBase)
    (hp2 : p2 < limbBase) :
    (row3 a b0 b1 b2 p0 p1 p2).q0 < limbBase ∧
      (row3 a b0 b1 b2 p0 p1 p2).q1 < limbBase ∧
      (row3 a b0 b1 b2 p0 p1 p2).q2 < limbBase ∧
      (row3 a b0 b1 b2 p0 p1 p2).carry < limbBase := by
  dsimp [row3]
  have h0 := limbCarryStep_lt 0 a b0 p0 (by decide) ha hb0 hp0
  have h1 := limbCarryStep_lt (limbCarryStep 0 a b0 p0).2 a b1 p1
    h0.2 ha hb1 hp1
  have h2 := limbCarryStep_lt (limbCarryStep (limbCarryStep 0 a b0 p0).2 a b1 p1).2 a b2 p2
    h1.2 ha hb2 hp2
  exact ⟨h0.1, h1.1, h2.1, h2.2⟩

theorem row0Of_bounds (a0 b0 b1 b2 : Nat)
    (ha0 : a0 < limbBase) (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (hb2 : b2 < limbBase) :
    (row0Of a0 b0 b1 b2).q0 < limbBase ∧
      (row0Of a0 b0 b1 b2).q1 < limbBase ∧
      (row0Of a0 b0 b1 b2).q2 < limbBase ∧
      (row0Of a0 b0 b1 b2).carry < limbBase := by
  dsimp [row0Of]
  exact row3_bounds a0 b0 b1 b2 0 0 0 ha0 hb0 hb1 hb2
    (by decide) (by decide) (by decide)

theorem row1Of_bounds (a0 a1 b0 b1 b2 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) (hb2 : b2 < limbBase) :
    (row1Of a0 a1 b0 b1 b2).q0 < limbBase ∧
      (row1Of a0 a1 b0 b1 b2).q1 < limbBase ∧
      (row1Of a0 a1 b0 b1 b2).q2 < limbBase ∧
      (row1Of a0 a1 b0 b1 b2).carry < limbBase := by
  have h0 := row0Of_bounds a0 b0 b1 b2 ha0 hb0 hb1 hb2
  dsimp [row1Of]
  exact row3_bounds a1 b0 b1 b2 (row0Of a0 b0 b1 b2).q1
    (row0Of a0 b0 b1 b2).q2 (row0Of a0 b0 b1 b2).carry
    ha1 hb0 hb1 hb2 h0.2.1 h0.2.2.1 h0.2.2.2

theorem row2Of_bounds (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) (hb2 : b2 < limbBase) :
    (row2Of a0 a1 a2 b0 b1 b2).q0 < limbBase ∧
      (row2Of a0 a1 a2 b0 b1 b2).q1 < limbBase ∧
      (row2Of a0 a1 a2 b0 b1 b2).q2 < limbBase ∧
      (row2Of a0 a1 a2 b0 b1 b2).carry < limbBase := by
  have h1 := row1Of_bounds a0 a1 b0 b1 b2 ha0 ha1 hb0 hb1 hb2
  dsimp [row2Of]
  exact row3_bounds a2 b0 b1 b2 (row1Of a0 a1 b0 b1 b2).q1
    (row1Of a0 a1 b0 b1 b2).q2 (row1Of a0 a1 b0 b1 b2).carry
    ha2 hb0 hb1 hb2 h1.2.1 h1.2.2.1 h1.2.2.2

theorem mul96Model_bounds (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) (hb2 : b2 < limbBase) :
    (row0Of a0 b0 b1 b2).q0 < limbBase ∧
    (row1Of a0 a1 b0 b1 b2).q0 < limbBase ∧
    (row2Of a0 a1 a2 b0 b1 b2).q0 < limbBase ∧
    (row2Of a0 a1 a2 b0 b1 b2).q1 < limbBase ∧
    (row2Of a0 a1 a2 b0 b1 b2).q2 < limbBase ∧
    (row2Of a0 a1 a2 b0 b1 b2).carry < limbBase := by
  have h0 := row0Of_bounds a0 b0 b1 b2 ha0 hb0 hb1 hb2
  have h1 := row1Of_bounds a0 a1 b0 b1 b2 ha0 ha1 hb0 hb1 hb2
  have h2 := row2Of_bounds a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  exact ⟨h0.1, h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

end FixedPoint
