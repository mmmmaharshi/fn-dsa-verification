/-
  FixedPoint/NTRUFFTRing.lean

  Ring-generic form of the polynomial-to-FFT NTRU evaluation identity.
  The carrier is any commutative ring with an integer embedding and an
  element `z` satisfying `z^n = -1`.  This includes the exact complex
  numbers with a primitive 2n-th root of unity; the Gaussian-integer model
  in NTRUFFTIdentity.lean is one concrete instance.
-/

import FixedPoint.NTRUFFTIdentity

namespace FixedPoint

structure CRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  ofInt : Int → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  neg_mul : ∀ x y, mul x (neg y) = neg (mul x y)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_one : ∀ x, mul x one = x
  mul_zero : ∀ x, mul x zero = zero
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ a b, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_neg : ∀ a, ofInt (-a) = neg (ofInt a)
  ofInt_mul : ∀ a b, ofInt (a * b) = mul (ofInt a) (ofInt b)

namespace CRing

theorem add_left_comm (r : CRing) (x y z : r.R) :
    r.add x (r.add y z) = r.add y (r.add x z) := by
  rw [← r.add_assoc, r.add_comm x y, r.add_assoc]

theorem zero_add (r : CRing) (x : r.R) : r.add r.zero x = x := by
  rw [r.add_comm, r.add_zero]

theorem neg_add_self (r : CRing) (x : r.R) : r.add (r.neg x) x = r.zero := by
  rw [r.add_comm, r.add_neg]

theorem zero_mul (r : CRing) (x : r.R) : r.mul r.zero x = r.zero := by
  rw [r.mul_comm, r.mul_zero]

theorem neg_zero (r : CRing) : r.neg r.zero = r.zero := by
  have h := r.add_neg r.zero
  rw [r.zero_add] at h
  exact h

theorem one_mul (r : CRing) (x : r.R) : r.mul r.one x = x := by
  rw [r.mul_comm, r.mul_one]

theorem mul_left_comm (r : CRing) (x y z : r.R) :
    r.mul x (r.mul y z) = r.mul y (r.mul x z) := by
  rw [← r.mul_assoc, r.mul_comm x y, r.mul_assoc]

theorem add_swap (r : CRing) (a b c : r.R) :
    r.add (r.add a b) c = r.add (r.add a c) b := by
  rw [r.add_assoc, r.add_assoc, r.add_comm c b]

theorem add_add_add (r : CRing) (a b c d : r.R) :
    r.add (r.add a b) (r.add c d) = r.add (r.add a c) (r.add b d) := by
  rw [r.add_assoc, r.add_left_comm b c d, ← r.add_assoc]

end CRing

def ringPow (r : CRing) (z : r.R) : Nat → r.R
  | 0 => r.one
  | n + 1 => r.mul z (ringPow r z n)

def ringEval (r : CRing) (z : r.R) : List Int → r.R
  | [] => r.zero
  | a :: as => r.add (r.ofInt a) (r.mul z (ringEval r z as))

theorem ringEval_polyAdd (r : CRing) (z : r.R) (a b : List Int) :
    ringEval r z (polyAdd a b) =
      r.add (ringEval r z a) (ringEval r z b) := by
  induction a generalizing b with
  | nil => simp [polyAdd, ringEval, r.zero_add]
  | cons a as ih =>
      cases b with
      | nil => simp [polyAdd, ringEval, r.add_zero]
      | cons b bs =>
          simp only [polyAdd, ringEval, ih, r.ofInt_add]
          rw [r.mul_add, r.add_add_add]

theorem ringEval_polyNeg (r : CRing) (z : r.R) (a : List Int) :
    ringEval r z (polyNeg a) = r.neg (ringEval r z a) := by
  induction a with
  | nil => simp [polyNeg, ringEval, CRing.neg_zero r]
  | cons a as ih =>
      change ringEval r z ((-a) :: polyNeg as) =
        r.neg (ringEval r z (a :: as))
      simp only [ringEval, ih, r.ofInt_neg]
      rw [r.neg_add, r.neg_mul]

theorem ringEval_polySub (r : CRing) (z : r.R) (a b : List Int) :
    ringEval r z (polySub a b) =
      r.add (ringEval r z a) (r.neg (ringEval r z b)) := by
  simp [polySub, ringEval_polyAdd, ringEval_polyNeg]

theorem ringEval_scalarMul (r : CRing) (z : r.R) (c : Int) (a : List Int) :
    ringEval r z (scalarMul c a) =
      r.mul (r.ofInt c) (ringEval r z a) := by
  induction a with
  | nil => simp [scalarMul, ringEval, r.mul_zero]
  | cons a as ih =>
      change ringEval r z ((c * a) :: scalarMul c as) =
        r.mul (r.ofInt c) (ringEval r z (a :: as))
      simp only [ringEval, ih, r.ofInt_mul, r.mul_add]
      rw [CRing.mul_left_comm r z (r.ofInt c) (ringEval r z as)]

theorem ringEval_shiftX (r : CRing) (z : r.R) (a : List Int) :
    ringEval r z (shiftX a) = r.mul z (ringEval r z a) := by
  simp only [shiftX, ringEval, r.ofInt_zero]
  rw [r.zero_add]

theorem ringEval_polyMul (r : CRing) (z : r.R) (a b : List Int) :
    ringEval r z (polyMul a b) =
      r.mul (ringEval r z a) (ringEval r z b) := by
  induction a generalizing b with
  | nil => simp [polyMul, ringEval, r.zero_mul]
  | cons a as ih =>
      simp only [polyMul, ringEval_polyAdd, ringEval_scalarMul,
        ringEval_shiftX, ih, ringEval]
      rw [r.mul_comm (r.add (r.ofInt a) (r.mul z (ringEval r z as)))
        (ringEval r z b), r.mul_add, r.mul_comm (ringEval r z b) (r.ofInt a),
        r.mul_comm (ringEval r z b) (r.mul z (ringEval r z as)),
        r.mul_assoc z (ringEval r z as) (ringEval r z b)]

theorem ringEval_monomial (r : CRing) (z : r.R) (n : Nat) (c : Int) :
    ringEval r z (monomial n c) =
      r.mul (r.ofInt c) (ringPow r z n) := by
  induction n with
  | zero =>
      simp only [monomial, ringEval, r.mul_zero, r.add_zero, ringPow]
      rw [r.mul_one]
  | succ n ih =>
      change ringEval r z (0 :: monomial n c) =
        r.mul (r.ofInt c) (ringPow r z (n + 1))
      simp only [ringEval, ih, r.ofInt_zero, ringPow]
      rw [r.zero_add, CRing.mul_left_comm r z (r.ofInt c) (ringPow r z n)]


theorem ringEval_xn_add_one {r : CRing} {z : r.R} {n : Nat}
    (hz : ringPow r z n = r.neg r.one) :
    ringEval r z (polyAdd [1] (monomial n 1)) = r.zero := by
  rw [ringEval_polyAdd, ringEval_monomial, hz]
  simp only [ringEval, r.ofInt_one, r.ofInt_zero, r.mul_zero, r.add_zero]
  rw [CRing.one_mul r, r.add_neg]

theorem ring_ntru_eval_eq {r : CRing} {z : r.R} {n : Nat}
    (hz : ringPow r z n = r.neg r.one)
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial n 1)) h)) :
    r.add (r.mul (ringEval r z f) (ringEval r z G))
          (r.neg (r.mul (ringEval r z g) (ringEval r z F))) =
      r.ofInt 12289 := by
  have hEq := congrArg (ringEval r z) hntru
  rw [ringEval_polySub, ringEval_polyMul, ringEval_polyMul,
    ringEval_polyAdd, ringEval_polyMul, ringEval_xn_add_one hz] at hEq
  rw [CRing.zero_mul r] at hEq
  have hRhs : r.add (ringEval r z [12289]) r.zero = r.ofInt 12289 := by
    simp only [ringEval, r.ofInt_zero, r.mul_zero, r.add_zero]
  rw [hRhs] at hEq
  exact hEq

end FixedPoint
namespace FixedPoint

theorem cpx_add_neg (x : Cpx) : Cpx.add x (Cpx.neg x) = Cpx.zero := by
  ext <;> simp [Cpx.add, Cpx.neg, Cpx.zero] <;> omega

theorem cpx_neg_add (x y : Cpx) :
    Cpx.neg (Cpx.add x y) = Cpx.add (Cpx.neg x) (Cpx.neg y) := by
  ext <;> simp [Cpx.add, Cpx.neg] <;> omega

theorem cpx_neg_mul (x y : Cpx) :
    Cpx.mul x (Cpx.neg y) = Cpx.neg (Cpx.mul x y) := by
  ext <;> simp [Cpx.mul, Cpx.neg] <;> grind

theorem cpx_mul_assoc (x y z : Cpx) :
    Cpx.mul (Cpx.mul x y) z = Cpx.mul x (Cpx.mul y z) := by
  ext <;> simp [Cpx.mul] <;> grind

theorem cpx_mul_comm (x y : Cpx) :
    Cpx.mul x y = Cpx.mul y x := by
  ext <;> simp [Cpx.mul] <;> grind

def cpxOfInt (a : Int) : Cpx := ⟨a, 0⟩

theorem cpx_ofInt_zero : cpxOfInt 0 = Cpx.zero := by
  ext <;> simp [cpxOfInt, Cpx.zero]

theorem cpx_ofInt_one : cpxOfInt 1 = Cpx.one := by
  ext <;> simp [cpxOfInt, Cpx.one]

theorem cpx_ofInt_add (a b : Int) :
    cpxOfInt (a + b) = Cpx.add (cpxOfInt a) (cpxOfInt b) := by
  ext <;> simp [cpxOfInt, Cpx.add]

theorem cpx_ofInt_neg (a : Int) :
    cpxOfInt (-a) = Cpx.neg (cpxOfInt a) := by
  ext <;> simp [cpxOfInt, Cpx.neg]

theorem cpx_ofInt_mul (a b : Int) :
    cpxOfInt (a * b) = Cpx.mul (cpxOfInt a) (cpxOfInt b) := by
  ext <;> simp [cpxOfInt, Cpx.mul]

def cpxCRing : CRing where
  R := Cpx
  zero := Cpx.zero
  one := Cpx.one
  add := Cpx.add
  neg := Cpx.neg
  mul := Cpx.mul
  ofInt := cpxOfInt
  add_assoc := Cpx.add_assoc
  add_comm := Cpx.add_comm
  add_zero := Cpx.add_zero
  add_neg := cpx_add_neg
  neg_add := cpx_neg_add
  neg_mul := cpx_neg_mul
  mul_assoc := cpx_mul_assoc
  mul_comm := cpx_mul_comm
  mul_one := Cpx.mul_one
  mul_zero := Cpx.mul_zero
  mul_add := Cpx.mul_add
  ofInt_zero := cpx_ofInt_zero
  ofInt_one := cpx_ofInt_one
  ofInt_add := cpx_ofInt_add
  ofInt_neg := cpx_ofInt_neg
  ofInt_mul := cpx_ofInt_mul

theorem ringEval_cpxCRing (z : Cpx) (a : List Int) :
    ringEval cpxCRing z a = cpxEval z a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
      simp only [ringEval, cpxEval, ih]
      rfl

theorem ringPow_cpxCRing (z : Cpx) (n : Nat) :
    ringPow cpxCRing z n = Cpx.pow z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Cpx.mul z (ringPow cpxCRing z n) = Cpx.mul z (Cpx.pow z n)
      rw [ih]

theorem cpxOfInt_eq_smul_one (a : Int) :
    cpxOfInt a = Cpx.smul a Cpx.one := by
  ext <;> simp [cpxOfInt, Cpx.smul, Cpx.one]

theorem cpxPow_i_two : Cpx.pow ⟨0, 1⟩ 2 = Cpx.neg Cpx.one := by
  decide

theorem ntru_eval_eq_gaussian_i
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial 2 1)) h)) :
    Cpx.add (Cpx.mul (cpxEval ⟨0, 1⟩ f) (cpxEval ⟨0, 1⟩ G))
            (Cpx.neg (Cpx.mul (cpxEval ⟨0, 1⟩ g) (cpxEval ⟨0, 1⟩ F))) =
      Cpx.smul 12289 Cpx.one := by
  have hz : ringPow cpxCRing (⟨0, 1⟩ : Cpx) 2 =
      cpxCRing.neg cpxCRing.one := by
    rw [ringPow_cpxCRing]
    exact cpxPow_i_two
  have h := ring_ntru_eval_eq (r := cpxCRing) (z := (⟨0, 1⟩ : Cpx))
    hz hntru
  rw [ringEval_cpxCRing] at h
  rw [ringEval_cpxCRing] at h
  rw [ringEval_cpxCRing] at h
  rw [ringEval_cpxCRing] at h
  dsimp [cpxCRing] at h
  rw [cpxOfInt_eq_smul_one] at h
  exact h

end FixedPoint
