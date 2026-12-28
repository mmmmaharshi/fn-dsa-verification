/-
  FixedPoint/NTRUFFTIdentity.lean

  Polynomial-to-FFT NTRU identity in a concrete complex-integer model.

  Polynomials are integer lists in ascending degree.  `cpxEval z` is Horner
  evaluation at a complex integer `z`.  If `z^n = -1`, evaluation is a ring
  homomorphism for ordinary polynomial multiplication and kills `x^n + 1`.
  Therefore the coefficient-domain NTRU equation
      f*G - g*F = q + (x^n + 1)*h
  maps to the pointwise complex equation
      f(z) G(z) - g(z) F(z) = q.
-/

import FixedPoint.Basic

namespace FixedPoint

structure Cpx where
  re : Int
  im : Int
  deriving DecidableEq

namespace Cpx

def zero : Cpx := ⟨0, 0⟩
def one : Cpx := ⟨1, 0⟩

def add (x y : Cpx) : Cpx := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Cpx) : Cpx := ⟨-x.re, -x.im⟩
def sub (x y : Cpx) : Cpx := add x (neg y)
def mul (x y : Cpx) : Cpx :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def smul (a : Int) (x : Cpx) : Cpx := ⟨a * x.re, a * x.im⟩

def pow (z : Cpx) : Nat → Cpx
  | 0 => one
  | n + 1 => mul z (pow z n)

@[ext] theorem ext {x y : Cpx} (hre : x.re = y.re) (him : x.im = y.im) :
    x = y := by
  cases x
  cases y
  simp_all

@[simp] theorem add_zero (x : Cpx) : add x zero = x := by
  ext <;> simp [add, zero]

@[simp] theorem zero_add (x : Cpx) : add zero x = x := by
  ext <;> simp [add, zero]

@[simp] theorem mul_zero (x : Cpx) : mul x zero = zero := by
  ext <;> simp [mul, zero]

@[simp] theorem zero_mul (x : Cpx) : mul zero x = zero := by
  ext <;> simp [mul, zero]

@[simp] theorem mul_one (x : Cpx) : mul x one = x := by
  ext <;> simp [mul, one]

@[simp] theorem one_mul (x : Cpx) : mul one x = x := by
  ext <;> simp [mul, one]

theorem add_assoc (x y z : Cpx) :
    add (add x y) z = add x (add y z) := by
  ext <;> simp [add] <;> omega

theorem add_comm (x y : Cpx) : add x y = add y x := by
  ext <;> simp [add] <;> omega

theorem mul_add (x y z : Cpx) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> simp [mul, add] <;> grind

theorem add_mul (x y z : Cpx) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  ext <;> simp [mul, add] <;> grind

theorem smul_add (a : Int) (x y : Cpx) :
    smul a (add x y) = add (smul a x) (smul a y) := by
  ext <;> simp [smul, add] <;> grind

theorem smul_smul (a b : Int) (x : Cpx) :
    smul a (smul b x) = smul (a * b) x := by
  ext <;> simp [smul] <;> grind

theorem smul_mul (a : Int) (x y : Cpx) :
    smul a (mul x y) = mul (smul a x) y := by
  ext <;> simp [smul, mul] <;> grind

end Cpx

def cpxEval (z : Cpx) : List Int → Cpx
  | [] => Cpx.zero
  | a :: as => Cpx.add ⟨a, 0⟩ (Cpx.mul z (cpxEval z as))

def polyAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyNeg (a : List Int) : List Int :=
  a.map (fun x => -x)

def polySub (a b : List Int) : List Int :=
  polyAdd a (polyNeg b)

def scalarMul (c : Int) (a : List Int) : List Int :=
  a.map (fun x => c * x)

def shiftX (a : List Int) : List Int :=
  0 :: a

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => polyAdd (scalarMul a b) (shiftX (polyMul as b))

def monomial : Nat → Int → List Int
  | 0, c => [c]
  | n + 1, c => 0 :: monomial n c

theorem cpxEval_polyAdd (z : Cpx) (a b : List Int) :
    cpxEval z (polyAdd a b) = Cpx.add (cpxEval z a) (cpxEval z b) := by
  induction a generalizing b with
  | nil => simp [polyAdd, cpxEval]
  | cons a as ih =>
      cases b with
      | nil => simp [polyAdd, cpxEval]
      | cons b bs =>
          simp only [polyAdd, cpxEval]
          rw [ih]
          ext <;> simp [Cpx.add, Cpx.mul] <;> grind

theorem cpxEval_polyNeg (z : Cpx) (a : List Int) :
    cpxEval z (polyNeg a) = Cpx.neg (cpxEval z a) := by
  induction a with
  | nil => simp [polyNeg, cpxEval, Cpx.neg, Cpx.zero]
  | cons a as ih =>
      change cpxEval z ((-a) :: polyNeg as) = Cpx.neg (cpxEval z (a :: as))
      simp only [cpxEval]
      rw [ih]
      ext <;> simp [Cpx.neg, Cpx.add, Cpx.mul] <;> grind

theorem cpxEval_polySub (z : Cpx) (a b : List Int) :
    cpxEval z (polySub a b) = Cpx.sub (cpxEval z a) (cpxEval z b) := by
  simp [polySub, cpxEval_polyAdd, cpxEval_polyNeg, Cpx.sub]

theorem cpxEval_scalarMul (z : Cpx) (c : Int) (a : List Int) :
    cpxEval z (scalarMul c a) = Cpx.smul c (cpxEval z a) := by
  induction a with
  | nil => simp [scalarMul, cpxEval, Cpx.smul, Cpx.zero]
  | cons a as ih =>
      change cpxEval z ((c * a) :: scalarMul c as) =
        Cpx.smul c (cpxEval z (a :: as))
      simp only [cpxEval]
      rw [ih]
      ext <;> simp [Cpx.smul, Cpx.add, Cpx.mul] <;> grind

theorem cpxEval_shiftX (z : Cpx) (a : List Int) :
    cpxEval z (shiftX a) = Cpx.mul z (cpxEval z a) := by
  change Cpx.add Cpx.zero (Cpx.mul z (cpxEval z a)) =
    Cpx.mul z (cpxEval z a)
  rw [Cpx.zero_add]

theorem cpxEval_polyMul (z : Cpx) (a b : List Int) :
    cpxEval z (polyMul a b) = Cpx.mul (cpxEval z a) (cpxEval z b) := by
  induction a generalizing b with
  | nil => simp [polyMul, cpxEval]
  | cons a as ih =>
      simp only [polyMul, cpxEval_polyAdd, cpxEval_scalarMul,
        cpxEval_shiftX, ih, cpxEval]
      ext <;> simp [Cpx.add, Cpx.mul, Cpx.smul] <;> grind

theorem cpxEval_monomial (z : Cpx) (n : Nat) (c : Int) :
    cpxEval z (monomial n c) = Cpx.smul c (Cpx.pow z n) := by
  induction n with
  | zero =>
      simp [monomial, cpxEval, Cpx.smul, Cpx.pow, Cpx.one, Cpx.add, Cpx.zero, Cpx.mul]
  | succ n ih =>
      change cpxEval z (0 :: monomial n c) =
        Cpx.smul c (Cpx.pow z (n + 1))
      simp only [cpxEval]
      change Cpx.add Cpx.zero (Cpx.mul z (cpxEval z (monomial n c))) =
        Cpx.smul c (Cpx.mul z (Cpx.pow z n))
      rw [ih, Cpx.zero_add]
      ext <;> simp [Cpx.smul, Cpx.mul] <;> grind

theorem cpxEval_xn_add_one {z : Cpx} {n : Nat}
    (hz : Cpx.pow z n = Cpx.neg Cpx.one) :
    cpxEval z (polyAdd [1] (monomial n 1)) = Cpx.zero := by
  rw [cpxEval_polyAdd, cpxEval_monomial, hz]
  ext <;> simp [cpxEval, Cpx.smul, Cpx.add, Cpx.neg, Cpx.one, Cpx.zero, Cpx.mul]

theorem ntru_eval_eq {z : Cpx} {n : Nat}
    (hz : Cpx.pow z n = Cpx.neg Cpx.one)
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial n 1)) h)) :
    Cpx.sub (Cpx.mul (cpxEval z f) (cpxEval z G))
            (Cpx.mul (cpxEval z g) (cpxEval z F)) =
      Cpx.smul 12289 Cpx.one := by
  have hEq := congrArg (cpxEval z) hntru
  rw [cpxEval_polySub, cpxEval_polyMul, cpxEval_polyMul,
    cpxEval_polyAdd, cpxEval_polyMul, cpxEval_xn_add_one hz] at hEq
  rw [Cpx.zero_mul] at hEq
  have hRhs : Cpx.add (cpxEval z [12289]) Cpx.zero =
      Cpx.smul 12289 Cpx.one := by
    simp [cpxEval, Cpx.smul, Cpx.add, Cpx.one, Cpx.zero, Cpx.mul]
  rw [hRhs] at hEq
  exact hEq

end FixedPoint
