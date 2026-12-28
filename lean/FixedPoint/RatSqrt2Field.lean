/-
  FixedPoint/RatSqrt2Field.lean

  Concrete quadratic extension Q(sqrt(2)) as a commutative field on pairs
  of rationals (a,b) representing a + b*sqrt(2), with inverse from
  a^2 - 2*b^2 and a proof that 2 is not a rational square.
-/

import FixedPoint.RatOrderedReal

namespace FixedPoint

theorem nat_even_of_sq_eq_two_mul_sq {N d : Nat} (h : N * N = 2 * (d * d)) :
    2 ∣ N ∧ 2 ∣ d := by
  have h2N : 2 ∣ N := by
    have hmod : (N * N) % 2 = 0 := by rw [h]; simp
    have hmul : (N * N) % 2 = ((N % 2) * (N % 2)) % 2 := by
      rw [Nat.mul_mod]
    rw [hmul] at hmod
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1] at hmod; simp at hmod
  rcases h2N with ⟨k, hk⟩
  have hd2 : d * d = 2 * (k * k) := by
    have h1 : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by grind
    rw [hk] at h
    rw [h1] at h
    exact (Nat.mul_left_cancel (by decide : 0 < 2) h).symm
  have h2d : 2 ∣ d := by
    have hmod : (d * d) % 2 = 0 := by rw [hd2]; simp
    have hmul : (d * d) % 2 = ((d % 2) * (d % 2)) % 2 := by
      rw [Nat.mul_mod]
    rw [hmul] at hmod
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1] at hmod; simp at hmod
  exact ⟨⟨k, hk⟩, h2d⟩

theorem rat_sqrt2_irrational (q : Rat) : q * q ≠ 2 := by
  intro h
  let n := q.num
  let d := q.den
  have hq : q = mkRat q.num q.den := (Rat.mkRat_self q).symm
  have hmul : q * q = mkRat (n * n) (d * d) := by
    rw [hq, Rat.mkRat_mul_mkRat]
  have h2 : (2 : Rat) = mkRat 2 1 := by decide
  have heq : mkRat (n * n) (d * d) = mkRat 2 1 := by
    rw [← hmul, h, h2]
  have hdd : d * d ≠ 0 := Nat.mul_ne_zero q.den_nz q.den_nz
  have hcross := (Rat.mkRat_eq_iff hdd (by decide : (1 : Nat) ≠ 0)).mp heq
  have hcross' : n * n = 2 * ((d * d : Nat) : Int) := by
    simpa using hcross
  have hNN : n.natAbs * n.natAbs = 2 * (d * d) := by
    have habs := congrArg Int.natAbs hcross'
    rw [Int.natAbs_mul n n] at habs
    have h2a : (2 : Int).natAbs = 2 := by decide
    rw [Int.natAbs_mul, h2a, Int.natAbs_natCast] at habs
    exact habs
  rcases nat_even_of_sq_eq_two_mul_sq hNN with ⟨h2N, h2d⟩
  have hcop : n.natAbs.Coprime d := q.reduced
  have hg : n.natAbs.gcd d = 1 := Nat.Coprime.gcd_eq_one hcop
  have hdiv : 2 ∣ n.natAbs.gcd d := Nat.dvd_gcd h2N h2d
  rw [hg] at hdiv
  rcases hdiv with ⟨k, hk⟩
  omega

abbrev Q2 := Rat × Rat

def q2Zero : Q2 := (0, 0)
def q2One : Q2 := (1, 0)

def q2Add (x y : Q2) : Q2 := (x.1 + y.1, x.2 + y.2)
def q2Neg (x : Q2) : Q2 := (-x.1, -x.2)
def q2Mul (x y : Q2) : Q2 :=
  (x.1 * y.1 + 2 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)
def q2OfInt (a : Int) : Q2 := ((a : Rat), 0)
def q2Norm (x : Q2) : Rat := x.1 * x.1 - 2 * (x.2 * x.2)

theorem q2Norm_ne_zero {x : Q2} (hx : x ≠ q2Zero) : q2Norm x ≠ 0 := by
  intro h
  have ha : x.1 * x.1 = 2 * (x.2 * x.2) := by dsimp [q2Norm] at h; grind
  have hb0 : x.2 = 0 := by
    by_cases hb : x.2 = 0
    · exact hb
    · exfalso
      have hsq : (x.1 / x.2) * (x.1 / x.2) = 2 := by
        have hbne : x.2 ≠ 0 := hb
        have hbb : x.2 * x.2 ≠ 0 := by
          intro h0
          rcases Rat.mul_eq_zero.mp h0 with h | h
          · exact hbne h
          · exact hbne h
        have hrat : (x.1 / x.2 * (x.1 / x.2)) * (x.2 * x.2) =
            (x.1 * x.1) := by grind
        have hrat2 : (2 : Rat) * (x.2 * x.2) = x.1 * x.1 := by rw [ha, Rat.mul_comm]
        have heq : (x.1 / x.2 * (x.1 / x.2)) * (x.2 * x.2) =
            2 * (x.2 * x.2) := by rw [hrat, hrat2]
        have hinv := Rat.mul_inv_cancel (x.2 * x.2) hbb
        have hstep := congrArg (fun t => t * (x.2 * x.2)⁻¹) heq
        have hl : (x.1 / x.2 * (x.1 / x.2) * (x.2 * x.2)) *
            (x.2 * x.2)⁻¹ = x.1 / x.2 * (x.1 / x.2) := by
          rw [Rat.mul_assoc, hinv, Rat.mul_one]
        have hr : (2 * (x.2 * x.2)) * (x.2 * x.2)⁻¹ = 2 := by
          rw [Rat.mul_assoc, hinv, Rat.mul_one]
        rw [hl, hr] at hstep
        exact hstep
      exact rat_sqrt2_irrational _ hsq
  have ha0 : x.1 = 0 := by
    rw [hb0] at ha
    have : x.1 * x.1 = 0 := by simpa using ha
    rcases Rat.mul_eq_zero.mp this with h | h
    · exact h
    · exact h
  apply hx
  apply Prod.ext
  · exact ha0
  · exact hb0

def q2Inv (x : Q2) : Q2 :=
  if _hx : x = q2Zero then q2Zero
  else
    let N := q2Norm x
    (x.1 / N, -x.2 / N)

theorem q2Inv_mul_cancel {x : Q2} (hx : x ≠ q2Zero) :
    q2Mul (q2Inv x) x = q2One := by
  unfold q2Inv
  rw [dif_neg hx]
  have hN := q2Norm_ne_zero hx
  dsimp only [q2Mul, q2One, q2Norm] at hN ⊢
  have hinv := Rat.mul_inv_cancel (x.1 * x.1 - 2 * (x.2 * x.2)) hN
  apply Prod.ext
  · grind
  · grind

def q2CRing : CRing where
  R := Q2
  zero := q2Zero
  one := q2One
  add := q2Add
  neg := q2Neg
  mul := q2Mul
  ofInt := q2OfInt
  add_assoc := by intro x y z; apply Prod.ext <;> dsimp [q2Add] <;> grind
  add_comm := by intro x y; apply Prod.ext <;> dsimp [q2Add] <;> grind
  add_zero := by intro x; apply Prod.ext <;> dsimp [q2Add, q2Zero] <;> grind
  add_neg := by intro x; apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
  neg_add := by intro x y; apply Prod.ext <;> dsimp [q2Add, q2Neg] <;> grind
  neg_mul := by intro x y; apply Prod.ext <;> dsimp [q2Mul, q2Neg] <;> grind
  mul_assoc := by intro x y z; apply Prod.ext <;> dsimp [q2Mul] <;> grind
  mul_comm := by intro x y; apply Prod.ext <;> dsimp [q2Mul] <;> grind
  mul_one := by intro x; apply Prod.ext <;> dsimp [q2Mul, q2One] <;> grind
  mul_zero := by intro x; apply Prod.ext <;> dsimp [q2Mul, q2Zero] <;> grind
  mul_add := by intro x y z; apply Prod.ext <;> dsimp [q2Mul, q2Add] <;> grind
  ofInt_zero := by
    apply Prod.ext
    · show ((0 : Int) : Rat) = 0
      simp
    · show (0 : Rat) = 0
      rfl
  ofInt_one := by
    apply Prod.ext
    · show ((1 : Int) : Rat) = 1
      simp
    · show (0 : Rat) = 0
      rfl
  ofInt_add := by
    intro a b
    apply Prod.ext
    · show ((a + b : Int) : Rat) = (a : Rat) + (b : Rat)
      exact Rat.intCast_add a b
    · show (0 : Rat) = 0 + 0
      exact (Rat.add_zero 0).symm
  ofInt_neg := by
    intro a
    apply Prod.ext
    · show ((-a : Int) : Rat) = -(a : Rat)
      exact Rat.intCast_neg a
    · show (0 : Rat) = -0
      simp
  ofInt_mul := by
    intro a b
    apply Prod.ext
    · show ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) + 2 * (0 * 0)
      rw [Rat.intCast_mul]
      grind
    · show (0 : Rat) = (a : Rat) * 0 + 0 * (b : Rat)
      grind


end FixedPoint
