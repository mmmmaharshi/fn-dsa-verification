import FixedPoint.OrderedTowerInduction
import FixedPoint.TowerStepGeneric
namespace FixedPoint

theorem conj_rootSum_fixed (b : RootedConj) :
    let R := b.rc.ring
    let rs := R.add b.rc.root (b.conj b.rc.root)
    b.conj rs = rs := by
  intro R rs
  dsimp [rs]
  rw [b.isConj.conj_add, b.isConj.conj_conj, R.add_comm]

def Twisted (b : RootedConj) (v : b.rc.ring.R) : Prop :=
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  v = R.neg (R.mul (b.conj v) q)

structure TowerRealBridge (b : RootedConj) where
  field : LinearOrderedField
  val : {x : b.rc.ring.R // b.conj x = x} → field.ring.R
  val_zero : val ⟨b.rc.ring.zero, b.isConj.conj_zero⟩ = field.ring.zero
  val_one : val ⟨b.rc.ring.one, b.isConj.conj_one⟩ = field.ring.one
  val_add : ∀ (x y : {x : b.rc.ring.R // b.conj x = x}),
    val ⟨b.rc.ring.add x.1 y.1, by
      rw [b.isConj.conj_add, x.2, y.2]⟩ =
      field.ring.add (val x) (val y)
  val_mul : ∀ (x y : {x : b.rc.ring.R // b.conj x = x}),
    val ⟨b.rc.ring.mul x.1 y.1, by
      rw [b.isConj.conj_mul, x.2, y.2]⟩ =
      field.ring.mul (val x) (val y)
  val_ofInt : ∀ a : Int,
    val ⟨b.rc.ring.ofInt a, b.isConj.conj_ofInt a⟩ =
      field.ring.ofInt a
  s : field.ring.R
  s_eq : s = val ⟨b.rc.ring.add b.rc.root (b.conj b.rc.root),
    conj_rootSum_fixed b⟩
  radicand_pos :
    LinearOrderedField.lt field field.ring.zero
      (field.ring.add (field.ring.ofInt 2) s)
  minus_radicand_pos :
    LinearOrderedField.lt field field.ring.zero
      (field.ring.add (field.ring.ofInt 2) (field.ring.neg s))
  plus_nonsquare : ∀ t : field.ring.R,
    field.ring.mul t t ≠ field.ring.add (field.ring.ofInt 2) s
  minus_nonsquare : ∀ t : field.ring.R,
    field.ring.mul t t ≠
      field.ring.add (field.ring.ofInt 2) (field.ring.neg s)
  factor : b.rc.ring.R → b.rc.ring.R
  factor_fixed : ∀ y, Twisted b y → b.conj (factor y) = factor y
  factor_eq : ∀ y, Twisted b y →
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    R.mul (R.add R.one (R.neg q)) (factor y) = y
  plusFactor : b.rc.ring.R → b.rc.ring.R
  plusFactor_fixed : ∀ x, b.conj (plusFactor x) = plusFactor x
  plusFactor_eq : ∀ x,
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    R.add x (R.mul (b.conj x) q) =
      R.mul (R.add R.one q) (plusFactor x)
  cancel_plus : ∀ u, b.conj u = u →
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    R.mul (R.add R.one q) u = R.zero → u = R.zero
  cancel_minus : ∀ u, b.conj u = u →
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    R.mul (R.add R.one (R.neg q)) u = R.zero → u = R.zero

namespace TowerRealBridge

variable {b : RootedConj} (T : TowerRealBridge b)

theorem factor_zero :
    T.factor b.rc.ring.zero = b.rc.ring.zero := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  have ht : Twisted b R.zero := by
    change R.zero = R.neg (R.mul (b.conj R.zero) q)
    rw [b.isConj.conj_zero, show b.rc.ring.zero = R.zero from rfl,
      CRing.zero_mul R q, R.neg_zero]
  have hfix := T.factor_fixed R.zero ht
  have heq := T.factor_eq R.zero ht
  apply T.cancel_minus (T.factor R.zero) hfix
  rw [heq]


theorem eq_of_fixed_mul_oneMinusQ (T : TowerRealBridge b) {a c : b.rc.ring.R}
    (ha : b.conj a = a) (hc : b.conj c = c)
    (h : b.rc.ring.mul
        (b.rc.ring.add b.rc.ring.one
          (b.rc.ring.neg (ringPow b.rc.ring b.rc.root (b.rc.n - 1)))) a =
      b.rc.ring.mul
        (b.rc.ring.add b.rc.ring.one
          (b.rc.ring.neg (ringPow b.rc.ring b.rc.root (b.rc.n - 1)))) c) :
    a = c := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  let d := R.add a (R.neg c)
  have hd_fixed : b.conj d = d := by
    dsimp [d]
    rw [b.isConj.conj_add, b.isConj.conj_neg, ha, hc]
  have hzero : R.mul (R.add R.one (R.neg q)) d = R.zero := by
    dsimp [d]
    rw [R.mul_add, CRing.neg_mul R (R.add R.one (R.neg q)) c, h, R.add_neg]
  have hd := T.cancel_minus d hd_fixed hzero
  have hda : R.add a (R.neg c) = R.zero := hd
  have heq := cring_eq_neg_of_add_eq_zero R hda
  rw [cring_neg_neg R c] at heq
  exact heq

theorem eq_of_fixed_mul_onePlusQ (T : TowerRealBridge b) {a c : b.rc.ring.R}
    (ha : b.conj a = a) (hc : b.conj c = c)
    (h : b.rc.ring.mul
        (b.rc.ring.add b.rc.ring.one
          (ringPow b.rc.ring b.rc.root (b.rc.n - 1))) a =
      b.rc.ring.mul
        (b.rc.ring.add b.rc.ring.one
          (ringPow b.rc.ring b.rc.root (b.rc.n - 1))) c) :
    a = c := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  let d := R.add a (R.neg c)
  have hd_fixed : b.conj d = d := by
    dsimp [d]
    rw [b.isConj.conj_add, b.isConj.conj_neg, ha, hc]
  have hzero : R.mul (R.add R.one q) d = R.zero := by
    dsimp [d]
    rw [R.mul_add, CRing.neg_mul R (R.add R.one q) c, h, R.add_neg]
  have hd := T.cancel_plus d hd_fixed hzero
  have hda : R.add a (R.neg c) = R.zero := hd
  have heq := cring_eq_neg_of_add_eq_zero R hda
  rw [cring_neg_neg R c] at heq
  exact heq

theorem twisted_add {y1 y2 : b.rc.ring.R}
    (h1 : Twisted b y1) (h2 : Twisted b y2) :
    Twisted b (b.rc.ring.add y1 y2) := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  dsimp [Twisted, q, R] at h1 h2 ⊢
  rw [b.isConj.conj_add, cring_add_mul R, CRing.neg_add R]
  rw [← h1, ← h2]

theorem factor_add {y1 y2 : b.rc.ring.R}
    (h1 : Twisted b y1) (h2 : Twisted b y2) :
    T.factor (b.rc.ring.add y1 y2) =
      b.rc.ring.add (T.factor y1) (T.factor y2) := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  have ht := twisted_add h1 h2
  have hf1 := T.factor_fixed y1 h1
  have hf2 := T.factor_fixed y2 h2
  have hf12 : b.conj (R.add (T.factor y1) (T.factor y2)) =
      R.add (T.factor y1) (T.factor y2) := by
    rw [b.isConj.conj_add, hf1, hf2]
  apply eq_of_fixed_mul_oneMinusQ T (T.factor_fixed (R.add y1 y2) ht) hf12
  rw [T.factor_eq (R.add y1 y2) ht, R.mul_add, T.factor_eq y1 h1,
    T.factor_eq y2 h2]

theorem factor_fixed_mul {a y : b.rc.ring.R}
    (ha : b.conj a = a) (hy : Twisted b y) :
    T.factor (b.rc.ring.mul a y) =
      b.rc.ring.mul a (T.factor y) := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  have hty : Twisted b (R.mul a y) := by
    dsimp [Twisted, q, R] at hy ⊢
    rw [b.isConj.conj_mul, ha, R.mul_assoc,
      ← CRing.neg_mul R a (R.mul (b.conj y) q), ← hy]
  have hf := T.factor_fixed y hy
  have hfa : b.conj (R.mul a (T.factor y)) = R.mul a (T.factor y) := by
    rw [b.isConj.conj_mul, ha, hf]
  apply eq_of_fixed_mul_oneMinusQ T (T.factor_fixed (R.mul a y) hty) hfa
  rw [T.factor_eq (R.mul a y) hty]
  have hcomm : R.mul (R.add R.one (R.neg q)) (R.mul a (T.factor y)) =
      R.mul a (R.mul (R.add R.one (R.neg q)) (T.factor y)) := by
    grind [R.mul_assoc, R.mul_comm, CRing.mul_left_comm R]
  rw [hcomm, T.factor_eq y hy]



theorem twisted_oneMinusQ_fixed {z : b.rc.ring.R}
    (hz : b.conj z = z) :
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    Twisted b (R.mul (R.add R.one (R.neg q)) z) := by
  intro R q
  dsimp [Twisted, q]
  rw [b.isConj.conj_mul, b.isConj.conj_add, b.isConj.conj_one,
    b.isConj.conj_neg, hz]
  have hcq : R.mul (b.conj q) q = R.one := towerQ_conj_mul b
  have hzq : R.mul (b.conj q) (R.mul z q) = z := by
    rw [← R.mul_assoc (b.conj q) z q, R.mul_comm (b.conj q) z,
      R.mul_assoc z (b.conj q) q, hcq, R.mul_one]
  have hcalc : R.neg (R.mul
      (R.mul (R.add R.one (R.neg (b.conj q))) z) q) =
      R.mul (R.add R.one (R.neg q)) z := by
    calc
      R.neg (R.mul (R.mul (R.add R.one (R.neg (b.conj q))) z) q)
          = R.neg (R.mul (R.add R.one (R.neg (b.conj q)))
              (R.mul z q)) := by rw [R.mul_assoc]
      _ = R.neg (R.add (R.mul z q)
            (R.neg (R.mul (b.conj q) (R.mul z q)))) := by
            rw [cring_add_mul R, CRing.one_mul R, cring_mul_neg_left R]
      _ = R.neg (R.add (R.mul z q) (R.neg z)) := by rw [hzq]
      _ = R.add z (R.neg (R.mul z q)) := by
            rw [CRing.neg_add R, cring_neg_neg R, R.add_comm]
      _ = R.mul (R.add R.one (R.neg q)) z := by
            rw [cring_add_mul R, CRing.one_mul R, cring_mul_neg_left R,
              R.mul_comm q z]
  exact hcalc.symm

theorem factor_oneMinusQ_fixed {z : b.rc.ring.R}
    (hz : b.conj z = z) :
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    T.factor (R.mul (R.add R.one (R.neg q)) z) = z := by
  intro R q
  have hty : Twisted b (R.mul (R.add R.one (R.neg q)) z) :=
    twisted_oneMinusQ_fixed hz
  have hf := T.factor_fixed (R.mul (R.add R.one (R.neg q)) z) hty
  have h := eq_of_fixed_mul_oneMinusQ T hf hz
  apply h
  rw [T.factor_eq (R.mul (R.add R.one (R.neg q)) z) hty]

theorem plusFactor_add (x1 x2 : b.rc.ring.R) :
    T.plusFactor (b.rc.ring.add x1 x2) =
      b.rc.ring.add (T.plusFactor x1) (T.plusFactor x2) := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  have hp1 := T.plusFactor_fixed x1
  have hp2 := T.plusFactor_fixed x2
  have hps : b.conj (R.add (T.plusFactor x1) (T.plusFactor x2)) =
      R.add (T.plusFactor x1) (T.plusFactor x2) := by
    rw [b.isConj.conj_add, hp1, hp2]
  apply eq_of_fixed_mul_onePlusQ T (T.plusFactor_fixed (R.add x1 x2)) hps
  rw [R.mul_add, ← T.plusFactor_eq x1, ← T.plusFactor_eq x2,
    ← T.plusFactor_eq (R.add x1 x2)]
  rw [b.isConj.conj_add, cring_add_mul R]
  grind [R.add_assoc, R.add_comm, CRing.add_left_comm R,
    cring_add_mul R, R.mul_add, R.mul_comm]

theorem plusFactor_fixed_mul {a x : b.rc.ring.R}
    (ha : b.conj a = a) :
    T.plusFactor (b.rc.ring.mul a x) =
      b.rc.ring.mul a (T.plusFactor x) := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  have hpx := T.plusFactor_fixed x
  have hfa : b.conj (R.mul a (T.plusFactor x)) =
      R.mul a (T.plusFactor x) := by
    rw [b.isConj.conj_mul, ha, hpx]
  apply eq_of_fixed_mul_onePlusQ T (T.plusFactor_fixed (R.mul a x)) hfa
  rw [← T.plusFactor_eq (R.mul a x)]
  have hrhs : R.mul (R.add R.one (ringPow R b.rc.root (b.rc.n - 1)))
      (R.mul a (T.plusFactor x)) =
      R.mul a (R.mul (R.add R.one (ringPow R b.rc.root (b.rc.n - 1)))
        (T.plusFactor x)) := by
    grind [R.mul_assoc, R.mul_comm, CRing.mul_left_comm R]
  rw [hrhs, ← T.plusFactor_eq x, b.isConj.conj_mul, ha]
  grind [R.mul_add, cring_add_mul R, R.mul_assoc, R.mul_comm,
    CRing.mul_left_comm R]

theorem plusFactor_of_fixed {u : b.rc.ring.R}
    (hu : b.conj u = u) : T.plusFactor u = u := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  apply eq_of_fixed_mul_onePlusQ T (T.plusFactor_fixed u) hu
  rw [← T.plusFactor_eq u, hu]
  change R.add u (R.mul u q) = R.mul (R.add R.one q) u
  rw [cring_add_mul R, CRing.one_mul R, R.mul_comm q u]

theorem plusFactor_twisted_add_fixed {u z : b.rc.ring.R}
    (hu : b.conj u = u) (hz : Twisted b z) :
    T.plusFactor (b.rc.ring.add u z) = u := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  have htz : R.add z (R.mul (b.conj z) q) = R.zero := by
    dsimp [Twisted, q, R] at hz
    rw [hz]
    grind [CRing.neg_mul R, cring_mul_neg_left R, R.mul_add,
      R.add_assoc, R.add_comm, CRing.add_left_comm R, R.add_neg,
      R.add_zero, CRing.zero_add R, CRing.one_mul R, R.mul_one]
  apply eq_of_fixed_mul_onePlusQ T (T.plusFactor_fixed (R.add u z)) hu
  rw [← T.plusFactor_eq (R.add u z), b.isConj.conj_add, hu,
    cring_add_mul R, cring_add_mul R, CRing.one_mul R,
    R.mul_comm q u]
  rw [show R.add (R.add u z) (R.add (R.mul u q) (R.mul (b.conj z) q)) =
      R.add (R.add u (R.mul u q)) (R.add z (R.mul (b.conj z) q)) by
    grind [R.add_assoc, R.add_comm, CRing.add_left_comm R]]
  rw [htz, R.add_zero]

end TowerRealBridge
