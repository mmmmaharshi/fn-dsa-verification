/-
  FixedPoint/CyclotomicConj.lean

  Exact complex conjugation on the cyclotomic tower from CyclotomicTower.
  The base Gaussian integers use (re,im) -> (re,-im).  At a quadratic
  extension with root t^2 = a, where a has order 2n, conjugation sends
  t to -a^(n-1) t, which equals t^(2n-1) = t^-1 as required for a primitive
  2n-th root of x^n+1.
-/

import FixedPoint.CyclotomicTower

namespace FixedPoint

structure IsConj (r : CRing) (conj : r.R → r.R) : Prop where
  conj_zero : conj r.zero = r.zero
  conj_one : conj r.one = r.one
  conj_add : ∀ x y, conj (r.add x y) = r.add (conj x) (conj y)
  conj_neg : ∀ x, conj (r.neg x) = r.neg (conj x)
  conj_mul : ∀ x y, conj (r.mul x y) = r.mul (conj x) (conj y)
  conj_ofInt : ∀ a, conj (r.ofInt a) = r.ofInt a
  conj_conj : ∀ x, conj (conj x) = x


theorem cring_neg_neg (r : CRing) (x : r.R) : r.neg (r.neg x) = x := by
  have h1 : r.add (r.neg (r.neg x)) (r.neg x) = r.zero := by
    rw [r.add_comm]
    exact r.add_neg (r.neg x)
  have h2 : r.add x (r.neg x) = r.zero := r.add_neg _
  have h3 : r.add (r.neg (r.neg x)) (r.neg x) =
      r.add x (r.neg x) := by rw [h1, h2]
  have h4 := congrArg (fun t => r.add t x) h3
  have hL : r.add (r.add (r.neg (r.neg x)) (r.neg x)) x =
      r.neg (r.neg x) := by
    rw [r.add_assoc, show r.add (r.neg x) x = r.zero from by
      rw [r.add_comm, r.add_neg], r.add_zero]
  have hR : r.add (r.add x (r.neg x)) x = x := by
    rw [r.add_assoc, show r.add (r.neg x) x = r.zero from by
      rw [r.add_comm, r.add_neg], r.add_zero]
  rw [hL, hR] at h4
  exact h4

structure RootedConj where
  rc : RootedRing
  hn : 1 ≤ rc.n
  conj : rc.ring.R → rc.ring.R
  isConj : IsConj rc.ring conj
  hconj_root : conj rc.root = ringPow rc.ring rc.root (2 * rc.n - 1)

theorem ringPow_mul_same (r : CRing) (x : r.R) :
    ∀ m n : Nat, ringPow r x (m + n) =
      r.mul (ringPow r x m) (ringPow r x n) := by
  intro m n
  induction m with
  | zero =>
      rw [Nat.zero_add]
      change ringPow r x n = r.mul r.one (ringPow r x n)
      rw [CRing.one_mul r]
  | succ m ih =>
      rw [Nat.succ_add]
      change r.mul x (ringPow r x (m + n)) =
        r.mul (r.mul x (ringPow r x m)) (ringPow r x n)
      rw [ih, r.mul_assoc]

theorem ringPow_two_mul_root (rc : RootedRing) :
    ringPow rc.ring rc.root (2 * rc.n) = rc.ring.one := by
  have hsum : 2 * rc.n = rc.n + rc.n := by omega
  rw [hsum, ringPow_mul_same]
  rw [rc.hroot]
  have hneg : rc.ring.mul (rc.ring.neg rc.ring.one)
      (rc.ring.neg rc.ring.one) = rc.ring.one := by
    rw [CRing.neg_mul rc.ring (rc.ring.neg rc.ring.one) rc.ring.one]
    rw [rc.ring.mul_one]
    exact cring_neg_neg rc.ring rc.ring.one
  exact hneg

theorem ringPow_mul_dist (r : CRing) (x y : r.R) :
    ∀ n : Nat, ringPow r (r.mul x y) n =
      r.mul (ringPow r x n) (ringPow r y n) := by
  intro n
  induction n with
  | zero =>
      simp only [ringPow]
      rw [r.mul_one]
  | succ n ih =>
      change r.mul (r.mul x y) (ringPow r (r.mul x y) n) =
        r.mul (r.mul x (ringPow r x n)) (r.mul y (ringPow r y n))
      rw [ih]
      grind [r.mul_assoc, r.mul_comm, CRing.mul_left_comm r]

def cpxConj (z : Cpx) : Cpx := ⟨z.re, -z.im⟩

theorem cpxConj_isConj : IsConj cpxCRing cpxConj where
  conj_zero := by apply Cpx.ext <;> simp [cpxConj, cpxCRing, Cpx.zero]
  conj_one := by apply Cpx.ext <;> simp [cpxConj, cpxCRing, Cpx.one]
  conj_add := by
    intro x y; apply Cpx.ext <;>
      simp [cpxConj, cpxCRing, Cpx.add] <;> omega
  conj_neg := by
    intro x; apply Cpx.ext <;> simp [cpxConj, cpxCRing, Cpx.neg]
  conj_mul := by
    intro x y; apply Cpx.ext <;> simp [cpxConj, cpxCRing, Cpx.mul] <;> grind
  conj_ofInt := by
    intro a; apply Cpx.ext <;> simp [cpxConj, cpxCRing, cpxOfInt]
  conj_conj := by
    intro x; apply Cpx.ext <;> simp [cpxConj]

theorem cpxConj_root :
    cpxConj (⟨0, 1⟩ : Cpx) =
      ringPow cpxCRing (⟨0, 1⟩ : Cpx) (2 * 2 - 1) := by
  rw [ringPow_cpxCRing]
  decide

def rootedBaseConj : RootedConj where
  rc := rootedBase
  hn := by decide
  conj := cpxConj
  isConj := cpxConj_isConj
  hconj_root := cpxConj_root


theorem ringPow_one_eq (r : CRing) (x : r.R) : ringPow r x 1 = x := by
  simpa [ringPow] using r.mul_one x

theorem ringPow_one_base (r : CRing) : ∀ n : Nat, ringPow r r.one n = r.one := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      change r.mul r.one (ringPow r r.one n) = r.one
      rw [CRing.one_mul r, ih]

theorem conj_ringPow_root (b : RootedConj) (k : Nat) :
    b.conj (ringPow b.rc.ring b.rc.root k) =
      ringPow b.rc.ring (b.conj b.rc.root) k := by
  induction k with
  | zero =>
      change b.conj b.rc.ring.one = b.rc.ring.one
      exact b.isConj.conj_one
  | succ k ih =>
      change b.conj (b.rc.ring.mul b.rc.root
        (ringPow b.rc.ring b.rc.root k)) =
        b.rc.ring.mul (b.conj b.rc.root)
          (ringPow b.rc.ring (b.conj b.rc.root) k)
      rw [b.isConj.conj_mul, ih]

theorem conj_root_mul (b : RootedConj) :
    b.rc.ring.mul (b.conj b.rc.root) b.rc.root = b.rc.ring.one := by
  rw [b.hconj_root]
  have hbn := b.hn
  have hsum : 2 * b.rc.n = (2 * b.rc.n - 1) + 1 := by omega
  have h := ringPow_mul_same b.rc.ring b.rc.root (2 * b.rc.n - 1) 1
  rw [show (2 * b.rc.n - 1) + 1 = 2 * b.rc.n by omega,
    ringPow_two_mul_root] at h
  rw [ringPow_one_eq] at h
  exact h.symm

theorem root_mul_conj_root (b : RootedConj) :
    b.rc.ring.mul b.rc.root (b.conj b.rc.root) = b.rc.ring.one := by
  rw [b.rc.ring.mul_comm]
  exact conj_root_mul b

theorem conj_q_mul_q (b : RootedConj) :
    let r := b.rc.ring
    let q := ringPow r b.rc.root (b.rc.n - 1)
    r.mul (b.conj q) q = r.one := by
  intro r q
  dsimp [q]
  rw [conj_ringPow_root b (b.rc.n - 1)]
  have hdist := ringPow_mul_dist r (b.conj b.rc.root) b.rc.root (b.rc.n - 1)
  rw [conj_root_mul b] at hdist
  rw [ringPow_one_base r] at hdist
  exact hdist.symm

theorem q_mul_conj_q (b : RootedConj) :
    let r := b.rc.ring
    let q := ringPow r b.rc.root (b.rc.n - 1)
    r.mul q (b.conj q) = r.one := by
  intro r q
  rw [r.mul_comm]
  exact conj_q_mul_q b

theorem root_eq_conj_a_q_q (b : RootedConj) :
    let r := b.rc.ring
    let a := b.rc.root
    let q := ringPow r a (b.rc.n - 1)
    let fa := b.conj a
    r.mul a (r.mul q q) = fa := by
  intro r a q fa
  have hbn := b.hn
  dsimp [q, fa]
  rw [b.hconj_root]
  let k := b.rc.n - 1
  have hq : r.mul q q = ringPow r a (k + k) := by
    have h := ringPow_mul_same r a k k
    exact h.symm
  rw [hq]
  have hadd := ringPow_mul_same r a 1 (k + k)
  have h1 : ringPow r a 1 = a := ringPow_one_eq r a
  rw [h1] at hadd
  rw [← hadd]
  congr 1
  dsimp [k]
  omega


def extConj (b : RootedConj) (x : QuadExt b.rc.ring b.rc.root) :
    QuadExt b.rc.ring b.rc.root :=
  let r := b.rc.ring
  ⟨b.conj x.re,
   r.neg (r.mul (b.conj x.im) (ringPow r b.rc.root (b.rc.n - 1)))⟩

theorem extConj_zero (b : RootedConj) :
    extConj b (QuadExt.zero (r := b.rc.ring) (a := b.rc.root)) =
      QuadExt.zero (r := b.rc.ring) (a := b.rc.root) := by
  apply QuadExt.ext
  · simp [extConj, QuadExt.zero, b.isConj.conj_zero]
  · simp [extConj, QuadExt.zero, b.isConj.conj_zero, CRing.zero_mul,
      CRing.neg_zero]

theorem extConj_one (b : RootedConj) :
    extConj b (QuadExt.one (r := b.rc.ring) (a := b.rc.root)) =
      QuadExt.one (r := b.rc.ring) (a := b.rc.root) := by
  apply QuadExt.ext
  · simp [extConj, QuadExt.one, b.isConj.conj_one]
  · simp [extConj, QuadExt.one, b.isConj.conj_zero, CRing.zero_mul,
      CRing.neg_zero]

theorem extConj_add (b : RootedConj)
    (x y : QuadExt b.rc.ring b.rc.root) :
    extConj b (QuadExt.add x y) = QuadExt.add (extConj b x) (extConj b y) := by
  apply QuadExt.ext
  · simp only [extConj, QuadExt.add, b.isConj.conj_add]
  · simp only [extConj, QuadExt.add, b.isConj.conj_add]
    rw [b.rc.ring.mul_comm
      (b.rc.ring.add (b.conj x.im) (b.conj y.im))
      (ringPow b.rc.ring b.rc.root (b.rc.n - 1))]
    rw [b.rc.ring.mul_add, b.rc.ring.neg_add]
    rw [b.rc.ring.mul_comm (ringPow b.rc.ring b.rc.root (b.rc.n - 1))
      (b.conj x.im)]
    rw [b.rc.ring.mul_comm (ringPow b.rc.ring b.rc.root (b.rc.n - 1))
      (b.conj y.im)]

theorem extConj_neg (b : RootedConj)
    (x : QuadExt b.rc.ring b.rc.root) :
    extConj b (QuadExt.neg x) = QuadExt.neg (extConj b x) := by
  apply QuadExt.ext
  · simp only [extConj, QuadExt.neg, b.isConj.conj_neg]
  · simp only [extConj, QuadExt.neg, b.isConj.conj_neg]
    let r := b.rc.ring
    let q := ringPow r b.rc.root (b.rc.n - 1)
    let a := b.conj x.im
    have hmul : r.mul (r.neg a) q = r.neg (r.mul a q) := by
      rw [r.mul_comm (r.neg a) q, CRing.neg_mul r q a, r.mul_comm q a]
    dsimp [r, q, a] at hmul ⊢
    rw [hmul, cring_neg_neg]

theorem extConj_ofInt (b : RootedConj) (c : Int) :
    extConj b (QuadExt.ofInt (r := b.rc.ring) (a := b.rc.root) c) =
      QuadExt.ofInt (r := b.rc.ring) (a := b.rc.root) c := by
  apply QuadExt.ext
  · simp [extConj, QuadExt.ofInt, b.isConj.conj_ofInt]
  · simp [extConj, QuadExt.ofInt, b.isConj.conj_zero, CRing.zero_mul,
      CRing.neg_zero]

theorem extConj_conj (b : RootedConj)
    (x : QuadExt b.rc.ring b.rc.root) :
    extConj b (extConj b x) = x := by
  apply QuadExt.ext
  · simp only [extConj]
    exact b.isConj.conj_conj x.re
  · simp only [extConj]
    let r := b.rc.ring
    let q := ringPow r b.rc.root (b.rc.n - 1)
    rw [b.isConj.conj_neg, b.isConj.conj_mul]
    rw [b.isConj.conj_conj]
    have hq : r.mul q (b.conj q) = r.one := by
      dsimp [q]
      exact q_mul_conj_q b
    have hmul : r.mul (r.neg (r.mul x.im (b.conj q))) q =
        r.neg (r.mul (r.mul x.im (b.conj q)) q) := by
      rw [r.mul_comm (r.neg (r.mul x.im (b.conj q))) q,
        CRing.neg_mul r q (r.mul x.im (b.conj q)),
        r.mul_comm q (r.mul x.im (b.conj q))]
    rw [hmul, cring_neg_neg]
    rw [r.mul_assoc, r.mul_comm (b.conj q) q, hq, r.mul_one]



theorem cring_add_mul (r : CRing) (x y z : r.R) :
    r.mul (r.add x y) z = r.add (r.mul x z) (r.mul y z) := by
  rw [r.mul_comm (r.add x y) z, r.mul_add, r.mul_comm z x, r.mul_comm z y]
theorem cring_mul_neg_left (r : CRing) (x y : r.R) :
    r.mul (r.neg x) y = r.neg (r.mul x y) := by
  rw [r.mul_comm (r.neg x) y, CRing.neg_mul r y x, r.mul_comm y x]

theorem cring_neg_mul_neg (r : CRing) (x y : r.R) :
    r.mul (r.neg x) (r.neg y) = r.mul x y := by
  rw [CRing.neg_mul r (r.neg x) y, cring_mul_neg_left r x y]
  exact cring_neg_neg r (r.mul x y)

theorem extConj_mul (b : RootedConj)
    (x y : QuadExt b.rc.ring b.rc.root) :
    extConj b (QuadExt.mul x y) =
      QuadExt.mul (extConj b x) (extConj b y) := by
  let r := b.rc.ring
  let a := b.rc.root
  let q := ringPow r a (b.rc.n - 1)
  have haqq : r.mul a (r.mul q q) = b.conj a := by
    dsimp [a, q, r]
    exact root_eq_conj_a_q_q b
  apply QuadExt.ext
  · simp only [extConj, QuadExt.mul, b.isConj.conj_add, b.isConj.conj_mul]
    dsimp [r, a, q] at haqq ⊢
    have hnegprod : b.rc.ring.mul
        (b.rc.ring.neg (b.rc.ring.mul (b.conj x.im) (ringPow b.rc.ring b.rc.root (b.rc.n - 1))))
        (b.rc.ring.neg (b.rc.ring.mul (b.conj y.im) (ringPow b.rc.ring b.rc.root (b.rc.n - 1)))) =
        b.rc.ring.mul (b.rc.ring.mul (b.conj x.im) (b.conj y.im))
          (b.rc.ring.mul (ringPow b.rc.ring b.rc.root (b.rc.n - 1))
            (ringPow b.rc.ring b.rc.root (b.rc.n - 1))) := by
      rw [cring_neg_mul_neg]
      grind [b.rc.ring.mul_assoc, b.rc.ring.mul_comm]
    rw [hnegprod]
    -- need relate a*( (fxi*fyi)*(q*q)) to (f a)*(fxi*fyi)
    have h : b.rc.ring.mul b.rc.root
        (b.rc.ring.mul (b.rc.ring.mul (b.conj x.im) (b.conj y.im))
          (b.rc.ring.mul (ringPow b.rc.ring b.rc.root (b.rc.n - 1))
            (ringPow b.rc.ring b.rc.root (b.rc.n - 1)))) =
        b.rc.ring.mul (b.conj b.rc.root)
          (b.rc.ring.mul (b.conj x.im) (b.conj y.im)) := by
      rw [← haqq]
      grind [b.rc.ring.mul_assoc, b.rc.ring.mul_comm]
    rw [h]
  · simp only [extConj, QuadExt.mul, b.isConj.conj_add, b.isConj.conj_mul]
    dsimp [r, a, q] at haqq ⊢
    rw [cring_add_mul b.rc.ring, b.rc.ring.neg_add]
    grind [b.rc.ring.mul_assoc, b.rc.ring.mul_comm, CRing.neg_mul,
      cring_mul_neg_left]


theorem ringPow_quad_root_odd (r : CRing) (a : r.R) (m : Nat) :
    ringPow (quadCRing r a) (qRoot r a) (2 * m + 1) =
      (⟨r.zero, ringPow r a m⟩ : QuadExt r a) := by
  have hstep : ringPow (quadCRing r a) (qRoot r a) (2 * m + 1) =
      (quadCRing r a).mul (qRoot r a)
        (ringPow (quadCRing r a) (qRoot r a) (2 * m)) := rfl
  rw [hstep, ringPow_quad_root]
  apply QuadExt.ext
  · dsimp [quadCRing, QuadExt.mul, qRoot, qEmbed]
    simp only [CRing.zero_mul r, CRing.one_mul r, r.mul_zero,
      CRing.zero_add r]
  · dsimp [quadCRing, QuadExt.mul, qRoot, qEmbed]
    simp only [CRing.zero_mul r, CRing.zero_add r, CRing.one_mul r]

theorem root_pow_two_n_sub_one_eq_neg (b : RootedConj) :
    let r := b.rc.ring
    ringPow r b.rc.root (2 * b.rc.n - 1) =
      r.neg (ringPow r b.rc.root (b.rc.n - 1)) := by
  intro r
  have hbn := b.hn
  have hexp : 2 * b.rc.n - 1 = (b.rc.n - 1) + b.rc.n := by omega
  rw [hexp, ringPow_mul_same, b.rc.hroot]
  rw [CRing.neg_mul r]
  rw [r.mul_one]

def extendRootedConj (b : RootedConj) : RootedConj where
  rc := extendRooted b.rc
  hn := by
    dsimp [extendRooted]
    have hbn := b.hn
    omega
  conj := extConj b
  isConj := {
    conj_zero := extConj_zero b
    conj_one := extConj_one b
    conj_add := extConj_add b
    conj_neg := extConj_neg b
    conj_mul := extConj_mul b
    conj_ofInt := extConj_ofInt b
    conj_conj := extConj_conj b
  }
  hconj_root := by
    have hodd := ringPow_quad_root_odd b.rc.ring b.rc.root (2 * b.rc.n - 1)
    have hnegexp := root_pow_two_n_sub_one_eq_neg b
    have hbn := b.hn
    change extConj b (qRoot b.rc.ring b.rc.root) =
      ringPow (quadCRing b.rc.ring b.rc.root) (qRoot b.rc.ring b.rc.root)
        (2 * (2 * b.rc.n) - 1)
    rw [show 2 * (2 * b.rc.n) - 1 = 2 * (2 * b.rc.n - 1) + 1 by omega, hodd]
    apply QuadExt.ext
    · simp [extConj, qRoot, quadCRing, QuadExt.zero, QuadExt.mul,
        b.isConj.conj_zero, b.rc.ring.mul_zero, CRing.zero_mul,
        CRing.one_mul, CRing.zero_add]
    · simp only [extConj, qRoot, quadCRing, QuadExt.neg, QuadExt.mul,
        b.isConj.conj_zero, b.isConj.conj_one, CRing.zero_mul,
        CRing.one_mul, CRing.zero_add, b.rc.ring.mul_zero]
      rw [← hnegexp]

end FixedPoint