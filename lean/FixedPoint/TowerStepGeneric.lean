/-
  FixedPoint/TowerStepGeneric.lean

  Generic next-step generator for an arbitrary RootedConj: the new
  root plus its conjugate is fixed under extendRootedConj.
-/

import FixedPoint.CyclotomicParseval

namespace FixedPoint

def towerRootT (b : RootedConj) : QuadExt b.rc.ring b.rc.root :=
  (⟨b.rc.ring.zero, b.rc.ring.one⟩ : QuadExt b.rc.ring b.rc.root)

def towerStepS (b : RootedConj) : QuadExt b.rc.ring b.rc.root :=
  (⟨b.rc.ring.zero,
    b.rc.ring.add b.rc.ring.one
      (b.rc.ring.neg (ringPow b.rc.ring b.rc.root (b.rc.n - 1)))⟩ :
    QuadExt b.rc.ring b.rc.root)

theorem towerStepS_eq (b : RootedConj) :
    towerStepS b = QuadExt.add (towerRootT b) (extConj b (towerRootT b)) := by
  apply QuadExt.ext
  · dsimp [towerStepS, towerRootT, extConj, QuadExt.add, quadCRing]
    have hz : b.conj b.rc.ring.zero = b.rc.ring.zero := b.isConj.conj_zero
    rw [hz]
    exact (b.rc.ring.add_zero b.rc.ring.zero).symm
  · dsimp [towerStepS, towerRootT, extConj, QuadExt.add, quadCRing]
    rw [b.isConj.conj_one, CRing.one_mul b.rc.ring, b.rc.ring.add_comm]

theorem towerStepS_fixed (b : RootedConj) :
    (extendRootedConj b).conj (towerStepS b) = towerStepS b := by
  rw [towerStepS_eq]
  have h := extConj_add b (towerRootT b) (extConj b (towerRootT b))
  have hc := extConj_conj b (towerRootT b)
  change extConj b (QuadExt.add (towerRootT b) (extConj b (towerRootT b))) =
    QuadExt.add (towerRootT b) (extConj b (towerRootT b))
  rw [h, hc, QuadExt.add_comm]

theorem towerStepS_sq (b : RootedConj) :
    QuadExt.mul (towerStepS b) (towerStepS b) =
      QuadExt.add
        (QuadExt.ofInt (r := b.rc.ring) (a := b.rc.root) 2)
        (qEmbed b.rc.ring b.rc.root
          (b.rc.ring.add b.rc.root (b.conj b.rc.root))) := by
  let R := b.rc.ring
  let a := b.rc.root
  let n := b.rc.n
  let q := ringPow R a (n - 1)
  let w := R.add R.one (R.neg q)
  have hq : towerStepS b = (⟨R.zero, w⟩ : QuadExt R a) := by
    rfl
  have hn := b.hn
  have hroot : ringPow R a n = R.neg R.one := b.rc.hroot
  have haq : R.mul a q = R.neg R.one := by
    have h1 : ringPow R a 1 = a := ringPow_one_eq R a
    have hm := ringPow_mul_same R a 1 (n - 1)
    have hexp : 1 + (n - 1) = n := by omega
    rw [hexp, h1] at hm
    dsimp [q]
    rw [← hm]
    exact hroot
  have haq2 : R.mul a (R.mul q q) = b.conj a := by
    have hqq : R.mul q q = ringPow R a ((n - 1) + (n - 1)) := by
      dsimp [q]
      exact (ringPow_mul_same R a (n - 1) (n - 1)).symm
    rw [hqq]
    have hm := ringPow_mul_same R a 1 ((n - 1) + (n - 1))
    have h1 : ringPow R a 1 = a := ringPow_one_eq R a
    have hexp : 1 + ((n - 1) + (n - 1)) = 2 * n - 1 := by omega
    rw [hexp, h1] at hm
    rw [← hm]
    exact b.hconj_root.symm
  have htwo : R.ofInt 2 = R.add R.one R.one := by
    have h := R.ofInt_add 1 1
    have h2 : (1 : Int) + 1 = 2 := by decide
    rw [h2] at h
    rw [h]
    simp [R.ofInt_one]
  have hw_sq : R.mul w w =
      R.add R.one (R.add (R.neg q)
        (R.add (R.neg q) (R.mul q q))) := by
    dsimp [w]
    rw [cring_add_mul R, CRing.one_mul R,
      R.mul_add (R.neg q) R.one (R.neg q), R.mul_one,
      cring_neg_mul_neg R]
    exact R.add_assoc R.one (R.neg q)
      (R.add (R.neg q) (R.mul q q))
  have hmain : R.mul a (R.mul w w) =
      R.add (R.ofInt 2) (R.add a (b.conj a)) := by
    rw [hw_sq]
    -- distribute a
    have hdist : R.mul a (R.add R.one (R.add (R.neg q)
        (R.add (R.neg q) (R.mul q q)))) =
        R.add (R.mul a R.one)
          (R.add (R.mul a (R.neg q))
            (R.add (R.mul a (R.neg q)) (R.mul a (R.mul q q)))) := by
      rw [R.mul_add, R.mul_add, R.mul_add]
    rw [hdist, R.mul_one]
    have hanq : R.mul a (R.neg q) = R.one := by
      rw [CRing.neg_mul R, haq]
      exact cring_neg_neg R R.one
    rw [hanq, haq2, htwo]
    grind [R.add_assoc, R.add_comm, CRing.add_left_comm R]
  have hsq : QuadExt.mul (towerStepS b) (towerStepS b) =
      (⟨R.mul a (R.mul w w), R.zero⟩ : QuadExt R a) := by
    rw [hq]
    apply QuadExt.ext
    · change R.add (R.mul R.zero R.zero) (R.mul a (R.mul w w)) =
        R.mul a (R.mul w w)
      rw [CRing.zero_mul R, CRing.zero_add R]
    · change R.add (R.mul R.zero w) (R.mul w R.zero) = R.zero
      rw [CRing.zero_mul R, R.mul_zero, R.add_zero]
  rw [hsq, hmain]
  apply QuadExt.ext
  · dsimp [QuadExt.add, QuadExt.ofInt, qEmbed, quadCRing]
  · dsimp [QuadExt.add, QuadExt.ofInt, qEmbed, quadCRing]
    exact (CRing.zero_add R R.zero).symm

theorem towerQ_conj_mul (b : RootedConj) :
    let R := b.rc.ring
    let a := b.rc.root
    let q := ringPow R a (b.rc.n - 1)
    R.mul (b.conj q) q = R.one := by
  intro R a q
  dsimp [q]
  have h1 : b.conj (ringPow R a (b.rc.n - 1)) =
      ringPow R (b.conj a) (b.rc.n - 1) :=
    conj_ringPow_root b (b.rc.n - 1)
  rw [h1]
  have hdist := ringPow_mul_dist R (b.conj a) a (b.rc.n - 1)
  rw [← hdist]
  have hcomm : R.mul (b.conj a) a = R.one := by
    dsimp [R, a]
    rw [R.mul_comm]
    exact root_mul_conj_root b
  rw [hcomm]
  exact ringPow_one_base R (b.rc.n - 1)

theorem towerOneMinusQ_mul_fixed_twisted (b : RootedConj)
    {w : b.rc.ring.R} (hw : b.conj w = w) :
    let R := b.rc.ring
    let a := b.rc.root
    let q := ringPow R a (b.rc.n - 1)
    let v := R.mul (R.add R.one (R.neg q)) w
    v = R.neg (R.mul (b.conj v) q) := by
  intro R a q v
  have hcq := towerQ_conj_mul b
  have hconj : b.conj v =
      R.mul (R.add R.one (R.neg (b.conj q))) w := by
    dsimp [v]
    rw [b.isConj.conj_mul, b.isConj.conj_add, b.isConj.conj_one,
      b.isConj.conj_neg, hw]
  have hc : R.mul (b.conj q) q = R.one := hcq
  rw [hconj]
  dsimp [v]
  grind [R.add_assoc, R.add_comm, CRing.add_left_comm R, R.mul_assoc,
    R.mul_comm, CRing.mul_left_comm R, R.mul_add, cring_add_mul R,
    CRing.neg_mul R, CRing.neg_add R, cring_mul_neg_left R,
    cring_neg_mul_neg R, cring_neg_neg R, R.add_neg, R.add_zero,
    CRing.zero_add R, R.mul_zero, CRing.zero_mul R, R.mul_one,
    CRing.one_mul R]

def HasTwistedFactor (b : RootedConj) : Prop :=
  ∀ v : b.rc.ring.R,
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    v = R.neg (R.mul (b.conj v) q) →
    ∃ w : b.rc.ring.R,
      b.conj w = w ∧ v = R.mul (R.add R.one (R.neg q)) w

theorem fixed_decomp_of_factor (b : RootedConj) (hf : HasTwistedFactor b)
    (x : QuadExt b.rc.ring b.rc.root)
    (hx : (extendRootedConj b).conj x = x) :
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    ∃ u w : R.R,
      b.conj u = u ∧ b.conj w = w ∧
      x = QuadExt.add (qEmbed R b.rc.root u)
        (QuadExt.mul (qEmbed R b.rc.root w) (towerStepS b)) := by
  intro R q
  have hre : b.conj x.re = x.re := by
    have h := congrArg QuadExt.re hx
    dsimp [extendRootedConj, extConj] at h
    exact h
  have him : x.im = R.neg (R.mul (b.conj x.im) q) := by
    have h := congrArg QuadExt.im hx
    dsimp [extendRootedConj, extConj] at h
    exact h.symm
  rcases hf x.im him with ⟨w, hw, hvw⟩
  refine ⟨x.re, w, hre, hw, ?_⟩
  apply QuadExt.ext
  · dsimp [towerStepS, qEmbed, QuadExt.add, QuadExt.mul, QuadExt.zero, quadCRing]
    change x.re = R.add x.re (R.add (R.mul w R.zero)
      (R.mul b.rc.root (R.mul R.zero
        (R.add R.one (R.neg (ringPow R b.rc.root (b.rc.n - 1)))))))
    rw [R.mul_zero, CRing.zero_mul R, R.mul_zero, R.add_zero, R.add_zero]
  · dsimp [towerStepS, qEmbed, QuadExt.add, QuadExt.mul, QuadExt.zero, quadCRing]
    change x.im = R.add R.zero (R.add
      (R.mul w (R.add R.one (R.neg (ringPow R b.rc.root (b.rc.n - 1)))))
      (R.mul R.zero R.zero))
    rw [CRing.zero_mul R, R.add_zero, CRing.zero_add R, R.mul_comm w
      (R.add R.one (R.neg (ringPow R b.rc.root (b.rc.n - 1)))), hvw]


theorem rootedBase_twisted_factor (v : Cpx)
    (hv : v = Cpx.neg (Cpx.mul (cpxConj v) (⟨0, 1⟩ : Cpx))) :
    ∃ w : Cpx, cpxConj w = w ∧ v = Cpx.mul (⟨1, -1⟩ : Cpx) w := by
  rcases v with ⟨x, y⟩
  have hfst := congrArg Cpx.re hv
  have hsnd := congrArg Cpx.im hv
  dsimp [cpxConj, Cpx.mul, Cpx.neg] at hfst hsnd
  refine ⟨(⟨x, 0⟩ : Cpx), ?_, ?_⟩
  · apply Cpx.ext <;> dsimp [cpxConj]
  · apply Cpx.ext <;> dsimp [Cpx.mul] at * <;> omega

theorem rootedBase_hasFactor : HasTwistedFactor rootedBaseConj := by
  intro v R q hv
  have hv' : v = Cpx.neg (Cpx.mul (cpxConj v) (⟨0, 1⟩ : Cpx)) := by
    simpa [R, q, rootedBaseConj, rootedBase, cpxCRing, ringPow, cpxConj,
      Cpx.mul, Cpx.neg, Cpx.add, Cpx.one, Cpx.zero] using hv
  rcases rootedBase_twisted_factor v hv' with ⟨w, hw, hvw⟩
  refine ⟨w, ?_, ?_⟩
  · change cpxConj w = w
    exact hw
  · change v = Cpx.mul (⟨1, -1⟩ : Cpx) w
    exact hvw

def HasPlusFactor (b : RootedConj) : Prop :=
  ∀ v : b.rc.ring.R,
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    ∃ u : R.R, b.conj u = u ∧
      R.add v (R.mul (b.conj v) q) = R.mul (R.add R.one q) u

theorem rootedBase_plus_factor (v : Cpx) :
    ∃ u : Cpx, cpxConj u = u ∧
      Cpx.add v (Cpx.mul (cpxConj v) (⟨0, 1⟩ : Cpx)) =
        Cpx.mul (Cpx.add Cpx.one (⟨0, 1⟩ : Cpx)) u := by
  rcases v with ⟨x, y⟩
  refine ⟨(⟨x + y, 0⟩ : Cpx), ?_, ?_⟩
  · apply Cpx.ext <;> dsimp [cpxConj]
  · apply Cpx.ext <;> dsimp [Cpx.add, Cpx.mul, Cpx.one, cpxConj] <;> omega

theorem rootedBase_hasPlusFactor : HasPlusFactor rootedBaseConj := by
  intro v R q
  have hq : q = (⟨0, 1⟩ : Cpx) := by
    dsimp [q, R, rootedBaseConj, rootedBase, cpxCRing, ringPow]
    rfl
  have hv : ∀ u : Cpx, cpxConj u = u ∧
      Cpx.add v (Cpx.mul (cpxConj v) (⟨0, 1⟩ : Cpx)) =
        Cpx.mul (Cpx.add Cpx.one (⟨0, 1⟩ : Cpx)) u →
      ∃ u : R.R, rootedBaseConj.conj u = u ∧
        R.add v (R.mul (rootedBaseConj.conj v) q) =
          R.mul (R.add R.one q) u := by
    intro u hu
    refine ⟨u, ?_, ?_⟩
    · change cpxConj u = u
      exact hu.1
    · rw [hq]
      change Cpx.add v (Cpx.mul (cpxConj v) (⟨0, 1⟩ : Cpx)) =
        Cpx.mul (Cpx.add Cpx.one (⟨0, 1⟩ : Cpx)) u
      exact hu.2
  rcases rootedBase_plus_factor v with ⟨u, hu1, hu2⟩
  exact hv u ⟨hu1, hu2⟩



theorem towerAQ_eq_neg_one (b : RootedConj) :
    let R := b.rc.ring
    let a := b.rc.root
    let q := ringPow R a (b.rc.n - 1)
    R.mul a q = R.neg R.one := by
  intro R a q
  have hn := b.hn
  have h1 : ringPow R a 1 = a := ringPow_one_eq R a
  have hm := ringPow_mul_same R a 1 (b.rc.n - 1)
  have hexp : 1 + (b.rc.n - 1) = b.rc.n := by omega
  rw [hexp, h1] at hm
  dsimp [q]
  rw [← hm]
  exact b.rc.hroot

theorem towerQ_extend_eq (b : RootedConj) :
    let R := b.rc.ring
    let a := b.rc.root
    let q := ringPow R a (b.rc.n - 1)
    ringPow (quadCRing R a) (qRoot R a) (2 * b.rc.n - 1) =
      (⟨R.zero, q⟩ : QuadExt R a) := by
  intro R a q
  have hn := b.hn
  have hodd := ringPow_quad_root_odd R a (b.rc.n - 1)
  have harg : 2 * b.rc.n - 1 = 2 * (b.rc.n - 1) + 1 := by omega
  rw [harg, hodd]

theorem towerQ_extend (b : RootedConj) :
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    let R' := (extendRootedConj b).rc.ring
    ringPow R' (extendRootedConj b).rc.root
        ((extendRootedConj b).rc.n - 1) =
      (⟨R.zero, q⟩ : QuadExt R b.rc.root) := by
  intro R q R'
  dsimp [R', extendRootedConj, extendRooted]
  exact towerQ_extend_eq b

theorem ext_twisted_coords (b : RootedConj) (v : QuadExt b.rc.ring b.rc.root)
    (hv : v = (extendRootedConj b).rc.ring.neg
      ((extendRootedConj b).rc.ring.mul
        ((extendRootedConj b).conj v)
        (ringPow (extendRootedConj b).rc.ring (extendRootedConj b).rc.root
          ((extendRootedConj b).rc.n - 1)))) :
    let R := b.rc.ring
    let a := b.rc.root
    let q := ringPow R a (b.rc.n - 1)
    v.re = b.conj (R.mul v.im a) ∧ v.im = R.neg (R.mul (b.conj v.re) q) := by
  intro R a q
  rw [towerQ_extend b] at hv
  rcases v with ⟨X, Y⟩
  have hre := congrArg QuadExt.re hv
  have him := congrArg QuadExt.im hv
  dsimp [extendRootedConj, extendRooted, extConj, quadCRing, QuadExt.neg,
    QuadExt.mul] at hre him
  constructor
  · -- simplify hre
    -- hre : X = neg (add (mul (conj X) 0) (mul a (mul (neg (mul (conj Y) q)) q)))
    have h1 : R.mul (b.conj X) R.zero = R.zero := R.mul_zero _
    have h2 : R.add R.zero (R.mul a (R.mul (R.neg (R.mul (b.conj Y) q)) q)) =
        R.mul a (R.mul (R.neg (R.mul (b.conj Y) q)) q) := CRing.zero_add R _
    rw [h1, h2] at hre
    -- now use a q2 = conj a
    have hq2 : R.mul a (R.mul q q) = b.conj a := root_eq_conj_a_q_q b
    have hneg : R.mul a (R.mul (R.neg (R.mul (b.conj Y) q)) q) =
        R.neg (R.mul a (R.mul (R.mul (b.conj Y) q) q)) := by
      grind [R.mul_assoc, R.mul_comm, CRing.mul_left_comm R,
        CRing.neg_mul R, cring_mul_neg_left R]
    rw [hneg] at hre
    have hrevneg : R.neg (R.neg (R.mul a (R.mul (R.mul (b.conj Y) q) q))) =
        R.mul a (R.mul (R.mul (b.conj Y) q) q) := cring_neg_neg R _
    rw [hrevneg] at hre
    -- rearrange to conj(Y*a)
    have hconjY : b.conj (R.mul Y a) = R.mul (b.conj Y) (b.conj a) := b.isConj.conj_mul Y a
    rw [hconjY]
    have hma : R.mul a (R.mul (R.mul (b.conj Y) q) q) =
        R.mul (b.conj Y) (R.mul a (R.mul q q)) := by
      grind [R.mul_assoc, R.mul_comm, CRing.mul_left_comm R]
    rw [hma, hq2] at hre
    exact hre
  · -- im equation
    have h1 : R.mul (b.conj X) q = R.mul (b.conj X) q := rfl
    -- simplify him
    dsimp [CRing.zero_mul]
    grind [R.add_zero, R.zero_add, R.mul_zero, CRing.zero_mul R,
      CRing.neg_mul R, cring_mul_neg_left R, cring_neg_neg R, cring_neg_neg R]



theorem cring_add_neg_eq_of_add_eq (r : CRing) {x a u b : r.R}
    (h : r.add x a = r.add u b) :
    r.add (r.neg a) b = r.add x (r.neg u) := by
  have h1 := congrArg (fun t => r.add t (r.neg a)) h
  have hL : r.add (r.add x a) (r.neg a) = x := by
    rw [r.add_assoc]
    have : r.add a (r.neg a) = r.zero := r.add_neg a
    rw [this, r.add_zero]
  rw [hL] at h1
  rw [r.add_assoc, r.add_comm b (r.neg a)] at h1
  have h4 := congrArg (fun t => r.add (r.neg u) t) h1
  have hL2 : r.add (r.neg u) (r.add u (r.add (r.neg a) b)) =
      r.add (r.neg a) b := by
    rw [← r.add_assoc]
    have hc : r.add (r.neg u) u = r.zero := by
      rw [r.add_comm, r.add_neg]
    rw [hc, CRing.zero_add r]
  rw [hL2] at h4
  rw [r.add_comm] at h4
  exact h4.symm

theorem cring_add_sub_eq_neg_of_add_eq (r : CRing) {x a u b : r.R}
    (h : r.add x a = r.add u b) :
    r.add (r.add x (r.neg u)) (r.neg b) = r.neg a := by
  have hp := cring_add_neg_eq_of_add_eq r h
  calc
    r.add (r.add x (r.neg u)) (r.neg b) =
        r.add (r.add (r.neg a) b) (r.neg b) := by rw [hp]
    _ = r.add (r.neg a) (r.add b (r.neg b)) := by rw [r.add_assoc]
    _ = r.add (r.neg a) r.zero := by rw [r.add_neg]
    _ = r.neg a := r.add_zero _

theorem extend_hasTwistedFactor (b : RootedConj) (hplus : HasPlusFactor b) :
    HasTwistedFactor (extendRootedConj b) := by
  intro v R' q' hv
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  change QuadExt R a at v
  have hcoords := ext_twisted_coords b v hv
  rcases v with ⟨X, Y⟩
  have hv_re : X = b.conj (R.mul Y a) := hcoords.1
  have hv_im : Y = R.neg (R.mul (b.conj X) q) := hcoords.2
  have hq' : q' = (⟨R.zero, q⟩ : QuadExt R a) := by
    dsimp [q', R', extendRootedConj, extendRooted]
    exact towerQ_extend_eq b
  have hplus' := hplus X
  rcases hplus' with ⟨u, huf, hue⟩
  let z := R.add X (R.neg u)
  refine ⟨(⟨u, z⟩ : QuadExt R a), ?_, ?_⟩
  · apply QuadExt.ext
    · change b.conj u = u
      exact huf
    · change R.neg (R.mul (b.conj z) q) = z
      have hcz : b.conj z = R.add (b.conj X) (R.neg u) := by
        dsimp [z]
        rw [b.isConj.conj_add, b.isConj.conj_neg, huf]
      rw [hcz]
      have hmul1 : R.mul (R.add (b.conj X) (R.neg u)) q =
          R.add (R.mul (b.conj X) q) (R.neg (R.mul u q)) := by
        rw [cring_add_mul R, cring_mul_neg_left R]
      rw [hmul1, CRing.neg_add R, cring_neg_neg R]
      have hue' : R.add X (R.mul (b.conj X) q) =
          R.add u (R.mul q u) := by
        have hh : R.mul (R.add R.one q) u = R.add X (R.mul (b.conj X) q) := hue.symm
        rw [← hh, cring_add_mul R, CRing.one_mul R]
      dsimp [z]
      have hue'' : R.add X (R.mul (b.conj X) q) =
          R.add u (R.mul u q) := by
        rw [hue', R.mul_comm q u]
      exact cring_add_neg_eq_of_add_eq R hue''
  · rw [hq']
    change (⟨X, Y⟩ : QuadExt R a) = QuadExt.mul
      (QuadExt.add (QuadExt.one (r := R) (a := a))
        (QuadExt.neg (⟨R.zero, q⟩ : QuadExt R a)))
      (⟨u, z⟩ : QuadExt R a)
    apply QuadExt.ext
    · dsimp [QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.one]
      rw [CRing.zero_add R, CRing.neg_zero R, R.add_zero, CRing.one_mul R]
      have haq : R.mul a q = R.neg R.one := towerAQ_eq_neg_one b
      dsimp [z]
      have hmulA : ∀ y : R.R,
          R.mul a (R.mul (R.neg q) y) = y := by
        intro y
        rw [cring_mul_neg_left R q y, CRing.neg_mul R a]
        rw [← R.mul_assoc, haq, cring_mul_neg_left R R.one y,
          cring_neg_neg R, CRing.one_mul R]
      rw [hmulA]
      rw [← R.add_assoc, R.add_comm u X, R.add_assoc, R.add_neg u, R.add_zero]
    · dsimp [QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.one]
      rw [CRing.zero_add R, CRing.neg_zero R, R.add_zero, CRing.one_mul R]
      rw [hv_im]
      have hue' : R.add X (R.mul (b.conj X) q) =
          R.add u (R.mul q u) := by
        have hh : R.mul (R.add R.one q) u = R.add X (R.mul (b.conj X) q) := hue.symm
        rw [← hh, cring_add_mul R, CRing.one_mul R]
      dsimp [z]
      rw [cring_mul_neg_left R q u]
      exact (cring_add_sub_eq_neg_of_add_eq R hue').symm


theorem conj_root_eq_neg_q (b : RootedConj) :
    let R := b.rc.ring
    let a := b.rc.root
    let q := ringPow R a (b.rc.n - 1)
    b.conj a = R.neg q := by
  intro R a q
  have h := root_eq_conj_a_q_q b
  have h' : R.mul a (R.mul q q) = b.conj a := h
  have haq : R.mul a q = R.neg R.one := towerAQ_eq_neg_one b
  have h1 : R.mul a (R.mul q q) = R.neg q := by
    rw [← R.mul_assoc, haq, cring_mul_neg_left R R.one q, CRing.one_mul R]
  rw [← h']
  exact h1

theorem cring_eq_neg_of_add_eq_zero (r : CRing) {x y : r.R}
    (h : r.add x y = r.zero) : x = r.neg y := by
  calc
    x = r.add x r.zero := (r.add_zero x).symm
    _ = r.add x (r.add y (r.neg y)) := by rw [r.add_neg]
    _ = r.add (r.add x y) (r.neg y) := by rw [r.add_assoc]
    _ = r.add r.zero (r.neg y) := by rw [h]
    _ = r.neg y := CRing.zero_add r _


theorem cring_add_cancel_left (r : CRing) (p q z : r.R) :
    r.add (r.add p q) (r.add (r.neg p) z) = r.add q z := by
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.add_neg, r.add_zero, CRing.zero_add r]

theorem cring_add_cancel_left2 (r : CRing) (p q s z : r.R) :
    r.add (r.add p q) (r.add s (r.add (r.neg p) z)) =
      r.add q (r.add s z) := by
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.add_neg, r.add_zero, CRing.zero_add r]

theorem cring_add_cancel_head (r : CRing) (p s z : r.R) :
    r.add p (r.add s (r.add (r.neg p) z)) = r.add s z := by
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.add_neg, r.add_zero, CRing.zero_add r]

theorem cring_sum_sub_eq_zero (r : CRing) {U Uq X a Y b : r.R}
    (h : r.add U Uq = r.add (r.add X a) (r.add Y b)) :
    r.add (r.add (r.add U (r.neg X)) (r.neg b))
      (r.add (r.add Uq (r.neg a)) (r.neg Y)) = r.zero := by
  have hL : r.add (r.add (r.add U (r.neg X)) (r.neg b))
      (r.add (r.add Uq (r.neg a)) (r.neg Y)) =
      r.add (r.add U Uq)
        (r.add (r.neg X) (r.add (r.neg a) (r.add (r.neg Y) (r.neg b)))) := by
    grind [r.add_assoc, r.add_comm, CRing.add_left_comm r]
  rw [hL, h, r.add_assoc]
  rw [cring_add_cancel_left2 r X a (r.add Y b)
    (r.add (r.neg a) (r.add (r.neg Y) (r.neg b)))]
  rw [cring_add_cancel_head r a (r.add Y b)
    (r.add (r.neg Y) (r.neg b))]
  rw [cring_add_cancel_left r Y b (r.neg b)]
  exact r.add_neg b


theorem cring_add_cancel_perm (r : CRing) (p s z : r.R) :
    r.add p (r.add (r.add (r.neg p) s) z) = r.add s z := by
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.add_neg, r.add_zero, CRing.zero_add r]

theorem cring_add_cancel_mid (r : CRing) (p s z : r.R) :
    r.add (r.add (r.add (r.neg p) s) z) p = r.add s z := by
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.add_neg, r.add_zero, CRing.zero_add r]

theorem cring_sub_add_eq (r : CRing) {U Uq X a Y b : r.R}
    (h : r.add U Uq = r.add (r.add X a) (r.add Y b)) :
    r.add (r.add (r.add U (r.neg X)) (r.neg b)) Uq = r.add Y a := by
  have z := cring_sum_sub_eq_zero r h
  have hV := cring_eq_neg_of_add_eq_zero r z
  rw [hV]
  have hnegW : r.neg (r.add (r.add Uq (r.neg a)) (r.neg Y)) =
      r.add (r.add (r.neg Uq) a) Y := by
    rw [CRing.neg_add r, CRing.neg_add r, cring_neg_neg r, cring_neg_neg r]
  rw [hnegW, cring_add_cancel_mid r Uq a Y, r.add_comm a Y]

theorem extend_hasPlusFactor (b : RootedConj) (hplus : HasPlusFactor b) :
    HasPlusFactor (extendRootedConj b) := by
  intro v R' q'
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  change QuadExt R a at v
  rcases v with ⟨X, Y⟩
  have hq' : q' = (⟨R.zero, q⟩ : QuadExt R a) := by
    dsimp [q', R', extendRootedConj, extendRooted]
    exact towerQ_extend_eq b
  have hX := hplus X
  rcases hX with ⟨U1, hU1f, hU1e⟩
  have hY := hplus Y
  rcases hY with ⟨U2, hU2f, hU2e⟩
  let U := R.add U1 U2
  let V := R.add (R.add U (R.neg X)) (b.conj (R.mul Y a))
  have hUf : b.conj U = U := by
    dsimp [U]
    rw [b.isConj.conj_add, hU1f, hU2f]
  have hconj_a : b.conj a = R.neg q := conj_root_eq_neg_q b
  have hYconj : b.conj (R.mul Y a) = R.neg (R.mul (b.conj Y) q) := by
    rw [b.isConj.conj_mul, hconj_a, CRing.neg_mul R]
  have hUsum : R.mul (R.add R.one q) U =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    dsimp [U]
    rw [R.mul_add, ← hU1e, ← hU2e]
  have hUexpand : R.add U (R.mul q U) =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    have h := hUsum
    rw [cring_add_mul R, CRing.one_mul R] at h
    exact h
  have hUexpandR : R.add U (R.mul U q) =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    rw [← hUexpand, R.mul_comm q U]
  have hVtw : V = R.neg (R.mul (b.conj V) q) := by
    have hVconj : b.conj V =
        R.add (R.add U (R.neg (b.conj X))) (R.mul Y a) := by
      dsimp [V]
      rw [b.isConj.conj_add, b.isConj.conj_add, b.isConj.conj_neg,
        hUf, b.isConj.conj_conj]
    have hVq : R.mul (b.conj V) q =
        R.add (R.add (R.mul U q) (R.neg (R.mul (b.conj X) q)))
          (R.mul (R.mul Y a) q) := by
      rw [hVconj, cring_add_mul R, cring_add_mul R,
        cring_mul_neg_left R (b.conj X) q]
    have hYaq : R.mul (R.mul Y a) q = R.neg Y := by
      rw [R.mul_assoc, towerAQ_eq_neg_one b, CRing.neg_mul R, R.mul_one]
    have hzero : R.add V (R.mul (b.conj V) q) = R.zero := by
      rw [hVq]
      dsimp [V]
      rw [hYconj, hYaq]
      exact cring_sum_sub_eq_zero R hUexpandR
    exact cring_eq_neg_of_add_eq_zero R hzero
  have hq2 : R.mul a (R.mul q q) = R.neg q := by
    have hroot : R.mul a (R.mul q q) = b.conj a := root_eq_conj_a_q_q b
    rw [hroot, hconj_a]
  have hterm : R.mul a (R.mul (R.neg (R.mul (b.conj Y) q)) q) =
      R.mul (b.conj Y) q := by
    rw [cring_mul_neg_left R (R.mul (b.conj Y) q) q, CRing.neg_mul R a]
    have hinner : R.mul a (R.mul (R.mul (b.conj Y) q) q) =
        R.neg (R.mul (b.conj Y) q) := by
      rw [R.mul_assoc (b.conj Y) q q, ← R.mul_assoc a (b.conj Y) (R.mul q q),
        R.mul_comm a (b.conj Y), R.mul_assoc (b.conj Y) a (R.mul q q),
        hq2, CRing.neg_mul R (b.conj Y) q]
    rw [hinner, cring_neg_neg R]
  have hVeq : V = R.add (R.add U (R.neg X)) (R.neg (R.mul (b.conj Y) q)) := by
    dsimp [V]
    rw [hYconj]
  refine ⟨(⟨U, V⟩ : QuadExt R a), ?_, ?_⟩
  · change (extendRootedConj b).conj (⟨U, V⟩ : QuadExt R a) =
      ⟨U, V⟩
    apply QuadExt.ext
    · change b.conj U = U
      exact hUf
    · change R.neg (R.mul (b.conj V) q) = V
      exact hVtw.symm
  · rw [hq']
    change QuadExt.add (⟨X, Y⟩ : QuadExt R a)
      (QuadExt.mul ((extendRootedConj b).conj (⟨X, Y⟩ : QuadExt R a))
        (⟨R.zero, q⟩ : QuadExt R a)) =
      QuadExt.mul
        (QuadExt.add (QuadExt.one (r := R) (a := a))
          (⟨R.zero, q⟩ : QuadExt R a))
        (⟨U, V⟩ : QuadExt R a)
    apply QuadExt.ext
    · dsimp [extendRootedConj, extendRooted, extConj, quadCRing,
        QuadExt.add, QuadExt.mul, QuadExt.neg, QuadExt.one]
      rw [R.mul_zero, CRing.zero_add R]
      rw [R.add_zero, CRing.zero_add R, CRing.one_mul R]
      rw [hterm]
      rw [← R.mul_assoc a q V, towerAQ_eq_neg_one b,
        cring_mul_neg_left R R.one V, CRing.one_mul R]
      rw [hVeq]
      rw [CRing.neg_add R, CRing.neg_add R, cring_neg_neg R, cring_neg_neg R]
      exact (cring_add_cancel_perm R U X (R.mul (b.conj Y) q)).symm
    · dsimp [extendRootedConj, extendRooted, extConj, quadCRing,
        QuadExt.add, QuadExt.mul, QuadExt.neg, QuadExt.one]
      rw [R.mul_zero, CRing.zero_add R]
      rw [R.add_zero, R.add_zero, CRing.one_mul R]
      rw [hVeq, R.mul_comm q U]
      exact (cring_sub_add_eq R hUexpandR).symm


def HasTowerFactors (b : RootedConj) : Prop :=
  HasTwistedFactor b ∧ HasPlusFactor b

theorem rootedBase_hasTowerFactors :
    HasTowerFactors rootedBaseConj :=
  ⟨rootedBase_hasFactor, rootedBase_hasPlusFactor⟩

theorem extend_hasTowerFactors (b : RootedConj) (h : HasTowerFactors b) :
    HasTowerFactors (extendRootedConj b) :=
  ⟨extend_hasTwistedFactor b h.2, extend_hasPlusFactor b h.2⟩

theorem iterateExtConj_hasTowerFactors (n : Nat) (b : RootedConj)
    (h : HasTowerFactors b) :
    HasTowerFactors (iterateExtConj n b) := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
      dsimp [iterateExtConj]
      exact ih (extendRootedConj b) (extend_hasTowerFactors b h)

theorem rooted512Conj_hasTowerFactors : HasTowerFactors rooted512Conj :=
  iterateExtConj_hasTowerFactors 8 rootedBaseConj rootedBase_hasTowerFactors

theorem rooted1024Conj_hasTowerFactors : HasTowerFactors rooted1024Conj :=
  iterateExtConj_hasTowerFactors 9 rootedBaseConj rootedBase_hasTowerFactors

end FixedPoint
