import FixedPoint.OrderedQuadQ2
import FixedPoint.CyclotomicConj
namespace FixedPoint

def ratLinearOrderedField : LinearOrderedField where
  toOrderedField := ratOrderedField
  le_antisymm := fun h1 h2 => Rat.le_antisymm h1 h2

theorem ofInt_two_eq_add (r : CRing) :
    r.ofInt 2 = r.add r.one r.one := by
  have h := r.ofInt_add 1 1
  have h2 : (1 : Int) + 1 = 2 := by decide
  rw [h2] at h
  rw [h, r.ofInt_one]

theorem ofInt_four_eq_add_two (r : CRing) :
    r.ofInt 4 = r.add (r.ofInt 2) (r.ofInt 2) := by
  have h := r.ofInt_add 2 2
  have h4 : (2 : Int) + 2 = 4 := by decide
  rw [h4] at h
  exact h

theorem mul_two_two (r : CRing) :
    r.mul (r.ofInt 2) (r.ofInt 2) =
      r.add (r.ofInt 2) (r.ofInt 2) := by
  rw [ofInt_two_eq_add r, cring_add_mul r]
  simp only [CRing.one_mul r]

theorem rat_two_pos :
    LinearOrderedField.lt ratLinearOrderedField
      ratLinearOrderedField.ring.zero
      (ratLinearOrderedField.ring.ofInt 2) := by
  constructor
  · have h := ratOrderedField.ofInt_le_ofInt (0 : Int) 2 (by decide)
    simpa [ratLinearOrderedField, ratOrderedField, ratCRing] using h
  · intro h
    have h' : ratCRing.ofInt 2 = ratCRing.ofInt 0 := by
      simpa [ratLinearOrderedField, ratOrderedField, ratCRing] using h.symm
    have hi := ratOrderedField.ofInt_inj 2 0 h'
    omega

structure TowerFieldState where
  F : LinearOrderedField
  s : F.ring.R
  s_nonneg : F.le F.ring.zero s
  s_lt_two : LinearOrderedField.lt F s (F.ring.ofInt 2)
  plus_nonsquare : ∀ t : F.ring.R,
    F.ring.mul t t ≠ F.ring.add (F.ring.ofInt 2) s
  minus_nonsquare : ∀ t : F.ring.R,
    F.ring.mul t t ≠
      F.ring.add (F.ring.ofInt 2) (F.ring.neg s)

def ratTowerState : TowerFieldState where
  F := ratLinearOrderedField
  s := ratLinearOrderedField.ring.zero
  s_nonneg := ratLinearOrderedField.le_refl _
  s_lt_two := by
    have h2 := rat_two_pos
    have hzero : ratLinearOrderedField.ring.zero =
        ratLinearOrderedField.ring.add
          ratLinearOrderedField.ring.zero
          ratLinearOrderedField.ring.zero :=
      (ratLinearOrderedField.ring.add_zero _).symm
    -- s=0, need 0 < ofInt2 already h2 after unfolding s
    simpa using h2
  plus_nonsquare := by
    intro t h
    change Rat at t
    have ht : t * t = 2 := by
      simpa [ratLinearOrderedField, ratOrderedField, ratCRing, Rat.add_zero] using h
    exact rat_sqrt2_irrational t ht
  minus_nonsquare := by
    intro t h
    change Rat at t
    have ht : t * t = 2 := by
      simpa [ratLinearOrderedField, ratOrderedField, ratCRing, Rat.add_zero] using h
    exact rat_sqrt2_irrational t ht


theorem lf_two_pos (F : LinearOrderedField) :
    LinearOrderedField.lt F F.ring.zero (F.ring.ofInt 2) := by
  have h1 := LinearOrderedField.zero_lt_one F
  have h2 := F.add_lt_add h1 h1
  rw [F.ring.add_zero, ← ofInt_two_eq_add F.ring] at h2
  exact h2

theorem norm_two_minus
    (F : LinearOrderedField) (s : F.ring.R) :
    let two := F.ring.ofInt 2
    let a := F.ring.add two s
    QuadOFG.norm (F := F) (a := a)
      (⟨two, F.ring.neg F.ring.one⟩ : QuadExt F.ring a) =
      F.ring.add two (F.ring.neg s) := by
  intro two a
  have h22 : F.ring.mul two two = F.ring.add two two := mul_two_two F.ring
  have hmm : F.ring.mul (F.ring.neg F.ring.one) (F.ring.neg F.ring.one) =
      F.ring.one := by
    rw [cring_neg_mul_neg F.ring F.ring.one F.ring.one, CRing.one_mul F.ring]
  dsimp [QuadOFG.norm, a]
  rw [h22, hmm, F.ring.mul_one]
  have hneg : F.ring.neg (F.ring.add two s) =
      F.ring.add (F.ring.neg two) (F.ring.neg s) := CRing.neg_add F.ring two s
  rw [hneg]
  grind [F.ring.add_assoc, F.ring.add_comm, CRing.add_left_comm F.ring,
    F.ring.add_neg, F.ring.add_zero]

theorem norm_two_plus
    (F : LinearOrderedField) (s : F.ring.R) :
    let two := F.ring.ofInt 2
    let a := F.ring.add two s
    QuadOFG.norm (F := F) (a := a)
      (⟨two, F.ring.one⟩ : QuadExt F.ring a) =
      F.ring.add two (F.ring.neg s) := by
  intro two a
  have h22 : F.ring.mul two two = F.ring.add two two := mul_two_two F.ring
  have hmm : F.ring.mul F.ring.one F.ring.one = F.ring.one := by
    rw [CRing.one_mul F.ring]
  dsimp [QuadOFG.norm, a]
  rw [h22, hmm, F.ring.mul_one]
  have hneg : F.ring.neg (F.ring.add two s) =
      F.ring.add (F.ring.neg two) (F.ring.neg s) := CRing.neg_add F.ring two s
  rw [hneg]
  grind [F.ring.add_assoc, F.ring.add_comm, CRing.add_left_comm F.ring,
    F.ring.add_neg, F.ring.add_zero]

def towerFieldStep (T : TowerFieldState) : TowerFieldState := by
  let F := T.F
  let s := T.s
  let two := F.ring.ofInt 2
  let a := F.ring.add two s
  have htwo_pos : LinearOrderedField.lt F F.ring.zero two := lf_two_pos F
  have ha_pos : LinearOrderedField.lt F F.ring.zero a := by
    have h := F.add_lt_le_add htwo_pos T.s_nonneg
    rw [F.ring.add_zero] at h
    exact h
  have ha_nonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a := T.plus_nonsquare
  let Fnew := QuadOFG.linearOrderedFieldAuto (F := F) (a := a) ha_pos ha_nonsq
  let snew : Fnew.ring.R := (⟨F.ring.zero, F.ring.one⟩ : QuadExt F.ring a)
  refine {
    F := Fnew
    s := snew
    s_nonneg := ?_
    s_lt_two := ?_
    plus_nonsquare := ?_
    minus_nonsquare := ?_
  }
  · change QuadOFG.le (QuadExt.zero : QuadExt F.ring a) snew
    have hnn : QuadOFG.nonneg (F := F) (a := a) snew := by
      apply QuadOFG.nonneg_mk_first
      · change F.le F.ring.zero F.ring.one
        exact F.zero_le_one
      · left
        exact F.le_refl F.ring.zero
    have he : QuadExt.add snew (QuadExt.neg (QuadExt.zero : QuadExt F.ring a)) = snew := by
      apply QuadExt.ext <;> dsimp [snew, QuadExt.add, QuadExt.neg, QuadExt.zero]
      · rw [CRing.neg_zero F.ring, CRing.zero_add F.ring]
      · rw [CRing.neg_zero F.ring, F.ring.add_zero]
    change QuadOFG.nonneg (QuadExt.add snew (QuadExt.neg (QuadExt.zero : QuadExt F.ring a)))
    rw [he]
    exact hnn
  · constructor
    · -- le snew two
      change QuadOFG.le snew
        (QuadExt.ofInt (r := F.ring) (a := a) 2)
      have hxeq : QuadExt.add
          (QuadExt.ofInt (r := F.ring) (a := a) 2)
          (QuadExt.neg snew) =
          (⟨two, F.ring.neg F.ring.one⟩ : QuadExt F.ring a) := by
        apply QuadExt.ext <;> dsimp [snew, QuadExt.ofInt, QuadExt.add, QuadExt.neg,
          QuadExt.zero, two] <;>
          grind [F.ring.add_zero, CRing.neg_zero F.ring, CRing.zero_add F.ring]
      change QuadOFG.nonneg
        (QuadExt.add (QuadExt.ofInt (r := F.ring) (a := a) 2)
          (QuadExt.neg snew))
      rw [hxeq]
      apply (QuadOFG.nonneg_iff_sign ha_pos ha_nonsq _).mpr
      left
      constructor
      · rw [norm_two_minus F s]
        have hlt0 := F.add_lt_add_right (c := F.ring.neg s) T.s_lt_two
        change LinearOrderedField.lt F
          (F.ring.add s (F.ring.neg s))
          (F.ring.add (F.ring.ofInt 2) (F.ring.neg s)) at hlt0
        rw [F.ring.add_neg] at hlt0
        exact hlt0
      · change LinearOrderedField.lt F F.ring.zero two
        exact htwo_pos
    · intro hEq
      have him := congrArg QuadExt.im hEq
      dsimp [snew, QuadExt.ofInt, QuadExt.zero] at him
      exact F.zero_ne_one him.symm
  · intro t h
    have hx : QuadExt.add (QuadExt.ofInt (r := F.ring) (a := a) 2) snew =
        (⟨two, F.ring.one⟩ : QuadExt F.ring a) := by
      apply QuadExt.ext <;> dsimp [snew, QuadExt.ofInt, QuadExt.add, QuadExt.zero, two] <;>
        grind [F.ring.add_zero, CRing.zero_add F.ring]
    change QuadExt.mul t t =
      QuadExt.add (QuadExt.ofInt (r := F.ring) (a := a) 2) snew at h
    rw [hx] at h
    have hn := congrArg (QuadOFG.norm (F := F) (a := a)) h
    have hmul := QuadOFG.norm_mul_generic (F := F) (a := a) (x := t) (y := t)
    have hEq : F.ring.mul (QuadOFG.norm (F := F) (a := a) t)
        (QuadOFG.norm (F := F) (a := a) t) =
        QuadOFG.norm (F := F) (a := a)
          (⟨two, F.ring.one⟩ : QuadExt F.ring a) :=
      hmul.symm.trans hn
    rw [norm_two_plus F s] at hEq
    exact T.minus_nonsquare (QuadOFG.norm (F := F) (a := a) t) hEq
  · intro t h
    have hx : QuadExt.add (QuadExt.ofInt (r := F.ring) (a := a) 2)
        (QuadExt.neg snew) =
        (⟨two, F.ring.neg F.ring.one⟩ : QuadExt F.ring a) := by
      apply QuadExt.ext <;> dsimp [snew, QuadExt.ofInt, QuadExt.add, QuadExt.neg,
        QuadExt.zero, two] <;>
        grind [F.ring.add_zero, CRing.neg_zero F.ring, CRing.zero_add F.ring]
    change QuadExt.mul t t =
      QuadExt.add (QuadExt.ofInt (r := F.ring) (a := a) 2)
        (QuadExt.neg snew) at h
    rw [hx] at h
    have hn := congrArg (QuadOFG.norm (F := F) (a := a)) h
    have hmul := QuadOFG.norm_mul_generic (F := F) (a := a) (x := t) (y := t)
    have hEq : F.ring.mul (QuadOFG.norm (F := F) (a := a) t)
        (QuadOFG.norm (F := F) (a := a) t) =
        QuadOFG.norm (F := F) (a := a)
          (⟨two, F.ring.neg F.ring.one⟩ : QuadExt F.ring a) :=
      hmul.symm.trans hn
    rw [norm_two_minus F s] at hEq
    exact T.minus_nonsquare (QuadOFG.norm (F := F) (a := a) t) hEq

def towerFieldStateIterate : Nat → TowerFieldState
  | 0 => ratTowerState
  | n + 1 => towerFieldStep (towerFieldStateIterate n)

theorem towerFieldStateIterate_succ (n : Nat) :
    towerFieldStateIterate (n + 1) =
      towerFieldStep (towerFieldStateIterate n) := rfl

end FixedPoint
