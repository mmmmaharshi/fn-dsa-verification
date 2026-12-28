/-
  FixedPoint/OrderedQuadField.lean

  Generic ordered quadratic field extension.  Given a linearly ordered
  field F and a positive nonsquare a in F, the extension F[sqrt(a)] is
  ordered by the sign of the norm x^2 - a y^2 together with the sign of
  x or y.  The construction is stated for LinearOrderedField, which is
  OrderedField plus antisymmetry of the order.
-/

import FixedPoint.RatSqrt2Closure

namespace FixedPoint

structure LinearOrderedField extends OrderedField where
  le_antisymm : ∀ {a b : ring.R}, le a b → le b a → a = b

def q2LinearOrderedField : LinearOrderedField where
  toOrderedField := q2OrderedField
  le_antisymm := fun h1 h2 => q2Le_antisymm h1 h2

namespace LinearOrderedField

variable (F : LinearOrderedField)

def lt (a b : F.ring.R) : Prop := F.le a b ∧ a ≠ b

theorem le_of_lt {a b : F.ring.R} (h : lt F a b) : F.le a b := h.1

theorem ne_of_lt {a b : F.ring.R} (h : lt F a b) : a ≠ b := h.2

theorem lt_irrefl (a : F.ring.R) : ¬ lt F a a := by
  intro h
  exact h.2 rfl

theorem not_le_of_gt {a b : F.ring.R} (h : lt F a b) : ¬ F.le b a := by
  intro hba
  exact h.2 (F.le_antisymm h.1 hba)

theorem lt_of_not_ge {a b : F.ring.R} (h : ¬ F.le b a) : lt F a b := by
  rcases F.le_total a b with hab | hba
  · refine ⟨hab, ?_⟩
    intro heq
    subst heq
    exact h (F.le_refl a)
  · exact False.elim (h hba)

theorem lt_trans {a b c : F.ring.R} (h1 : lt F a b) (h2 : lt F b c) : lt F a c := by
  refine ⟨F.le_trans h1.1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (F.le_antisymm h2.1 h1.1)

theorem le_lt_trans {a b c : F.ring.R} (h1 : F.le a b) (h2 : lt F b c) : lt F a c := by
  refine ⟨F.le_trans h1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (F.le_antisymm h2.1 h1)

theorem lt_le_trans {a b c : F.ring.R} (h1 : lt F a b) (h2 : F.le b c) : lt F a c := by
  refine ⟨F.le_trans h1.1 h2, ?_⟩
  intro heq
  subst heq
  exact h1.2 (F.le_antisymm h1.1 h2)


theorem zero_ne_one : F.ring.zero ≠ F.ring.one := by
  intro h
  have h' : F.ring.ofInt 0 = F.ring.ofInt 1 := by
    rw [F.ring.ofInt_zero, F.ring.ofInt_one]
    exact h
  have := F.ofInt_inj 0 1 h'
  omega

theorem zero_lt_one : lt F F.ring.zero F.ring.one :=
  ⟨F.zero_le_one, zero_ne_one F⟩

theorem add_le_add_right {a b c : F.ring.R} (h : F.le a b) :
    F.le (F.ring.add a c) (F.ring.add b c) :=
  F.add_le_add h (F.le_refl c)

theorem add_le_add_left {a b c : F.ring.R} (h : F.le a b) :
    F.le (F.ring.add c a) (F.ring.add c b) :=
  F.add_le_add (F.le_refl c) h

theorem le_add_of_nonneg_right {a b : F.ring.R} (hb : F.le F.ring.zero b) :
    F.le a (F.ring.add a b) := by
  have h := F.add_le_add (F.le_refl a) hb
  rwa [F.ring.add_zero a] at h

theorem le_add_of_nonneg_left {a b : F.ring.R} (ha : F.le F.ring.zero a) :
    F.le b (F.ring.add a b) := by
  have h := F.add_le_add ha (F.le_refl b)
  rwa [CRing.zero_add F.ring] at h

theorem neg_le_neg {a b : F.ring.R} (h : F.le a b) :
    F.le (F.ring.neg b) (F.ring.neg a) := by
  have h1 : F.le F.ring.zero (F.ring.add b (F.ring.neg a)) := by
    have h' := F.add_le_add h (F.le_refl (F.ring.neg a))
    rwa [F.ring.add_neg a] at h'
  have h2 := F.add_le_add (F.le_refl (F.ring.neg b)) h1
  have e1 : F.ring.add (F.ring.neg b) F.ring.zero = F.ring.neg b :=
    F.ring.add_zero _
  have e2 : F.ring.add (F.ring.neg b) (F.ring.add b (F.ring.neg a)) =
      F.ring.neg a := by
    rw [← F.ring.add_assoc, F.ring.add_comm (F.ring.neg b) b,
      F.ring.add_neg, CRing.zero_add]
  rwa [e1, e2] at h2

theorem neg_lt_neg {a b : F.ring.R} (h : lt F a b) :
    lt F (F.ring.neg b) (F.ring.neg a) := by
  refine ⟨neg_le_neg F h.1, ?_⟩
  intro heq
  apply h.2
  have h' := congrArg F.ring.neg heq
  rw [cring_neg_neg F.ring b, cring_neg_neg F.ring a] at h'
  exact h'.symm

theorem zero_lt_neg {a : F.ring.R} (h : lt F a F.ring.zero) :
    lt F F.ring.zero (F.ring.neg a) := by
  have h' := neg_lt_neg F h
  simpa [CRing.neg_zero F.ring] using h'

theorem neg_lt_zero {a : F.ring.R} (h : lt F F.ring.zero a) :
    lt F (F.ring.neg a) F.ring.zero := by
  have h' := neg_lt_neg F h
  simpa [CRing.neg_zero F.ring] using h'

theorem add_lt_add_left {a b c : F.ring.R} (h : lt F a b) :
    lt F (F.ring.add c a) (F.ring.add c b) := by
  refine ⟨add_le_add_left F h.1, ?_⟩
  intro heq
  apply h.2
  have h' := congrArg (fun x => F.ring.add x (F.ring.neg c)) heq
  grind [F.ring.add_assoc, F.ring.add_comm, F.ring.add_neg, F.ring.add_zero,
    CRing.zero_add]

theorem add_lt_add_right {a b c : F.ring.R} (h : lt F a b) :
    lt F (F.ring.add a c) (F.ring.add b c) := by
  refine ⟨add_le_add_right F h.1, ?_⟩
  intro heq
  apply h.2
  have h' := congrArg (fun x => F.ring.add (F.ring.neg c) x) heq
  grind [F.ring.add_assoc, F.ring.add_comm, F.ring.add_neg, F.ring.add_zero,
    CRing.zero_add]

theorem add_le_lt_add {a b c d : F.ring.R}
    (h1 : F.le a b) (h2 : lt F c d) :
    lt F (F.ring.add a c) (F.ring.add b d) :=
  lt_le_trans F (add_lt_add_left F h2) (add_le_add_right F h1)

theorem add_lt_le_add {a b c d : F.ring.R}
    (h1 : lt F a b) (h2 : F.le c d) :
    lt F (F.ring.add a c) (F.ring.add b d) :=
  lt_le_trans F (add_lt_add_right F h1) (add_le_add_left F h2)

theorem add_lt_add {a b c d : F.ring.R}
    (h1 : lt F a b) (h2 : lt F c d) :
    lt F (F.ring.add a c) (F.ring.add b d) :=
  add_lt_le_add F h1 h2.1

theorem add_neg_lt_zero {a b : F.ring.R}
    (ha : lt F a F.ring.zero) (hb : lt F b F.ring.zero) :
    lt F (F.ring.add a b) F.ring.zero := by
  have h := F.add_lt_add ha hb
  rwa [F.ring.add_zero] at h

theorem mul_pos {a b : F.ring.R}
    (ha : lt F F.ring.zero a) (hb : lt F F.ring.zero b) :
    lt F F.ring.zero (F.ring.mul a b) := by
  have hne : F.ring.mul a b ≠ F.ring.zero :=
    F.mul_ne_zero ha.2.symm hb.2.symm
  exact ⟨F.mul_nonneg ha.1 hb.1, hne.symm⟩

theorem mul_pos_of_pos_of_neg {a b : F.ring.R}
    (ha : lt F F.ring.zero a) (hb : lt F b F.ring.zero) :
    lt F (F.ring.mul a b) F.ring.zero := by
  have h := F.mul_pos ha (zero_lt_neg F hb)
  have e : F.ring.mul a (F.ring.neg b) = F.ring.neg (F.ring.mul a b) :=
    CRing.neg_mul F.ring a b
  rw [e] at h
  have h' := F.neg_lt_zero h
  simpa [cring_neg_neg F.ring (F.ring.mul a b)] using h'

theorem mul_pos_of_neg_of_neg {a b : F.ring.R}
    (ha : lt F a F.ring.zero) (hb : lt F b F.ring.zero) :
    lt F F.ring.zero (F.ring.mul a b) := by
  have h := F.mul_pos (zero_lt_neg F ha) (zero_lt_neg F hb)
  have e : F.ring.mul (F.ring.neg a) (F.ring.neg b) =
      F.ring.mul a b := cring_neg_mul_neg F.ring a b
  rwa [e] at h

theorem sq_nonneg (a : F.ring.R) : F.nonneg (F.ring.mul a a) := by
  rcases F.le_total F.ring.zero a with h | h
  · exact F.mul_nonneg h h
  · have hn : F.le F.ring.zero (F.ring.neg a) := by
      have h' := neg_le_neg F h
      simpa [CRing.neg_zero F.ring] using h'
    have hsq := F.mul_nonneg hn hn
    have e : F.ring.mul (F.ring.neg a) (F.ring.neg a) =
        F.ring.mul a a := by
      grind [F.ring.mul_comm, CRing.neg_mul, cring_neg_neg F.ring a]
    rwa [e] at hsq

theorem sq_pos_of_ne {a : F.ring.R} (h : a ≠ F.ring.zero) :
    lt F F.ring.zero (F.ring.mul a a) :=
  ⟨sq_nonneg F a, (F.mul_ne_zero h h).symm⟩

theorem mul_le_mul_of_nonneg {a b c d : F.ring.R}
    (ha : F.le F.ring.zero a) (hb : F.le F.ring.zero b)
    (hac : F.le a c) (hbd : F.le b d) :
    F.le (F.ring.mul a b) (F.ring.mul c d) := by
  have hc : F.le F.ring.zero c := F.le_trans ha hac
  have h1 : F.le (F.ring.mul a b) (F.ring.mul c b) := by
    have h := F.mul_le_mul_of_nonneg_left hac hb
    rwa [F.ring.mul_comm b a, F.ring.mul_comm b c] at h
  have h2 : F.le (F.ring.mul c b) (F.ring.mul c d) :=
    F.mul_le_mul_of_nonneg_left hbd hc
  exact F.le_trans h1 h2

theorem sq_le_sq_of_le_of_nonneg {x y : F.ring.R}
    (hx : F.le F.ring.zero x) (hxy : F.le x y) :
    F.le (F.ring.mul x x) (F.ring.mul y y) :=
  mul_le_mul_of_nonneg F hx hx hxy hxy

theorem sq_le_sq_of_neg {s t : F.ring.R}
    (hs : lt F s F.ring.zero) (ht : lt F t F.ring.zero)
    (hst : F.le t s) :
    F.le (F.ring.mul s s) (F.ring.mul t t) := by
  have hns := zero_lt_neg F hs
  have hnt := zero_lt_neg F ht
  have hle : F.le (F.ring.neg s) (F.ring.neg t) :=
    neg_le_neg F hst
  have hsq := sq_le_sq_of_le_of_nonneg F (le_of_lt F hns) hle
  have es : F.ring.mul (F.ring.neg s) (F.ring.neg s) = F.ring.mul s s := by
    grind [F.ring.mul_comm, CRing.neg_mul, cring_neg_neg F.ring s]
  have et : F.ring.mul (F.ring.neg t) (F.ring.neg t) = F.ring.mul t t := by
    grind [F.ring.mul_comm, CRing.neg_mul, cring_neg_neg F.ring t]
  rwa [es, et] at hsq

theorem mul_le_mul_of_nonneg_right {a b c : F.ring.R}
    (h : F.le a b) (hc : F.le F.ring.zero c) :
    F.le (F.ring.mul a c) (F.ring.mul b c) := by
  have h' := F.mul_le_mul_of_nonneg_left h hc
  rwa [F.ring.mul_comm c a, F.ring.mul_comm c b] at h'

theorem mul_lt_mul_of_pos_right {a b c : F.ring.R}
    (h : lt F a b) (hc : lt F F.ring.zero c) :
    lt F (F.ring.mul a c) (F.ring.mul b c) := by
  refine ⟨mul_le_mul_of_nonneg_right F h.1 hc.1, ?_⟩
  intro heq
  apply h.2
  have hcne : c ≠ F.ring.zero := hc.2.symm
  have h' := congrArg (fun x => F.ring.mul x (F.inv c)) heq
  have e1 : F.ring.mul (F.ring.mul a c) (F.inv c) = a := by
    rw [F.ring.mul_assoc, F.ring.mul_comm c (F.inv c),
      F.inv_mul_cancel c hcne, F.ring.mul_one]
  have e2 : F.ring.mul (F.ring.mul b c) (F.inv c) = b := by
    rw [F.ring.mul_assoc, F.ring.mul_comm c (F.inv c),
      F.inv_mul_cancel c hcne, F.ring.mul_one]
  rwa [e1, e2] at h'

theorem mul_lt_mul_of_pos_left {a b c : F.ring.R}
    (h : lt F a b) (hc : lt F F.ring.zero c) :
    lt F (F.ring.mul c a) (F.ring.mul c b) := by
  refine ⟨F.mul_le_mul_of_nonneg_left h.1 hc.1, ?_⟩
  intro heq
  apply h.2
  have hcne : c ≠ F.ring.zero := hc.2.symm
  have h' := congrArg (fun x => F.ring.mul (F.inv c) x) heq
  have e1 : F.ring.mul (F.inv c) (F.ring.mul c a) = a := by
    rw [← F.ring.mul_assoc, F.inv_mul_cancel c hcne, CRing.one_mul]
  have e2 : F.ring.mul (F.inv c) (F.ring.mul c b) = b := by
    rw [← F.ring.mul_assoc, F.inv_mul_cancel c hcne, CRing.one_mul]
  rwa [e1, e2] at h'

theorem mul_lt_mul_of_nonneg {a b c d : F.ring.R}
    (ha : F.le F.ring.zero a) (hb : F.le F.ring.zero b)
    (hac : lt F a c) (hbd : lt F b d) :
    lt F (F.ring.mul a b) (F.ring.mul c d) := by
  have hc : lt F F.ring.zero c := le_lt_trans F ha hac
  have h1 : F.le (F.ring.mul a b) (F.ring.mul c b) :=
    mul_le_mul_of_nonneg_right F (le_of_lt F hac) hb
  have h2 : lt F (F.ring.mul c b) (F.ring.mul c d) :=
    mul_lt_mul_of_pos_left F hbd hc
  exact le_lt_trans F h1 h2

theorem le_of_sq_le_sq {x y : F.ring.R}
    (hx : F.le F.ring.zero x) (hy : F.le F.ring.zero y)
    (h : F.le (F.ring.mul x x) (F.ring.mul y y)) : F.le x y := by
  by_cases hxy : F.le x y
  · exact hxy
  · exfalso
    have hyx_le : F.le y x := by
      rcases F.le_total x y with h1 | h2
      · exact False.elim (hxy h1)
      · exact h2
    have hyx : lt F y x := by
      refine ⟨hyx_le, ?_⟩
      intro heq
      exact hxy (by rw [heq]; exact F.le_refl x)
    have hxpos : lt F F.ring.zero x := by
      refine ⟨hx, ?_⟩
      intro hx0
      exact hxy (by rw [← hx0]; exact hy)
    have h1 : F.le (F.ring.mul y y) (F.ring.mul x y) :=
      mul_le_mul_of_nonneg_right F (le_of_lt F hyx) hy
    have h2 : lt F (F.ring.mul x y) (F.ring.mul x x) :=
      mul_lt_mul_of_pos_left F hyx hxpos
    exact not_le_of_gt F (le_lt_trans F h1 h2) h


theorem lt_of_sq_lt_sq {x y : F.ring.R}
    (hx : F.le F.ring.zero x) (hy : F.le F.ring.zero y)
    (h : lt F (F.ring.mul x x) (F.ring.mul y y)) : lt F x y := by
  refine ⟨le_of_sq_le_sq F hx hy h.1, ?_⟩
  intro heq
  subst heq
  exact lt_irrefl F _ h

theorem sq_lt_sq_of_lt {x y : F.ring.R}
    (hx : F.le F.ring.zero x) (hxy : lt F x y) :
    lt F (F.ring.mul x x) (F.ring.mul y y) := by
  have hy : F.le F.ring.zero y := F.le_trans hx (le_of_lt F hxy)
  by_cases hx0 : x = F.ring.zero
  · subst hx0
    have hyne : y ≠ F.ring.zero := by
      intro hy0
      rw [hy0] at hxy
      exact lt_irrefl F F.ring.zero hxy
    have hpos := sq_pos_of_ne F hyne
    simpa [CRing.zero_mul F.ring] using hpos
  · have hxpos : lt F F.ring.zero x := by
      refine ⟨hx, ?_⟩
      intro h0
      exact hx0 h0.symm
    have h1 : lt F (F.ring.mul x x) (F.ring.mul x y) :=
      mul_lt_mul_of_pos_left F hxy hxpos
    have h2 : F.le (F.ring.mul x y) (F.ring.mul y y) :=
      mul_le_mul_of_nonneg_right F (le_of_lt F hxy) hy
    exact lt_le_trans F h1 h2

theorem inv_eq_of_mul_eq_one {x y : F.ring.R}
    (hx : x ≠ F.ring.zero) (h : F.ring.mul x y = F.ring.one) :
    F.inv x = y := by
  calc
    F.inv x = F.ring.mul (F.inv x) F.ring.one := (F.ring.mul_one _).symm
    _ = F.ring.mul (F.inv x) (F.ring.mul x y) := by rw [h]
    _ = F.ring.mul (F.ring.mul (F.inv x) x) y := (F.ring.mul_assoc _ _ _).symm
    _ = F.ring.mul F.ring.one y := by rw [F.inv_mul_cancel x hx]
    _ = y := CRing.one_mul F.ring y

theorem mul_eq_zero {a b : F.ring.R}
    (h : F.ring.mul a b = F.ring.zero) :
    a = F.ring.zero ∨ b = F.ring.zero := by
  by_cases ha : a = F.ring.zero
  · exact Or.inl ha
  · right
    have h' := congrArg (fun x => F.ring.mul (F.inv a) x) h
    have e1 : F.ring.mul (F.inv a) (F.ring.mul a b) = b := by
      rw [← F.ring.mul_assoc, F.inv_mul_cancel a ha, CRing.one_mul]
    have e2 : F.ring.mul (F.inv a) F.ring.zero = F.ring.zero :=
      F.ring.mul_zero _
    rw [e1, e2] at h'
    exact h'

theorem inv_ne_zero {a : F.ring.R} (ha : a ≠ F.ring.zero) :
    F.inv a ≠ F.ring.zero := by
  intro h
  have h1 := F.inv_mul_cancel a ha
  rw [h, CRing.zero_mul] at h1
  exact zero_ne_one F h1

theorem inv_pos {a : F.ring.R} (ha : lt F F.ring.zero a) :
    lt F F.ring.zero (F.inv a) := by
  have hne : a ≠ F.ring.zero := ha.2.symm
  have hnn := F.inv_nonneg a ha.1 ha.2.symm
  exact ⟨hnn, (inv_ne_zero F hne).symm⟩

theorem inv_neg {a : F.ring.R} (ha : lt F a F.ring.zero) :
    lt F (F.inv a) F.ring.zero := by
  have hne : a ≠ F.ring.zero := ha.2
  have hna : lt F F.ring.zero (F.ring.neg a) := zero_lt_neg F ha
  have hnn := F.inv_nonneg (F.ring.neg a) (le_of_lt F hna) hna.2.symm
  have hrel : F.inv (F.ring.neg a) = F.ring.neg (F.inv a) := by
    apply inv_eq_of_mul_eq_one F
    · exact hna.2.symm
    · have hcancel := F.inv_mul_cancel a hne
      grind [F.ring.mul_comm, CRing.neg_mul, cring_neg_neg F.ring (F.inv a)]
  rw [hrel] at hnn
  have hle : F.le (F.inv a) F.ring.zero := by
    have h' := neg_le_neg F hnn
    rw [CRing.neg_zero F.ring, cring_neg_neg F.ring (F.inv a)] at h'
    exact h'
  refine ⟨hle, ?_⟩
  exact inv_ne_zero F hne

end LinearOrderedField


end FixedPoint
