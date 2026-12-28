/-
  FixedPoint/ValidatorGSRootLink.lean

  Explicit ordered-field interface linking the exact cyclotomic root terms
  in CyclotomicParseval.lean to the validator Gram-Schmidt harmonic average
  used by check_ortho_norm.  No core-Lean Real type is available, so the
  ordered real values are represented by an abstract OrderedField with a
  ring-homomorphic valuation on conjugation-fixed tower elements.
-/

import FixedPoint.CyclotomicParseval
import FixedPoint.ValidatorDjjGS

namespace FixedPoint

structure OrderedField where
  ring : CRing
  le : ring.R → ring.R → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {a b c : ring.R}, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add : ∀ {a b c d : ring.R}, le a b → le c d →
    le (ring.add a c) (ring.add b d)
  mul_le_mul_of_nonneg_left : ∀ {a b c : ring.R}, le a b →
    le ring.zero c → le (ring.mul c a) (ring.mul c b)
  zero_le_one : le ring.zero ring.one
  inv : ring.R → ring.R
  inv_mul_cancel : ∀ x, x ≠ ring.zero → ring.mul (inv x) x = ring.one
  inv_nonneg : ∀ x, le ring.zero x → x ≠ ring.zero →
    le ring.zero (inv x)
  ofInt_le_ofInt : ∀ a b : Int, a ≤ b →
    le (ring.ofInt a) (ring.ofInt b)
  ofInt_inj : ∀ a b : Int, ring.ofInt a = ring.ofInt b → a = b

namespace OrderedField

def nonneg (F : OrderedField) (x : F.ring.R) : Prop := F.le F.ring.zero x
def pos (F : OrderedField) (x : F.ring.R) : Prop :=
  F.le F.ring.zero x ∧ x ≠ F.ring.zero

theorem add_nonneg (F : OrderedField) {a b : F.ring.R}
    (ha : F.nonneg a) (hb : F.nonneg b) : F.nonneg (F.ring.add a b) := by
  have h := F.add_le_add ha hb
  rwa [F.ring.add_zero] at h

theorem add_le_add_right (F : OrderedField) {a b c : F.ring.R}
    (h : F.le a b) : F.le (F.ring.add a c) (F.ring.add b c) :=
  F.add_le_add h (F.le_refl c)

theorem mul_nonneg (F : OrderedField) {a b : F.ring.R}
    (ha : F.nonneg a) (hb : F.nonneg b) : F.nonneg (F.ring.mul a b) := by
  have h := F.mul_le_mul_of_nonneg_left ha hb
  rw [F.ring.mul_zero] at h
  rwa [F.ring.mul_comm b a] at h

theorem pos_of_nonneg_ne (F : OrderedField) {x : F.ring.R}
    (hx : F.nonneg x) (hne : x ≠ F.ring.zero) : F.pos x := ⟨hx, hne⟩

theorem mul_ne_zero (F : OrderedField) {a b : F.ring.R}
    (ha : a ≠ F.ring.zero) (hb : b ≠ F.ring.zero) :
    F.ring.mul a b ≠ F.ring.zero := by
  intro hzero
  let ia := F.inv a
  have h1 : F.ring.mul ia (F.ring.mul a b) = F.ring.mul ia F.ring.zero := by
    rw [hzero]
  rw [← F.ring.mul_assoc, F.inv_mul_cancel a ha, CRing.one_mul F.ring] at h1
  rw [F.ring.mul_zero] at h1
  exact hb h1

theorem pos_mul (F : OrderedField) {a b : F.ring.R}
    (ha : F.pos a) (hb : F.pos b) : F.pos (F.ring.mul a b) := by
  constructor
  · exact F.mul_nonneg ha.1 hb.1
  · exact F.mul_ne_zero ha.2 hb.2

theorem ofInt_nonneg (F : OrderedField) {a : Int} (ha : 0 ≤ a) :
    F.nonneg (F.ring.ofInt a) := by
  have h := F.ofInt_le_ofInt 0 a ha
  rw [F.ring.ofInt_zero] at h
  exact h

theorem ofInt_pos (F : OrderedField) {a : Int} (ha : 0 < a) :
    F.pos (F.ring.ofInt a) := by
  constructor
  · exact F.ofInt_nonneg (by omega)
  · intro hzero
    have h : F.ring.ofInt a = F.ring.ofInt 0 := by rwa [F.ring.ofInt_zero]
    have := F.ofInt_inj a 0 h
    omega

theorem le_total_or (F : OrderedField) (a b : F.ring.R) : F.le a b ∨ F.le b a :=
  F.le_total a b

theorem sumTo_nonneg (F : OrderedField) (G : Nat → F.ring.R) :
    ∀ n, (∀ k, k < n → F.nonneg (G k)) →
      F.nonneg (sumTo F.ring G n) := by
  intro n
  induction n with
  | zero =>
      intro _
      change F.le F.ring.zero F.ring.zero
      exact F.le_refl F.ring.zero
  | succ n ih =>
      intro h
      rw [sumTo_succ]
      exact F.add_nonneg (ih (fun k hk => h k (by omega))) (h n (by omega))

theorem le_sumTo_of_mem (F : OrderedField) (G : Nat → F.ring.R) :
    ∀ n k, k < n → (∀ j, j < n → F.nonneg (G j)) →
      F.le (G k) (sumTo F.ring G n) := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
      intro k hk hnonneg
      rw [sumTo_succ]
      have hsum_nonneg : F.nonneg (sumTo F.ring G n) :=
        F.sumTo_nonneg G n (fun j hj => hnonneg j (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hle := ih k hlt (fun j hj => hnonneg j (by omega))
        have hstep : F.le (sumTo F.ring G n)
            (F.ring.add (sumTo F.ring G n) (G n)) := by
          have h := F.add_le_add (F.le_refl (sumTo F.ring G n))
            (hnonneg n (by omega))
          rw [F.ring.add_zero] at h
          exact h
        exact F.le_trans hle hstep
      · subst k
        have h := F.add_le_add hsum_nonneg (F.le_refl (G n))
        rw [CRing.zero_add F.ring] at h
        exact h

end OrderedField

/-- Conjugation fixedness of the exact norm term and pair norm term. -/
theorem normTerm_conj_fixed (b : RootedConj) (k : Nat) (f : List Int) :
    b.conj (normTerm b k f) = normTerm b k f := by
  unfold normTerm
  rw [b.isConj.conj_mul, b.isConj.conj_conj]
  exact b.rc.ring.mul_comm _ _

theorem pairNormTerm_conj_fixed (b : RootedConj) (k : Nat) (f g : List Int) :
    b.conj (pairNormTerm b k f g) = pairNormTerm b k f g := by
  unfold pairNormTerm
  rw [b.isConj.conj_add, normTerm_conj_fixed b k f, normTerm_conj_fixed b k g]

/-- Valuation of a conjugation-fixed tower element in an ordered field. -/
structure RootRealModel (b : RootedConj) where
  field : OrderedField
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

def exactRT (b : RootedConj) (f g : List Int) (k : Nat) :
    {x : b.rc.ring.R // b.conj x = x} :=
  ⟨pairNormTerm b k f g, pairNormTerm_conj_fixed b k f g⟩

namespace ValidatorGSLink

variable {b : RootedConj} (rm : RootRealModel b)

def q2 : rm.field.ring.R := rm.field.ring.ofInt (12289 ^ 2)
def Sval : rm.field.ring.R := rm.field.ring.ofInt (pow2 64)

def harmonicTerm (f g : List Int) (k : Nat) : rm.field.ring.R :=
  rm.field.ring.mul (q2 rm) (rm.field.inv (rm.val (exactRT b f g k)))

def harmonicSum (f g : List Int) : rm.field.ring.R :=
  sumTo rm.field.ring (fun k => harmonicTerm rm f g k) b.rc.n

def djjTerm (rt : rm.field.ring.R) : rm.field.ring.R :=
  rm.field.ring.mul (rm.field.ring.mul (q2 rm) (Sval rm)) (rm.field.inv rt)

def averageBound : rm.field.ring.R :=
  rm.field.ring.ofInt ((b.rc.n * 16823 : Nat) : Int)

def djjBound : rm.field.ring.R :=
  rm.field.ring.ofInt (((b.rc.n * 16823 : Nat) : Int) * pow2 64)

theorem harmonicTerm_nonneg (f g : List Int)
    (hpos : ∀ k, k < b.rc.n → rm.field.pos (rm.val (exactRT b f g k)))
    {k : Nat} (hk : k < b.rc.n) :
    rm.field.nonneg (harmonicTerm rm f g k) := by
  have hrt := hpos k hk
  have hinv : rm.field.nonneg (rm.field.inv (rm.val (exactRT b f g k))) :=
    rm.field.inv_nonneg _ hrt.1 hrt.2
  have hq2 : rm.field.nonneg (q2 rm) :=
    rm.field.ofInt_nonneg (by decide : (0 : Int) ≤ 12289 ^ 2)
  exact rm.field.mul_nonneg hq2 hinv

theorem harmonic_each_le_average (f g : List Int)
    (hpos : ∀ k, k < b.rc.n → rm.field.pos (rm.val (exactRT b f g k)))
    (hcheck : rm.field.le (harmonicSum rm f g) (averageBound rm))
    {k : Nat} (hk : k < b.rc.n) :
    rm.field.le (harmonicTerm rm f g k) (averageBound rm) := by
  have hle := rm.field.le_sumTo_of_mem (fun j => harmonicTerm rm f g j)
    b.rc.n k hk (fun j hj => harmonicTerm_nonneg rm f g hpos hj)
  exact rm.field.le_trans hle hcheck

theorem harmonic_term_to_cross_bound (f g : List Int)
    (hpos : ∀ k, k < b.rc.n → rm.field.pos (rm.val (exactRT b f g k)))
    {k : Nat} (hk : k < b.rc.n)
    (hterm : rm.field.le (harmonicTerm rm f g k) (averageBound rm)) :
    rm.field.le (q2 rm)
      (rm.field.ring.mul (averageBound rm) (rm.val (exactRT b f g k))) := by
  let r := rm.field.ring
  let rt := rm.val (exactRT b f g k)
  have hrt := hpos k hk
  have hmul := rm.field.mul_le_mul_of_nonneg_left hterm hrt.1
  -- hmul : rt * (q2 rm * inv rt) <= rt * averageBound
  have hleft : r.mul rt (harmonicTerm rm f g k) = (q2 rm) := by
    dsimp [harmonicTerm]
    calc
      r.mul rt (r.mul (q2 rm) (rm.field.inv rt))
          = r.mul (r.mul rt (q2 rm)) (rm.field.inv rt) := by rw [r.mul_assoc]
      _ = r.mul (r.mul (q2 rm) rt) (rm.field.inv rt) := by
          rw [r.mul_comm rt (q2 rm)]
      _ = r.mul (q2 rm) (r.mul rt (rm.field.inv rt)) := by rw [r.mul_assoc]
      _ = r.mul (q2 rm) r.one := by
          rw [r.mul_comm rt (rm.field.inv rt), rm.field.inv_mul_cancel rt hrt.2]
      _ = q2 rm := by rw [r.mul_one]
  have hright : r.mul rt (averageBound rm) =
      r.mul (averageBound rm) rt := r.mul_comm _ _
  rw [hleft, hright] at hmul
  exact hmul

theorem djj_term_bound (f g : List Int)
    (hpos : ∀ k, k < b.rc.n → rm.field.pos (rm.val (exactRT b f g k)))
    (hcheck : rm.field.le (harmonicSum rm f g) (averageBound rm))
    {k : Nat} (hk : k < b.rc.n) :
    rm.field.le (djjTerm rm (rm.val (exactRT b f g k))) (djjBound rm) := by
  let r := rm.field.ring
  let rt := rm.val (exactRT b f g k)
  have hrt := hpos k hk
  have hterm := harmonic_each_le_average rm f g hpos hcheck hk
  have hcross := harmonic_term_to_cross_bound rm f g hpos hk hterm
  have hSpos : rm.field.pos (Sval rm) :=
    rm.field.ofInt_pos (pow2_pos 64)
  have hinv_nonneg := rm.field.inv_nonneg rt hrt.1 hrt.2
  have hmult_nonneg : rm.field.nonneg (r.mul (Sval rm) (rm.field.inv rt)) :=
    rm.field.mul_nonneg hSpos.1 hinv_nonneg
  have hmul := rm.field.mul_le_mul_of_nonneg_left hcross hmult_nonneg
  -- (S * inv rt) * (q2 rm) <= (S * inv rt) * (averageBound * rt)
  have hq2S : r.mul (Sval rm) (q2 rm) = r.mul (q2 rm) (Sval rm) := r.mul_comm _ _
  have hlhs : r.mul (r.mul (Sval rm) (rm.field.inv rt)) (q2 rm) =
      djjTerm rm rt := by
    dsimp [djjTerm]
    rw [r.mul_assoc, r.mul_comm (rm.field.inv rt) (q2 rm)]
    rw [← r.mul_assoc (Sval rm) (q2 rm) (rm.field.inv rt)]
    rw [hq2S]
  have hrhs : r.mul (r.mul (Sval rm) (rm.field.inv rt))
      (r.mul (averageBound rm) rt) = djjBound rm := by
    have h1 : r.mul (r.mul (Sval rm) (rm.field.inv rt))
        (r.mul (averageBound rm) rt) =
        r.mul (r.mul (Sval rm) (averageBound rm))
          (r.mul (rm.field.inv rt) rt) := by
      grind [r.mul_assoc, r.mul_comm]
    rw [h1, rm.field.inv_mul_cancel rt hrt.2, r.mul_one]
    dsimp [djjBound, averageBound, Sval]
    rw [r.mul_comm (r.ofInt (pow2 64)) (r.ofInt ((b.rc.n : Int) * 16823))]
    exact (r.ofInt_mul ((b.rc.n : Int) * 16823) (pow2 64)).symm
  rw [hlhs, hrhs] at hmul
  exact hmul


theorem validator_check_ortho_512_djj_fits
    (rm : RootRealModel rooted512Conj) (f g : List Int)
    (hpos : ∀ k, k < 512 →
      rm.field.pos (rm.val (exactRT rooted512Conj f g k)))
    (hcheck : rm.field.le (harmonicSum rm f g)
      (rm.field.ring.ofInt ((512 * 16823 : Nat) : Int)))
    {k : Nat} (hk : k < 512) :
    rm.field.le
        (djjTerm rm (rm.val (exactRT rooted512Conj f g k)))
        (rm.field.ring.ofInt
          (((512 * 16823 : Nat) : Int) * pow2 64)) ∧
      ((512 * 16823 : Int) * pow2 64 < pow2 95) := by
  have hpos' : ∀ j, j < rooted512Conj.rc.n →
      rm.field.pos (rm.val (exactRT rooted512Conj f g j)) := by
    simpa [rooted512Conj_n] using hpos
  have hcheck' : rm.field.le (harmonicSum rm f g) (averageBound rm) := by
    simpa [averageBound, rooted512Conj_n] using hcheck
  have hk' : k < rooted512Conj.rc.n := by simpa [rooted512Conj_n] using hk
  have hb := djj_term_bound rm f g hpos' hcheck' hk'
  constructor
  · simpa [djjBound, rooted512Conj_n] using hb
  · exact gs_512_constant_fits

theorem validator_check_ortho_1024_djj_fits
    (rm : RootRealModel rooted1024Conj) (f g : List Int)
    (hpos : ∀ k, k < 1024 →
      rm.field.pos (rm.val (exactRT rooted1024Conj f g k)))
    (hcheck : rm.field.le (harmonicSum rm f g)
      (rm.field.ring.ofInt ((1024 * 16823 : Nat) : Int)))
    {k : Nat} (hk : k < 1024) :
    rm.field.le
        (djjTerm rm (rm.val (exactRT rooted1024Conj f g k)))
        (rm.field.ring.ofInt
          (((1024 * 16823 : Nat) : Int) * pow2 64)) ∧
      ((1024 * 16823 : Int) * pow2 64 < pow2 95) := by
  have hpos' : ∀ j, j < rooted1024Conj.rc.n →
      rm.field.pos (rm.val (exactRT rooted1024Conj f g j)) := by
    simpa [rooted1024Conj_n] using hpos
  have hcheck' : rm.field.le (harmonicSum rm f g) (averageBound rm) := by
    simpa [averageBound, rooted1024Conj_n] using hcheck
  have hk' : k < rooted1024Conj.rc.n := by simpa [rooted1024Conj_n] using hk
  have hb := djj_term_bound rm f g hpos' hcheck' hk'
  constructor
  · simpa [djjBound, rooted1024Conj_n] using hb
  · exact gs_1024_constant_fits

end ValidatorGSLink

end FixedPoint
