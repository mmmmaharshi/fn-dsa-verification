/-
  FixedPoint/NTRUSolveTower.lean

  Concrete instantiation of the NTRUSolve lift recursion on the FIPS-degree
  cyclotomic tower.  The degree-doubling involution x -> -x acts on the
  quadratic tower by fixing the lower-level ring pointwise and negating the
  top coefficient.  Its folded ring is embedded into the fixed subring by
  qEmbed.  This gives concrete LiftDatum objects at the 128 -> 256 -> 512
  FIPS levels, and a two-level NTRU equation preservation theorem.
-/

import FixedPoint.NTRUSolveRecursion

namespace FixedPoint

structure FlippedTower where
  rc : RootedRing
  conj : rc.ring.R → rc.ring.R
  isConj : IsConj rc.ring conj

def flipQuad (r : CRing) (a : r.R) (x : QuadExt r a) : QuadExt r a :=
  ⟨x.re, r.neg x.im⟩

theorem flipQuad_isConj (r : CRing) (a : r.R) :
    IsConj (quadCRing r a) (flipQuad r a) where
  conj_zero := by
    apply QuadExt.ext
    · simp [flipQuad, QuadExt.zero, quadCRing]
    · simp [flipQuad, QuadExt.zero, quadCRing, CRing.neg_zero r]
  conj_one := by
    apply QuadExt.ext
    · simp [flipQuad, QuadExt.one, quadCRing]
    · simp [flipQuad, QuadExt.one, quadCRing, CRing.neg_zero r]
  conj_add := by
    intro x y
    apply QuadExt.ext
    · simp [flipQuad, QuadExt.add, quadCRing]
    · simp [flipQuad, QuadExt.add, quadCRing, r.neg_add]
  conj_neg := by
    intro x
    apply QuadExt.ext
    · simp [flipQuad, QuadExt.neg, quadCRing]
    · simp [flipQuad, QuadExt.neg, quadCRing]
  conj_mul := by
    intro x y
    apply QuadExt.ext
    · simp [flipQuad, QuadExt.mul, quadCRing, cring_neg_mul_neg r]
    · simp [flipQuad, QuadExt.mul, quadCRing]
      grind [r.mul_assoc, r.mul_comm, r.add_assoc, r.add_comm, r.neg_add,
        CRing.neg_mul r, cring_mul_neg_left r]
  conj_ofInt := by
    intro c
    apply QuadExt.ext
    · simp [flipQuad, QuadExt.ofInt, quadCRing]
    · simp [flipQuad, QuadExt.ofInt, quadCRing, CRing.neg_zero r]
  conj_conj := by
    intro x
    apply QuadExt.ext
    · simp [flipQuad]
    · simp [flipQuad, cring_neg_neg r]

def flippedBase : FlippedTower where
  rc := rootedBase
  conj := cpxConj
  isConj := cpxConj_isConj

def extendFlipped (ft : FlippedTower) : FlippedTower where
  rc := extendRooted ft.rc
  conj := flipQuad ft.rc.ring ft.rc.root
  isConj := flipQuad_isConj ft.rc.ring ft.rc.root

def iterateFlipped : Nat → FlippedTower → FlippedTower
  | 0, x => x
  | n + 1, x => iterateFlipped n (extendFlipped x)

def flipped128 : FlippedTower := iterateFlipped 6 flippedBase
def flipped256 : FlippedTower := iterateFlipped 7 flippedBase
def flipped512 : FlippedTower := iterateFlipped 8 flippedBase

def foldQuadCoord (r : CRing) (a : r.R) (x : QuadExt r a) : r.R :=
  r.add (r.mul x.re x.re)
    (r.neg (r.mul a (r.mul x.im x.im)))

theorem mul_flipQuad_eq_embed_fold (r : CRing) (a : r.R) (x : QuadExt r a) :
    (quadCRing r a).mul x (flipQuad r a x) =
      qEmbed r a (foldQuadCoord r a x) := by
  apply QuadExt.ext
  · simp only [quadCRing, QuadExt.mul, flipQuad, qEmbed, foldQuadCoord]
    rw [CRing.neg_mul r x.im x.im, CRing.neg_mul r a (r.mul x.im x.im)]
  · simp only [quadCRing, QuadExt.mul, flipQuad, qEmbed, foldQuadCoord]
    rw [CRing.neg_mul r x.re x.im, r.mul_comm x.im x.re, r.add_comm]
    exact r.add_neg (r.mul x.re x.im)


theorem qEmbed_zero (r : CRing) (a : r.R) :
    qEmbed r a r.zero = QuadExt.zero := by
  apply QuadExt.ext <;> simp [qEmbed, QuadExt.zero]

theorem qEmbed_one (r : CRing) (a : r.R) :
    qEmbed r a r.one = QuadExt.one := by
  apply QuadExt.ext <;> simp [qEmbed, QuadExt.one]

theorem qEmbed_add (r : CRing) (a : r.R) (x y : r.R) :
    qEmbed r a (r.add x y) = QuadExt.add (qEmbed r a x) (qEmbed r a y) := by
  change (⟨r.add x y, r.zero⟩ : QuadExt r a) =
    QuadExt.add (⟨x, r.zero⟩ : QuadExt r a) (⟨y, r.zero⟩ : QuadExt r a)
  apply QuadExt.ext
  · rfl
  · simp [QuadExt.add, r.add_zero]

theorem qEmbed_neg (r : CRing) (a : r.R) (x : r.R) :
    qEmbed r a (r.neg x) = QuadExt.neg (qEmbed r a x) := by
  change (⟨r.neg x, r.zero⟩ : QuadExt r a) =
    QuadExt.neg (⟨x, r.zero⟩ : QuadExt r a)
  apply QuadExt.ext
  · rfl
  · simp [QuadExt.neg, CRing.neg_zero r]

theorem qEmbed_mul (r : CRing) (a : r.R) (x y : r.R) :
    qEmbed r a (r.mul x y) = QuadExt.mul (qEmbed r a x) (qEmbed r a y) := by
  apply QuadExt.ext
  · simp [qEmbed, QuadExt.mul, quadCRing, r.mul_zero, CRing.zero_mul r,
      r.add_zero]
  · simp [qEmbed, QuadExt.mul, quadCRing, r.mul_zero, CRing.zero_mul r,
      r.add_zero]

theorem qEmbed_ofInt (r : CRing) (a : r.R) (c : Int) :
    qEmbed r a (r.ofInt c) = QuadExt.ofInt (r := r) (a := a) c := by
  apply QuadExt.ext <;> simp [qEmbed, QuadExt.ofInt]

theorem qEmbed_fixed_flip (r : CRing) (a : r.R) (x : r.R) :
    flipQuad r a (qEmbed r a x) = qEmbed r a x := by
  apply QuadExt.ext
  · simp [flipQuad, qEmbed]
  · simp [flipQuad, qEmbed, CRing.neg_zero r]

def liftDatumOfFlipped (ft : FlippedTower)
    (fDst gDst : (extendRooted ft.rc).ring.R)
    (reduceK : (extendRooted ft.rc).ring.R) : LiftDatum :=
  let nft := extendFlipped ft
  let srcLevel : NTRULevel := {
    ring := ft.rc.ring
    conj := ft.conj
    isConj := ft.isConj
    f := foldQuadCoord ft.rc.ring ft.rc.root fDst
    g := foldQuadCoord ft.rc.ring ft.rc.root gDst
  }
  let dstLevel : NTRULevel := {
    ring := nft.rc.ring
    conj := nft.conj
    isConj := nft.isConj
    f := fDst
    g := gDst
  }
  {
    src := srcLevel
    dst := dstLevel
    embed := qEmbed ft.rc.ring ft.rc.root
    embed_zero := qEmbed_zero ft.rc.ring ft.rc.root
    embed_one := qEmbed_one ft.rc.ring ft.rc.root
    embed_add := qEmbed_add ft.rc.ring ft.rc.root
    embed_neg := qEmbed_neg ft.rc.ring ft.rc.root
    embed_mul := qEmbed_mul ft.rc.ring ft.rc.root
    embed_ofInt := qEmbed_ofInt ft.rc.ring ft.rc.root
    embed_fixed := qEmbed_fixed_flip ft.rc.ring ft.rc.root
    fold_f := mul_flipQuad_eq_embed_fold ft.rc.ring ft.rc.root fDst
    fold_g := mul_flipQuad_eq_embed_fold ft.rc.ring ft.rc.root gDst
    reduceK := reduceK
  }


def tower128 : FlippedTower := iterateFlipped 6 flippedBase
def tower256 : FlippedTower := extendFlipped tower128
def tower512 : FlippedTower := extendFlipped tower256

theorem tower512_two_level_preserves
    (f g : tower512.rc.ring.R)
    (F0 G0 : tower128.rc.ring.R)
    (k256 : tower256.rc.ring.R)
    (k512 : tower512.rc.ring.R)
    (h0 : NTRUCheck tower128.rc.ring 12289
      (foldQuadCoord tower128.rc.ring tower128.rc.root
        (foldQuadCoord tower256.rc.ring tower256.rc.root f))
      (foldQuadCoord tower128.rc.ring tower128.rc.root
        (foldQuadCoord tower256.rc.ring tower256.rc.root g))
      F0 G0) :
    let f256 := foldQuadCoord tower256.rc.ring tower256.rc.root f
    let g256 := foldQuadCoord tower256.rc.ring tower256.rc.root g
    let f128 := foldQuadCoord tower128.rc.ring tower128.rc.root f256
    let g128 := foldQuadCoord tower128.rc.ring tower128.rc.root g256
    let ld256 := liftDatumOfFlipped tower128 f256 g256 k256
    let ld512 := liftDatumOfFlipped tower256 f g k512
    NTRUCheck tower512.rc.ring 12289 f g
      (ld512.stepF (ld256.stepF F0))
      (ld512.stepG (ld256.stepG G0)) := by
  intro f256 g256 f128 g128 ld256 ld512
  have h256 : NTRUCheck tower256.rc.ring 12289 f256 g256
      (ld256.stepF F0) (ld256.stepG G0) := by
    exact ld256.step_preserves F0 G0 h0
  exact ld512.step_preserves (ld256.stepF F0) (ld256.stepG G0) h256

theorem tower512_two_level_output
    (f g : tower512.rc.ring.R)
    (F0 G0 : tower128.rc.ring.R)
    (k256 : tower256.rc.ring.R)
    (k512 : tower512.rc.ring.R)
    (h0 : NTRUCheck tower128.rc.ring 12289
      (foldQuadCoord tower128.rc.ring tower128.rc.root
        (foldQuadCoord tower256.rc.ring tower256.rc.root f))
      (foldQuadCoord tower128.rc.ring tower128.rc.root
        (foldQuadCoord tower256.rc.ring tower256.rc.root g))
      F0 G0) :
    ∃ F G : tower512.rc.ring.R,
      NTRUCheck tower512.rc.ring 12289 f g F G := by
  let f256 := foldQuadCoord tower256.rc.ring tower256.rc.root f
  let g256 := foldQuadCoord tower256.rc.ring tower256.rc.root g
  let ld256 := liftDatumOfFlipped tower128 f256 g256 k256
  let ld512 := liftDatumOfFlipped tower256 f g k512
  refine ⟨ld512.stepF (ld256.stepF F0),
    ld512.stepG (ld256.stepG G0), ?_⟩
  exact tower512_two_level_preserves f g F0 G0 k256 k512 h0


def flipLevel0 : FlippedTower := flippedBase
def flipLevel1 : FlippedTower := extendFlipped flipLevel0
def flipLevel2 : FlippedTower := extendFlipped flipLevel1
def flipLevel3 : FlippedTower := extendFlipped flipLevel2
def flipLevel4 : FlippedTower := extendFlipped flipLevel3
def flipLevel5 : FlippedTower := extendFlipped flipLevel4
def flipLevel6 : FlippedTower := extendFlipped flipLevel5
def flipLevel7 : FlippedTower := extendFlipped flipLevel6
def flipLevel8 : FlippedTower := extendFlipped flipLevel7

theorem flipLevel8_n : flipLevel8.rc.n = 512 := by rfl

theorem tower512_full_chain
    (f g : flipLevel8.rc.ring.R)
    (F0 G0 : flipLevel0.rc.ring.R)
    (k1 : flipLevel1.rc.ring.R)
    (k2 : flipLevel2.rc.ring.R)
    (k3 : flipLevel3.rc.ring.R)
    (k4 : flipLevel4.rc.ring.R)
    (k5 : flipLevel5.rc.ring.R)
    (k6 : flipLevel6.rc.ring.R)
    (k7 : flipLevel7.rc.ring.R)
    (k8 : flipLevel8.rc.ring.R)
    (f7 g7 : flipLevel7.rc.ring.R)
    (f6 g6 : flipLevel6.rc.ring.R)
    (f5 g5 : flipLevel5.rc.ring.R)
    (f4 g4 : flipLevel4.rc.ring.R)
    (f3 g3 : flipLevel3.rc.ring.R)
    (f2 g2 : flipLevel2.rc.ring.R)
    (f1 g1 : flipLevel1.rc.ring.R)
    (f0 g0 : flipLevel0.rc.ring.R)
    (hf7 : f7 = foldQuadCoord flipLevel7.rc.ring flipLevel7.rc.root f)
    (hg7 : g7 = foldQuadCoord flipLevel7.rc.ring flipLevel7.rc.root g)
    (hf6 : f6 = foldQuadCoord flipLevel6.rc.ring flipLevel6.rc.root f7)
    (hg6 : g6 = foldQuadCoord flipLevel6.rc.ring flipLevel6.rc.root g7)
    (hf5 : f5 = foldQuadCoord flipLevel5.rc.ring flipLevel5.rc.root f6)
    (hg5 : g5 = foldQuadCoord flipLevel5.rc.ring flipLevel5.rc.root g6)
    (hf4 : f4 = foldQuadCoord flipLevel4.rc.ring flipLevel4.rc.root f5)
    (hg4 : g4 = foldQuadCoord flipLevel4.rc.ring flipLevel4.rc.root g5)
    (hf3 : f3 = foldQuadCoord flipLevel3.rc.ring flipLevel3.rc.root f4)
    (hg3 : g3 = foldQuadCoord flipLevel3.rc.ring flipLevel3.rc.root g4)
    (hf2 : f2 = foldQuadCoord flipLevel2.rc.ring flipLevel2.rc.root f3)
    (hg2 : g2 = foldQuadCoord flipLevel2.rc.ring flipLevel2.rc.root g3)
    (hf1 : f1 = foldQuadCoord flipLevel1.rc.ring flipLevel1.rc.root f2)
    (hg1 : g1 = foldQuadCoord flipLevel1.rc.ring flipLevel1.rc.root g2)
    (hf0 : f0 = foldQuadCoord flipLevel0.rc.ring flipLevel0.rc.root f1)
    (hg0 : g0 = foldQuadCoord flipLevel0.rc.ring flipLevel0.rc.root g1)
    (h0 : NTRUCheck flipLevel0.rc.ring 12289 f0 g0 F0 G0) :
    ∃ F G : flipLevel8.rc.ring.R,
      NTRUCheck flipLevel8.rc.ring 12289 f g F G := by
  rw [hf0, hg0] at h0
  let ld1 := liftDatumOfFlipped flipLevel0 f1 g1 k1
  let F1 := ld1.stepF F0
  let G1 := ld1.stepG G0
  let ld2 := liftDatumOfFlipped flipLevel1 f2 g2 k2
  let F2 := ld2.stepF F1
  let G2 := ld2.stepG G1
  let ld3 := liftDatumOfFlipped flipLevel2 f3 g3 k3
  let F3 := ld3.stepF F2
  let G3 := ld3.stepG G2
  let ld4 := liftDatumOfFlipped flipLevel3 f4 g4 k4
  let F4 := ld4.stepF F3
  let G4 := ld4.stepG G3
  let ld5 := liftDatumOfFlipped flipLevel4 f5 g5 k5
  let F5 := ld5.stepF F4
  let G5 := ld5.stepG G4
  let ld6 := liftDatumOfFlipped flipLevel5 f6 g6 k6
  let F6 := ld6.stepF F5
  let G6 := ld6.stepG G5
  let ld7 := liftDatumOfFlipped flipLevel6 f7 g7 k7
  let F7 := ld7.stepF F6
  let G7 := ld7.stepG G6
  let ld8 := liftDatumOfFlipped flipLevel7 f g k8
  let F8 := ld8.stepF F7
  let G8 := ld8.stepG G7
  have h1 : NTRUCheck flipLevel1.rc.ring 12289 f1 g1 F1 G1 := by
    exact ld1.step_preserves F0 G0 h0
  rw [hf1, hg1] at h1
  have h2 : NTRUCheck flipLevel2.rc.ring 12289 f2 g2 F2 G2 := by
    exact ld2.step_preserves F1 G1 h1
  rw [hf2, hg2] at h2
  have h3 : NTRUCheck flipLevel3.rc.ring 12289 f3 g3 F3 G3 := by
    exact ld3.step_preserves F2 G2 h2
  rw [hf3, hg3] at h3
  have h4 : NTRUCheck flipLevel4.rc.ring 12289 f4 g4 F4 G4 := by
    exact ld4.step_preserves F3 G3 h3
  rw [hf4, hg4] at h4
  have h5 : NTRUCheck flipLevel5.rc.ring 12289 f5 g5 F5 G5 := by
    exact ld5.step_preserves F4 G4 h4
  rw [hf5, hg5] at h5
  have h6 : NTRUCheck flipLevel6.rc.ring 12289 f6 g6 F6 G6 := by
    exact ld6.step_preserves F5 G5 h5
  rw [hf6, hg6] at h6
  have h7 : NTRUCheck flipLevel7.rc.ring 12289 f7 g7 F7 G7 := by
    exact ld7.step_preserves F6 G6 h6
  rw [hf7, hg7] at h7
  have h8 : NTRUCheck flipLevel8.rc.ring 12289 f g F8 G8 := by
    exact ld8.step_preserves F7 G7 h7
  exact ⟨F8, G8, h8⟩

end FixedPoint
