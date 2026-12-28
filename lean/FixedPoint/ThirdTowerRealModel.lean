import FixedPoint.ThirdTowerCoords
namespace FixedPoint

abbrev E3 := QuadExt SLF.ring a3

def thirdTowerRawVal (x : ThirdRing) : E3 :=
  (⟨secondTowerRawVal x.re,
    secondTowerRawVal (thirdImagFactor x.im)⟩ : E3)

theorem thirdImagFactor_add (v w : SecondCRing.R) :
    thirdImagFactor (QuadExt.add v w) =
      QuadExt.add (thirdImagFactor v) (thirdImagFactor w) := by
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
    dsimp [thirdImagFactor, QuadExt.add, FirstCRing, quadCRing, cpxCRing,
      Cpx.add] <;> omega


theorem thirdTowerRawVal_zero :
    thirdTowerRawVal (QuadExt.zero : ThirdRing) = (QuadExt.zero : E3) := by
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Prod.ext <;>
    dsimp [thirdTowerRawVal, QuadExt.zero, thirdImagFactor,
      secondTowerRawVal, Q2, q2CRing, q2Zero, SecondCRing, FirstCRing,
      quadCRing, cpxCRing, Cpx.zero] <;> decide

theorem thirdTowerRawVal_one :
    thirdTowerRawVal (QuadExt.one : ThirdRing) = (QuadExt.one : E3) := by
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Prod.ext <;>
    dsimp [thirdTowerRawVal, QuadExt.one, QuadExt.zero, thirdImagFactor,
      secondTowerRawVal, q2CRing, q2One, q2Zero, SecondCRing, FirstCRing,
      quadCRing, cpxCRing, Cpx.one, Cpx.zero] <;> decide

theorem thirdImagFactor_zero :
    thirdImagFactor (QuadExt.zero : SecondRing) = (QuadExt.zero : SecondRing) := by
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
    dsimp [thirdImagFactor, QuadExt.zero, FirstCRing, quadCRing, cpxCRing,
      Cpx.zero] <;> decide

theorem thirdTowerRawVal_ofInt (c : Int) :
    thirdTowerRawVal (QuadExt.ofInt (r := SecondCRing) (a := secondTowerRoot) c) =
      QuadExt.ofInt (r := SLF.ring) (a := a3) c := by
  apply QuadExt.ext
  · change secondTowerRawVal
        (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) c) =
      QuadExt.ofInt (r := q2CRing) (a := a2) c
    rw [secondTowerRawVal_ofInt]
  · change secondTowerRawVal (thirdImagFactor (QuadExt.zero : SecondRing)) =
      (QuadExt.zero : E2)
    rw [thirdImagFactor_zero, secondTowerRawVal_zero]


theorem thirdTowerRawVal_add (x y : ThirdRing)
    (hx : thirdTowerConj.conj x = x) (hy : thirdTowerConj.conj y = y) :
    thirdTowerRawVal (QuadExt.add x y) =
      QuadExt.add (thirdTowerRawVal x) (thirdTowerRawVal y) := by
  apply QuadExt.ext
  · change secondTowerRawVal (QuadExt.add x.re y.re) =
      QuadExt.add (secondTowerRawVal x.re) (secondTowerRawVal y.re)
    exact secondTowerRawVal_add x.re y.re
      (thirdTower_fixed_re_eq x hx) (thirdTower_fixed_re_eq y hy)
  · change secondTowerRawVal
        (thirdImagFactor (QuadExt.add x.im y.im)) =
      QuadExt.add (secondTowerRawVal (thirdImagFactor x.im))
        (secondTowerRawVal (thirdImagFactor y.im))
    rw [thirdImagFactor_add]
    exact secondTowerRawVal_add (thirdImagFactor x.im)
      (thirdImagFactor y.im) (thirdImagFactor_fixed x.im)
      (thirdImagFactor_fixed y.im)

def thirdTowerVal
    (x : {x : thirdTowerConj.rc.ring.R // thirdTowerConj.conj x = x}) : E3 :=
  thirdTowerRawVal x.1

theorem thirdTowerVal_zero :
    thirdTowerVal ⟨thirdTowerConj.rc.ring.zero,
      thirdTowerConj.isConj.conj_zero⟩ = (QuadExt.zero : E3) :=
  thirdTowerRawVal_zero

theorem thirdTowerVal_one :
    thirdTowerVal ⟨thirdTowerConj.rc.ring.one,
      thirdTowerConj.isConj.conj_one⟩ = (QuadExt.one : E3) :=
  thirdTowerRawVal_one

theorem thirdTowerVal_add
    (x y : {x : thirdTowerConj.rc.ring.R // thirdTowerConj.conj x = x}) :
    thirdTowerVal ⟨thirdTowerConj.rc.ring.add x.1 y.1, by
      rw [thirdTowerConj.isConj.conj_add, x.2, y.2]⟩ =
      QuadExt.add (thirdTowerVal x) (thirdTowerVal y) :=
  thirdTowerRawVal_add x.1 y.1 x.2 y.2

theorem thirdTowerVal_ofInt (c : Int) :
    thirdTowerVal ⟨thirdTowerConj.rc.ring.ofInt c,
      thirdTowerConj.isConj.conj_ofInt c⟩ =
      QuadExt.ofInt (r := SLF.ring) (a := a3) c :=
  thirdTowerRawVal_ofInt c

theorem thirdImagFactor_mul_oneMinusQ_fixed (b : SecondRing)
    (hb : secondTowerConj.conj b = b) :
    thirdImagFactor (QuadExt.mul b thirdTowerOneMinusQ) = b := by
  have hc := secondTower_fixed_coords b hb
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
    dsimp [thirdImagFactor, thirdTowerOneMinusQ, secondTowerQ, firstTowerQ,
      firstRoot, secondTowerRoot, QuadExt.mul, QuadExt.add, QuadExt.neg,
      QuadExt.one, QuadExt.zero, SecondRing, FirstCRing, quadCRing, cpxCRing,
      Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] at hc ⊢ <;>
    omega


theorem thirdTowerTwoPlusS2_fixed :
    secondTowerConj.conj thirdTowerTwoPlusS2 = thirdTowerTwoPlusS2 := by
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
    dsimp [thirdTowerTwoPlusS2, secondTowerS2, firstTowerOneMinusQ,
      secondTowerConj, extendRootedConj, extConj, firstTowerConj,
      extendRooted, quadCRing, rootedBaseConj, rootedBase, cpxCRing,
      firstRoot, firstTowerQ, secondTowerQ, QuadExt.add, QuadExt.neg,
      QuadExt.ofInt, QuadExt.zero, QuadExt.one, Cpx.mul, Cpx.add, Cpx.neg,
      Cpx.zero, Cpx.one, cpxConj] <;> decide

theorem secondTowerRawVal_ofInt_two :
    secondTowerRawVal
      (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) 2) =
      (⟨q2OfInt 2, q2Zero⟩ : E2) := by
  rw [secondTowerRawVal_ofInt]
  rfl

theorem thirdTowerRawVal_A :
    secondTowerRawVal thirdTowerTwoPlusS2 = a3 := by
  have h := secondTowerRawVal_add
    (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) 2) secondTowerS2
    (secondTowerConj.isConj.conj_ofInt 2) secondTowerS2_fixed
  dsimp [thirdTowerTwoPlusS2]
  rw [h, secondTowerRawVal_ofInt_two]
  have hs2 : secondTowerRawVal secondTowerS2 = (⟨q2Zero, q2One⟩ : E2) :=
    secondTowerS2_val
  rw [hs2]
  apply QuadExt.ext <;> apply Prod.ext <;>
    dsimp [a3, QuadExt.add, q2CRing, q2Add, q2OfInt, q2Zero, q2One] <;> grind

theorem firstEmbed3_add (a b : SecondRing) :
    QuadExt.add (firstEmbed3 a) (firstEmbed3 b) = firstEmbed3 (QuadExt.add a b) := by
  apply QuadExt.ext
  · rfl
  · exact QuadExt.add_zero (QuadExt.zero : SecondRing)

theorem firstEmbed3_mul (a b : SecondRing) :
    QuadExt.mul (firstEmbed3 a) (firstEmbed3 b) = firstEmbed3 (QuadExt.mul a b) := by
  apply QuadExt.ext
  · change QuadExt.add (QuadExt.mul a b)
        (QuadExt.mul secondTowerRoot
          (QuadExt.mul (QuadExt.zero : SecondRing)
            (QuadExt.zero : SecondRing))) = QuadExt.mul a b
    rw [QuadExt.mul_zero, QuadExt.mul_zero, QuadExt.add_zero]
  · change QuadExt.add (QuadExt.mul a (QuadExt.zero : SecondRing))
        (QuadExt.mul (QuadExt.zero : SecondRing) b) =
      (QuadExt.zero : SecondRing)
    rw [QuadExt.mul_comm (QuadExt.zero : SecondRing) b,
      QuadExt.mul_zero, QuadExt.mul_zero, QuadExt.add_zero]



theorem thirdTowerS3_mul_sq (x : SecondRing) :
    QuadExt.mul (QuadExt.mul (firstEmbed3 x) thirdTowerS3) thirdTowerS3 =
      firstEmbed3 (QuadExt.mul thirdTowerTwoPlusS2 x) := by
  have e := QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot)
    (firstEmbed3 x) thirdTowerS3 thirdTowerS3
  rw [e, thirdTowerS3_sq]
  change QuadExt.mul (firstEmbed3 x) (firstEmbed3 thirdTowerTwoPlusS2) =
    firstEmbed3 (QuadExt.mul thirdTowerTwoPlusS2 x)
  rw [firstEmbed3_mul]
  change firstEmbed3 (QuadExt.mul x thirdTowerTwoPlusS2) =
    firstEmbed3 (QuadExt.mul thirdTowerTwoPlusS2 x)
  rw [QuadExt.mul_comm]


theorem thirdRing_mul_add_right
    (x y z : QuadExt SecondCRing secondTowerRoot) :
    QuadExt.mul (QuadExt.add x y) z =
      QuadExt.add (QuadExt.mul x z) (QuadExt.mul y z) := by
  calc
    QuadExt.mul (QuadExt.add x y) z =
        QuadExt.mul z (QuadExt.add x y) :=
      QuadExt.mul_comm (r := SecondCRing) (a := secondTowerRoot) _ _
    _ = QuadExt.add (QuadExt.mul z x) (QuadExt.mul z y) :=
      QuadExt.mul_add (r := SecondCRing) (a := secondTowerRoot) z x y
    _ = QuadExt.add (QuadExt.mul x z) (QuadExt.mul y z) := by
      rw [QuadExt.mul_comm (r := SecondCRing) (a := secondTowerRoot) z x,
        QuadExt.mul_comm (r := SecondCRing) (a := secondTowerRoot) z y]

theorem thirdTower_bd_sq (b d : SecondRing) :
    QuadExt.mul (QuadExt.mul (firstEmbed3 b) thirdTowerS3)
      (QuadExt.mul (firstEmbed3 d) thirdTowerS3) =
    firstEmbed3 (QuadExt.mul thirdTowerTwoPlusS2
      (QuadExt.mul b d)) := by
  have h1 : QuadExt.mul (firstEmbed3 b) thirdTowerS3 =
      QuadExt.mul thirdTowerS3 (firstEmbed3 b) :=
    QuadExt.mul_comm (r := SecondCRing) (a := secondTowerRoot) _ _
  have h2 : QuadExt.mul (firstEmbed3 d) thirdTowerS3 =
      QuadExt.mul thirdTowerS3 (firstEmbed3 d) :=
    QuadExt.mul_comm (r := SecondCRing) (a := secondTowerRoot) _ _
  -- use calc through reassociation
  have hassoc1 : QuadExt.mul (QuadExt.mul (firstEmbed3 b) thirdTowerS3)
      (QuadExt.mul (firstEmbed3 d) thirdTowerS3) =
      QuadExt.mul (QuadExt.mul (QuadExt.mul (firstEmbed3 b) thirdTowerS3)
        (firstEmbed3 d)) thirdTowerS3 :=
    (QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot) _ _ _).symm
  rw [hassoc1]
  have hassoc2 : QuadExt.mul (QuadExt.mul (firstEmbed3 b) thirdTowerS3)
      (firstEmbed3 d) =
      QuadExt.mul (firstEmbed3 b)
        (QuadExt.mul thirdTowerS3 (firstEmbed3 d)) :=
    QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot) _ _ _
  rw [hassoc2, ← h2]
  have h3 : QuadExt.mul (firstEmbed3 b) (QuadExt.mul (firstEmbed3 d) thirdTowerS3) =
      QuadExt.mul (QuadExt.mul (firstEmbed3 b) (firstEmbed3 d)) thirdTowerS3 :=
    (QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot) _ _ _).symm
  rw [h3, firstEmbed3_mul, thirdTowerS3_mul_sq]


theorem thirdTower_ad (a d : SecondRing) :
    QuadExt.mul (firstEmbed3 a)
      (QuadExt.mul (firstEmbed3 d) thirdTowerS3) =
    QuadExt.mul (firstEmbed3 (QuadExt.mul a d)) thirdTowerS3 := by
  rw [← QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot)
    (firstEmbed3 a) (firstEmbed3 d) thirdTowerS3, firstEmbed3_mul]

theorem thirdTower_bc (b c : SecondRing) :
    QuadExt.mul (QuadExt.mul (firstEmbed3 b) thirdTowerS3)
      (firstEmbed3 c) =
    QuadExt.mul (firstEmbed3 (QuadExt.mul b c)) thirdTowerS3 := by
  calc
    QuadExt.mul (QuadExt.mul (firstEmbed3 b) thirdTowerS3)
        (firstEmbed3 c) =
        QuadExt.mul (firstEmbed3 b)
          (QuadExt.mul thirdTowerS3 (firstEmbed3 c)) :=
      QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot) _ _ _
    _ = QuadExt.mul (firstEmbed3 b)
          (QuadExt.mul (firstEmbed3 c) thirdTowerS3) := by
      rw [QuadExt.mul_comm (r := SecondCRing) (a := secondTowerRoot)
        thirdTowerS3 (firstEmbed3 c)]
    _ = QuadExt.mul (QuadExt.mul (firstEmbed3 b) (firstEmbed3 c))
          thirdTowerS3 :=
      (QuadExt.mul_assoc (r := SecondCRing) (a := secondTowerRoot) _ _ _).symm
    _ = QuadExt.mul (firstEmbed3 (QuadExt.mul b c)) thirdTowerS3 := by
      rw [firstEmbed3_mul]

theorem thirdTower_mul_decomp (a b c d : SecondRing) :
    QuadExt.mul
      (QuadExt.add (firstEmbed3 a)
        (QuadExt.mul (firstEmbed3 b) thirdTowerS3))
      (QuadExt.add (firstEmbed3 c)
        (QuadExt.mul (firstEmbed3 d) thirdTowerS3)) =
    QuadExt.add
      (firstEmbed3 (QuadExt.add (QuadExt.mul a c)
        (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d))))
      (QuadExt.mul
        (firstEmbed3 (QuadExt.add (QuadExt.mul a d)
          (QuadExt.mul b c))) thirdTowerS3) := by
  rw [QuadExt.mul_add (r := SecondCRing) (a := secondTowerRoot)]
  rw [thirdRing_mul_add_right, thirdRing_mul_add_right]
  rw [firstEmbed3_mul, thirdTower_bc, thirdTower_ad, thirdTower_bd_sq]
  have hR1 : firstEmbed3 (QuadExt.add (QuadExt.mul a c)
      (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d))) =
      QuadExt.add (firstEmbed3 (QuadExt.mul a c))
        (firstEmbed3 (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d))) :=
    (firstEmbed3_add _ _).symm
  have hR2 : firstEmbed3 (QuadExt.add (QuadExt.mul a d)
      (QuadExt.mul b c)) =
      QuadExt.add (firstEmbed3 (QuadExt.mul a d))
        (firstEmbed3 (QuadExt.mul b c)) :=
    (firstEmbed3_add _ _).symm
  have hR3 : QuadExt.mul (QuadExt.add (firstEmbed3 (QuadExt.mul a d))
      (firstEmbed3 (QuadExt.mul b c))) thirdTowerS3 =
      QuadExt.add
        (QuadExt.mul (firstEmbed3 (QuadExt.mul a d)) thirdTowerS3)
        (QuadExt.mul (firstEmbed3 (QuadExt.mul b c)) thirdTowerS3) :=
    thirdRing_mul_add_right _ _ _
  rw [hR1, hR2, hR3]
  grind [QuadExt.add_assoc, QuadExt.add_comm, CRing.add_left_comm SecondCRing]

theorem secondTower_fixed_add {a b : SecondRing}
    (ha : secondTowerConj.conj a = a) (hb : secondTowerConj.conj b = b) :
    secondTowerConj.conj (QuadExt.add a b) = QuadExt.add a b := by
  have h := (show secondTowerConj.conj (secondTowerConj.rc.ring.add a b) =
      secondTowerConj.rc.ring.add (secondTowerConj.conj a) (secondTowerConj.conj b)
      from secondTowerConj.isConj.conj_add a b)
  rw [ha, hb] at h
  exact h

theorem secondTower_fixed_mul {a b : SecondRing}
    (ha : secondTowerConj.conj a = a) (hb : secondTowerConj.conj b = b) :
    secondTowerConj.conj (QuadExt.mul a b) = QuadExt.mul a b := by
  have h := (show secondTowerConj.conj (secondTowerConj.rc.ring.mul a b) =
      secondTowerConj.rc.ring.mul (secondTowerConj.conj a) (secondTowerConj.conj b)
      from secondTowerConj.isConj.conj_mul a b)
  rw [ha, hb] at h
  exact h

theorem thirdTowerRawVal_embed_decomp (aa bb : SecondRing)
    (hbb : secondTowerConj.conj bb = bb) :
    thirdTowerRawVal
      (QuadExt.add (firstEmbed3 aa)
        (QuadExt.mul (firstEmbed3 bb) thirdTowerS3)) =
      (⟨secondTowerRawVal aa, secondTowerRawVal bb⟩ : E3) := by
  have hprod_re : (QuadExt.mul (firstEmbed3 bb) thirdTowerS3).re =
      (QuadExt.zero : SecondRing) := by
    change QuadExt.add (QuadExt.mul bb (QuadExt.zero : SecondRing))
      (QuadExt.mul secondTowerRoot
        (QuadExt.mul (QuadExt.zero : SecondRing) thirdTowerOneMinusQ)) =
      (QuadExt.zero : SecondRing)
    rw [QuadExt.mul_zero, QuadExt.mul_comm (QuadExt.zero : SecondRing)
      thirdTowerOneMinusQ, QuadExt.mul_zero, QuadExt.mul_zero,
      QuadExt.add_zero]
  have hprod_im : (QuadExt.mul (firstEmbed3 bb) thirdTowerS3).im =
      QuadExt.mul bb thirdTowerOneMinusQ := by
    change QuadExt.add (QuadExt.mul bb thirdTowerOneMinusQ)
      (QuadExt.mul secondTowerRoot
        (QuadExt.mul (QuadExt.zero : SecondRing) thirdTowerOneMinusQ)) =
      QuadExt.mul bb thirdTowerOneMinusQ
    rw [QuadExt.mul_comm (QuadExt.zero : SecondRing) thirdTowerOneMinusQ,
      QuadExt.mul_zero, QuadExt.mul_zero, QuadExt.add_zero]
  apply QuadExt.ext
  · change secondTowerRawVal
        (QuadExt.add aa
          (QuadExt.mul (firstEmbed3 bb) thirdTowerS3).re) =
      secondTowerRawVal aa
    rw [hprod_re, QuadExt.add_zero]
  · change secondTowerRawVal
        (thirdImagFactor
          (QuadExt.add (QuadExt.zero : SecondRing)
            (QuadExt.mul (firstEmbed3 bb) thirdTowerS3).im)) =
      secondTowerRawVal bb
    rw [hprod_im]
    rw [show QuadExt.add (QuadExt.zero : SecondRing)
        (QuadExt.mul bb thirdTowerOneMinusQ) =
        QuadExt.mul bb thirdTowerOneMinusQ by
      rw [QuadExt.add_comm, QuadExt.add_zero]]
    rw [thirdImagFactor_mul_oneMinusQ_fixed bb hbb]


theorem thirdTowerRawVal_mul (x y : ThirdRing)
    (hx : thirdTowerConj.conj x = x) (hy : thirdTowerConj.conj y = y) :
    thirdTowerRawVal (QuadExt.mul x y) =
      QuadExt.mul (thirdTowerRawVal x) (thirdTowerRawVal y) := by
  let a : SecondRing := x.re
  let b : SecondRing := thirdImagFactor x.im
  let c : SecondRing := y.re
  let d : SecondRing := thirdImagFactor y.im
  have ha : secondTowerConj.conj a = a := thirdTower_fixed_re_eq x hx
  have hb : secondTowerConj.conj b = b := thirdImagFactor_fixed x.im
  have hc : secondTowerConj.conj c = c := thirdTower_fixed_re_eq y hy
  have hd : secondTowerConj.conj d = d := thirdImagFactor_fixed y.im
  have hA : secondTowerConj.conj thirdTowerTwoPlusS2 = thirdTowerTwoPlusS2 :=
    thirdTowerTwoPlusS2_fixed
  have hxeq : x = QuadExt.add (firstEmbed3 a)
      (QuadExt.mul (firstEmbed3 b) thirdTowerS3) :=
    thirdTower_fixed_decomp_explicit x hx
  have hyeq : y = QuadExt.add (firstEmbed3 c)
      (QuadExt.mul (firstEmbed3 d) thirdTowerS3) :=
    thirdTower_fixed_decomp_explicit y hy
  let al : SecondRing := QuadExt.add (QuadExt.mul a c)
    (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d))
  let be : SecondRing := QuadExt.add (QuadExt.mul a d) (QuadExt.mul b c)
  have hac : secondTowerConj.conj (QuadExt.mul a c) = QuadExt.mul a c :=
    secondTower_fixed_mul ha hc
  have hbd : secondTowerConj.conj (QuadExt.mul b d) = QuadExt.mul b d :=
    secondTower_fixed_mul hb hd
  have hA_bd : secondTowerConj.conj
      (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d)) =
      QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d) :=
    secondTower_fixed_mul hA hbd
  have had : secondTowerConj.conj (QuadExt.mul a d) = QuadExt.mul a d :=
    secondTower_fixed_mul ha hd
  have hbc : secondTowerConj.conj (QuadExt.mul b c) = QuadExt.mul b c :=
    secondTower_fixed_mul hb hc
  have hbe : secondTowerConj.conj be = be :=
    secondTower_fixed_add had hbc
  have hxy : QuadExt.mul x y =
      QuadExt.add (firstEmbed3 al)
        (QuadExt.mul (firstEmbed3 be) thirdTowerS3) := by
    rw [hxeq, hyeq]
    exact thirdTower_mul_decomp a b c d
  have hxval : thirdTowerRawVal x =
      (⟨secondTowerRawVal a, secondTowerRawVal b⟩ : E3) := by
    rw [hxeq]
    exact thirdTowerRawVal_embed_decomp a b hb
  have hyval : thirdTowerRawVal y =
      (⟨secondTowerRawVal c, secondTowerRawVal d⟩ : E3) := by
    rw [hyeq]
    exact thirdTowerRawVal_embed_decomp c d hd
  have hprod : thirdTowerRawVal (QuadExt.mul x y) =
      (⟨secondTowerRawVal al, secondTowerRawVal be⟩ : E3) := by
    rw [hxy]
    exact thirdTowerRawVal_embed_decomp al be hbe
  rw [hprod, hxval, hyval]
  apply QuadExt.ext
  · change secondTowerRawVal al =
      QuadExt.add
        (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal c))
        (QuadExt.mul a3
          (QuadExt.mul (secondTowerRawVal b) (secondTowerRawVal d)))
    have h1 := secondTowerRawVal_add (QuadExt.mul a c)
      (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d)) hac hA_bd
    have h2 := secondTowerRawVal_mul a c ha hc
    have h3 := secondTowerRawVal_mul thirdTowerTwoPlusS2 (QuadExt.mul b d) hA hbd
    have h4 := secondTowerRawVal_mul b d hb hd
    have h5 := thirdTowerRawVal_A
    calc
      secondTowerRawVal al =
          QuadExt.add (secondTowerRawVal (QuadExt.mul a c))
            (secondTowerRawVal
              (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d))) := h1
      _ = QuadExt.add
            (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal c))
            (secondTowerRawVal
              (QuadExt.mul thirdTowerTwoPlusS2 (QuadExt.mul b d))) := by
          rw [h2]
      _ = QuadExt.add
            (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal c))
            (QuadExt.mul (secondTowerRawVal thirdTowerTwoPlusS2)
              (secondTowerRawVal (QuadExt.mul b d))) := by
          rw [h3]
      _ = QuadExt.add
            (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal c))
            (QuadExt.mul a3 (secondTowerRawVal (QuadExt.mul b d))) := by
          rw [h5]
      _ = QuadExt.add
            (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal c))
            (QuadExt.mul a3
              (QuadExt.mul (secondTowerRawVal b) (secondTowerRawVal d))) := by
          rw [h4]
  · change secondTowerRawVal be =
      QuadExt.add
        (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal d))
        (QuadExt.mul (secondTowerRawVal b) (secondTowerRawVal c))
    have h1 := secondTowerRawVal_add (QuadExt.mul a d) (QuadExt.mul b c) had hbc
    have h2 := secondTowerRawVal_mul a d ha hd
    have h3 := secondTowerRawVal_mul b c hb hc
    calc
      secondTowerRawVal be =
          QuadExt.add (secondTowerRawVal (QuadExt.mul a d))
            (secondTowerRawVal (QuadExt.mul b c)) := h1
      _ = QuadExt.add
            (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal d))
            (secondTowerRawVal (QuadExt.mul b c)) := by rw [h2]
      _ = QuadExt.add
            (QuadExt.mul (secondTowerRawVal a) (secondTowerRawVal d))
            (QuadExt.mul (secondTowerRawVal b) (secondTowerRawVal c)) := by
          rw [h3]


theorem thirdTowerVal_mul
    (x y : {x : thirdTowerConj.rc.ring.R // thirdTowerConj.conj x = x}) :
    thirdTowerVal ⟨thirdTowerConj.rc.ring.mul x.1 y.1, by
      rw [thirdTowerConj.isConj.conj_mul, x.2, y.2]⟩ =
      QuadExt.mul (thirdTowerVal x) (thirdTowerVal y) :=
  thirdTowerRawVal_mul x.1 y.1 x.2 y.2

def thirdTowerRootRealModel : RootRealModel thirdTowerConj where
  field := thirdOrderedField
  val := thirdTowerVal
  val_zero := thirdTowerVal_zero
  val_one := thirdTowerVal_one
  val_add := thirdTowerVal_add
  val_mul := thirdTowerVal_mul
  val_ofInt := thirdTowerVal_ofInt

end FixedPoint
