import FixedPoint.ThirdTowerField
namespace FixedPoint

def thirdImagFactor (v : SecondRing) : SecondRing :=
  let d1 : Int := - v.re.re.im
  let c1 : Int := v.re.im.re + v.re.re.im
  let d0 : Int := - v.re.im.im - v.re.im.re
  let c0 : Int := v.re.re.re + v.re.im.im + v.re.im.re + v.re.re.im
  let C : FirstCRing.R :=
    (⟨Cpx.mk c0 0, Cpx.mk c1 (-c1)⟩ : FirstCRing.R)
  let D : FirstCRing.R :=
    (⟨Cpx.mk (d0 + d1) (-d1), Cpx.mk d1 (-d0 - d1)⟩ : FirstCRing.R)
  (⟨C, D⟩ : SecondRing)

theorem thirdImagFactor_re_fixed (v : SecondRing) :
    firstTowerConj.conj (thirdImagFactor v).re = (thirdImagFactor v).re := by
  rw [firstTowerConj_apply]
  dsimp [thirdImagFactor]
  apply QuadExt.ext <;> apply Cpx.ext <;>
    dsimp [cpxConj, Cpx.mul, Cpx.neg, Cpx.add, Cpx.zero, Cpx.one] <;> omega

theorem thirdImagFactor_fixed (v : SecondRing) :
    secondTowerConj.conj (thirdImagFactor v) = thirdImagFactor v := by
  dsimp [secondTowerConj, extendRootedConj, extConj]
  apply QuadExt.ext
  · exact thirdImagFactor_re_fixed v
  · rw [firstTower_q_eq]
    dsimp [thirdImagFactor, secondTowerQ, firstTowerQ, extConj, firstTowerConj,
      extendRootedConj, extendRooted, quadCRing, rootedBaseConj, rootedBase,
      cpxCRing, firstRoot, QuadExt.neg, QuadExt.mul, QuadExt.zero, QuadExt.one,
      Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one, cpxConj]
    simp only [ringPow_one_eq] at *
    apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [FirstCRing, quadCRing, cpxCRing, Cpx.mul, Cpx.add, Cpx.neg,
        Cpx.zero, Cpx.one] <;> omega


theorem thirdImagFactor_mul_oneMinusQ {v : SecondRing}
    (hv : v = secondTowerConj.rc.ring.neg
      (secondTowerConj.rc.ring.mul (secondTowerConj.conj v) secondTowerQ)) :
    QuadExt.mul (thirdImagFactor v) thirdTowerOneMinusQ = v := by
  dsimp [secondTowerConj, extendRootedConj, extConj] at hv ⊢
  rw [firstTower_q_eq] at hv
  have hv1 := congrArg (fun z : SecondRing => z.re.re.re) hv
  have hv2 := congrArg (fun z : SecondRing => z.re.re.im) hv
  have hv3 := congrArg (fun z : SecondRing => z.re.im.re) hv
  have hv4 := congrArg (fun z : SecondRing => z.re.im.im) hv
  have hv5 := congrArg (fun z : SecondRing => z.im.re.re) hv
  have hv6 := congrArg (fun z : SecondRing => z.im.re.im) hv
  have hv7 := congrArg (fun z : SecondRing => z.im.im.re) hv
  have hv8 := congrArg (fun z : SecondRing => z.im.im.im) hv
  dsimp [secondTowerQ, firstTowerQ, extConj, extendRootedConj, firstTowerConj,
    extendRooted, quadCRing, rootedBaseConj, rootedBase,
    cpxCRing, firstRoot, firstTowerOneMinusQ, thirdTowerOneMinusQ,
    QuadExt.neg, QuadExt.mul, QuadExt.add, QuadExt.one, QuadExt.zero]
    at hv hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 ⊢
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
    dsimp [thirdImagFactor, secondTowerQ, firstTowerOneMinusQ,
      FirstCRing, firstTowerQ, firstRoot, quadCRing, cpxCRing, qRoot,
      QuadExt.neg, QuadExt.mul, QuadExt.add, QuadExt.one, QuadExt.zero,
      Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one, cpxConj]
      at hv hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 ⊢
  simp only [ringPow_one_eq] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 ⊢
  all_goals omega


abbrev ThirdRing := QuadExt SecondCRing secondTowerRoot

def firstEmbed3 (a : SecondRing) : ThirdRing :=
  (⟨a, (QuadExt.zero : SecondRing)⟩ : ThirdRing)

theorem thirdTower_fixed_re_eq (x : ThirdRing)
    (hx : thirdTowerConj.conj x = x) :
    secondTowerConj.conj x.re = x.re := by
  have hre := congrArg QuadExt.re hx
  dsimp [thirdTowerConj, extendRootedConj, extConj] at hre
  exact hre

theorem thirdTower_fixed_im_eq (x : ThirdRing)
    (hx : thirdTowerConj.conj x = x) :
    x.im = secondTowerConj.rc.ring.neg
      (secondTowerConj.rc.ring.mul (secondTowerConj.conj x.im)
        (ringPow secondTowerConj.rc.ring secondTowerConj.rc.root
          (secondTowerConj.rc.n - 1))) := by
  have him := congrArg QuadExt.im hx
  dsimp [thirdTowerConj, extendRootedConj, extConj] at him
  exact him.symm

theorem thirdTower_fixed_decomp_explicit (x : ThirdRing)
    (hx : thirdTowerConj.conj x = x) :
    x = QuadExt.add (firstEmbed3 x.re)
      (QuadExt.mul (firstEmbed3 (thirdImagFactor x.im)) thirdTowerS3) := by
  have him := thirdTower_fixed_im_eq x hx
  rw [secondTower_q_eq] at him
  have hb := thirdImagFactor_mul_oneMinusQ him
  clear hx
  apply QuadExt.ext
  · apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [firstEmbed3, QuadExt.add, QuadExt.mul, thirdTowerS3,
        thirdTowerOneMinusQ, secondTowerQ, secondTowerRoot, firstRoot,
        firstTowerQ, firstTowerOneMinusQ, FirstCRing, SecondCRing,
        quadCRing, cpxCRing, QuadExt.zero, QuadExt.one, Cpx.mul, Cpx.add,
        Cpx.neg, Cpx.zero, Cpx.one] at hb ⊢ <;> grind
  · apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [firstEmbed3, QuadExt.add, QuadExt.mul, thirdTowerS3,
        thirdTowerOneMinusQ, secondTowerQ, secondTowerRoot, firstRoot,
        firstTowerQ, firstTowerOneMinusQ, FirstCRing, SecondCRing,
        quadCRing, cpxCRing, QuadExt.zero, QuadExt.one, Cpx.mul, Cpx.add,
        Cpx.neg, Cpx.zero, Cpx.one] at hb ⊢ <;> grind

end FixedPoint
