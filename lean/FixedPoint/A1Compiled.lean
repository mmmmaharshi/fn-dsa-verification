import FixedPoint.A1Bridge
import FixedPoint.CorrectionClosed

namespace FixedPoint

/-- The modeled compiled correction loop for raw input `x` and raw
    pre-correction reciprocal `pre`. -/
def corrLoopResult (x pre : Int) : CorrLoopResult :=
  let X := Int.toNat x
  let D := Int.toNat pre
  let x0 := X % limbBase
  let x1 := (X / limbBase) % limbBase
  let x2 := (X / limbBase ^ 2) % limbBase
  let d0 := D % limbBase
  let d1 := (D / limbBase) % limbBase
  let d2 := (D / limbBase ^ 2) % limbBase
  let q := mul96Model x0 x1 x2 d0 d1 d2
  let xs := [x0, x1, x2, 0, 0, 0]
  let t := doubleLimbsC q
  corrLoopAux 0 0 0 0 t xs corrConstLimbs

theorem fprInv_compiled_A1_contract {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    let pre := fprInvPre x k d96 y
    let R := recipStageFinal d96 y
    let r := corrLoopResult x pre
    (u192ShrRn96Ct
      (Int.toNat R % limbBase)
      ((Int.toNat R / limbBase) % limbBase)
      ((Int.toNat R / limbBase ^ 2) % limbBase)
      ((Int.toNat R / limbBase ^ 3) % limbBase)
      0 0 (94 - k) =
        splitLow96 (Int.toNat pre)) ∧
    (pre + ((r.up : Nat) : Int) - ((r.dn : Nat) : Int) =
        fprInvModel x k d96 y) ∧
    ((fprInvModel x k d96 y - 1) * x ≤ pow2 128 ∧
      pow2 128 ≤ (fprInvModel x k d96 y + 1) * x) := by
  let pre := fprInvPre x k d96 y
  let R := recipStageFinal d96 y
  let r := corrLoopResult x pre
  have hshift := fprInvModel_contract_via_u192 hxlo hk1 hk31 hdrel hdlo hdhi
    hy0 hy64 hE
  have hxpos : 0 < x := by
    have hp : (0 : Int) < pow2 64 := by decide
    omega
  have hcorr := fprInv_compiled_correction_value hxlo hk1 hk31 hdrel hdlo hdhi
    hy0 hy64 hE hxpos
  have hcorr' : pre + ((r.up : Nat) : Int) - ((r.dn : Nat) : Int) =
      fprInvCorrection x pre := by
    dsimp [r, corrLoopResult, pre]
    exact hcorr
  have hmodel : fprInvCorrection x pre = fprInvModel x k d96 y := by
    dsimp [fprInvModel, pre]
  refine ⟨?_, ?_, hshift.2⟩
  · exact hshift.1
  · rw [hcorr', hmodel]

end FixedPoint
