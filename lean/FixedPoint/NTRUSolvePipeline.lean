/-
  FixedPoint/NTRUSolvePipeline.lean

  Connects the frequency-domain NTT numerator/denominator identity, the FXR
  rounded quotient list, coefficient-list polynomial Reduce, recomputed-G,
  and depth-0 congruence-to-integer recovery into one model path.
-/

import FixedPoint.NTRUSolveFXR
import FixedPoint.NTRUSolveNTT

namespace FixedPoint

def fxrBabaiReduced (num den f g F G : List Int) : List Int × List Int :=
  let k := fxrBabaiK num den
  (polySub F (polyMul k f), polySub G (polyMul k g))

theorem fxrBabaiReduced_ntru_eval (r : CRing) (z : r.R)
    (num den f g F G : List Int) {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    let P := fxrBabaiReduced num den f g F G
    r.add (r.mul (ringEval r z f) (ringEval r z P.2))
      (r.neg (r.mul (ringEval r z g) (ringEval r z P.1))) = r.ofInt q := by
  intro P
  exact fxrBabaiReduce_ntru_preserved r z num den f g F G hntru

theorem fxrBabaiReduced_recomputeG (r : CRing) (z : r.R)
    (num den f g F G : List Int) {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    let P := fxrBabaiReduced num den f g F G
    r.mul (ringEval r z f) (ringEval r z P.2) =
      r.add (r.ofInt q)
        (r.mul (ringEval r z g) (ringEval r z P.1)) := by
  intro P
  exact fxrBabaiReduce_recomputeG r z num den f g F G hntru

theorem fxrBabaiReduced_ntt_identity (r : CRing) (z zInv : r.R)
    (num den f g F G : List Int) {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    let P := fxrBabaiReduced num den f g F G
    r.mul (ringEval r z f) (nttNumHat r z zInv f g P.1 P.2) =
      r.add (r.mul (ringEval r z P.1) (nttDenHat r z zInv f g))
        (r.mul (r.ofInt q) (adjEval r zInv g)) := by
  intro P
  have hntru' := fxrBabaiReduced_ntru_eval r z num den f g F G hntru
  exact ntt_num_den_identity r z zInv q f g P.1 P.2 hntru'

theorem fxrBabaiReduced_depth0_recovery_512
    (num den f g F G : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 512) (hgl : g.length ≤ 512)
    (hF' : listAbsLe 127 (fxrBabaiReduced num den f g F G).1)
    (hG' : listAbsLe 127 (fxrBabaiReduced num den f g F G).2)
    (hmod : ∀ i : Nat, i < 512 →
      ∃ h : Int,
        (foldMod 512 (polySub
          (polyMul f (fxrBabaiReduced num den f g F G).2)
          (polyMul g (fxrBabaiReduced num den f g F G).1))).getD i 0 =
          (if i = 0 then (12289 : Int) else 0) + p0 * h)
    {i : Nat} (hi : i < 512) :
    (foldMod 512 (polySub
      (polyMul f (fxrBabaiReduced num den f g F G).2)
      (polyMul g (fxrBabaiReduced num den f g F G).1))).getD i 0 =
      (if i = 0 then (12289 : Int) else 0) := by
  exact depth0_integer_recovery_512 hf hg hF' hG' hfl hgl hmod hi

theorem fxrBabaiReduced_depth0_recovery_1024
    (num den f g F G : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 1024) (hgl : g.length ≤ 1024)
    (hF' : listAbsLe 127 (fxrBabaiReduced num den f g F G).1)
    (hG' : listAbsLe 127 (fxrBabaiReduced num den f g F G).2)
    (hmod : ∀ i : Nat, i < 1024 →
      ∃ h : Int,
        (foldMod 1024 (polySub
          (polyMul f (fxrBabaiReduced num den f g F G).2)
          (polyMul g (fxrBabaiReduced num den f g F G).1))).getD i 0 =
          (if i = 0 then (12289 : Int) else 0) + p0 * h)
    {i : Nat} (hi : i < 1024) :
    (foldMod 1024 (polySub
      (polyMul f (fxrBabaiReduced num den f g F G).2)
      (polyMul g (fxrBabaiReduced num den f g F G).1))).getD i 0 =
      (if i = 0 then (12289 : Int) else 0) := by
  exact depth0_integer_recovery_1024 hf hg hF' hG' hfl hgl hmod hi

end FixedPoint
