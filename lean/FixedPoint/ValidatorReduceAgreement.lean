/-
  FixedPoint/ValidatorReduceAgreement.lean

  Compatibility of the coefficient-level Reduce step with the NTRU
  equation in any ring evaluation model.  For F' = F - k f and
  G' = G - k g, the evaluated NTRU determinant f.G' - g.F' equals
  f.G - g.F, so the Reduce step preserves the NTRU equation checked by the
  validator agreement path.
-/

import FixedPoint.NTRUFFTRing
import FixedPoint.ValidatorNTRUVec

namespace FixedPoint

theorem ringEval_vecSubMul (r : CRing) (z : r.R) (k : Int) (a b : List Int)
    (hlen : a.length = b.length) :
    ringEval r z (vecSubMul k a b) =
      r.add (ringEval r z b)
        (r.neg (r.mul (r.ofInt k) (ringEval r z a))) := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil =>
          simp [ringEval, vecSubMul, r.mul_zero, r.neg_zero, r.add_zero]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases b with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp only [vecSubMul, ringEval, ih bs htail]
          have hcoeff : r.ofInt (b - k * a) =
              r.add (r.ofInt b) (r.neg (r.mul (r.ofInt k) (r.ofInt a))) := by
            have hsub : b - k * a = b + -(k * a) := by omega
            rw [hsub, r.ofInt_add, r.ofInt_neg, r.ofInt_mul]
          rw [hcoeff]
          grind [r.add_assoc, r.add_comm, r.mul_add, r.mul_comm,
            r.neg_add, r.neg_mul, r.mul_assoc, r.add_zero, r.mul_zero,
            r.add_neg, CRing.add_left_comm r, CRing.mul_left_comm r]

theorem ringEval_ntru_preserved (r : CRing) (z : r.R) (k : Int)
    {f g F G : List Int}
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
        (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt 12289) :
    r.add (r.mul (ringEval r z f) (ringEval r z (vecSubMul k g G)))
      (r.neg (r.mul (ringEval r z g) (ringEval r z (vecSubMul k f F)))) =
      r.ofInt 12289 := by
  have hF := ringEval_vecSubMul r z k f F hfF
  have hG := ringEval_vecSubMul r z k g G hgG
  rw [hF, hG]
  grind [r.add_assoc, r.add_comm, r.mul_add, r.mul_comm,
    r.neg_add, r.neg_mul, r.mul_assoc, r.add_zero, r.mul_zero,
    r.add_neg, CRing.add_left_comm r, CRing.mul_left_comm r]


def reduceFGQuot (f g F G : List Int) : Int :=
  reduceQuot (dot f F + dot g G) (dot f f + dot g g)

def reduceFGStep (f g F G : List Int) : List Int × List Int :=
  let k := reduceFGQuot f g F G
  (vecSubMul k f F, vecSubMul k g G)

def reduceFGLoop : Nat → List Int → List Int → List Int → List Int →
    List Int × List Int
  | 0, _, _, F, G => (F, G)
  | fuel + 1, f, g, F, G =>
      if reduceFGQuot f g F G = 0 then
        (F, G)
      else
        let k := reduceFGQuot f g F G
        reduceFGLoop fuel f g (vecSubMul k f F) (vecSubMul k g G)

theorem reduceFGLoop_is_reduction (fuel : Nat) (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length) :
    ∃ k : Int, reduceFGLoop fuel f g F G =
      (vecSubMul k f F, vecSubMul k g G) := by
  induction fuel generalizing F G with
  | zero =>
      refine ⟨0, ?_⟩
      apply Prod.ext
      · exact (vecSubMul_zero_eq f F hfF).symm
      · exact (vecSubMul_zero_eq g G hgG).symm
  | succ fuel ih =>
      by_cases hzero : reduceFGQuot f g F G = 0
      · refine ⟨0, ?_⟩
        simp [reduceFGLoop, hzero]
        constructor
        · exact (vecSubMul_zero_eq f F hfF).symm
        · exact (vecSubMul_zero_eq g G hgG).symm
      · let k := reduceFGQuot f g F G
        have hFlen : f.length = (vecSubMul k f F).length := by
          rw [length_vecSubMul k f F hfF]
          exact hfF
        have hGlen : g.length = (vecSubMul k g G).length := by
          rw [length_vecSubMul k g G hgG]
          exact hgG
        obtain ⟨k', hk'⟩ := ih (vecSubMul k f F) (vecSubMul k g G) hFlen hGlen
        refine ⟨k' + k, ?_⟩
        have hstep : reduceFGLoop (fuel + 1) f g F G =
            reduceFGLoop fuel f g (vecSubMul k f F) (vecSubMul k g G) := by
          simp [reduceFGLoop, hzero, k]
        rw [hstep, hk']
        apply Prod.ext
        · dsimp
          rw [vecSubMul_comp]
        · dsimp
          rw [vecSubMul_comp]

theorem reduceFGLoop_ntru_preserved (r : CRing) (z : r.R) (fuel : Nat)
    {f g F G : List Int}
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
        (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt 12289) :
    let R := reduceFGLoop fuel f g F G
    r.add (r.mul (ringEval r z f) (ringEval r z R.2))
      (r.neg (r.mul (ringEval r z g) (ringEval r z R.1))) =
      r.ofInt 12289 := by
  obtain ⟨k, hk⟩ := reduceFGLoop_is_reduction fuel f g F G hfF hgG
  dsimp
  rw [hk]
  exact ringEval_ntru_preserved r z k hfF hgG hntru
theorem reduceFGLoop_stop_projection_bound (fuel : Nat)
    (f g F G : List Int)
    (hb1 : 0 < dot f f + dot g g)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0) :
    2 * (dot f (reduceFGLoop fuel f g F G).1 +
          dot g (reduceFGLoop fuel f g F G).2) ≤
        dot f f + dot g g ∧
      -(dot f f + dot g g) ≤
        2 * (dot f (reduceFGLoop fuel f g F G).1 +
          dot g (reduceFGLoop fuel f g F G).2) :=
  reduceQuot_zero_projection_bound hb1 hstop


/-- Degree-1 polynomial NTRU witness f=[-74,-73], g=[-73], F=[69,-98],
    G=[-98].  The NTRU equation holds exactly, the infinity norm of (F,G)
    is 98 <= 127, the Gram-Schmidt bound holds (||b1||^2 = 16134 <= 16823
    and q^2 <= 16823*16134), but the projection inner product is 9202,
    violating 2*|<b2,b1>| <= ||b1||^2. -/
theorem nonreduced_polynomial_witness :
    polySub (polyMul [-74, -73] [-98]) (polyMul [-73] [69, -98]) =
      [12289, 0] ∧
    ((69 : Int).natAbs ≤ 127) ∧
    (((-98 : Int).natAbs ≤ 127)) ∧
    (dot [-74, -73] [-74, -73] + dot [-73] [-73] = 16134) ∧
    (dot [-74, -73] [69, -98] + dot [-73] [-98] = 9202) ∧
    16134 < 2 * 9202 ∧
    12289 * 12289 ≤ 16823 * 16134 := by
  decide


theorem reduceFGLoop_reduced_norm_bound (fuel : Nat)
    (f g F G : List Int) {b2starsq : Int}
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hstar : b2starsq ≤ 16823)
    (hdecomp :
      (dot f f + dot g g) *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) =
        (dot f f + dot g g) * b2starsq +
          (dot f (reduceFGLoop fuel f g F G).1 +
            dot g (reduceFGLoop fuel f g F G).2) *
          (dot f (reduceFGLoop fuel f g F G).1 +
            dot g (reduceFGLoop fuel f g F G).2))
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0) :
    dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
      dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2 ≤ 21029 := by
  have hproj := reduceFGLoop_stop_projection_bound fuel f g F G hb1pos hstop
  exact reduced_b2_norm_bound hb1pos hproj hstar hB1 hdecomp


theorem reduceFGLoop_lengths (fuel : Nat) (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length) :
    let R := reduceFGLoop fuel f g F G
    f.length = R.1.length ∧ g.length = R.2.length := by
  obtain ⟨k, hk⟩ := reduceFGLoop_is_reduction fuel f g F G hfF hgG
  dsimp
  rw [hk]
  constructor
  · rw [length_vecSubMul k f F hfF]
    exact hfF
  · rw [length_vecSubMul k g G hgG]
    exact hgG

end FixedPoint
