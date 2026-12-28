/-
  FixedPoint/ValidatorOrthDecomp.lean

  Orthogonal decomposition of a coefficient vector b2 relative to b1:
    w = ||b1||^2 * b2 - <b2,b1> * b1,
  which is orthogonal to b1 and satisfies
    ||b1||^4 * ||b2||^2 = ||b1||^2 * <b2,b1>^2 + ||w||^2.
  Combined with the Gram-Schmidt bound ||b2^*||^2 <= 16823 (i.e.
  ||w||^2 <= 16823 * ||b1||^4) and reducedness 2*|<b2,b1>| <= ||b1||^2,
  this gives ||b2||^2 <= 21029 without assuming an integer orthogonal norm.
-/

import FixedPoint.ValidatorReduceAgreement
import FixedPoint.FFTCauchy

namespace FixedPoint

theorem length_negList (a : List Int) : (negList a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [negList, ih]

def vecScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => c * a :: vecScale c as

def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vecAdd as bs

def orthVec (b1 b2 : List Int) : List Int :=
  vecAdd (vecScale (dot b1 b1) b2) (vecScale (-(dot b1 b2)) b1)

theorem dot_vecScale (u v : List Int) (c : Int)
    (hlen : u.length = v.length) :
    dot u (vecScale c v) = c * dot u v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => simp [dot, vecScale]
      | cons a as => simp at hlen
  | cons a as ih =>
      cases v with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp only [dot, vecScale, ih bs htail]
          grind

theorem dot_vecAdd (u v w : List Int)
    (hlen1 : u.length = v.length) (hlen2 : u.length = w.length) :
    dot u (vecAdd v w) = dot u v + dot u w := by
  induction u generalizing v w with
  | nil =>
      cases v <;> cases w <;> simp [dot, vecAdd]
  | cons a as ih =>
      cases v with
      | nil => simp at hlen1
      | cons b bs =>
          cases w with
          | nil => simp at hlen2
          | cons c cs =>
              simp only [List.length_cons] at hlen1 hlen2
              have h1 : as.length = bs.length := by omega
              have h2 : as.length = cs.length := by omega
              simp only [dot, vecAdd, ih bs cs h1 h2]
              grind

theorem dot_comm (u v : List Int) (hlen : u.length = v.length) :
    dot u v = dot v u := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => simp [dot]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases v with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp only [dot, ih bs htail]
          grind

theorem length_vecScale (c : Int) (v : List Int) :
    (vecScale c v).length = v.length := by
  induction v with
  | nil => rfl
  | cons a as ih => simp [vecScale, ih]

theorem length_vecAdd (u v : List Int) (hlen : u.length = v.length) :
    (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases v with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp [vecAdd, ih bs htail]

theorem dot_vecAdd_left (u v w : List Int)
    (hlen1 : u.length = w.length) (hlen2 : v.length = w.length) :
    dot (vecAdd u v) w = dot u w + dot v w := by
  have huv : u.length = v.length := by omega
  have hlenw : (vecAdd u v).length = w.length := by
    rw [length_vecAdd u v huv]
    exact hlen1
  have hwu : w.length = u.length := hlen1.symm
  have hwv : w.length = v.length := hlen2.symm
  rw [dot_comm (vecAdd u v) w hlenw, dot_vecAdd w u v hwu hwv]
  rw [dot_comm w u hwu, dot_comm w v hwv]

theorem dot_orthVec_zero (b1 b2 : List Int)
    (hlen : b1.length = b2.length) :
    dot b1 (orthVec b1 b2) = 0 := by
  dsimp [orthVec]
  have hA : b1.length = (vecScale (dot b1 b1) b2).length := by
    rw [length_vecScale]; exact hlen
  have hB : b1.length = (vecScale (-(dot b1 b2)) b1).length := by
    rw [length_vecScale]
  rw [dot_vecAdd b1 (vecScale (dot b1 b1) b2)
    (vecScale (-(dot b1 b2)) b1) hA hB]
  rw [dot_vecScale b1 b2 (dot b1 b1) hlen]
  rw [dot_vecScale b1 b1 (-(dot b1 b2)) (by rfl)]
  grind

theorem orthVec_decomp (b1 b2 : List Int)
    (hlen : b1.length = b2.length) :
    (dot b1 b1) ^ 2 * dot b2 b2 =
      (dot b1 b1) * (dot b1 b2) ^ 2 +
        dot (orthVec b1 b2) (orthVec b1 b2) := by
  let A := vecScale (dot b1 b1) b2
  let B := vecScale (-(dot b1 b2)) b1
  let w := vecAdd A B
  have hA : A.length = b2.length := length_vecScale _ _
  have hB : B.length = b1.length := length_vecScale _ _
  have hAB : A.length = B.length := by
    rw [hA, hB]; exact hlen.symm
  have hwlen : w.length = b2.length := by
    dsimp [w]; rw [length_vecAdd A B hAB, hA]
  have hBlen : B.length = b2.length := by rw [hB, hlen]
  have hwA_len : w.length = A.length := hwlen.trans hA.symm
  have hwB_len : w.length = B.length := hwlen.trans hBlen.symm
  have hwA : dot w w = dot A A + 2 * dot A B + dot B B := by
    have h1 : dot w w = dot w A + dot w B := by
      dsimp [w]
      exact dot_vecAdd w A B hwA_len hwB_len
    have h2 : dot w A = dot A A + dot A B := by
      rw [dot_comm w A hwA_len]
      dsimp [w]
      exact dot_vecAdd A A B rfl hAB
    have h3 : dot w B = dot A B + dot B B := by
      rw [dot_comm w B hwB_len]
      dsimp [w]
      rw [dot_vecAdd B A B hAB.symm rfl, dot_comm B A hAB.symm]
    rw [h1, h2, h3]
    grind
  have hAA : dot A A = (dot b1 b1) ^ 2 * dot b2 b2 := by
    dsimp [A]
    rw [dot_vecScale A b2 (dot b1 b1) hA]
    have hAcomm : dot A b2 = dot b2 A := dot_comm A b2 (by rw [hA])
    rw [hAcomm]
    dsimp [A]
    rw [dot_vecScale b2 b2 (dot b1 b1) (by rfl)]
    grind
  have hABval : dot A B = -((dot b1 b1) * (dot b1 b2) ^ 2) := by
    dsimp [A, B]
    rw [dot_vecScale (vecScale (dot b1 b1) b2) b1 (-(dot b1 b2))
      (by rw [length_vecScale, hlen])]
    have hAcomm : dot (vecScale (dot b1 b1) b2) b1 =
        dot b1 (vecScale (dot b1 b1) b2) :=
      dot_comm _ _ (by rw [length_vecScale, hlen])
    rw [hAcomm, dot_vecScale b1 b2 (dot b1 b1) hlen]
    grind
  have hBB : dot B B = (dot b1 b1) * (dot b1 b2) ^ 2 := by
    dsimp [B]
    rw [dot_vecScale B b1 (-(dot b1 b2)) (by rw [hB])]
    have hBcomm : dot B b1 = dot b1 B := dot_comm B b1 (by rw [hB])
    rw [hBcomm]
    dsimp [B]
    rw [dot_vecScale b1 b1 (-(dot b1 b2)) (by rfl)]
    grind
  dsimp [orthVec]
  change (dot b1 b1) ^ 2 * dot b2 b2 =
    (dot b1 b1) * (dot b1 b2) ^ 2 + dot w w
  rw [hwA, hAA, hABval, hBB]
  grind

theorem reduced_b2_norm_bound_orth {b1sq b2sq inner wSq : Int}
    (hb1 : 0 < b1sq)
    (hinner : 2 * inner ≤ b1sq ∧ -b1sq ≤ 2 * inner)
    (hB1 : b1sq ≤ 16823)
    (hw : wSq ≤ 16823 * b1sq ^ 2)
    (hdecomp : b1sq ^ 2 * b2sq = b1sq * inner ^ 2 + wSq) :
    b2sq ≤ 21029 := by
  have hb1_nonneg : 0 ≤ b1sq := by omega
  have h4inner : 4 * (inner * inner) ≤ b1sq * b1sq := by
    by_cases h0 : 0 ≤ inner
    · have h2 : 0 ≤ 2 * inner := by omega
      have hsq := Int.mul_le_mul hinner.1 hinner.1 h2 hb1_nonneg
      have hEq : (2 * inner) * (2 * inner) = 4 * (inner * inner) := by grind
      rwa [hEq] at hsq
    · have hneg : 0 ≤ -(2 * inner) := by omega
      have hk : -(2 * inner) ≤ b1sq := by omega
      have hsq := Int.mul_le_mul hk hk hneg hb1_nonneg
      have hEq : (-(2 * inner)) * (-(2 * inner)) = 4 * (inner * inner) := by grind
      rwa [hEq] at hsq
  have h4inner2 : 4 * (inner ^ 2) ≤ b1sq ^ 2 := by grind
  have hmul : 4 * (b1sq * inner ^ 2) ≤ b1sq * b1sq ^ 2 := by
    have := Int.mul_le_mul_of_nonneg_left h4inner2 hb1_nonneg
    grind
  have hw4 : 4 * wSq ≤ 4 * (16823 * b1sq ^ 2) := by omega
  have hdecomp4 : 4 * (b1sq ^ 2 * b2sq) =
      4 * (b1sq * inner ^ 2) + 4 * wSq := by grind
  have hle : 4 * (b1sq ^ 2 * b2sq) ≤
      b1sq * b1sq ^ 2 + 4 * (16823 * b1sq ^ 2) := by omega
  have hb1sq_nonneg : 0 ≤ b1sq ^ 2 := by
    have h := Int.sq_nonneg b1sq
    grind
  have hB1cube : b1sq * b1sq ^ 2 ≤ 16823 * b1sq ^ 2 := by
    have h := Int.mul_le_mul_of_nonneg_left hB1 hb1sq_nonneg
    rw [Int.mul_comm (b1sq ^ 2) b1sq, Int.mul_comm (b1sq ^ 2) 16823] at h
    exact h
  have hle2 : 4 * (b1sq ^ 2 * b2sq) ≤ b1sq ^ 2 * 84115 := by
    have hb1sq2 : b1sq ^ 2 = b1sq * b1sq := by grind
    have hB1cube' : b1sq * (b1sq * b1sq) ≤ 16823 * (b1sq * b1sq) := by
      rw [← hb1sq2]
      exact hB1cube
    have hsum_le : b1sq * b1sq ^ 2 + 4 * (16823 * b1sq ^ 2) ≤
        b1sq ^ 2 * 84115 := by
      rw [hb1sq2]
      have h := Int.add_le_add hB1cube'
        (Int.le_refl (4 * (16823 * (b1sq * b1sq))))
      have hEq : 16823 * (b1sq * b1sq) + 4 * (16823 * (b1sq * b1sq)) =
          (b1sq * b1sq) * 84115 := by grind
      rwa [hEq] at h
    exact Int.le_trans hle hsum_le
  have hEqL : 4 * (b1sq ^ 2 * b2sq) = b1sq ^ 2 * (4 * b2sq) := by grind
  rw [hEqL] at hle2
  have hb1sq_pos : 0 < b1sq ^ 2 := by
    have hEq : b1sq ^ 2 = b1sq * b1sq := by grind
    rw [hEq]
    exact Int.mul_pos hb1 hb1
  have hle3 : 4 * b2sq ≤ 84115 := Int.le_of_mul_le_mul_left hle2 hb1sq_pos
  omega


theorem reduceFGLoop_orth_norm_bound (fuel : Nat)
    (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hw : dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      16823 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0) :
    dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
      dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2 ≤ 21029 := by
  let R := reduceFGLoop fuel f g F G
  have hlen := reduceFGLoop_lengths fuel f g F G hfF hgG
  have hfR : f.length = R.1.length := hlen.1
  have hgR : g.length = R.2.length := hlen.2
  have hb1len : (b1Vec f g).length = (b2Vec R.1 R.2).length := by
    dsimp [b1Vec, b2Vec]
    simp [List.length_append, length_negList]
    omega
  have hdecomp := orthVec_decomp (b1Vec f g) (b2Vec R.1 R.2) hb1len
  have hb1sq_eq : dot (b1Vec f g) (b1Vec f g) = dot f f + dot g g :=
    dot_b1_b1 f g
  have hinner_eq : dot (b1Vec f g) (b2Vec R.1 R.2) =
      dot f R.1 + dot g R.2 :=
    dot_b1_b2 f g R.1 R.2 hfR hgR
  have hb2sq_eq : dot (b2Vec R.1 R.2) (b2Vec R.1 R.2) =
      dot R.1 R.1 + dot R.2 R.2 :=
    dot_b1_b2 R.1 R.2 R.1 R.2 (by rfl) (by rfl)
  rw [hb1sq_eq, hinner_eq, hb2sq_eq] at hdecomp
  have hproj := reduceFGLoop_stop_projection_bound fuel f g F G hb1pos hstop
  exact reduced_b2_norm_bound_orth hb1pos hproj hB1 hw hdecomp


theorem validator_gs_threshold :
    (13689 : Int) * 12289 < (16823 : Int) * 10000 := by decide

theorem scaled_gs_bound_of_validator_threshold {wSq b1sq : Int}
    (h : 10000 * wSq ≤ 13689 * 12289 * b1sq ^ 2) :
    wSq ≤ 16823 * b1sq ^ 2 := by
  have hnum : (13689 : Int) * 12289 < (16823 : Int) * 10000 :=
    validator_gs_threshold
  have hb1sq2 : 0 ≤ b1sq ^ 2 := Int.sq_nonneg b1sq
  have h1 : 13689 * 12289 * b1sq ^ 2 ≤
      16823 * 10000 * b1sq ^ 2 :=
    Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hnum) hb1sq2
  have h2 : 10000 * wSq ≤ 10000 * (16823 * b1sq ^ 2) := by
    have h3 := Int.le_trans h h1
    grind
  exact Int.le_of_mul_le_mul_left h2 (by decide)

theorem reduceFGLoop_validator_orth_norm_bound (fuel : Nat)
    (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hgs : 10000 * dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      13689 * 12289 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0) :
    dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
      dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2 ≤ 21029 := by
  have hw : dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      16823 * (dot f f + dot g g) ^ 2 :=
    scaled_gs_bound_of_validator_threshold hgs
  exact reduceFGLoop_orth_norm_bound fuel f g F G hfF hgG hb1pos hB1 hw hstop


theorem reduceFGLoop_validator_djj_bound_512 (fuel : Nat)
    (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hgs : 10000 * dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      13689 * 12289 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0)
    {sFG rt3 : Int} (hrt3 : 0 ≤ rt3)
    (hFFT : sFG ≤ 512 *
      (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
       dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
      (pow2 64) ^ 2)
    (hdet : 12289 ^ 2 * (pow2 64) ^ 4 ≤ rt3 * sFG) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤ (512 * 21029 * pow2 64) * rt3 ∧
      (512 * 21029 : Int) * pow2 64 < pow2 95 := by
  have hb2 := reduceFGLoop_validator_orth_norm_bound fuel f g F G
    hfF hgG hb1pos hB1 hgs hstop
  have hsFG : sFG ≤ 512 * 21029 * (pow2 64) ^ 2 := by
    have h1 : 512 *
        (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
         dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
        (pow2 64) ^ 2 ≤ 512 * 21029 * (pow2 64) ^ 2 := by
      have hb2' : dot (reduceFGLoop fuel f g F G).1
          (reduceFGLoop fuel f g F G).1 +
          dot (reduceFGLoop fuel f g F G).2
            (reduceFGLoop fuel f g F G).2 ≤ 21029 := hb2
      have hm := Int.mul_le_mul_of_nonneg_left hb2'
        (by decide : (0 : Int) ≤ 512 * (pow2 64) ^ 2)
      have hEq : 512 * (pow2 64) ^ 2 *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) =
          512 * (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
          (pow2 64) ^ 2 := by grind
      have hEq2 : 512 * (pow2 64) ^ 2 * 21029 =
          512 * 21029 * (pow2 64) ^ 2 := by grind
      rwa [hEq, hEq2] at hm
    exact Int.le_trans hFFT h1
  exact ⟨djj_bound_from_reduced_sFG (q := 12289) (S := pow2 64)
    (rt3 := rt3) (sFG := sFG) (n := 512)
    (pow2_pos 64) (by decide) hrt3 hdet hsFG, reduced_djj_bound_512⟩

theorem reduceFGLoop_validator_djj_bound_1024 (fuel : Nat)
    (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hgs : 10000 * dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      13689 * 12289 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0)
    {sFG rt3 : Int} (hrt3 : 0 ≤ rt3)
    (hFFT : sFG ≤ 1024 *
      (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
       dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
      (pow2 64) ^ 2)
    (hdet : 12289 ^ 2 * (pow2 64) ^ 4 ≤ rt3 * sFG) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤ (1024 * 21029 * pow2 64) * rt3 ∧
      (1024 * 21029 : Int) * pow2 64 < pow2 95 := by
  have hb2 := reduceFGLoop_validator_orth_norm_bound fuel f g F G
    hfF hgG hb1pos hB1 hgs hstop
  have hsFG : sFG ≤ 1024 * 21029 * (pow2 64) ^ 2 := by
    have h1 : 1024 *
        (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
         dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
        (pow2 64) ^ 2 ≤ 1024 * 21029 * (pow2 64) ^ 2 := by
      have hb2' : dot (reduceFGLoop fuel f g F G).1
          (reduceFGLoop fuel f g F G).1 +
          dot (reduceFGLoop fuel f g F G).2
            (reduceFGLoop fuel f g F G).2 ≤ 21029 := hb2
      have hm := Int.mul_le_mul_of_nonneg_left hb2'
        (by decide : (0 : Int) ≤ 1024 * (pow2 64) ^ 2)
      have hEq : 1024 * (pow2 64) ^ 2 *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) =
          1024 * (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
          (pow2 64) ^ 2 := by grind
      have hEq2 : 1024 * (pow2 64) ^ 2 * 21029 =
          1024 * 21029 * (pow2 64) ^ 2 := by grind
      rwa [hEq, hEq2] at hm
    exact Int.le_trans hFFT h1
  exact ⟨djj_bound_from_reduced_sFG (q := 12289) (S := pow2 64)
    (rt3 := rt3) (sFG := sFG) (n := 1024)
    (pow2_pos 64) (by decide) hrt3 hdet hsFG, reduced_djj_bound_1024⟩


theorem reduced_djj_factor2_bound_512 :
    ((2 * 512) * 21029 : Int) * pow2 64 < pow2 95 := by decide

theorem reduced_djj_factor2_bound_1024 :
    ((2 * 1024) * 21029 : Int) * pow2 64 < pow2 95 := by decide

theorem reduceFGLoop_validator_djj_bound_factor2_512 (fuel : Nat)
    (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hgs : 10000 * dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      13689 * 12289 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0)
    {sFG rt3 : Int} (hrt3 : 0 ≤ rt3)
    (hFFT : sFG ≤ 2 * 512 *
      (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
       dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
      (pow2 64) ^ 2)
    (hdet : 12289 ^ 2 * (pow2 64) ^ 4 ≤ rt3 * sFG) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤ ((2 * 512) * 21029 * pow2 64) * rt3 ∧
      ((2 * 512) * 21029 : Int) * pow2 64 < pow2 95 := by
  have hb2 := reduceFGLoop_validator_orth_norm_bound fuel f g F G
    hfF hgG hb1pos hB1 hgs hstop
  have hsFG : sFG ≤ (2 * 512) * 21029 * (pow2 64) ^ 2 := by
    have h1 : 2 * 512 *
        (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
         dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
        (pow2 64) ^ 2 ≤ (2 * 512) * 21029 * (pow2 64) ^ 2 := by
      have hm := Int.mul_le_mul_of_nonneg_left hb2
        (by decide : (0 : Int) ≤ (2 * 512) * (pow2 64) ^ 2)
      have hEq : (2 * 512) * (pow2 64) ^ 2 *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) =
          2 * 512 *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
          (pow2 64) ^ 2 := by grind
      have hEq2 : (2 * 512) * (pow2 64) ^ 2 * 21029 =
          (2 * 512) * 21029 * (pow2 64) ^ 2 := by grind
      rwa [hEq, hEq2] at hm
    exact Int.le_trans hFFT h1
  exact ⟨djj_bound_from_reduced_sFG (q := 12289) (S := pow2 64)
    (rt3 := rt3) (sFG := sFG) (n := 2 * 512)
    (pow2_pos 64) (by decide) hrt3 hdet hsFG, reduced_djj_factor2_bound_512⟩

theorem reduceFGLoop_validator_djj_bound_factor2_1024 (fuel : Nat)
    (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hgs : 10000 * dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      13689 * 12289 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0)
    {sFG rt3 : Int} (hrt3 : 0 ≤ rt3)
    (hFFT : sFG ≤ 2 * 1024 *
      (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
       dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
      (pow2 64) ^ 2)
    (hdet : 12289 ^ 2 * (pow2 64) ^ 4 ≤ rt3 * sFG) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤ ((2 * 1024) * 21029 * pow2 64) * rt3 ∧
      ((2 * 1024) * 21029 : Int) * pow2 64 < pow2 95 := by
  have hb2 := reduceFGLoop_validator_orth_norm_bound fuel f g F G
    hfF hgG hb1pos hB1 hgs hstop
  have hsFG : sFG ≤ (2 * 1024) * 21029 * (pow2 64) ^ 2 := by
    have h1 : 2 * 1024 *
        (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
         dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
        (pow2 64) ^ 2 ≤ (2 * 1024) * 21029 * (pow2 64) ^ 2 := by
      have hm := Int.mul_le_mul_of_nonneg_left hb2
        (by decide : (0 : Int) ≤ (2 * 1024) * (pow2 64) ^ 2)
      have hEq : (2 * 1024) * (pow2 64) ^ 2 *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) =
          2 * 1024 *
          (dot (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).1 +
           dot (reduceFGLoop fuel f g F G).2 (reduceFGLoop fuel f g F G).2) *
          (pow2 64) ^ 2 := by grind
      have hEq2 : (2 * 1024) * (pow2 64) ^ 2 * 21029 =
          (2 * 1024) * 21029 * (pow2 64) ^ 2 := by grind
      rwa [hEq, hEq2] at hm
    exact Int.le_trans hFFT h1
  exact ⟨djj_bound_from_reduced_sFG (q := 12289) (S := pow2 64)
    (rt3 := rt3) (sFG := sFG) (n := 2 * 1024)
    (pow2_pos 64) (by decide) hrt3 hdet hsFG, reduced_djj_factor2_bound_1024⟩


theorem dotList_eq_dot (a b : List Int) : dotList a b = dot a b := by
  induction a generalizing b with
  | nil => simp [dotList, dot]
  | cons x xs ih =>
      cases b with
      | nil => simp [dotList, dot]
      | cons y ys => simp [dotList, dot, ih]

theorem reduceFGLoop_validator_djj_bound_components (fuel : Nat)
    (f g F G : List Int) (n : Nat)
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1pos : 0 < dot f f + dot g g)
    (hB1 : dot f f + dot g g ≤ 16823)
    (hgs : 10000 * dot (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2))
      (orthVec (b1Vec f g)
        (b2Vec (reduceFGLoop fuel f g F G).1 (reduceFGLoop fuel f g F G).2)) ≤
      13689 * 12289 * (dot f f + dot g g) ^ 2)
    (hstop : reduceQuot
      (dot f (reduceFGLoop fuel f g F G).1 +
        dot g (reduceFGLoop fuel f g F G).2)
      (dot f f + dot g g) = 0)
    (hFlen : F.length = n) (hGlen : G.length = n)
    {reF imF reG imG : List Int}
    (hreF : ∀ x ∈ reF, x.natAbs ≤ 2 ^ 64)
    (himF : ∀ x ∈ imF, x.natAbs ≤ 2 ^ 64)
    (hreG : ∀ x ∈ reG, x.natAbs ≤ 2 ^ 64)
    (himG : ∀ x ∈ imG, x.natAbs ≤ 2 ^ 64)
    {rt3 : Int} (hrt3 : 0 ≤ rt3)
    (hdet : 12289 ^ 2 * (pow2 64) ^ 4 ≤ rt3 *
      ((dotList (reduceFGLoop fuel f g F G).1 reF) *
          (dotList (reduceFGLoop fuel f g F G).1 reF) +
       (dotList (reduceFGLoop fuel f g F G).1 imF) *
          (dotList (reduceFGLoop fuel f g F G).1 imF) +
       (dotList (reduceFGLoop fuel f g F G).2 reG) *
          (dotList (reduceFGLoop fuel f g F G).2 reG) +
       (dotList (reduceFGLoop fuel f g F G).2 imG) *
          (dotList (reduceFGLoop fuel f g F G).2 imG)))
    (hnum : ((2 * n) * 21029 : Int) * pow2 64 < pow2 95) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤ ((2 * n) * 21029 * pow2 64) * rt3 ∧
      ((2 * n) * 21029 : Int) * pow2 64 < pow2 95 := by
  let R := reduceFGLoop fuel f g F G
  have hlen := reduceFGLoop_lengths fuel f g F G hfF hgG
  have hFlenR : R.1.length = n := by
    rw [← hlen.1, hfF]
    exact hFlen
  have hGlenR : R.2.length = n := by
    rw [← hlen.2, hgG]
    exact hGlen
  have hfft := fft_sFG_bound (F := R.1) (G := R.2)
    (reF := reF) (imF := imF) (reG := reG) (imG := imG)
    (S := 2 ^ 64) (n := n) hFlenR hGlenR hreF himF hreG himG
  have hcast : ((2 ^ 64 : Nat) : Int) = pow2 64 := pow2_natCast 64
  rw [hcast] at hfft
  have hfft' : (dotList R.1 reF) * (dotList R.1 reF) +
        (dotList R.1 imF) * (dotList R.1 imF) +
        (dotList R.2 reG) * (dotList R.2 reG) +
        (dotList R.2 imG) * (dotList R.2 imG) ≤
      2 * (n : Int) * (dot R.1 R.1 + dot R.2 R.2) *
        (pow2 64) * (pow2 64) := by
    rw [dotList_eq_dot R.1 R.1, dotList_eq_dot R.2 R.2] at hfft
    simpa [Int.mul_assoc] using hfft
  have hfft2 : (dotList R.1 reF) * (dotList R.1 reF) +
        (dotList R.1 imF) * (dotList R.1 imF) +
        (dotList R.2 reG) * (dotList R.2 reG) +
        (dotList R.2 imG) * (dotList R.2 imG) ≤
      2 * (n : Int) * (dot R.1 R.1 + dot R.2 R.2) *
        (pow2 64) ^ 2 := by
    have hEq : 2 * (n : Int) * (dot R.1 R.1 + dot R.2 R.2) *
        (pow2 64) * (pow2 64) =
        2 * (n : Int) * (dot R.1 R.1 + dot R.2 R.2) *
        (pow2 64) ^ 2 := by grind
    rwa [hEq] at hfft'
  have hFFT : ((dotList R.1 reF) * (dotList R.1 reF) +
        (dotList R.1 imF) * (dotList R.1 imF) +
        (dotList R.2 reG) * (dotList R.2 reG) +
        (dotList R.2 imG) * (dotList R.2 imG)) ≤
      2 * (n : Int) * (dot R.1 R.1 + dot R.2 R.2) * (pow2 64) ^ 2 := hfft2
  have hb2 := reduceFGLoop_validator_orth_norm_bound fuel f g F G
    hfF hgG hb1pos hB1 hgs hstop
  have hsFG : ((dotList R.1 reF) * (dotList R.1 reF) +
        (dotList R.1 imF) * (dotList R.1 imF) +
        (dotList R.2 reG) * (dotList R.2 reG) +
        (dotList R.2 imG) * (dotList R.2 imG)) ≤
      (2 * n) * 21029 * (pow2 64) ^ 2 := by
    have hb2' : dot R.1 R.1 + dot R.2 R.2 ≤ 21029 := hb2
    have hnn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
    have hS2 : (0 : Int) ≤ (pow2 64) ^ 2 := Int.sq_nonneg (pow2 64)
    have hcoef : (0 : Int) ≤ (2 * n) * (pow2 64) ^ 2 :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hnn) hS2
    have hm := Int.mul_le_mul_of_nonneg_left hb2' hcoef
    have hEq : (2 * n) * (pow2 64) ^ 2 * (dot R.1 R.1 + dot R.2 R.2) =
        2 * (n : Int) * (dot R.1 R.1 + dot R.2 R.2) * (pow2 64) ^ 2 := by grind
    have hEq2 : (2 * n) * (pow2 64) ^ 2 * 21029 =
        (2 * n) * 21029 * (pow2 64) ^ 2 := by grind
    rw [hEq, hEq2] at hm
    exact Int.le_trans hFFT hm
  have hdet' : 12289 ^ 2 * (pow2 64) ^ 4 ≤ rt3 *
      ((dotList R.1 reF) * (dotList R.1 reF) +
        (dotList R.1 imF) * (dotList R.1 imF) +
        (dotList R.2 reG) * (dotList R.2 reG) +
        (dotList R.2 imG) * (dotList R.2 imG)) := hdet
  have hbound := djj_bound_from_reduced_sFG (q := 12289) (S := pow2 64)
    (rt3 := rt3)
    (sFG := ((dotList R.1 reF) * (dotList R.1 reF) +
        (dotList R.1 imF) * (dotList R.1 imF) +
        (dotList R.2 reG) * (dotList R.2 reG) +
        (dotList R.2 imG) * (dotList R.2 imG)))
    (n := 2 * n) (pow2_pos 64) (by decide) hrt3 hdet' hsFG
  exact ⟨hbound, hnum⟩

end FixedPoint
