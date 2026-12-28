/-
  FixedPoint/ValidatorReduceVec.lean

  Coefficient-vector model of the final Reduce loop.  Vectors are integer
  lists; `dot` is the inner product and `vecSubMul k b1 b2` performs the
  elementary reduction step b2 <- b2 - k*b1.  The nearest-integer quotient
  is `reduceQuot` from ValidatorDjjReduced.lean.  If the fueled loop stops
  with quotient zero, the reduced inner product satisfies the projection
  bound used by the Djj argument.
-/

import FixedPoint.ValidatorDjjReduced

namespace FixedPoint

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def vecSubMul (k : Int) : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (b - k * a) :: vecSubMul k as bs

def reduceVecStep (b1 b2 : List Int) : List Int :=
  vecSubMul (reduceQuot (dot b1 b2) (dot b1 b1)) b1 b2

def reduceVecLoop : Nat → List Int → List Int → List Int
  | 0, _, b2 => b2
  | fuel + 1, b1, b2 =>
      if reduceQuot (dot b1 b2) (dot b1 b1) = 0 then
        b2
      else
        reduceVecLoop fuel b1 (reduceVecStep b1 b2)

theorem dot_vecSubMul (b1 b2 : List Int) (k : Int)
    (hlen : b1.length = b2.length) :
    dot b1 (vecSubMul k b1 b2) = dot b1 b2 - k * dot b1 b1 := by
  induction b1 generalizing b2 with
  | nil =>
      cases b2 <;> simp [dot, vecSubMul]
  | cons a as ih =>
      cases b2 with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp only [dot, vecSubMul, ih bs htail]
          grind

theorem reduceVecStep_projection_bound {b1 b2 : List Int}
    (hb1 : 0 < dot b1 b1) (hlen : b1.length = b2.length) :
    2 * dot b1 (reduceVecStep b1 b2) ≤ dot b1 b1 ∧
      -dot b1 b1 ≤ 2 * dot b1 (reduceVecStep b1 b2) := by
  have h := reduceInner_projection_bound (inner := dot b1 b2)
    (b1sq := dot b1 b1) hb1
  have hdot := dot_vecSubMul b1 b2 (reduceQuot (dot b1 b2) (dot b1 b1)) hlen
  dsimp [reduceVecStep]
  rw [hdot]
  dsimp [reduceInner] at h
  exact h

theorem reduceVecLoop_stop_projection_bound (fuel : Nat) (b1 b2 : List Int)
    (hb1 : 0 < dot b1 b1)
    (hstop : reduceQuot (dot b1 (reduceVecLoop fuel b1 b2)) (dot b1 b1) = 0) :
    2 * dot b1 (reduceVecLoop fuel b1 b2) ≤ dot b1 b1 ∧
      -dot b1 b1 ≤ 2 * dot b1 (reduceVecLoop fuel b1 b2) :=
  reduceQuot_zero_projection_bound hb1 hstop

theorem reduceVecLoop_zero_step (fuel : Nat) (b1 b2 : List Int)
    (hzero : reduceQuot (dot b1 b2) (dot b1 b1) = 0) :
    reduceVecLoop (fuel + 1) b1 b2 = b2 := by
  simp [reduceVecLoop, hzero]

theorem reduceVecLoop_step (fuel : Nat) (b1 b2 : List Int)
    (hnz : reduceQuot (dot b1 b2) (dot b1 b1) ≠ 0) :
    reduceVecLoop (fuel + 1) b1 b2 =
      reduceVecLoop fuel b1 (reduceVecStep b1 b2) := by
  simp [reduceVecLoop, hnz]


theorem vecSubMul_comp (k1 k2 : Int) (b1 b2 : List Int) :
    vecSubMul k1 b1 (vecSubMul k2 b1 b2) =
      vecSubMul (k1 + k2) b1 b2 := by
  induction b1 generalizing b2 with
  | nil => simp [vecSubMul]
  | cons a as ih =>
      cases b2 with
      | nil => simp [vecSubMul]
      | cons b bs =>
          simp only [vecSubMul]
          rw [ih]
          congr 1
          grind

theorem length_vecSubMul (k : Int) (b1 b2 : List Int)
    (hlen : b1.length = b2.length) :
    (vecSubMul k b1 b2).length = b2.length := by
  induction b1 generalizing b2 with
  | nil =>
      cases b2 with
      | nil => simp [vecSubMul]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases b2 with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp [vecSubMul, ih bs htail]

theorem vecSubMul_zero_eq (b1 b2 : List Int)
    (hlen : b1.length = b2.length) :
    vecSubMul 0 b1 b2 = b2 := by
  induction b1 generalizing b2 with
  | nil =>
      cases b2 with
      | nil => simp [vecSubMul]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases b2 with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp [vecSubMul, ih bs htail]

theorem reduceVecLoop_is_reduction (fuel : Nat) (b1 b2 : List Int)
    (hlen : b1.length = b2.length) :
    ∃ k : Int, reduceVecLoop fuel b1 b2 = vecSubMul k b1 b2 := by
  induction fuel generalizing b2 with
  | zero =>
      refine ⟨0, ?_⟩
      change b2 = vecSubMul 0 b1 b2
      exact (vecSubMul_zero_eq b1 b2 hlen).symm
  | succ fuel ih =>
      by_cases hzero : reduceQuot (dot b1 b2) (dot b1 b1) = 0
      · refine ⟨0, ?_⟩
        rw [reduceVecLoop_zero_step fuel b1 b2 hzero]
        exact (vecSubMul_zero_eq b1 b2 hlen).symm
      · have hstep := reduceVecLoop_step fuel b1 b2 hzero
        have hlen' : b1.length = (reduceVecStep b1 b2).length := by
          dsimp [reduceVecStep]
          rw [length_vecSubMul (reduceQuot (dot b1 b2) (dot b1 b1)) b1 b2 hlen]
          exact hlen
        obtain ⟨k', hk'⟩ := ih (reduceVecStep b1 b2) hlen'
        refine ⟨k' + reduceQuot (dot b1 b2) (dot b1 b1), ?_⟩
        rw [hstep, hk']
        dsimp [reduceVecStep]
        rw [vecSubMul_comp]

end FixedPoint
