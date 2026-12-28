/-
  FixedPoint/ValidatorNTRUVec.lean

  Connects the coefficient-vector Reduce model to actual polynomial
  coefficient lists f, g, F, G.  The NTRU basis vectors are
    b1 = (g, -f),   b2 = (G, -F),
  and a Reduce step F' = F - k f, G' = G - k g preserves the NTRU equation
  f G' - g F' = f G - g F while reducing the projection inner product
    <b2,b1> = f.F + g.G
  to reduceInner <b2,b1> ||b1||^2.
-/

import FixedPoint.ValidatorReduceVec

namespace FixedPoint

def negList : List Int → List Int
  | [] => []
  | a :: as => (-a) :: negList as

def b1Vec (f g : List Int) : List Int :=
  g ++ negList f

def b2Vec (F G : List Int) : List Int :=
  G ++ negList F

theorem dot_append (a b c d : List Int) (h1 : a.length = c.length) :
    dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => simp [dot]
      | cons c cs => simp at h1
  | cons a as ih =>
      cases c with
      | nil => simp at h1
      | cons c cs =>
          simp only [List.length_cons] at h1
          have htail : as.length = cs.length := by omega
          simp only [List.cons_append, dot, ih cs htail]
          grind

theorem dot_negList (a b : List Int) (hlen : a.length = b.length) :
    dot (negList a) (negList b) = dot a b := by
  induction a generalizing b with
  | nil =>
      cases b <;> simp [negList, dot]
  | cons a as ih =>
      cases b with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp only [negList, dot, ih bs htail]
          grind

theorem dot_b1_b2 (f g F G : List Int)
    (hfF : f.length = F.length) (hgG : g.length = G.length) :
    dot (b1Vec f g) (b2Vec F G) = dot f F + dot g G := by
  dsimp [b1Vec, b2Vec]
  rw [dot_append g (negList f) G (negList F) hgG]
  rw [dot_negList f F hfF]
  rw [Int.add_comm]

theorem dot_b1_b1 (f g : List Int) :
    dot (b1Vec f g) (b1Vec f g) = dot f f + dot g g := by
  exact dot_b1_b2 f g f g (by rfl) (by rfl)

theorem reduceFGStep_projection_bound {f g F G : List Int}
    (hfF : f.length = F.length) (hgG : g.length = G.length)
    (hb1 : 0 < dot f f + dot g g) :
    let k := reduceQuot (dot f F + dot g G) (dot f f + dot g g)
    let F' := vecSubMul k f F
    let G' := vecSubMul k g G
    2 * (dot f F' + dot g G') ≤ dot f f + dot g g ∧
      -(dot f f + dot g g) ≤ 2 * (dot f F' + dot g G') := by
  intro k F' G'
  have hf := dot_vecSubMul f F k hfF
  have hg := dot_vecSubMul g G k hgG
  have hinner : dot f F' + dot g G' =
      reduceInner (dot f F + dot g G) (dot f f + dot g g) := by
    dsimp [F', G', reduceInner, k]
    rw [hf, hg]
    grind
  have hbound := reduceInner_projection_bound
    (inner := dot f F + dot g G) (b1sq := dot f f + dot g g) hb1
  rw [hinner]
  exact hbound

end FixedPoint
