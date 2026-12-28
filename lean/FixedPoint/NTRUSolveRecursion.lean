/-
  FixedPoint/NTRUSolveRecursion.lean

  Algebraic model of the degree-doubling NTRUSolve output-generation
  recursion.  At one level, a ring R carries an involutive ring
  automorphism conj (the x -> -x folding involution).  The folded problem
  lives on conj-invariant elements via an explicit ring homomorphism
  `embed`; the fold identities are
    f_dst * conj(f_dst) = embed f_src,
    g_dst * conj(g_dst) = embed g_src.
  Given a solution (F',G') at the folded level, the concrete lift is
    F = conj(g_dst) F',  G = conj(f_dst) G',
  followed by any coefficient-ring Reduce step (F,G) -> (F + k f, G + k g),
  which preserves the NTRU equation.  `Chain` packages an arbitrary finite
  stack of such lift-and-reduce levels; `Chain.ntru_solution` proves the
  generated top-level pair satisfies f G - g F = 12289.
-/

import FixedPoint.CyclotomicConj

namespace FixedPoint

def NTRUCheck (r : CRing) (q : Int) (f g F G : r.R) : Prop :=
  r.add (r.mul f G) (r.neg (r.mul g F)) = r.ofInt q

structure NTRULevel where
  ring : CRing
  conj : ring.R → ring.R
  isConj : IsConj ring conj
  f : ring.R
  g : ring.R

structure LiftDatum where
  src : NTRULevel
  dst : NTRULevel
  embed : src.ring.R → dst.ring.R
  embed_zero : embed src.ring.zero = dst.ring.zero
  embed_one : embed src.ring.one = dst.ring.one
  embed_add : ∀ x y : src.ring.R,
    embed (src.ring.add x y) = dst.ring.add (embed x) (embed y)
  embed_neg : ∀ x : src.ring.R,
    embed (src.ring.neg x) = dst.ring.neg (embed x)
  embed_mul : ∀ x y : src.ring.R,
    embed (src.ring.mul x y) = dst.ring.mul (embed x) (embed y)
  embed_ofInt : ∀ a : Int,
    embed (src.ring.ofInt a) = dst.ring.ofInt a
  embed_fixed : ∀ x : src.ring.R,
    dst.conj (embed x) = embed x
  fold_f : dst.ring.mul dst.f (dst.conj dst.f) = embed src.f
  fold_g : dst.ring.mul dst.g (dst.conj dst.g) = embed src.g
  reduceK : dst.ring.R

def LiftDatum.liftF (d : LiftDatum) (Fsrc : d.src.ring.R) : d.dst.ring.R :=
  d.dst.ring.mul (d.dst.conj d.dst.g) (d.embed Fsrc)

def LiftDatum.liftG (d : LiftDatum) (Gsrc : d.src.ring.R) : d.dst.ring.R :=
  d.dst.ring.mul (d.dst.conj d.dst.f) (d.embed Gsrc)

def LiftDatum.stepF (d : LiftDatum) (Fsrc : d.src.ring.R) : d.dst.ring.R :=
  d.dst.ring.add (d.liftF Fsrc)
    (d.dst.ring.mul d.reduceK d.dst.f)

def LiftDatum.stepG (d : LiftDatum) (Gsrc : d.src.ring.R) : d.dst.ring.R :=
  d.dst.ring.add (d.liftG Gsrc)
    (d.dst.ring.mul d.reduceK d.dst.g)

theorem LiftDatum.lift_preserves (d : LiftDatum) (Fsrc Gsrc : d.src.ring.R)
    (h : NTRUCheck d.src.ring 12289 d.src.f d.src.g Fsrc Gsrc) :
    NTRUCheck d.dst.ring 12289 d.dst.f d.dst.g
      (d.liftF Fsrc) (d.liftG Gsrc) := by
  let r := d.dst.ring
  have hid : r.add (r.mul d.dst.f (d.liftG Gsrc))
      (r.neg (r.mul d.dst.g (d.liftF Fsrc))) =
      d.embed (d.src.ring.add (d.src.ring.mul d.src.f Gsrc)
        (d.src.ring.neg (d.src.ring.mul d.src.g Fsrc))) := by
    have h1 : r.mul d.dst.f (d.liftG Gsrc) =
        r.mul (r.mul d.dst.f (d.dst.conj d.dst.f)) (d.embed Gsrc) := by
      dsimp [LiftDatum.liftG]
      rw [r.mul_assoc]
    have h2 : r.mul d.dst.g (d.liftF Fsrc) =
        r.mul (r.mul d.dst.g (d.dst.conj d.dst.g)) (d.embed Fsrc) := by
      dsimp [LiftDatum.liftF]
      rw [r.mul_assoc]
    rw [h1, h2, d.fold_f, d.fold_g, ← d.embed_mul, ← d.embed_mul,
      ← d.embed_neg, ← d.embed_add]
  dsimp [NTRUCheck] at h ⊢
  rw [hid, h, d.embed_ofInt]

theorem reduce_preserves (L : NTRULevel) (k F G : L.ring.R)
    (h : NTRUCheck L.ring 12289 L.f L.g F G) :
    NTRUCheck L.ring 12289 L.f L.g
      (L.ring.add F (L.ring.mul k L.f))
      (L.ring.add G (L.ring.mul k L.g)) := by
  let r := L.ring
  have hexpand : r.add (r.mul L.f (r.add G (r.mul k L.g)))
      (r.neg (r.mul L.g (r.add F (r.mul k L.f)))) =
      r.add (r.mul L.f G)
        (r.add (r.neg (r.mul L.g F))
          (r.add (r.mul L.f (r.mul k L.g))
            (r.neg (r.mul L.g (r.mul k L.f))))) := by
    rw [r.mul_add, r.mul_add]
    grind [r.add_assoc, r.add_comm, r.neg_add]
  have hcancel : r.add (r.mul L.f (r.mul k L.g))
      (r.neg (r.mul L.g (r.mul k L.f))) = r.zero := by
    have heq : r.mul L.f (r.mul k L.g) =
        r.mul L.g (r.mul k L.f) := by
      grind [r.mul_assoc, r.mul_comm]
    rw [heq, r.add_neg]
  dsimp [NTRUCheck] at h ⊢
  rw [hexpand]
  rw [hcancel]
  rw [r.add_zero]
  grind [r.add_assoc, r.add_comm]

theorem LiftDatum.step_preserves (d : LiftDatum) (Fsrc Gsrc : d.src.ring.R)
    (h : NTRUCheck d.src.ring 12289 d.src.f d.src.g Fsrc Gsrc) :
    NTRUCheck d.dst.ring 12289 d.dst.f d.dst.g
      (d.stepF Fsrc) (d.stepG Gsrc) := by
  have hlift := d.lift_preserves Fsrc Gsrc h
  exact reduce_preserves d.dst d.reduceK (d.liftF Fsrc) (d.liftG Gsrc) hlift

inductive SolveChain : NTRULevel → Nat → Type 2 where
  | leaf (L : NTRULevel) (F G : L.ring.R)
      (h : NTRUCheck L.ring 12289 L.f L.g F G) : SolveChain L 0
  | lift (d : LiftDatum) {n : Nat}
      (child : SolveChain d.src n) : SolveChain d.dst (n + 1)

def SolveChain.solution {L : NTRULevel} : {n : Nat} → SolveChain L n →
    L.ring.R × L.ring.R
  | 0, SolveChain.leaf _ F G _ => (F, G)
  | n + 1, SolveChain.lift d child =>
      let s := SolveChain.solution child
      (d.stepF s.1, d.stepG s.2)

theorem SolveChain.ntru_solution {L : NTRULevel} {n : Nat}
    (c : SolveChain L n) :
    let s := SolveChain.solution c
    NTRUCheck L.ring 12289 L.f L.g s.1 s.2 := by
  induction c with
  | leaf L F G h =>
      dsimp [SolveChain.solution]
      exact h
  | lift d child ih =>
      dsimp [SolveChain.solution]
      exact d.step_preserves _ _ ih

end FixedPoint
