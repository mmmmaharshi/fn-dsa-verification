/-
  FixedPoint/Trace.lean

  Generic pinned-chain width-equivalence theorem.

  A pinned fixed-point signing computation is a sequence of integer-valued
  operation steps.  `runExact` evaluates the unbounded raw-integer chain.
  `runWrapped w` applies the signed-w-bit wrap after every operation.
  `Safe w x steps` states that every intermediate raw integer (including
  the input) lies in the signed w-bit range.

  The theorems show:
    * if a chain is Safe in width w, wrapped execution equals exact
      unbounded execution;
    * if the chain is Safe in two widths w1 and w2, both wrapped executions
      are identical.

  This applies to every operation whose raw-domain contract is integer
  valued, including the Newton reciprocal and square-root contracts used
  in the range certificate.
-/

import FixedPoint.Basic

namespace FixedPoint

def runExact : List (Int → Int) → Int → Int
  | [], x => x
  | f :: fs, x => runExact fs (f x)

def runWrapped (w : Nat) : List (Int → Int) → Int → Int
  | [], x => x
  | f :: fs, x => runWrapped w fs (toSigned w (f x))

inductive Safe (w : Nat) : Int → List (Int → Int) → Prop
  | nil {x : Int} : Representable w x → Safe w x []
  | cons {x : Int} {f : Int → Int} {fs : List (Int → Int)}
      (hstep : Representable w (f x))
      (hrest : Safe w (f x) fs) : Safe w x (f :: fs)

theorem runWrapped_eq_exact {w : Nat} (hw : 1 ≤ w) {x : Int}
    {steps : List (Int → Int)} (hs : Safe w x steps) :
    runWrapped w steps x = runExact steps x := by
  induction hs with
  | nil _ => rfl
  | cons hstep _ ih =>
      dsimp [runWrapped, runExact]
      rw [toSigned_of_representable hstep hw]
      exact ih

theorem runWrapped_width_independent {w1 w2 : Nat} (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    {x : Int} {steps : List (Int → Int)}
    (hs1 : Safe w1 x steps) (hs2 : Safe w2 x steps) :
    runWrapped w1 steps x = runWrapped w2 steps x := by
  rw [runWrapped_eq_exact h1 hs1, runWrapped_eq_exact h2 hs2]

end FixedPoint
