/-
  FixedPoint/Chain.lean

  Concrete instantiations of the generic pinned-chain theorem in
  FixedPoint/Trace.lean for fixed-point FN-DSA operations:
    * scale-first target computation (divide by q, multiply by F_hat),
      as a scalar component chain;
    * coefficient-domain target multiplication;
    * one Newton reciprocal update;
    * a fused square-root * inverse-sigma leaf step under an explicit
      abstract sqrt contract function.
-/

import FixedPoint.Trace
import FixedPoint.Ops
import FixedPoint.Recip
import FixedPoint.FFT
import FixedPoint.Sampler

namespace FixedPoint

/-- Round-to-nearest (ties up) right shift by k bits. -/
def roundShift (k : Nat) (n : Int) : Int :=
  Int.fdiv (n + pow2 (k - 1)) (pow2 k)

/-- Stored 77-bit inverse of q = 12289 used by Falcon-FxP-M4. -/
def INV_Q_Q77 : Int := 0xAAA71C84BD3C0EC0

/-- Raw Q64 division by q via the stored 77-bit constant. -/
def divQRaw (x : Int) : Int :=
  roundShift 77 (x * INV_Q_Q77)

/-- Raw Q64 multiplication. -/
def mulQ64 (x y : Int) : Int := mulQ 64 x y

/-- Scale-first target component: x/q then multiply by F_hat. -/
def scaleFirstTargetSteps (F : Int) : List (Int → Int) :=
  [divQRaw, fun x => mulQ64 x F]

/-- Coefficient-domain target component: FFT(c/q) is the input, multiply
    by F_hat. -/
def coefficientDomainTargetSteps (F : Int) : List (Int → Int) :=
  [fun x => mulQ64 x F]

/-- Concrete scale-first target-component width-equivalence theorem. -/
theorem scaleFirstTarget_width_independent {x F : Int}
    (hs96 : Safe 96 x (scaleFirstTargetSteps F))
    (hs128 : Safe 128 x (scaleFirstTargetSteps F)) :
    runWrapped 96 (scaleFirstTargetSteps F) x =
      runWrapped 128 (scaleFirstTargetSteps F) x := by
  exact runWrapped_width_independent (by decide) (by decide) hs96 hs128

theorem coefficientDomainTarget_width_independent {x F : Int}
    (hs96 : Safe 96 x (coefficientDomainTargetSteps F))
    (hs128 : Safe 128 x (coefficientDomainTargetSteps F)) :
    runWrapped 96 (coefficientDomainTargetSteps F) x =
      runWrapped 128 (coefficientDomainTargetSteps F) x := by
  exact runWrapped_width_independent (by decide) (by decide) hs96 hs128

/-- One Newton reciprocal update as a state transition on y for fixed x. -/
def newtonRecipSteps (x : Int) : List (Int → Int) :=
  [fun y => newtonRecipStep x y]

theorem newtonRecip_width_independent {x y : Int}
    (hs96 : Safe 96 y (newtonRecipSteps x))
    (hs128 : Safe 128 y (newtonRecipSteps x)) :
    runWrapped 96 (newtonRecipSteps x) y =
      runWrapped 128 (newtonRecipSteps x) y := by
  exact runWrapped_width_independent (by decide) (by decide) hs96 hs128

/-- Fused leaf step: take a square root via an abstract sqrt contract
    function, then multiply by the inverse-sigma raw constant. -/
def leafSqrtSteps (sqrtFn : Int → Int) (invSigma : Int) : List (Int → Int) :=
  [sqrtFn, fun x => mulQ64 x invSigma]

theorem leafSqrt_width_independent {x invSigma : Int} {sqrtFn : Int → Int}
    (hs96 : Safe 96 x (leafSqrtSteps sqrtFn invSigma))
    (hs128 : Safe 128 x (leafSqrtSteps sqrtFn invSigma)) :
    runWrapped 96 (leafSqrtSteps sqrtFn invSigma) x =
      runWrapped 128 (leafSqrtSteps sqrtFn invSigma) x := by
  exact runWrapped_width_independent (by decide) (by decide) hs96 hs128


/-- One concrete concatenated signing-step fragment covering target
    scale-first, Newton reciprocal update, and fused leaf sqrt/sigma. -/
def pinnedSigningFragmentSteps (F x invSigma : Int) (sqrtFn : Int → Int) :
    List (Int → Int) :=
  scaleFirstTargetSteps F ++ newtonRecipSteps x ++ leafSqrtSteps sqrtFn invSigma

/-- Width equivalence for the concatenated pinned fragment. -/
theorem pinnedSigningFragment_width_independent
    {F x invSigma : Int} {sqrtFn : Int → Int} {s : Int}
    (hs96 : Safe 96 s (pinnedSigningFragmentSteps F x invSigma sqrtFn))
    (hs128 : Safe 128 s (pinnedSigningFragmentSteps F x invSigma sqrtFn)) :
    runWrapped 96 (pinnedSigningFragmentSteps F x invSigma sqrtFn) s =
      runWrapped 128 (pinnedSigningFragmentSteps F x invSigma sqrtFn) s := by
  exact runWrapped_width_independent (by decide) (by decide) hs96 hs128


/-! ### Five-lane state and complete pinned chain -/

structure State5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def Rep5 (w : Nat) (s : State5) : Prop :=
  Representable w s.c0 ∧ Representable w s.c1 ∧ Representable w s.c2 ∧
    Representable w s.c3 ∧ Representable w s.c4

def wrap5 (w : Nat) (s : State5) : State5 :=
  { c0 := toSigned w s.c0, c1 := toSigned w s.c1, c2 := toSigned w s.c2,
    c3 := toSigned w s.c3, c4 := toSigned w s.c4 }

theorem wrap5_eq_self {w : Nat} (hw : 1 ≤ w) {s : State5} (hs : Rep5 w s) :
    wrap5 w s = s := by
  rcases hs with ⟨h0, h1, h2, h3, h4⟩
  cases s
  dsimp [wrap5, Rep5] at *
  rw [toSigned_of_representable h0 hw, toSigned_of_representable h1 hw,
    toSigned_of_representable h2 hw, toSigned_of_representable h3 hw,
    toSigned_of_representable h4 hw]

def runExact5 : List (State5 → State5) → State5 → State5
  | [], s => s
  | f :: fs, s => runExact5 fs (f s)

def runWrapped5 (w : Nat) : List (State5 → State5) → State5 → State5
  | [], s => s
  | f :: fs, s => runWrapped5 w fs (wrap5 w (f s))

inductive Safe5 (w : Nat) : State5 → List (State5 → State5) → Prop
  | nil {s : State5} : Rep5 w s → Safe5 w s []
  | cons {s : State5} {f : State5 → State5} {fs : List (State5 → State5)}
      (hstep : Rep5 w (f s)) (hrest : Safe5 w (f s) fs) : Safe5 w s (f :: fs)

theorem runWrapped5_eq_exact {w : Nat} (hw : 1 ≤ w) {s : State5}
    {steps : List (State5 → State5)} (hs : Safe5 w s steps) :
    runWrapped5 w steps s = runExact5 steps s := by
  induction hs with
  | nil _ => rfl
  | cons hstep _ ih =>
      dsimp [runWrapped5, runExact5]
      rw [wrap5_eq_self hw hstep]
      exact ih

theorem runWrapped5_width_independent {w1 w2 : Nat} (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    {s : State5} {steps : List (State5 → State5)}
    (hs1 : Safe5 w1 s steps) (hs2 : Safe5 w2 s steps) :
    runWrapped5 w1 steps s = runWrapped5 w2 steps s := by
  rw [runWrapped5_eq_exact h1 hs1, runWrapped5_eq_exact h2 hs2]

/-- A state transition applying one scalar operation to lane c0. -/
def liftScalar (f : Int → Int) : State5 → State5 :=
  fun s => { s with c0 := f s.c0 }


/-- One integer Newton step for the raw Q64 square root: if y approximates
    sqrt(x_raw) * 2^32, then y' = floor((y + floor(x_raw * 2^64 / y))/2). -/
def sqrtNewtonStep (x y : Int) : Int :=
  Int.fdiv (y + Int.fdiv (x * pow2 64) y) 2

/-- Iterated integer Newton step for the raw Q64 square root. -/
def sqrtNewtonIter : Nat → Int → Int → Int
  | 0, _, y => y
  | k + 1, x, y => sqrtNewtonIter k x (sqrtNewtonStep x y)

/-- A concrete eight-step square-root Newton model from the raw Q64 seed
    2^70. This replaces the abstract sqrtFn in the chain theorem; the actual
    Falcon-FxP-M4 rsqrt kernel is covered by assumption A2. -/
def sqrtNewtonModel (x : Int) : Int :=
  sqrtNewtonIter 8 x (pow2 70)


/-- A concrete state transition for the radix-2 FFT butterfly on lanes
    c0..c3, with twiddle (wr, wi). -/
def butterflyStep (wr wi : Int) : State5 → State5 :=
  fun s =>
    let y := butterfly 64 wr wi s.c0 s.c1 s.c2 s.c3
    { s with c0 := y.1, c1 := y.2.1, c2 := y.2.2.1, c3 := y.2.2.2 }

/-- A concrete sampler step: add a sampled signed base output to the
    integer centre in lane c0. -/
def samplerStep (z0 : Int) (b : Bool) : State5 → State5 :=
  liftScalar (fun k => samplerzIntegerOut k z0 b)

/-- Complete pinned scalar/vector/sampler chain used for the certificate:
    scale-first target (div by q, multiply F_hat), FFT butterfly, Newton
    reciprocal, leaf sqrt and inverse-sigma multiply, and SamplerZ integer
    output. -/
def completePinnedChainSteps (F x invSigma wr wi z0 : Int) (b : Bool) :
    List (State5 → State5) :=
  [liftScalar divQRaw,
   liftScalar (fun v => mulQ64 v F),
   butterflyStep wr wi,
   liftScalar (newtonRecipStep x),
   liftScalar sqrtNewtonModel,
   liftScalar (fun v => mulQ64 v invSigma),
   samplerStep z0 b]

/-- Width-equivalence theorem for the complete five-lane pinned chain. -/
theorem completePinnedChain_width_independent
    {F x invSigma wr wi z0 : Int} {b : Bool} {s : State5}
    (hs96 : Safe5 96 s (completePinnedChainSteps F x invSigma wr wi z0 b))
    (hs128 : Safe5 128 s (completePinnedChainSteps F x invSigma wr wi z0 b)) :
    runWrapped5 96 (completePinnedChainSteps F x invSigma wr wi z0 b) s =
      runWrapped5 128 (completePinnedChainSteps F x invSigma wr wi z0 b) s := by
  exact runWrapped5_width_independent (by decide) (by decide) hs96 hs128

end FixedPoint
