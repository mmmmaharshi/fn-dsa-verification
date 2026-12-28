/-
  FixedPoint/Sampler.lean

  Integer-support and width-independence facts for Falcon's SamplerZ output
  generation (Falcon base sampler + sign bit + integer centre shift).
-/

import FixedPoint.Basic
import FixedPoint.Ops

namespace FixedPoint

/-- Falcon base sampler returns an integer z0 in [0, 18]; the sign bit b
    selects the signed sample `(2b-1)*z0 + b` (Garg ePrint 2026/3113,
    Section 5, support [-18, 19]). -/
def baseSamplerSigned (z0 : Int) (b : Bool) : Int :=
  if b then z0 + 1 else -z0

/-- SamplerZ returns the signed base sample plus the integer part of the
    centre (`floor(u)`). -/
def samplerzIntegerOut (k z0 : Int) (b : Bool) : Int :=
  k + baseSamplerSigned z0 b

theorem baseSamplerSigned_range {z0 : Int}
    (h0 : 0 ≤ z0) (h18 : z0 ≤ 18) (b : Bool) :
    -18 ≤ baseSamplerSigned z0 b ∧ baseSamplerSigned z0 b ≤ 19 := by
  cases b
  · dsimp [baseSamplerSigned]
    omega
  · dsimp [baseSamplerSigned]
    omega

/-- If the centre integer and base sample are representable in two signed
    word widths, the final SamplerZ integer reads identically. -/
theorem samplerzIntegerOut_width_independent {w1 w2 : Nat}
    {k z0 : Int} {b : Bool}
    (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (hrep1 : Representable w1 (samplerzIntegerOut k z0 b))
    (hrep2 : Representable w2 (samplerzIntegerOut k z0 b)) :
    toSigned w1 (samplerzIntegerOut k z0 b) =
      toSigned w2 (samplerzIntegerOut k z0 b) := by
  exact toSigned_width_independent h1 h2 hrep1 hrep2

/-- Bound on the integer output if |floor(u)| <= 2^23 and z0 is in
    [0, 18]. -/
theorem samplerzIntegerOut_bound {k z0 : Int} {b : Bool}
    (hk : -(2 ^ 23 : Int) ≤ k ∧ k ≤ (2 ^ 23 : Int))
    (h0 : 0 ≤ z0) (h18 : z0 ≤ 18) :
    -(2 ^ 23 : Int) - 18 ≤ samplerzIntegerOut k z0 b ∧
      samplerzIntegerOut k z0 b ≤ (2 ^ 23 : Int) + 19 := by
  have hz := baseSamplerSigned_range h0 h18 b
  dsimp [samplerzIntegerOut]
  omega

end FixedPoint
