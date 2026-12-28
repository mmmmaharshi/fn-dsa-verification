/-
  FixedPoint/Ops.lean

  Width-independence and error lemmas for the exact-integer operations of a
  fused fixed-point complex multiply (Falcon-FxP-M4, fxp32.64/ops_c.c,
  FNDSA_FXP_CMUL_FUSED) and for same-format addition.
-/

import FixedPoint.Basic

namespace FixedPoint

/-- Exact integer sum of two Q*.f raw values (same fraction bits). -/
def addQ (a b : Int) : Int := a + b

/-- Real part of a fused complex product: both exact 2f-bit products are
    subtracted at full width and rounded once to f fractional bits. -/
def cmulRe (f : Nat) (ar ai br bi : Int) : Int :=
  roundTiesUp f (ar * br - ai * bi)

/-- Imaginary part of a fused complex product: exact integer sum rounded once. -/
def cmulIm (f : Nat) (ar ai br bi : Int) : Int :=
  roundTiesUp f (ar * bi + ai * br)

theorem cmulRe_error (f : Nat) (hf : 1 ≤ f) (ar ai br bi : Int) :
    -pow2 (f - 1) ≤ cmulRe f ar ai br bi * pow2 f - (ar * br - ai * bi) ∧
      cmulRe f ar ai br bi * pow2 f - (ar * br - ai * bi) ≤ pow2 (f - 1) := by
  exact roundTiesUp_error f hf (ar * br - ai * bi)

theorem cmulIm_error (f : Nat) (hf : 1 ≤ f) (ar ai br bi : Int) :
    -pow2 (f - 1) ≤ cmulIm f ar ai br bi * pow2 f - (ar * bi + ai * br) ∧
      cmulIm f ar ai br bi * pow2 f - (ar * bi + ai * br) ≤ pow2 (f - 1) := by
  exact roundTiesUp_error f hf (ar * bi + ai * br)

/-- Addition of two Q*.f values is exact on raw integers.  If the sum is
    representable in two signed word widths, both widths return the same
    integer as unbounded arithmetic. -/
theorem addQ_agree_width {w1 w2 : Nat} {a b : Int}
    (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (hrep : Representable w1 (addQ a b))
    (hrep2 : Representable w2 (addQ a b)) :
    toSigned w1 (addQ a b) = toSigned w2 (addQ a b) ∧
      toSigned w1 (addQ a b) = addQ a b := by
  have e1 := toSigned_of_representable hrep h1
  have e2 := toSigned_of_representable hrep2 h2
  exact ⟨by rw [e1, e2], e1⟩

end FixedPoint
