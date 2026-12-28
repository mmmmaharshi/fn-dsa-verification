/-
  FixedPoint/FFT.lean

  A first compositional model of a radix-2 fixed-point FFT butterfly used
  in the split/merge signing code (Falcon-FxP-M4 fxp_fft.h and
  fxp32.64/fxp_fft.h).  Only the width-independence layer is proved here:
  addition/subtraction are exact integers and the twiddle multiply is the
  fused single-rounding complex product of FixedPoint.Ops.
-/

import FixedPoint.Basic
import FixedPoint.Ops

namespace FixedPoint

/-- Exact raw Q*.64 sums and differences. -/
def addRaw (a b : Int) : Int := a + b
def subRaw (a b : Int) : Int := a - b

/-- Fused complex multiply by a complex twiddle `(wr, wi)`, in raw Q*.64
    integers: each output component is rounded once at 64 fractional bits. -/
def cmulTwiddleRe (f : Nat) (xr xi wr wi : Int) : Int :=
  cmulRe f xr xi wr wi

def cmulTwiddleIm (f : Nat) (xr xi wr wi : Int) : Int :=
  cmulIm f xr xi wr wi

/-- One forward butterfly on two complex Q*.64 inputs:
      y0 = x0 + x1
      y1 = (x0 - x1) * twiddle
    Raw integer outputs are returned; wrapping to a word width is applied by
    `toSigned` at the boundary. -/
def butterfly (f : Nat) (wr wi : Int)
    (x0r x0i x1r x1i : Int) : Int × Int × Int × Int :=
  let dr := subRaw x0r x1r
  let di := subRaw x0i x1i
  (addRaw x0r x1r,
   addRaw x0i x1i,
   cmulTwiddleRe f dr di wr wi,
   cmulTwiddleIm f dr di wr wi)

/-- If the sum, difference and fused twiddle-product outputs are representable
    in two signed word widths, then every butterfly output reads identically
    in both widths.  This is the modular building block for extending the
    width-independence proof across the FFT stages. -/
theorem butterfly_width_independent {w1 w2 : Nat} {f : Nat}
    {wr wi x0r x0i x1r x1i : Int}
    (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (hs0r1 : Representable w1 (addRaw x0r x1r))
    (hs0r2 : Representable w2 (addRaw x0r x1r))
    (hs0i1 : Representable w1 (addRaw x0i x1i))
    (hs0i2 : Representable w2 (addRaw x0i x1i))
    (_hd1 : Representable w1 (subRaw x0r x1r))
    (_hd2 : Representable w2 (subRaw x0r x1r))
    (_hdi1 : Representable w1 (subRaw x0i x1i))
    (_hdi2 : Representable w2 (subRaw x0i x1i))
    (hpRe1 : Representable w1 (cmulTwiddleRe f (subRaw x0r x1r) (subRaw x0i x1i) wr wi))
    (hpRe2 : Representable w2 (cmulTwiddleRe f (subRaw x0r x1r) (subRaw x0i x1i) wr wi))
    (hpIm1 : Representable w1 (cmulTwiddleIm f (subRaw x0r x1r) (subRaw x0i x1i) wr wi))
    (hpIm2 : Representable w2 (cmulTwiddleIm f (subRaw x0r x1r) (subRaw x0i x1i) wr wi)) :
    let y1 := butterfly f wr wi x0r x0i x1r x1i
    toSigned w1 y1.1 = toSigned w2 y1.1 ∧
    toSigned w1 y1.2.1 = toSigned w2 y1.2.1 ∧
    toSigned w1 y1.2.2.1 = toSigned w2 y1.2.2.1 ∧
    toSigned w1 y1.2.2.2 = toSigned w2 y1.2.2.2 := by
  intro y1
  dsimp [y1, butterfly]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact toSigned_width_independent h1 h2 hs0r1 hs0r2
  · exact toSigned_width_independent h1 h2 hs0i1 hs0i2
  · exact toSigned_width_independent h1 h2 hpRe1 hpRe2
  · exact toSigned_width_independent h1 h2 hpIm1 hpIm2

/-- Error of the fused twiddle product is at most 1/2 ULP in raw integers
    (for f=64, at most 2^63). -/
theorem butterfly_twiddle_error (wr wi x0r x0i x1r x1i : Int) :
    -pow2 63 ≤
      cmulTwiddleRe 64 (subRaw x0r x1r) (subRaw x0i x1i) wr wi * pow2 64
        - (subRaw x0r x1r * wr - subRaw x0i x1i * wi) ∧
    cmulTwiddleRe 64 (subRaw x0r x1r) (subRaw x0i x1i) wr wi * pow2 64
        - (subRaw x0r x1r * wr - subRaw x0i x1i * wi) ≤ pow2 63 := by
  simpa [cmulTwiddleRe, cmulRe, pow2] using
    cmulRe_error 64 (by decide) (subRaw x0r x1r) (subRaw x0i x1i) wr wi

end FixedPoint
