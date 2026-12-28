/-
  FixedPoint/Target.lean

  Machine-checked integer-budget facts for the three target-computation
  orders of fixed-point FN-DSA (Halmans, Kumar, Gueneysu, ePrint 2026/2431,
  Section 3.1).  Values are in Q*.64 with raw integers scaled by 2^64; the
  signed 96-bit 32.64 representation holds raw integers with |X| < 2^95.

  These theorems are the arithmetic kernel of the range-certificate work:
  under the key-check bounds ||c_hat|| <= n(q-1) and ||F_hat|| < gamma_FG,
  the multiply-first product exceeds the 32.64 range, while the
  scale-first and coefficient-domain intermediates fit.
-/

import FixedPoint.Basic

namespace FixedPoint

def qFalcon : Int := 12289

/-- Raw magnitude bound for a real value bounded by `B`: `B * 2^64`. -/
def rawBound (B : Nat) : Int := (B : Int) * pow2 64

/-- If |x| ≤ B and B < 2^(w-1), then x is representable in a signed w-bit
    word. -/
theorem representable_of_abs_le {w : Nat} {B x : Int}
    (hB : B < pow2 (w - 1)) (hx : -B ≤ x ∧ x ≤ B) :
    Representable w x := by
  dsimp [Representable]
  omega

/-! ### Multiply-first `-(c_hat * F_hat) / q` -/

/-- At n = 512, gamma_FG = 3500: the raw multiply-first product has magnitude
    bound above 2^95, so it cannot be represented in 32.64. -/
theorem multiply_first_512_overflows :
    pow2 95 < rawBound (512 * 12288 * 3500) := by
  dsimp [rawBound, pow2]
  native_decide

/-- At n = 1024, gamma_FG = 7365 (tuple B): same overflow. -/
theorem multiply_first_1024_overflows :
    pow2 95 < rawBound (1024 * 12288 * 7365) := by
  dsimp [rawBound, pow2]
  native_decide

/-- If an intermediate's raw magnitude can reach any value up to `B`, then
    the multiply-first order has a word outside 32.64's signed range. -/
theorem multiply_first_512_not_representable :
    ¬ Representable 96 (rawBound (512 * 12288 * 3500)) := by
  dsimp [Representable]
  have h := multiply_first_512_overflows
  dsimp [pow2] at h ⊢
  omega

/-! ### Scale-first `(-c_hat / q) * F_hat` -/

/-- n=512: the materialised `c_hat` bound fits 32.64. -/
theorem scale_first_512_cHat_fits :
    rawBound (512 * 12288) < pow2 95 := by
  dsimp [rawBound, pow2]
  native_decide

/-- n=512: the final scale-first product bound fits 32.64 (including the
    1/2-ULP rounding margin). -/
theorem scale_first_512_product_fits :
    rawBound (512 * 3500) + pow2 63 < pow2 95 := by
  dsimp [rawBound, pow2]
  native_decide

/-- n=512: every scale-first intermediate is in range, hence representable. -/
theorem scale_first_512_cHat_representable {x : Int}
    (hx : -rawBound (512 * 12288) ≤ x ∧ x ≤ rawBound (512 * 12288)) :
    Representable 96 x := by
  apply representable_of_abs_le (B := rawBound (512 * 12288))
  · exact scale_first_512_cHat_fits
  · exact hx

/-- n=512: if the raw product is within the scaled bound plus rounding, it is
    representable in 32.64. -/
theorem scale_first_512_product_representable {x : Int}
    (hx : -(rawBound (512 * 3500) + pow2 63) ≤ x ∧
      x ≤ rawBound (512 * 3500) + pow2 63) :
    Representable 96 x := by
  apply representable_of_abs_le (B := rawBound (512 * 3500) + pow2 63)
  · exact scale_first_512_product_fits
  · exact hx

/-! ### Coefficient-domain `FFT(-c/q) * F_hat` -/

/-- n=512: FFT of c/q has magnitude at most n (each time-domain coefficient
    lies in [0,1)), and the product with F_hat has raw bound below 2^95. -/
theorem coefficient_domain_512_product_fits :
    rawBound (512 * 3500) + pow2 63 < pow2 95 := by
  dsimp [rawBound, pow2]
  native_decide

/-- n=1024, gamma_FG = 7365: FFT(c/q) has magnitude at most 1024, and the
    product with F_hat fits in 32.64. -/
theorem coefficient_domain_1024_product_fits :
    rawBound (1024 * 7365) + pow2 63 < pow2 95 := by
  dsimp [rawBound, pow2]
  native_decide

/-- Raw bound on the intermediate multiply-first product before division by q
    exceeds the 32.64 range at both degrees. -/
theorem multiply_first_overflows_both :
    pow2 95 < rawBound (512 * 12288 * 3500) ∧
      pow2 95 < rawBound (1024 * 12288 * 7365) :=
  ⟨multiply_first_512_overflows, multiply_first_1024_overflows⟩

end FixedPoint
