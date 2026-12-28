/-
  FixedPoint/NTRUSolveModular.lean

  Modular arithmetic pieces of the compiled NTRUSolve path:
  * radix-2 negacyclic butterfly invertibility modulo p;
  * recomputed G = (q + g*F') / f modulo p when f is invertible, proving
    f*G' - g*F' == q (mod p).
-/

import FixedPoint.NTRUSolvePipeline

namespace FixedPoint

theorem butterfly_inverse_congruence (p a b u v w winv inv2 : Int)
    (h2 : p ∣ 2 * inv2 - 1)
    (hw : p ∣ w * winv - 1)
    (ha : p ∣ a - (u + w * v))
    (hb : p ∣ b - (u - w * v)) :
    p ∣ u - (a + b) * inv2 ∧ p ∣ v - (a - b) * inv2 * winv := by
  rcases h2 with ⟨k2, hk2⟩
  rcases hw with ⟨kw, hkw⟩
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  constructor
  · refine ⟨-(u * k2 + (ka + kb) * inv2), ?_⟩
    grind
  · refine ⟨-(v * kw + v * k2 + p * v * k2 * kw +
        (ka - kb) * inv2 * winv), ?_⟩
    grind

theorem recomputedG_mod_congruence (p q f invF g Fp Gp : Int)
    (hfinv : p ∣ f * invF - 1)
    (hGp : p ∣ Gp - (q + g * Fp) * invF) :
    p ∣ f * Gp - g * Fp - q := by
  rcases hfinv with ⟨a, ha⟩
  rcases hGp with ⟨b, hb⟩
  refine ⟨a * (q + g * Fp) + f * b, ?_⟩
  grind

end FixedPoint
