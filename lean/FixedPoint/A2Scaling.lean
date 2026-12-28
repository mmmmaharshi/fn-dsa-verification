import FixedPoint.A2Bridge

namespace FixedPoint

/-- Normalization shift `raw_x << t`, written as exact multiplication. -/
def fprSqrtNorm (X t : Nat) : Nat := X * 2 ^ t

/-- Final output right shift used by `fpr_sqrt` after normalization. -/
def fprSqrtShift (t : Nat) : Nat := 110 - t / 2

/-- Exact pre-stage reciprocal-square-root condition on the normalized
    word `m` and Q94 output `Y`. -/
def RsqrtPreExact (m Y : Nat) : Prop := m * Y * Y = 2 ^ 284

/-- Scaling identity behind `fpr_sqrt`: if `m = X * 2^t`, `t` is even,
    and `m * Y^2 = 2^284`, then `(X*Y)^2` equals the scaled square
    target `X * 2^64 * 2^(2*(110 - t/2))`. -/
theorem sqrt_scaling_square (X m Y t : Nat)
    (hteven : t % 2 = 0) (htle : t ≤ 30)
    (hm : m = fprSqrtNorm X t)
    (hy : RsqrtPreExact m Y) :
    (X * Y) ^ 2 =
      X * 2 ^ 64 * 2 ^ (2 * (fprSqrtShift t)) := by
  let sh := fprSqrtShift t
  have ht2 : t = 2 * (t / 2) := by
    have h := Nat.div_add_mod t 2
    omega
  have hshrel : 2 * sh + t = 220 := by
    dsimp [sh, fprSqrtShift]
    omega
  have h1 : (X * Y) ^ 2 * 2 ^ t = X * 2 ^ 284 := by
    have h := hy
    dsimp [RsqrtPreExact] at h
    rw [hm, fprSqrtNorm] at h
    rw [Nat.pow_two]
    calc
      (X * Y) * (X * Y) * 2 ^ t = X * (X * 2 ^ t * Y * Y) := by ac_rfl
      _ = X * 2 ^ 284 := by rw [h]
  have hpow : 2 ^ 64 * 2 ^ (2 * sh) * 2 ^ t = 2 ^ 284 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have h2 : (X * 2 ^ 64 * 2 ^ (2 * sh)) * 2 ^ t = X * 2 ^ 284 := by
    calc
      (X * 2 ^ 64 * 2 ^ (2 * sh)) * 2 ^ t =
          X * (2 ^ 64 * 2 ^ (2 * sh) * 2 ^ t) := by ac_rfl
      _ = X * 2 ^ 284 := by rw [hpow]
  have heq : (X * Y) ^ 2 * 2 ^ t =
      (X * 2 ^ 64 * 2 ^ (2 * sh)) * 2 ^ t := by rw [h1, h2]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) heq

end FixedPoint
