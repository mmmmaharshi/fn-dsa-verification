/-
  FixedPoint/FFTBound.lean

  Coefficient-to-component bound for an integer-scaled FFT:
  a component of the DFT is a dot product of the coefficients with the
  corresponding real (or imaginary) twiddle components.  If all
  coefficients have magnitude at most M and all twiddle components have
  magnitude at most S (the fixed-point scale), then each raw component has
  magnitude at most n * M * S.  For S = 2^64 and M = 127 this is the
  `|F_hat| <= 127*n` bound used in the validator target argument.
-/

import FixedPoint.Basic

namespace FixedPoint

/-- Dot product of two integer lists, truncated at the shorter list. -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, c :: cs => a * c + dotList as cs

/-- Convert an integer absolute-value bound into a two-sided interval. -/
theorem bounds_of_natAbs_le {z : Int} {K : Nat} (h : z.natAbs ≤ K) :
    -((K : Nat) : Int) ≤ z ∧ z ≤ ((K : Nat) : Int) := by
  by_cases h0 : 0 ≤ z
  · have hz : (z.natAbs : Int) = z := Int.natAbs_of_nonneg h0
    have hle : (z.natAbs : Int) ≤ (K : Int) := Int.ofNat_le.2 h
    constructor <;> omega
  · have hneg : z ≤ 0 := by omega
    have hz : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos hneg
    have hle : (z.natAbs : Int) ≤ (K : Int) := Int.ofNat_le.2 h
    constructor <;> omega

theorem dotList_natAbs_le (as cs : List Int) {M S : Nat}
    (ha : ∀ a ∈ as, a.natAbs ≤ M)
    (hc : ∀ c ∈ cs, c.natAbs ≤ S) :
    (dotList as cs).natAbs ≤ as.length * M * S := by
  induction as generalizing cs with
  | nil => simp [dotList]
  | cons a as ih =>
      cases cs with
      | nil => simp [dotList]
      | cons c cs =>
          have ha0 : a.natAbs ≤ M := ha a (by simp)
          have hc0 : c.natAbs ≤ S := hc c (by simp)
          have harest : ∀ a' ∈ as, a'.natAbs ≤ M := by
            intro a' h
            exact ha a' (by simp [h])
          have hcrest : ∀ c' ∈ cs, c'.natAbs ≤ S := by
            intro c' h
            exact hc c' (by simp [h])
          have hih := ih cs harest hcrest
          have hprod : (a * c).natAbs ≤ M * S := by
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul ha0 hc0
          have hsum := Int.natAbs_add_le (a * c) (dotList as cs)
          have hle : (dotList (a :: as) (c :: cs)).natAbs ≤
              M * S + as.length * M * S :=
            Nat.le_trans hsum (Nat.add_le_add hprod hih)
          have harith : M * S + as.length * M * S =
              (as.length + 1) * M * S := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
            rw [Nat.add_comm]
          rwa [harith] at hle

/-- Raw FFT component bound: n coefficients bounded by M and twiddle
    components bounded by the fixed-point scale S give component magnitude
    at most n * M * S. -/
theorem fft_component_natAbs_le {as cs : List Int} {n M S : Nat}
    (hlen : as.length = n)
    (ha : ∀ a ∈ as, a.natAbs ≤ M)
    (hc : ∀ c ∈ cs, c.natAbs ≤ S) :
    (dotList as cs).natAbs ≤ n * M * S := by
  rw [← hlen]
  exact dotList_natAbs_le as cs ha hc

theorem fft_component_bounds {as cs : List Int} {n M S : Nat}
    (hlen : as.length = n)
    (ha : ∀ a ∈ as, a.natAbs ≤ M)
    (hc : ∀ c ∈ cs, c.natAbs ≤ S) :
    -((n * M * S : Nat) : Int) ≤ dotList as cs ∧
      dotList as cs ≤ ((n * M * S : Nat) : Int) :=
  bounds_of_natAbs_le (fft_component_natAbs_le hlen ha hc)

theorem fft_Fhat_bound_512 {a re im : List Int}
    (hlen : a.length = 512)
    (ha : ∀ v ∈ a, v.natAbs ≤ 127)
    (hre : ∀ v ∈ re, v.natAbs ≤ 2 ^ 64)
    (him : ∀ v ∈ im, v.natAbs ≤ 2 ^ 64) :
    (dotList a re).natAbs ≤ 512 * 127 * 2 ^ 64 ∧
      (dotList a im).natAbs ≤ 512 * 127 * 2 ^ 64 := by
  constructor
  · rw [← hlen]
    exact dotList_natAbs_le a re ha hre
  · rw [← hlen]
    exact dotList_natAbs_le a im ha him

theorem fft_Fhat_bound_1024 {a re im : List Int}
    (hlen : a.length = 1024)
    (ha : ∀ v ∈ a, v.natAbs ≤ 127)
    (hre : ∀ v ∈ re, v.natAbs ≤ 2 ^ 64)
    (him : ∀ v ∈ im, v.natAbs ≤ 2 ^ 64) :
    (dotList a re).natAbs ≤ 1024 * 127 * 2 ^ 64 ∧
      (dotList a im).natAbs ≤ 1024 * 127 * 2 ^ 64 := by
  constructor
  · rw [← hlen]
    exact dotList_natAbs_le a re ha hre
  · rw [← hlen]
    exact dotList_natAbs_le a im ha him

end FixedPoint
