/-
  FixedPoint/FFTCauchy.lean

  Coefficient/FFT algebra bounds derived from integer list identities:
  * Lagrange identity gives Cauchy-Schwarz for `dotList`;
  * the L1-L2 bound `(sum |a_i|)^2 <= n * sum a_i^2`;
  * a component FFT bound `|dotList a c|^2 <= n * (dotList a a) * S^2`;
  * a factor-2 complex norm bound for real and imaginary components.
-/

import FixedPoint.FFTBound
import FixedPoint.ShrRn96

namespace FixedPoint

def sumAbs : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs + sumAbs as

def absList : List Int → List Int
  | [] => []
  | a :: as => (a.natAbs : Int) :: absList as

def crossSum (x y : Int) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (x * b - a * y) ^ 2 + crossSum x y as bs

def pairSum : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => crossSum a b as bs + pairSum as bs

theorem crossSum_formula (x y : Int) (as bs : List Int)
    (hlen : as.length = bs.length) :
    crossSum x y as bs =
      x ^ 2 * dotList bs bs + y ^ 2 * dotList as as -
        2 * x * y * dotList as bs := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => simp [crossSum, dotList]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          simp only [crossSum, dotList, ih bs htail]
          grind

theorem crossSum_nonneg (x y : Int) (as bs : List Int) :
    0 ≤ crossSum x y as bs := by
  induction as generalizing bs with
  | nil => simp [crossSum]
  | cons a as ih =>
      cases bs with
      | nil => simp [crossSum]
      | cons b bs =>
          simp only [crossSum]
          have h1 := Int.sq_nonneg (x * b - a * y)
          have h2 := ih bs
          omega

theorem pairSum_nonneg (as bs : List Int) : 0 ≤ pairSum as bs := by
  induction as generalizing bs with
  | nil => simp [pairSum]
  | cons a as ih =>
      cases bs with
      | nil => simp [pairSum]
      | cons b bs =>
          simp only [pairSum]
          have hcross := crossSum_nonneg a b as bs
          have hpair := ih bs
          omega

theorem lagrange_identity (as bs : List Int)
    (hlen : as.length = bs.length) :
    dotList as as * dotList bs bs - dotList as bs * dotList as bs =
      pairSum as bs := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => simp [dotList, pairSum]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          have htail : as.length = bs.length := by omega
          rw [show pairSum (a :: as) (b :: bs) =
              crossSum a b as bs + pairSum as bs from rfl]
          rw [crossSum_formula a b as bs htail]
          rw [← ih bs htail]
          simp only [dotList]
          grind

theorem dotList_cauchy (as bs : List Int)
    (hlen : as.length = bs.length) :
    dotList as bs * dotList as bs ≤ dotList as as * dotList bs bs := by
  have hid := lagrange_identity as bs hlen
  have hnn := pairSum_nonneg as bs
  omega

theorem length_absList (a : List Int) : (absList a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [absList, ih]

theorem dotList_absList_self (a : List Int) :
    dotList (absList a) (absList a) = dotList a a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      simp only [absList, dotList, ih]
      have hsq : ((x.natAbs : Int)) * ((x.natAbs : Int)) = x * x := by
        cases x with
        | ofNat n => simp
        | negSucc n => simp [Int.negSucc_eq]; grind
      rw [hsq]

def onesList : Nat → List Int
  | 0 => []
  | n + 1 => 1 :: onesList n

theorem length_onesList (n : Nat) : (onesList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [onesList, ih]

theorem dotList_absList_ones (a : List Int) :
    dotList (absList a) (onesList a.length) = (sumAbs a : Int) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      simp [absList, onesList, dotList, sumAbs, ih]

theorem sumAbs_sq_le (a : List Int) :
    (sumAbs a : Int) * (sumAbs a : Int) ≤
      (a.length : Int) * dotList a a := by
  let b := onesList a.length
  have hlen : (absList a).length = b.length := by
    rw [length_absList, length_onesList]
  have hcs := dotList_cauchy (absList a) b hlen
  have hdot := dotList_absList_ones a
  have hself := dotList_absList_self a
  have hb : dotList b b = (a.length : Int) := by
    dsimp [b]
    induction a.length with
    | zero => rfl
    | succ n ih => simp [onesList, dotList, ih]; omega
  rw [hdot, hself, hb] at hcs
  simpa [Int.mul_comm] using hcs

theorem dotList_natAbs_le_sumAbs (a c : List Int) {S : Nat}
    (hc : ∀ x ∈ c, x.natAbs ≤ S) :
    (dotList a c).natAbs ≤ sumAbs a * S := by
  induction a generalizing c with
  | nil => simp [dotList, sumAbs]
  | cons a as ih =>
      cases c with
      | nil => simp [dotList]
      | cons b bs =>
          have hb : b.natAbs ≤ S := hc b (by simp)
          have hrest : ∀ x ∈ bs, x.natAbs ≤ S := by
            intro x hx; exact hc x (by simp [hx])
          have hih := ih bs hrest
          have hprod : (a * b).natAbs ≤ a.natAbs * S := by
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul_left a.natAbs hb
          have hsum := Int.natAbs_add_le (a * b) (dotList as bs)
          have hle : (dotList (a :: as) (b :: bs)).natAbs ≤
              a.natAbs * S + sumAbs as * S :=
            Nat.le_trans hsum (Nat.add_le_add hprod hih)
          have harith : a.natAbs * S + sumAbs as * S =
              sumAbs (a :: as) * S := by
            simp [sumAbs, Nat.add_mul]
          rwa [harith] at hle

theorem fft_component_sq_le {a c : List Int} {S : Nat}
    (hc : ∀ x ∈ c, x.natAbs ≤ S) :
    (dotList a c) * (dotList a c) ≤
      (a.length : Int) * dotList a a * (S : Int) * (S : Int) := by
  have hle := dotList_natAbs_le_sumAbs a c hc
  have hsq_nat : (dotList a c).natAbs * (dotList a c).natAbs ≤
      (sumAbs a * S) * (sumAbs a * S) :=
    Nat.mul_le_mul hle hle
  have hle_int : (((dotList a c).natAbs * (dotList a c).natAbs : Nat) : Int) ≤
      (((sumAbs a * S) * (sumAbs a * S) : Nat) : Int) :=
    Int.ofNat_le.2 hsq_nat
  rw [Int.natCast_mul, Int.natCast_mul] at hle_int
  have h1 : ((dotList a c).natAbs : Int) * ((dotList a c).natAbs : Int) =
      (dotList a c) * (dotList a c) := by
    cases h : dotList a c with
    | ofNat n => simp
    | negSucc n => simp [Int.negSucc_eq]; grind
  rw [h1] at hle_int
  have hsum := sumAbs_sq_le a
  have hSnonneg : (0 : Int) ≤ (S : Int) := Int.natCast_nonneg S
  have hsqS : 0 ≤ (S : Int) * (S : Int) := Int.mul_nonneg hSnonneg hSnonneg
  have hmul := Int.mul_le_mul_of_nonneg_right hsum hsqS
  have hEq1 : (((sumAbs a * S) : Nat) : Int) * (((sumAbs a * S) : Nat) : Int) =
      ((sumAbs a : Int) * (sumAbs a : Int)) * ((S : Int) * (S : Int)) := by
    rw [Int.natCast_mul]
    grind
  rw [hEq1] at hle_int
  have hEq2 : ((a.length : Int) * dotList a a) * ((S : Int) * (S : Int)) =
      (a.length : Int) * dotList a a * (S : Int) * (S : Int) := by grind
  rw [hEq2] at hmul
  exact Int.le_trans hle_int hmul

theorem fft_complex_norm_bound {a re im : List Int} {S : Nat}
    (hre : ∀ x ∈ re, x.natAbs ≤ S)
    (him : ∀ x ∈ im, x.natAbs ≤ S) :
    (dotList a re) * (dotList a re) + (dotList a im) * (dotList a im) ≤
      2 * (a.length : Int) * dotList a a * (S : Int) * (S : Int) := by
  have h1 := fft_component_sq_le hre (a := a) (S := S)
  have h2 := fft_component_sq_le him (a := a) (S := S)
  have hsum := Int.add_le_add h1 h2
  have hEq : 2 * (a.length : Int) * dotList a a * (S : Int) * (S : Int) =
      (a.length : Int) * dotList a a * (S : Int) * (S : Int) +
        (a.length : Int) * dotList a a * (S : Int) * (S : Int) := by grind
  rw [hEq]
  exact hsum


theorem fft_sFG_bound {F G reF imF reG imG : List Int} {S n : Nat}
    (hF : F.length = n) (hG : G.length = n)
    (hreF : ∀ x ∈ reF, x.natAbs ≤ S)
    (himF : ∀ x ∈ imF, x.natAbs ≤ S)
    (hreG : ∀ x ∈ reG, x.natAbs ≤ S)
    (himG : ∀ x ∈ imG, x.natAbs ≤ S) :
    (dotList F reF) * (dotList F reF) +
        (dotList F imF) * (dotList F imF) +
        (dotList G reG) * (dotList G reG) +
        (dotList G imG) * (dotList G imG) ≤
      2 * (n : Int) * (dotList F F + dotList G G) *
        (S : Int) * (S : Int) := by
  have h1 := fft_complex_norm_bound (a := F) (re := reF) (im := imF)
    (S := S) hreF himF
  have h2 := fft_complex_norm_bound (a := G) (re := reG) (im := imG)
    (S := S) hreG himG
  rw [hF] at h1
  rw [hG] at h2
  have hsum := Int.add_le_add h1 h2
  have hEq : 2 * (n : Int) * (dotList F F + dotList G G) *
        (S : Int) * (S : Int) =
      2 * (n : Int) * dotList F F * (S : Int) * (S : Int) +
      2 * (n : Int) * dotList G G * (S : Int) * (S : Int) := by grind
  rw [hEq]
  grind


theorem fft_sFG_bound_512 {F G reF imF reG imG : List Int}
    (hF : F.length = 512) (hG : G.length = 512)
    (hreF : ∀ x ∈ reF, x.natAbs ≤ 2 ^ 64)
    (himF : ∀ x ∈ imF, x.natAbs ≤ 2 ^ 64)
    (hreG : ∀ x ∈ reG, x.natAbs ≤ 2 ^ 64)
    (himG : ∀ x ∈ imG, x.natAbs ≤ 2 ^ 64) :
    (dotList F reF) * (dotList F reF) +
        (dotList F imF) * (dotList F imF) +
        (dotList G reG) * (dotList G reG) +
        (dotList G imG) * (dotList G imG) ≤
      2 * (512 : Int) * (dotList F F + dotList G G) *
        (pow2 64) * (pow2 64) := by
  have h := fft_sFG_bound (S := 2 ^ 64) (n := 512) hF hG
    hreF himF hreG himG
  have hcast : ((2 ^ 64 : Nat) : Int) = pow2 64 := pow2_natCast 64
  simpa [hcast, Int.mul_assoc] using h

theorem fft_sFG_bound_1024 {F G reF imF reG imG : List Int}
    (hF : F.length = 1024) (hG : G.length = 1024)
    (hreF : ∀ x ∈ reF, x.natAbs ≤ 2 ^ 64)
    (himF : ∀ x ∈ imF, x.natAbs ≤ 2 ^ 64)
    (hreG : ∀ x ∈ reG, x.natAbs ≤ 2 ^ 64)
    (himG : ∀ x ∈ imG, x.natAbs ≤ 2 ^ 64) :
    (dotList F reF) * (dotList F reF) +
        (dotList F imF) * (dotList F imF) +
        (dotList G reG) * (dotList G reG) +
        (dotList G imG) * (dotList G imG) ≤
      2 * (1024 : Int) * (dotList F F + dotList G G) *
        (pow2 64) * (pow2 64) := by
  have h := fft_sFG_bound (S := 2 ^ 64) (n := 1024) hF hG
    hreF himF hreG himG
  have hcast : ((2 ^ 64 : Nat) : Int) = pow2 64 := pow2_natCast 64
  simpa [hcast, Int.mul_assoc] using h

end FixedPoint
