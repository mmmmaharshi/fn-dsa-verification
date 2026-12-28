/-
  FixedPoint/NTRUSolveTwiddleGen.lean

  Literal twiddle-generation recurrences from `mp_mkgm`, `mp_mkigm`,
  and `mp_mkgmigm` in `kgen_mp31.c`: repeated squaring of the primitive
  root (`montSqLoop`), the initial `mp_R(p)` / `mp_hR(p)` values, and
  the step-by-step Montgomery multiplication sequence.

  The plain forward/inverse twiddle lists are proved to satisfy
  `TwiddleInv`, the generated Montgomery lists satisfy `TwiddleMont` and
  `TwiddleInvMont`, and the generated lists are shown to meet the
  hypotheses of `wordStage_roundtrip_cong_p0`.
-/

import FixedPoint.NTRUSolveWordStage

namespace FixedPoint

def mpRModel (p : Int) : Int := R32 % p
def mpHModel (p : Int) : Int := (2147483648 : Int) % p

theorem mpRModel_cong (p : Int) : p ∣ R32 * 1 - mpRModel p := by
  unfold mpRModel
  rw [Int.mul_one]
  have h := Int.mul_ediv_add_emod R32 p
  refine ⟨R32 / p, ?_⟩
  grind

theorem mpHModel_cong {p inv2 : Int} (h2 : p ∣ 2 * inv2 - 1) :
    p ∣ R32 * inv2 - mpHModel p := by
  unfold mpHModel
  rcases h2 with ⟨k, hk⟩
  have hdiv := Int.mul_ediv_add_emod (2147483648 : Int) p
  have hstep : R32 * inv2 - 2147483648 = p * (k * 2147483648) := by
    have hR : R32 = 2 * 2147483648 := by decide
    rw [hR]
    grind
  refine ⟨k * 2147483648 + 2147483648 / p, ?_⟩
  grind

theorem mpMmul_mont_mul {p p0i s1 s2 w1 w2 : Int}
    (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1) (hp : 0 < p)
    (h1 : p ∣ R32 * w1 - s1) (h2 : p ∣ R32 * w2 - s2) :
    p ∣ R32 * (w1 * w2) - mpMmulModel s1 s2 p p0i := by
  have hc := mpMmul_congruence (a := s1) (b := s2) hp0i hp
  have hmul : p ∣ R32 * (R32 * (w1 * w2) -
      mpMmulModel s1 s2 p p0i) := by
    rcases hc with ⟨x, hx⟩
    rcases h1 with ⟨y, hy⟩
    rcases h2 with ⟨z, hz⟩
    refine ⟨R32 * w1 * z + R32 * w2 * y - p * y * z - x, ?_⟩
    grind
  have hpow : R32 = (2 : Int) ^ 32 := by decide
  rw [hpow] at hmul
  exact dvd_of_two_pow_mul_odd hpodd 32 hmul

def montSqLoop (p p0i : Int) (s : Int) : Nat → Int
  | 0 => s
  | k + 1 => montSqLoop p p0i (mpMmulModel s s p p0i) k

def plainSqLoop (w : Int) : Nat → Int
  | 0 => w
  | k + 1 => plainSqLoop (w * w) k

theorem montSqLoop_cong {p p0i w s : Int}
    (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1) (hp : 0 < p)
    (h : p ∣ R32 * w - s) :
    ∀ k, p ∣ R32 * plainSqLoop w k - montSqLoop p p0i s k := by
  intro k
  induction k generalizing w s with
  | zero => exact h
  | succ k ih =>
      have hsq : p ∣ R32 * (w * w) - mpMmulModel s s p p0i :=
        mpMmul_mont_mul hpodd hp0i hp h h
      exact ih hsq

theorem montSqLoop_range {p p0i step : Int}
    (hp : 0 < p) (hp_le : p ≤ R32 + 1)
    (hs0 : 0 ≤ step) (hsp : step < p) :
    ∀ k, 0 ≤ montSqLoop p p0i step k ∧ montSqLoop p p0i step k < p := by
  intro k
  induction k generalizing step with
  | zero => exact ⟨hs0, hsp⟩
  | succ k ih =>
      have hsq := mpMmul_range_of_lt (a := step) (b := step)
        (p0i := p0i) hp hp_le hs0 hsp hs0 hsp
      exact ih hsq.1 hsq.2

def powListAux (w cur : Int) : Nat → List Int
  | 0 => []
  | n + 1 => cur :: powListAux w (cur * w) n

def powList (w : Int) (n : Nat) : List Int := powListAux w 1 n

def montSeq (p p0i step : Int) : Nat → Int → List Int
  | 0, _ => []
  | n + 1, x => x :: montSeq p p0i step n (mpMmulModel x step p p0i)

theorem powListAux_length (w cur : Int) :
    ∀ n, (powListAux w cur n).length = n := by
  intro n
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
      simp [powListAux, ih]

theorem powList_length (w : Int) (n : Nat) : (powList w n).length = n :=
  powListAux_length w 1 n

theorem TwiddleMont_montSeq_aux {p p0i step W : Int}
    (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1) (hp : 0 < p)
    (hstep : p ∣ R32 * W - step) :
    ∀ (n : Nat) (start w0 : Int),
      p ∣ R32 * w0 - start →
      TwiddleMont p (montSeq p p0i step n start) (powListAux W w0 n) := by
  intro n
  induction n with
  | zero =>
      intro start w0 _
      exact TwiddleMont.nil
  | succ n ih =>
      intro start w0 h0
      have htail0 : p ∣ R32 * (w0 * W) -
          mpMmulModel start step p p0i :=
        mpMmul_mont_mul hpodd hp0i hp h0 hstep
      exact TwiddleMont.cons h0
        (ih (mpMmulModel start step p p0i) (w0 * W) htail0)

theorem TwiddleInvMont_montSeq_aux {p p0i inv2 step W : Int}
    (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1) (hp : 0 < p)
    (hstep : p ∣ R32 * W - step) :
    ∀ (n : Nat) (start winv : Int),
      p ∣ R32 * (inv2 * winv) - start →
      TwiddleInvMont p inv2 (montSeq p p0i step n start)
        (powListAux W winv n) := by
  intro n
  induction n with
  | zero =>
      intro start winv _
      exact TwiddleInvMont.nil
  | succ n ih =>
      intro start winv hcur
      have hm := mpMmul_mont_mul hpodd hp0i hp hcur hstep
      have hre : (inv2 * winv) * W = inv2 * (winv * W) := by grind
      rw [hre] at hm
      exact TwiddleInvMont.cons hcur
        (ih (mpMmulModel start step p p0i) (winv * W) hm)

theorem TwiddleInv_powListAux {p w winv : Int}
    (h : p ∣ w * winv - 1) :
    ∀ (n : Nat) (c d : Int), p ∣ c * d - 1 →
      TwiddleInv p (powListAux w c n) (powListAux winv d n) := by
  intro n
  induction n with
  | zero =>
      intro c d _
      exact TwiddleInv.nil
  | succ n ih =>
      intro c d hc
      have hnext : p ∣ (c * w) * (d * winv) - 1 := by
        rcases h with ⟨a, ha⟩
        rcases hc with ⟨b, hb⟩
        refine ⟨a + b + p * a * b, ?_⟩
        grind
      exact TwiddleInv.cons hc (ih (c * w) (d * winv) hnext)

theorem TwiddleInv_powList {p w winv : Int}
    (h : p ∣ w * winv - 1) (n : Nat) :
    TwiddleInv p (powList w n) (powList winv n) := by
  unfold powList
  exact TwiddleInv_powListAux h n 1 1 (by refine ⟨0, ?_⟩; grind)

theorem plainSqLoop_inv {p w winv : Int} (h : p ∣ w * winv - 1) :
    ∀ k, p ∣ plainSqLoop w k * plainSqLoop winv k - 1 := by
  intro k
  induction k generalizing w winv with
  | zero => exact h
  | succ k ih =>
      have hsq : p ∣ (w * w) * (winv * winv) - 1 := by
        rcases h with ⟨a, ha⟩
        refine ⟨a + a + p * a * a, ?_⟩
        grind
      exact ih hsq

theorem montSeq_range {p p0i step : Int}
    (hp : 0 < p) (hp_le : p ≤ R32 + 1)
    (hstep0 : 0 ≤ step) (hstepp : step < p) :
    ∀ (n : Nat) (start : Int), 0 ≤ start → start < p →
      TwiddleRange p (montSeq p p0i step n start) := by
  intro n
  induction n with
  | zero =>
      intro start _ _
      exact TwiddleRange.nil
  | succ n ih =>
      intro start hs0 hsp
      have hnext := mpMmul_range_of_lt (a := start) (b := step)
        (p0i := p0i) hp hp_le hs0 hsp hstep0 hstepp
      exact TwiddleRange.cons hs0 hsp
        (ih (mpMmulModel start step p p0i) hnext.1 hnext.2)

-- Concrete FIPS depth-0 constants from `PRIMES[0]`.
def p0GPlain : Int := 383167813
def p0IGPlain : Int := 1083842360
def p0Inv2 : Int := 1073736705
def p0GTable : Int := 1790111537
def p0IGTable : Int := 786166065

theorem p0_g_mont : p0 ∣ R32 * p0GPlain - p0GTable := by decide
theorem p0_ig_mont : p0 ∣ R32 * p0IGPlain - p0IGTable := by decide
theorem p0_g_inv : p0 ∣ p0GPlain * p0IGPlain - 1 := by decide
theorem p0_inv2_spec : p0 ∣ 2 * p0Inv2 - 1 := by decide
theorem p0_mpR : mpRModel p0 = 20478 := by decide
theorem p0_mpH : mpHModel p0 = 10239 := by decide

def p0TwiddlesForward (logn : Nat) : List Int :=
  montSeq p0 p0i (montSqLoop p0 p0i p0GTable (10 - logn))
    (2 ^ logn) (mpRModel p0)

def p0TwiddlesInverse (logn : Nat) : List Int :=
  montSeq p0 p0i (montSqLoop p0 p0i p0IGTable (10 - logn))
    (2 ^ logn) (mpHModel p0)

def p0PlainForward (logn : Nat) : List Int :=
  powList (plainSqLoop p0GPlain (10 - logn)) (2 ^ logn)

def p0PlainInverse (logn : Nat) : List Int :=
  powList (plainSqLoop p0IGPlain (10 - logn)) (2 ^ logn)

theorem p0PlainForward_length (logn : Nat) :
    (p0PlainForward logn).length = 2 ^ logn := by
  unfold p0PlainForward
  exact powList_length _ _

theorem p0TwiddlesForward_mont (logn : Nat) :
    TwiddleMont p0 (p0TwiddlesForward logn) (p0PlainForward logn) := by
  unfold p0TwiddlesForward p0PlainForward
  have hstep := montSqLoop_cong p0_odd p0_mont p0_pos
    p0_g_mont (10 - logn)
  have h0 : p0 ∣ R32 * 1 - mpRModel p0 := mpRModel_cong p0
  exact TwiddleMont_montSeq_aux p0_odd p0_mont p0_pos hstep
    (2 ^ logn) (mpRModel p0) 1 h0

theorem p0TwiddlesInverse_mont (logn : Nat) :
    TwiddleInvMont p0 p0Inv2 (p0TwiddlesInverse logn) (p0PlainInverse logn) := by
  unfold p0TwiddlesInverse p0PlainInverse
  have hstep := montSqLoop_cong p0_odd p0_mont p0_pos
    p0_ig_mont (10 - logn)
  have h0 : p0 ∣ R32 * (p0Inv2 * 1) - mpHModel p0 := by
    have := mpHModel_cong (p := p0) (inv2 := p0Inv2) p0_inv2_spec
    simpa using this
  exact TwiddleInvMont_montSeq_aux p0_odd p0_mont p0_pos hstep
    (2 ^ logn) (mpHModel p0) 1 h0

theorem p0Plain_twiddle_inv (logn : Nat) :
    TwiddleInv p0 (p0PlainForward logn) (p0PlainInverse logn) := by
  unfold p0PlainForward p0PlainInverse
  exact TwiddleInv_powList
    (plainSqLoop_inv p0_g_inv (10 - logn)) (2 ^ logn)

theorem p0TwiddlesForward_range (logn : Nat) :
    TwiddleRange p0 (p0TwiddlesForward logn) := by
  unfold p0TwiddlesForward
  have hs := montSqLoop_range (p := p0) (p0i := p0i)
    p0_pos p0_le (by decide : 0 ≤ p0GTable) (by decide : p0GTable < p0)
    (10 - logn)
  have hstart : 0 ≤ mpRModel p0 ∧ mpRModel p0 < p0 := by
    rw [p0_mpR]
    decide
  exact montSeq_range (p := p0) (p0i := p0i)
    (step := montSqLoop p0 p0i p0GTable (10 - logn))
    p0_pos p0_le hs.1 hs.2 (2 ^ logn) (mpRModel p0) hstart.1 hstart.2

theorem p0GeneratedTwiddles_roundtrip {xs : List (Int × Int)}
    (logn : Nat) (hlen : xs.length = 2 ^ logn) (hr : PairRanges p0 xs) :
    PairCong p0 xs
      (wordStageInverse p0 p0i (p0TwiddlesInverse logn)
        (wordStageForward p0 p0i (p0TwiddlesForward logn) xs)) := by
  have hlen' : xs.length = (p0PlainForward logn).length := by
    rw [p0PlainForward_length]
    exact hlen
  exact wordStage_roundtrip_cong_p0 (inv2 := p0Inv2)
    (ssFwd := p0TwiddlesForward logn)
    (ssInv := p0TwiddlesInverse logn)
    (ws := p0PlainForward logn)
    (winvs := p0PlainInverse logn)
    p0_inv2_spec
    (p0TwiddlesForward_mont logn)
    (p0TwiddlesForward_range logn)
    (p0Plain_twiddle_inv logn)
    (p0TwiddlesInverse_mont logn)
    hlen' hr

end FixedPoint
