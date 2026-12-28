/-
  FixedPoint/NTRUSolveWordStage.lean

  Connects the literal 31-bit modular word arithmetic from
  `NTRUSolveWordArith.lean` (mp_add, mp_sub, mp_mmul, mp_half) and the
  bit-loop division model from `NTRUSolveWordDiv.lean` to the abstract
  radix-2 butterfly network in `NTRUSolveNTTArray.lean`.

  `wordBflyForward` and `wordBflyInverse` are the word-level butterfly
  steps.  Under the Montgomery twiddle relation
  `p | 2^32 * w - s` they agree modulo `p` with `bflyForward` and
  `bflyInverse`, preserve the word range `[0, p)`, and a word forward
  stage followed by a word inverse stage recovers the input modulo `p`.
-/

import FixedPoint.NTRUSolveNTTArray
import FixedPoint.NTRUSolveWordArith
import FixedPoint.NTRUSolveWordDiv
import FixedPoint.NTRUSolveCompiled

namespace FixedPoint

abbrev R32 : Int := 4294967296

theorem dvd_of_two_pow_mul_odd {p z : Int} (hpodd : p % 2 = 1) :
    ∀ n : Nat, p ∣ (2 : Int) ^ n * z → p ∣ z := by
  intro n
  induction n with
  | zero =>
      intro h
      simpa using h
  | succ n ih =>
      intro h
      have h' : p ∣ 2 * ((2 : Int) ^ n * z) := by
        have heq : (2 : Int) ^ (n + 1) * z = 2 * ((2 : Int) ^ n * z) := by
          rw [Int.pow_succ]
          grind
        rwa [heq] at h
      exact ih (dvd_of_dvd_two_mul_odd hpodd h')

theorem mpMmul_cong_plain {a b p p0i w : Int}
    (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1) (hp : 0 < p)
    (hw : p ∣ R32 * w - b) :
    p ∣ mpMmulModel a b p p0i - a * w := by
  have hc := mpMmul_congruence (a := a) (b := b) hp0i hp
  have hmul : p ∣ R32 * (mpMmulModel a b p p0i - a * w) := by
    rcases hc with ⟨x, hx⟩
    rcases hw with ⟨y, hy⟩
    refine ⟨x - a * y, ?_⟩
    grind
  have hpow : R32 = (2 : Int) ^ 32 := by decide
  rw [hpow] at hmul
  exact dvd_of_two_pow_mul_odd hpodd 32 hmul

theorem mpMmul_range_of_lt {a b p p0i : Int}
    (hp : 0 < p) (hp_le : p ≤ R32 + 1)
    (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p) :
    0 ≤ mpMmulModel a b p p0i ∧ mpMmulModel a b p p0i < p := by
  apply mpMmul_range ha0 hb0 hp
  have ha1 : a ≤ p - 1 := by omega
  have hb1 : b ≤ p - 1 := by omega
  have hnonneg : 0 ≤ p - 1 := by omega
  have hpm : p - 1 ≤ R32 := by omega
  have hmul1 : a * b ≤ (p - 1) * (p - 1) :=
    Int.mul_le_mul ha1 hb1 hb0 hnonneg
  have hmul2 : (p - 1) * (p - 1) ≤ (p - 1) * R32 :=
    Int.mul_le_mul_of_nonneg_left hpm hnonneg
  have hok : a * b ≤ p + (p - 1) * R32 := by omega
  simpa [R32] using hok

def wordBflyForward (p p0i s a b : Int) : Int × Int :=
  let x1 := mpMmulModel b s p p0i
  (mpAddModel a x1 p, mpSubModel a x1 p)

theorem wordBflyForward_range {a b p p0i s : Int}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
    (hs0 : 0 ≤ s) (hsp : s < p) :
    0 ≤ (wordBflyForward p p0i s a b).1 ∧
      (wordBflyForward p p0i s a b).1 < p ∧
      0 ≤ (wordBflyForward p p0i s a b).2 ∧
      (wordBflyForward p p0i s a b).2 < p := by
  unfold wordBflyForward
  dsimp only
  have hm := mpMmul_range_of_lt (a := b) (b := s) (p0i := p0i)
    hp0 hp_le hb0 hbp hs0 hsp
  have hadd := mpAdd_range ha0 hap hm.1 hm.2
  have hsub := mpSub_range ha0 hap hm.1 hm.2
  exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩

theorem wordBflyForward_cong {a b p p0i s w : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : p ∣ R32 * w - s) :
    p ∣ (a + w * b) - (wordBflyForward p p0i s a b).1 ∧
    p ∣ (a - w * b) - (wordBflyForward p p0i s a b).2 := by
  unfold wordBflyForward
  dsimp only
  have hx := mpMmul_cong_plain (a := b) (b := s) (w := w) hpodd hp0i hp0 hw
  have hx' : p ∣ mpMmulModel b s p p0i - w * b := by
    rw [Int.mul_comm b w] at hx
    exact hx
  have hadd := mpAdd_congruence a (mpMmulModel b s p p0i) p
  have hsub := mpSub_congruence a (mpMmulModel b s p p0i) p
  constructor
  · rcases hadd with ⟨y, hy⟩
    rcases hx' with ⟨x, hx⟩
    refine ⟨-x - y, ?_⟩
    grind
  · rcases hsub with ⟨y, hy⟩
    rcases hx' with ⟨x, hx⟩
    refine ⟨x - y, ?_⟩
    grind

def wordBflyInverse (p p0i s a b : Int) : Int × Int :=
  let sum := mpHalfModel (mpAddModel a b p) p
  let diff := mpMmulModel (mpSubModel a b p) s p p0i
  (sum, diff)

theorem wordBflyInverse_range {a b p p0i s : Int}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
    (hs0 : 0 ≤ s) (hsp : s < p) :
    0 ≤ (wordBflyInverse p p0i s a b).1 ∧
      (wordBflyInverse p p0i s a b).1 < p ∧
      0 ≤ (wordBflyInverse p p0i s a b).2 ∧
      (wordBflyInverse p p0i s a b).2 < p := by
  unfold wordBflyInverse
  dsimp only
  have hadd := mpAdd_range ha0 hap hb0 hbp
  have hhalf := mpHalf_range hadd.1 hadd.2 hp0
  have hsub := mpSub_range ha0 hap hb0 hbp
  have hmm := mpMmul_range_of_lt (a := mpSubModel a b p) (b := s)
    (p0i := p0i) hp0 hp_le hsub.1 hsub.2 hs0 hsp
  exact ⟨hhalf.1, hhalf.2, hmm.1, hmm.2⟩

theorem half_apply_cong {p u inv2 : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1)
    (h2 : p ∣ 2 * inv2 - 1) (hu0 : 0 ≤ u) (hup : u < p) :
    p ∣ u * inv2 - mpHalfModel u p := by
  have hhalf := mpHalf_congruence hu0 hup hp0 hpodd
  have h2u : p ∣ 2 * (u * inv2) - u := by
    rcases h2 with ⟨x, hx⟩
    refine ⟨u * x, ?_⟩
    grind
  have hdiff : p ∣ 2 * (u * inv2 - mpHalfModel u p) := by
    rcases h2u with ⟨x, hx⟩
    rcases hhalf with ⟨y, hy⟩
    refine ⟨x - y, ?_⟩
    grind
  exact dvd_of_dvd_two_mul_odd hpodd hdiff

theorem wordBflyInverse_cong {a b p p0i s inv2 winv : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs : p ∣ R32 * (inv2 * winv) - s)
    (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p) :
    p ∣ (a + b) * inv2 - (wordBflyInverse p p0i s a b).1 ∧
    p ∣ (a - b) * inv2 * winv - (wordBflyInverse p p0i s a b).2 := by
  unfold wordBflyInverse
  dsimp only
  have hadd := mpAdd_congruence a b p
  have hsub := mpSub_congruence a b p
  have hu_range := mpAdd_range ha0 hap hb0 hbp
  have hhalf := half_apply_cong hp0 hpodd h2 hu_range.1 hu_range.2
  have h1part : p ∣ (a + b) * inv2 -
      mpAddModel a b p * inv2 := by
    rcases hadd with ⟨x, hx⟩
    refine ⟨-x * inv2, ?_⟩
    grind
  have h1 : p ∣ (a + b) * inv2 -
      mpHalfModel (mpAddModel a b p) p := by
    rcases h1part with ⟨x, hx⟩
    rcases hhalf with ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    grind
  have hmm := mpMmul_cong_plain (a := mpSubModel a b p) (b := s)
    (w := inv2 * winv) hpodd hp0i hp0 hs
  have h2part : p ∣ (a - b) * (inv2 * winv) -
      mpSubModel a b p * (inv2 * winv) := by
    rcases hsub with ⟨x, hx⟩
    refine ⟨-x * (inv2 * winv), ?_⟩
    grind
  have h2 : p ∣ (a - b) * inv2 * winv -
      mpMmulModel (mpSubModel a b p) s p p0i := by
    rcases h2part with ⟨x, hx⟩
    rcases hmm with ⟨y, hy⟩
    refine ⟨x - y, ?_⟩
    grind
  exact ⟨h1, h2⟩

inductive TwiddleMont (p : Int) : List Int → List Int → Prop where
  | nil : TwiddleMont p [] []
  | cons {s w : Int} {ss ws : List Int}
      (h : p ∣ R32 * w - s) (htail : TwiddleMont p ss ws) :
      TwiddleMont p (s :: ss) (w :: ws)

inductive TwiddleInvMont (p : Int) (inv2 : Int) :
    List Int → List Int → Prop where
  | nil : TwiddleInvMont p inv2 [] []
  | cons {s winv : Int} {ss ws : List Int}
      (h : p ∣ R32 * (inv2 * winv) - s)
      (htail : TwiddleInvMont p inv2 ss ws) :
      TwiddleInvMont p inv2 (s :: ss) (winv :: ws)

inductive TwiddleRange (p : Int) : List Int → Prop where
  | nil : TwiddleRange p []
  | cons {s : Int} {ss : List Int}
      (h0 : 0 ≤ s) (hp : s < p) (htail : TwiddleRange p ss) :
      TwiddleRange p (s :: ss)

inductive PairRanges (p : Int) : List (Int × Int) → Prop where
  | nil : PairRanges p []
  | cons {a b : Int} {rest : List (Int × Int)}
      (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
      (htail : PairRanges p rest) : PairRanges p ((a, b) :: rest)

def wordStageForward (p p0i : Int) : List Int → List (Int × Int) →
    List (Int × Int)
  | [], _ => []
  | _, [] => []
  | s :: ss, (a, b) :: rest =>
      wordBflyForward p p0i s a b :: wordStageForward p p0i ss rest

def wordStageInverse (p p0i : Int) : List Int → List (Int × Int) →
    List (Int × Int)
  | [], _ => []
  | _, [] => []
  | s :: ss, (a, b) :: rest =>
      wordBflyInverse p p0i s a b :: wordStageInverse p p0i ss rest

theorem wordStageForward_cong {p p0i : Int} {ss ws : List Int}
    (xs : List (Int × Int))
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hm : TwiddleMont p ss ws) :
    PairCong p (bflyForward ws xs) (wordStageForward p p0i ss xs) := by
  induction hm generalizing xs with
  | nil =>
      cases xs <;> exact PairCong.nil
  | @cons s w ss ws hw htail ih =>
      cases xs with
      | nil => exact PairCong.nil
      | cons pair rest =>
          rcases pair with ⟨a, b⟩
          have hhead := wordBflyForward_cong (a := a) (b := b)
            hp0 hpodd hp0i hw
          exact PairCong.cons hhead.1 hhead.2 (ih rest)

theorem wordStageInverse_cong {p p0i inv2 : Int} {ss winvs : List Int}
    (xs : List (Int × Int))
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hm : TwiddleInvMont p inv2 ss winvs)
    (hr : PairRanges p xs) :
    PairCong p (bflyInverse winvs inv2 xs) (wordStageInverse p p0i ss xs) := by
  induction hm generalizing xs with
  | nil =>
      cases xs <;> exact PairCong.nil
  | @cons s winv ss ws hs htail ih =>
      cases xs with
      | nil => exact PairCong.nil
      | cons pair rest =>
          rcases pair with ⟨a, b⟩
          cases hr with
          | cons ha0 hap hb0 hbp hrest =>
              have hhead := wordBflyInverse_cong (a := a) (b := b)
                hp0 hpodd hp0i h2 hs ha0 hap hb0 hbp
              exact PairCong.cons hhead.1 hhead.2 (ih rest hrest)

theorem wordStageForward_range {p p0i : Int} {ss : List Int}
    (xs : List (Int × Int))
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (htw : TwiddleRange p ss) (hpr : PairRanges p xs) :
    PairRanges p (wordStageForward p p0i ss xs) := by
  induction htw generalizing xs with
  | nil =>
      cases xs <;> exact PairRanges.nil
  | @cons s ss hs0 hsp htail ih =>
      cases xs with
      | nil => exact PairRanges.nil
      | cons pair rest =>
          rcases pair with ⟨a, b⟩
          cases hpr with
          | cons ha0 hap hb0 hbp hrest =>
              have hhead := wordBflyForward_range (a := a) (b := b) (s := s)
                (p0i := p0i) hp0 hp_le ha0 hap hb0 hbp hs0 hsp
              exact PairRanges.cons hhead.1 hhead.2.1 hhead.2.2.1
                hhead.2.2.2 (ih rest hrest)

theorem wordStageInverse_range {p p0i : Int} {ss : List Int}
    (xs : List (Int × Int))
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (htw : TwiddleRange p ss) (hpr : PairRanges p xs) :
    PairRanges p (wordStageInverse p p0i ss xs) := by
  induction htw generalizing xs with
  | nil =>
      cases xs <;> exact PairRanges.nil
  | @cons s ss hs0 hsp htail ih =>
      cases xs with
      | nil => exact PairRanges.nil
      | cons pair rest =>
          rcases pair with ⟨a, b⟩
          cases hpr with
          | cons ha0 hap hb0 hbp hrest =>
              have hhead := wordBflyInverse_range (a := a) (b := b) (s := s)
                (p0i := p0i) hp0 hp_le ha0 hap hb0 hbp hs0 hsp
              exact PairRanges.cons hhead.1 hhead.2.1 hhead.2.2.1
                hhead.2.2.2 (ih rest hrest)

theorem wordStage_roundtrip_cong {p p0i inv2 : Int}
    {ssFwd ssInv ws winvs : List Int} {xs : List (Int × Int)}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hp_le : p ≤ R32 + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hfw : TwiddleMont p ssFwd ws)
    (htwRange : TwiddleRange p ssFwd)
    (hinv : TwiddleInv p ws winvs)
    (hinvWord : TwiddleInvMont p inv2 ssInv winvs)
    (hlen : xs.length = ws.length)
    (hr : PairRanges p xs) :
    PairCong p xs
      (wordStageInverse p p0i ssInv (wordStageForward p p0i ssFwd xs)) := by
  have hfwd := wordStageForward_cong (p := p) (p0i := p0i) xs
    hp0 hpodd hp0i hfw
  have hrange := wordStageForward_range (p := p) (p0i := p0i) xs
    hp0 hp_le htwRange hr
  have habstr := bflyForward_inverse_cong p inv2 ws winvs xs
    h2 hinv hlen
  have hinv1 := bflyInverse_cong winvs inv2 hfwd
  have hinv2 := wordStageInverse_cong (p := p) (p0i := p0i)
    (inv2 := inv2) (wordStageForward p p0i ssFwd xs)
    hp0 hpodd hp0i h2 hinvWord hrange
  exact PairCong.trans habstr (PairCong.trans hinv1 hinv2)

abbrev p0i : Int := 2042615807

theorem p0_mont : R32 ∣ p0 * p0i + 1 := by decide
theorem p0_odd : p0 % 2 = 1 := by decide
theorem p0_pos : 0 < p0 := by decide
theorem p0_le : p0 ≤ R32 + 1 := by decide

theorem wordBflyForward_cong_p0 {a b s w : Int}
    (hw : p0 ∣ R32 * w - s) :
    p0 ∣ (a + w * b) - (wordBflyForward p0 p0i s a b).1 ∧
    p0 ∣ (a - w * b) - (wordBflyForward p0 p0i s a b).2 :=
  wordBflyForward_cong p0_pos p0_odd p0_mont hw

theorem wordStage_roundtrip_cong_p0 {inv2 : Int}
    {ssFwd ssInv ws winvs : List Int} {xs : List (Int × Int)}
    (h2 : p0 ∣ 2 * inv2 - 1)
    (hfw : TwiddleMont p0 ssFwd ws)
    (htwRange : TwiddleRange p0 ssFwd)
    (hinv : TwiddleInv p0 ws winvs)
    (hinvWord : TwiddleInvMont p0 inv2 ssInv winvs)
    (hlen : xs.length = ws.length)
    (hr : PairRanges p0 xs) :
    PairCong p0 xs
      (wordStageInverse p0 p0i ssInv (wordStageForward p0 p0i ssFwd xs)) :=
  wordStage_roundtrip_cong p0_pos p0_odd p0_mont p0_le
    h2 hfw htwRange hinv hinvWord hlen hr

end FixedPoint
