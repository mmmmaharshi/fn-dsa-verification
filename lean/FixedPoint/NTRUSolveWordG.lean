/-
  FixedPoint/NTRUSolveWordG.lean

  Literal word-level recomputation of G used by `solve_NTRU_depth0`:
      mf = mp_mmul(tf, R2, p0, p0i)
      mg = mp_mmul(tg, R2, p0, p0i)
      F' = mp_sub(tF, mp_mmul(mf, tk, p0, p0i), p0)
      num = mp_add(Q, mp_mmul(mg, F', p0, p0i), p0)
      G' = mp_div(num, tf, p0)
  Proves that when the word `mp_div` gcd condition holds, the word result
  satisfies `tf * G' - tg * F' == Q (mod p0)`, matching the modular
  recomputed-G contract in `NTRUSolveModular.lean`.
-/

import FixedPoint.NTRUSolveWordStage
import FixedPoint.NTRUSolveModular

namespace FixedPoint

abbrev R2_0 : Int := 419348484
abbrev Q0 : Int := 12289

theorem p0_R2 : p0 ∣ R2_0 - R32 * R32 := by decide
theorem p0_R2_range : 0 ≤ R2_0 ∧ R2_0 < p0 := by decide
theorem p0_Q_range : 0 ≤ Q0 ∧ Q0 < p0 := by decide

theorem p0_mmul_R2_cong (a : Int) :
    p0 ∣ mpMmulModel a R2_0 p0 p0i - a * R32 := by
  have hc := mpMmul_congruence (a := a) (b := R2_0) p0_mont p0_pos
  have hmul : p0 ∣ R32 * (mpMmulModel a R2_0 p0 p0i - a * R32) := by
    rcases hc with ⟨x, hx⟩
    rcases p0_R2 with ⟨y, hy⟩
    refine ⟨x + a * y, ?_⟩
    grind
  have hpow : R32 = (2 : Int) ^ 32 := by decide
  rw [hpow] at hmul
  exact dvd_of_two_pow_mul_odd p0_odd 32 hmul

theorem p0_mmul_R_cancel {m tf a : Int}
    (hm : p0 ∣ m - tf * R32) :
    p0 ∣ mpMmulModel m a p0 p0i - tf * a := by
  have hc := mpMmul_congruence (a := m) (b := a) p0_mont p0_pos
  have hmul : p0 ∣ R32 * (mpMmulModel m a p0 p0i - tf * a) := by
    rcases hc with ⟨x, hx⟩
    rcases hm with ⟨y, hy⟩
    refine ⟨x + a * y, ?_⟩
    grind
  have hpow : R32 = (2 : Int) ^ 32 := by decide
  rw [hpow] at hmul
  exact dvd_of_two_pow_mul_odd p0_odd 32 hmul

def wordMf (tf : Int) : Int := mpMmulModel tf R2_0 p0 p0i

def wordMg (tg : Int) : Int := mpMmulModel tg R2_0 p0 p0i

def wordFp (tf tF tk : Int) : Int :=
  mpSubModel tF (mpMmulModel (wordMf tf) tk p0 p0i) p0

def wordNum (tg Fp : Int) : Int :=
  mpAddModel Q0 (mpMmulModel (wordMg tg) Fp p0 p0i) p0

def wordG (tg Fp tf : Int) : Int :=
  mpDivModel p0 (wordNum tg Fp) tf

def wordRecomputeStep (tf tg tF tk : Int) : Int × Int :=
  let Fp := wordFp tf tF tk
  let Gp := mpDivModel p0 (wordNum tg Fp) tf
  (Fp, Gp)

theorem word_recomputeG_congruence_p0
    (tf tg tF tk : Int)
    (htf0 : 0 ≤ tf) (htfp : tf < p0)
    (htg0 : 0 ≤ tg) (htgp : tg < p0)
    (htF0 : 0 ≤ tF) (htFp : tF < p0)
    (htk0 : 0 ≤ tk) (htkp : tk < p0)
    (hfinal : (mpDivLoop p0 (wordNum tg (wordFp tf tF tk)) tf 62).b = 1) :
    p0 ∣ tf * wordG tg (wordFp tf tF tk) tf -
      tg * wordFp tf tF tk - Q0 := by
  -- ranges of the word intermediates
  have hmf_range := mpMmul_range_of_lt (a := tf) (b := R2_0)
    (p0i := p0i) p0_pos p0_le htf0 htfp p0_R2_range.1 p0_R2_range.2
  have hmg_range := mpMmul_range_of_lt (a := tg) (b := R2_0)
    (p0i := p0i) p0_pos p0_le htg0 htgp p0_R2_range.1 p0_R2_range.2
  have hmF_range := mpMmul_range_of_lt (a := wordMf tf) (b := tk)
    (p0i := p0i) p0_pos p0_le hmf_range.1 hmf_range.2 htk0 htkp
  have hFp_range := mpSub_range htF0 htFp hmF_range.1 hmF_range.2
  have hn_range := mpMmul_range_of_lt (a := wordMg tg)
    (b := wordFp tf tF tk) (p0i := p0i)
    p0_pos p0_le hmg_range.1 hmg_range.2 hFp_range.1 hFp_range.2
  have hnum_range := mpAdd_range p0_Q_range.1 p0_Q_range.2 hn_range.1 hn_range.2
  -- congruence of the Montgomery products and sum
  have hmg_cong : p0 ∣ wordMg tg - tg * R32 := p0_mmul_R2_cong tg
  have hn_cong : p0 ∣ mpMmulModel (wordMg tg) (wordFp tf tF tk) p0 p0i -
      tg * wordFp tf tF tk :=
    p0_mmul_R_cancel hmg_cong
  have hadd := mpAdd_congruence Q0
    (mpMmulModel (wordMg tg) (wordFp tf tF tk) p0 p0i) p0
  have hnum_cong : p0 ∣ wordNum tg (wordFp tf tF tk) -
      (Q0 + tg * wordFp tf tF tk) := by
    rcases hadd with ⟨x, hx⟩
    rcases hn_cong with ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    unfold wordNum
    grind
  -- division contract for G'
  have hdiv := mpDivModel_congruence p0_pos p0_odd
    hnum_range.1 hnum_range.2 htf0 hfinal
  -- final recomputed-G congruence
  rcases hdiv with ⟨x, hx⟩
  rcases hnum_cong with ⟨y, hy⟩
  refine ⟨x + y, ?_⟩
  unfold wordG
  unfold wordNum at hy ⊢
  grind

theorem wordRecomputeStep_congruence_p0
    (tf tg tF tk : Int)
    (htf0 : 0 ≤ tf) (htfp : tf < p0)
    (htg0 : 0 ≤ tg) (htgp : tg < p0)
    (htF0 : 0 ≤ tF) (htFp : tF < p0)
    (htk0 : 0 ≤ tk) (htkp : tk < p0)
    (hfinal : (mpDivLoop p0 (wordNum tg (wordFp tf tF tk)) tf 62).b = 1) :
    p0 ∣ tf * (wordRecomputeStep tf tg tF tk).2 -
      tg * (wordRecomputeStep tf tg tF tk).1 - Q0 := by
  unfold wordRecomputeStep
  dsimp only
  exact word_recomputeG_congruence_p0 tf tg tF tk
    htf0 htfp htg0 htgp htF0 htFp htk0 htkp hfinal

end FixedPoint
