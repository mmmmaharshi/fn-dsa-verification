import FixedPoint.ApproxExpError

namespace FixedPoint

theorem approxExpP63_close_series48
    (x ccs : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) :
    let z := zOf x
    let E48 := expPartial 48 z
    let T := ((ccs : Rat)/2) * E48
    0 < T ∧
    (((approxExpP63 x ccs : Nat) : Rat) - T).abs ≤ T * ((1 : Rat)/2^44) := by
  have hbridge : expPartial 48 (zOf x) = polyEval eList48 (zOf x) := expPartial48_eq_eList48 (zOf x)
  simpa [hbridge] using approxExpP63_relative_error_E x ccs hx hcc_lo hcc_hi

theorem approxExpP63_close_seriesM
    (x ccs M : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) (hM : 49 ≤ M) :
    let z := zOf x
    let E48 := expPartial 48 z
    let T48 := ((ccs : Rat)/2) * E48
    let EM := expPartial M z
    let TM := ((ccs : Rat)/2) * EM
    (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤
      T48 * ((1 : Rat)/2^44) + ((ccs : Rat)/2) * absTerm z 49 := by
  intro z E48 T48 EM TM
  have hz0 : 0 ≤ z := zOf_nonneg x
  have hzL : z ≤ (7 : Rat)/10 := zOf_le_of_hx x hx
  have h48 := approxExpP63_close_series48 x ccs hx hcc_lo hcc_hi
  rcases h48 with ⟨hpos, hA⟩
  -- hA with same E48,T48 definition
  have hhalf_nonneg : 0 ≤ (ccs : Rat)/2 := by
    have hR : ((2^62 : Nat) : Rat) ≤ (ccs : Rat) := by exact_mod_cast hcc_lo
    have h2 : (0 : Rat) < (2^62 : Nat) := by grind
    grind
  have hdiff : (E48 - EM).abs ≤ absTerm z 49 := by
    have h := expPartial_tail_bound M hM z hz0 hzL
    -- h: |EM - E48| ≤ T ; abs_sub_comm
    simpa [Rat.abs_sub_comm] using h
  have hscaled : (T48 - TM).abs ≤ ((ccs : Rat)/2) * absTerm z 49 := by
    dsimp [T48, TM]
    have hfac : ((ccs : Rat)/2) * E48 - ((ccs : Rat)/2) * EM =
        ((ccs : Rat)/2) * (E48 - EM) := by grind
    rw [hfac, rat_abs_mul]
    rw [Rat.abs_of_nonneg hhalf_nonneg]
    exact Rat.mul_le_mul_of_nonneg_left hdiff hhalf_nonneg
  have htri : (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤
      (((approxExpP63 x ccs : Nat) : Rat) - T48).abs + (T48 - TM).abs := by
    have h := rat_abs_add_le (((approxExpP63 x ccs : Nat) : Rat) - T48) (T48 - TM)
    have e : (((approxExpP63 x ccs : Nat) : Rat) - T48) + (T48 - TM) =
        ((approxExpP63 x ccs : Nat) : Rat) - TM := by grind
    rwa [e] at h
  have h1 := Rat.add_le_add_right (c := (T48 - TM).abs) |>.mpr hA
  have h2 := Rat.add_le_add_left (c := T48 * ((1 : Rat)/2^44)) |>.mpr hscaled
  have h3 : (((approxExpP63 x ccs : Nat) : Rat) - T48).abs + (T48 - TM).abs ≤
      T48 * ((1 : Rat)/2^44) + ((ccs : Rat)/2) * absTerm z 49 :=
    Rat.le_trans h1 h2
  exact Rat.le_trans htri h3

end FixedPoint


namespace FixedPoint

def ExpNegScaledCut (z scale : Rat) : Rat → Prop :=
  fun q => ∃ M : Nat, 49 ≤ M ∧ M % 2 = 1 ∧ q < scale * expPartial M z

theorem rat_neg_abs_le (x : Rat) : -x.abs ≤ x := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]; grind
  · have hxn : x ≤ 0 := rat_le_neg_of_not_le hx
    rw [Rat.abs_of_nonpos hxn]; grind

theorem rat_div_le_of_mul_le {x : Rat} {d : Nat} {c : Rat}
    (hd : 0 < d) (h : x ≤ c * (d : Rat)) : x / (d : Rat) ≤ c := by
  have hdR : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  have hinv : 0 ≤ (d : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hdR)
  calc x / (d : Rat) = x * (d : Rat)⁻¹ := by rw [Rat.div_def]
    _ ≤ (c * (d : Rat)) * (d : Rat)⁻¹ := Rat.mul_le_mul_of_nonneg_right h hinv
    _ = c := by rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdR), Rat.mul_one]

theorem absTerm49_le_hundred (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    absTerm z 49 ≤ (1 : Rat)/100 := by
  have hfact : (100 : Nat) ≤ factNatT 49 := by decide
  have hfactR : ((100 : Nat) : Rat) ≤ (factNatT 49 : Rat) := by exact_mod_cast hfact
  have hz1 : z ≤ 1 := by grind
  have hpow : z^49 ≤ 1 := by
    have h := rat_pow_le_pow hz0 hz1 49
    have hone : ∀ n : Nat, (1 : Rat)^n = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    have h1 : (1 : Rat)^49 = 1 := hone 49
    rw [h1] at h
    exact h
  have hmul : (1 : Rat) ≤ ((1 : Rat)/100) * ((factNatT 49) : Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_left hfactR (by grind : (0:Rat) ≤ (1:Rat)/100)
    have he : ((1 : Rat)/100) * ((100 : Nat) : Rat) = 1 := by grind
    rwa [he] at h
  have hprod : z^49 ≤ ((1 : Rat)/100) * ((factNatT 49) : Rat) := Rat.le_trans hpow hmul
  unfold absTerm
  exact rat_div_le_of_mul_le (factNatT_pos 49) hprod

theorem expPartial_ge_quarter (M : Nat) (hM : 49 ≤ M) (z : Rat)
    (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (1 : Rat)/4 ≤ expPartial M z := by
  have htail := expPartial_tail_bound M hM z hz0 hzL
  have hsmall := absTerm49_le_hundred z hz0 hzL
  have hE48 := expPartial48_ge z hz0 hzL
  have htail100 : (expPartial M z - expPartial 48 z).abs ≤ (1 : Rat)/100 :=
    Rat.le_trans htail hsmall
  have hE48minus : expPartial 48 z - (1 : Rat)/100 ≤ expPartial M z := by
    have hneg := rat_neg_abs_le (expPartial M z - expPartial 48 z)
    have hneg2 := Rat.neg_le_neg htail100
    have hlow := Rat.le_trans hneg2 hneg
    grind
  grind

theorem expPartial48_le_one (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    expPartial 48 z ≤ 1 := by
  have h := expPartial_sub_general 1 46 z
  have hmod : (1 + 1) % 2 = 0 := by decide
  rw [show 1 + 1 + 46 = 48 by omega, hmod] at h
  simp only [ite_true] at h
  have hb := altSum_bounds (absTerm z) (absTerm_nonneg hz0)
    (absTerm_succ_le hz0 hzL) 2 46
  have hS := (hb.1 (by decide)).2
  have hE1 := expPartial_one z
  rw [hE1] at h
  have hzsq : absTerm z 2 ≤ z / 2 := by
    have hT2 : absTerm z 2 = z^2 / (factNatT 2 : Nat) := rfl
    have hfact2 : (factNatT 2 : Nat) = 2 := rfl
    rw [hT2, hfact2]
    have hz2 : z^2 ≤ z := by
      have hz1 : z ≤ 1 := by grind
      calc z^2 = z * z := by
            rw [show (2:Nat) = 1 + 1 by decide, Rat.pow_succ]
            simp
        _ ≤ z * 1 := Rat.mul_le_mul_of_nonneg_left hz1 hz0
        _ = z := Rat.mul_one _
    have hzdiv : (z / 2) * ((2 : Nat) : Rat) = z := by rw [Rat.div_def]; grind
    exact rat_div_le_of_mul_le (by decide : 0 < 2) (by rw [hzdiv]; exact hz2)
  have hS' : altSum (absTerm z) 2 46 ≤ z / 2 := Rat.le_trans hS hzsq
  calc expPartial 48 z = (1 - z) + altSum (absTerm z) 2 46 := by grind
    _ ≤ (1 - z) + z / 2 := Rat.add_le_add_left.mpr hS'
    _ ≤ 1 := by grind

end FixedPoint

namespace FixedPoint

theorem approxExpP63_closeM_half
    (x ccs M : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) (hM : 49 ≤ M) :
    let z := zOf x
    let scale := ((ccs : Rat)/2)
    let TM := scale * expPartial M z
    (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤ TM / 2 := by
  intro z scale TM
  have hz0 : 0 ≤ z := zOf_nonneg x
  have hzL : z ≤ (7 : Rat)/10 := zOf_le_of_hx x hx
  have hscale_pos : 0 < scale := by
    have hpos : (0 : Rat) < (ccs : Rat) := by
      have : (0 : Nat) < ccs := by omega
      exact_mod_cast this
    dsimp [scale]; grind
  have hscale_nn : 0 ≤ scale := Rat.le_of_lt hscale_pos
  have hEM_ge : (1 : Rat)/4 ≤ expPartial M z := expPartial_ge_quarter M hM z hz0 hzL
  have hEM_pos : 0 < expPartial M z := by grind
  have hTM_pos : 0 < TM := by dsimp [TM]; exact Rat.mul_pos hscale_pos hEM_pos
  have hclose := approxExpP63_close_seriesM x ccs M hx hcc_lo hcc_hi hM
  have htail := absTerm49_le_hundred z hz0 hzL
  have hE48_le := expPartial48_le_one z hz0 hzL
  have hscale_le_TM4 : scale ≤ TM * 4 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hEM_ge hscale_nn
    dsimp [TM]
    have : scale * ((1 : Rat)/4) ≤ scale * expPartial M z := hm
    grind
  have hT48_le : scale * expPartial 48 z ≤ scale := by
    have hm := Rat.mul_le_mul_of_nonneg_left hE48_le hscale_nn
    simpa using hm
  have hterm1 : scale * expPartial 48 z / (((2^44 : Nat)) : Rat) ≤ TM / 8 := by
    have hpos : (0 : Rat) < (2^44 : Nat) := by decide
    have hstep : scale * expPartial 48 z / (((2^44 : Nat)) : Rat) ≤ scale / (((2^44 : Nat)) : Rat) := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right hT48_le (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have h2 : scale / (((2^44 : Nat)) : Rat) ≤ TM / 8 := by
      have hc : (4 : Rat) / (2^44 : Nat) ≤ (1 : Rat)/8 := by
        rw [show (2^44 : Nat) = 17592186044416 by decide]; grind
      calc scale / (((2^44 : Nat)) : Rat) = scale * ((2^44 : Nat) : Rat)⁻¹ := by rw [Rat.div_def]
        _ ≤ (TM * 4) * ((2^44 : Nat) : Rat)⁻¹ :=
            Rat.mul_le_mul_of_nonneg_right hscale_le_TM4 (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
        _ = TM * ((4 : Rat) / (2^44 : Nat)) := by rw [Rat.div_def]; grind
        _ ≤ TM * ((1 : Rat)/8) := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt hTM_pos)
        _ = TM / 8 := by rw [Rat.div_def]; grind
    exact Rat.le_trans hstep h2
  have hterm2 : scale * absTerm z 49 ≤ TM / 4 := by
    have hstep : scale * absTerm z 49 ≤ scale / ((100 : Nat) : Rat) := by
      calc scale * absTerm z 49 ≤ scale * ((1 : Rat)/100) :=
            Rat.mul_le_mul_of_nonneg_left htail hscale_nn
        _ = scale / ((100 : Nat) : Rat) := by rw [Rat.div_def]; grind
    have h2 : scale / ((100 : Nat) : Rat) ≤ TM / 4 := by
      have hc : (4 : Rat) / 100 ≤ (1 : Rat)/4 := by grind
      calc scale / ((100 : Nat) : Rat) = scale * (((100 : Nat) : Rat))⁻¹ := by rw [Rat.div_def]
        _ ≤ (TM * 4) * (((100 : Nat) : Rat))⁻¹ :=
            Rat.mul_le_mul_of_nonneg_right hscale_le_TM4 (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : (0:Rat) < (((100 : Nat)) : Rat))))
        _ = TM * ((4 : Rat) / ((100 : Nat) : Rat)) := by rw [Rat.div_def]; grind
        _ ≤ TM * ((1 : Rat)/4) := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt hTM_pos)
        _ = TM / 4 := by rw [Rat.div_def]; grind
    exact Rat.le_trans hstep h2
  have hden_eq : ((2 ^ 44 : Rat)⁻¹) = (((17592186044416 : Nat)) : Rat)⁻¹ := by
    norm_cast
  have hclose' : (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤
      scale * expPartial 48 z / (((2^44 : Nat)) : Rat) + scale * absTerm z 49 := by
    simpa [scale, TM, z, Rat.div_def, Rat.one_mul, hden_eq] using hclose
  have ha := Rat.add_le_add_right (c := scale * absTerm z 49) |>.mpr hterm1
  have hb := Rat.add_le_add_left (c := TM / 8) |>.mpr hterm2
  have htri := Rat.le_trans hclose' (Rat.le_trans ha hb)
  have hsum : TM / 8 + TM / 4 ≤ TM / 2 := by grind
  exact Rat.le_trans htri hsum

end FixedPoint

namespace FixedPoint

theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  have h := rat_neg_abs_le (-x)
  rw [Rat.abs_neg] at h
  grind

theorem approxExpP63_cut_bracket
    (x ccs : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) :
    let z := zOf x
    let scale := ((ccs : Rat)/2)
    let a : Rat := ((approxExpP63 x ccs : Nat) : Rat)
    ExpNegScaledCut z scale (a / 2) ∧ ¬ ExpNegScaledCut z scale (2 * a) := by
  intro z scale a
  have hz0 : 0 ≤ z := zOf_nonneg x
  have hzL : z ≤ (7 : Rat)/10 := zOf_le_of_hx x hx
  have hscale_pos : 0 < scale := by
    have hpos : (0 : Rat) < (ccs : Rat) := by
      have : (0 : Nat) < ccs := by omega
      exact_mod_cast this
    dsimp [scale]; grind
  have hscale_nn : 0 ≤ scale := Rat.le_of_lt hscale_pos
  have hE49 : (1 : Rat)/4 ≤ expPartial 49 z :=
    expPartial_ge_quarter 49 (by decide) z hz0 hzL
  have hT49_pos : 0 < scale * expPartial 49 z :=
    Rat.mul_pos hscale_pos (by grind)
  refine ⟨?_, ?_⟩
  · refine ⟨49, by decide, by decide, ?_⟩
    have herr := approxExpP63_closeM_half x ccs 49 hx hcc_lo hcc_hi (by decide)
    have hm : a - scale * expPartial 49 z ≤ (scale * expPartial 49 z) / 2 :=
      Rat.le_trans (rat_le_abs (a - scale * expPartial 49 z)) herr
    grind
  · intro hcut
    rcases hcut with ⟨M, hM, hmod, hlt⟩
    have herr := approxExpP63_closeM_half x ccs M hx hcc_lo hcc_hi hM
    have hE := expPartial_ge_quarter M hM z hz0 hzL
    have hTMpos : 0 < scale * expPartial M z :=
      Rat.mul_pos hscale_pos (by grind)
    have hm : scale * expPartial M z - a ≤ (scale * expPartial M z) / 2 := by
      have hlow : -((scale * expPartial M z) / 2) ≤ a - scale * expPartial M z :=
        Rat.le_trans (Rat.neg_le_neg herr) (rat_neg_abs_le (a - scale * expPartial M z))
      grind
    grind

end FixedPoint

namespace FixedPoint


end FixedPoint

namespace FixedPoint

theorem absTerm49_le_pow100 (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    absTerm z 49 ≤ (1 : Rat)/(2^100 : Nat) := by
  have hfact : (2^100 : Nat) ≤ factNatT 49 := by decide
  have hfactR : ((2^100 : Nat) : Rat) ≤ (factNatT 49 : Rat) := by exact_mod_cast hfact
  have hz1 : z ≤ 1 := by grind
  have hpow : z^49 ≤ 1 := by
    have h := rat_pow_le_pow hz0 hz1 49
    have hone : ∀ n : Nat, (1 : Rat)^n = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    have h1 : (1 : Rat)^49 = 1 := hone 49
    rw [h1] at h
    exact h
  have hmul : (1 : Rat) ≤ ((1 : Rat)/(2^100 : Nat)) * ((factNatT 49) : Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_left hfactR (by grind : (0:Rat) ≤ (1:Rat)/(2^100 : Nat))
    have he : ((1 : Rat)/(2^100 : Nat)) * ((2^100 : Nat) : Rat) = 1 := by
      rw [Rat.div_def]
      have hne : (((2^100 : Nat)) : Rat) ≠ 0 := by grind
      rw [Rat.one_mul, Rat.inv_mul_cancel _ hne]
    rwa [he] at h
  have hprod : z^49 ≤ ((1 : Rat)/(2^100 : Nat)) * ((factNatT 49) : Rat) := Rat.le_trans hpow hmul
  unfold absTerm
  exact rat_div_le_of_mul_le (factNatT_pos 49) hprod

theorem approxExpP63_closeM_tight
    (x ccs M : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) (hM : 49 ≤ M) :
    let z := zOf x
    let scale := ((ccs : Rat)/2)
    let TM := scale * expPartial M z
    (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤
      TM * (((1 : Rat)/2^44) + ((1 : Rat)/2^97)) := by
  intro z scale TM
  have hz0 : 0 ≤ z := zOf_nonneg x
  have hzL : z ≤ (7 : Rat)/10 := zOf_le_of_hx x hx
  have hscale_pos : 0 < scale := by
    have hpos : (0 : Rat) < (ccs : Rat) := by
      have : (0 : Nat) < ccs := by omega
      exact_mod_cast this
    dsimp [scale]; grind
  have hscale_nn : 0 ≤ scale := Rat.le_of_lt hscale_pos
  have hEM_ge : (1 : Rat)/4 ≤ expPartial M z := expPartial_ge_quarter M hM z hz0 hzL
  have hEM_pos : 0 < expPartial M z := by grind
  have hTM_pos : 0 < TM := by dsimp [TM]; exact Rat.mul_pos hscale_pos hEM_pos
  have hclose := approxExpP63_relative_error_E x ccs hx hcc_lo hcc_hi
  rcases hclose with ⟨_, hcloseA⟩
  have htail := absTerm49_le_pow100 z hz0 hzL
  have hscale_le_TM4 : scale ≤ TM * 4 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hEM_ge hscale_nn
    dsimp [TM]; grind
  have habs_sub : (expPartial 48 z - expPartial M z).abs ≤ (1 : Rat)/(2^100 : Nat) := by
    have hdiff := expPartial_tail_bound M hM z hz0 hzL
    have hcomm : (expPartial 48 z - expPartial M z).abs =
        (expPartial M z - expPartial 48 z).abs := Rat.abs_sub_comm
    rw [hcomm]
    exact Rat.le_trans hdiff htail
  have hT48le : scale * expPartial 48 z ≤ TM + scale * ((1:Rat)/(2^100 : Nat)) := by
    have h1 := rat_le_abs (expPartial 48 z - expPartial M z)
    have hle : expPartial 48 z ≤ expPartial M z + (1:Rat)/(2^100 : Nat) := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hle hscale_nn
    dsimp [TM]
    have hdist : scale * (expPartial M z + (1:Rat)/(2^100 : Nat)) =
        scale * expPartial M z + scale * ((1:Rat)/(2^100 : Nat)) := by grind
    rw [hdist] at hm; exact hm
  have hsmalltail : scale * ((1:Rat)/(2^100 : Nat)) ≤ TM * ((1:Rat)/2^98) := by
    have h1 : scale * ((1:Rat)/(2^100 : Nat)) ≤ (TM * 4) * ((1:Rat)/(2^100 : Nat)) :=
      Rat.mul_le_mul_of_nonneg_right hscale_le_TM4 (by grind)
    have h2 : (TM * 4) * ((1:Rat)/(2^100 : Nat)) = TM * ((1:Rat)/2^98) := by
      rw [Rat.div_def, Rat.div_def]
      have hpow : (((2^100 : Nat) : Rat))⁻¹ * 4 = (((2^98 : Nat) : Rat))⁻¹ := by grind
      grind
    calc scale * ((1:Rat)/(2^100 : Nat)) ≤ (TM * 4) * ((1:Rat)/(2^100 : Nat)) := h1
      _ = TM * ((1:Rat)/2^98) := h2
  have hbound48 : (((approxExpP63 x ccs : Nat) : Rat) - scale * expPartial 48 z).abs ≤
      scale * expPartial 48 z * ((1:Rat)/2^44) := by
    have hb := expPartial48_eq_eList48 (zOf x)
    have h := hcloseA
    rw [← hb] at h
    simpa [scale, Rat.div_def] using h
  have htri1 : (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤
      scale * expPartial 48 z * ((1:Rat)/2^44) +
        scale * ((1:Rat)/(2^100 : Nat)) := by
    have h1 : (((approxExpP63 x ccs : Nat) : Rat) - TM).abs ≤
        (((approxExpP63 x ccs : Nat) : Rat) - scale * expPartial 48 z).abs +
          (scale * expPartial 48 z - TM).abs := by
      have h := rat_abs_add_le (((approxExpP63 x ccs : Nat) : Rat) - scale * expPartial 48 z)
        (scale * expPartial 48 z - TM)
      have e : (((approxExpP63 x ccs : Nat) : Rat) - scale * expPartial 48 z) +
          (scale * expPartial 48 z - TM) =
          (((approxExpP63 x ccs : Nat) : Rat) - TM) := by grind
      rwa [e] at h
    have h2 : (scale * expPartial 48 z - TM).abs ≤ scale * ((1:Rat)/(2^100 : Nat)) := by
      have hlow : scale * expPartial M z - scale * ((1:Rat)/(2^100 : Nat)) ≤
          scale * expPartial 48 z := by
        have hE48low : expPartial M z - (1:Rat)/(2^100 : Nat) ≤ expPartial 48 z := by
          have hneg := rat_neg_abs_le (expPartial 48 z - expPartial M z)
          have hneg2 := Rat.neg_le_neg habs_sub
          have hlow := Rat.le_trans hneg2 hneg
          grind
        have hm := Rat.mul_le_mul_of_nonneg_left hE48low hscale_nn
        dsimp [TM]
        have hdist : scale * (expPartial M z - (1:Rat)/(2^100 : Nat)) =
            scale * expPartial M z - scale * ((1:Rat)/(2^100 : Nat)) := by grind
        rwa [hdist] at hm
      have hup := hT48le
      have habs := rat_le_abs (scale * expPartial 48 z - TM)
      have hnegabs := rat_neg_abs_le (scale * expPartial 48 z - TM)
      have h3 : TM - scale * expPartial 48 z ≤ scale * ((1:Rat)/(2^100 : Nat)) := by grind
      have h4 : scale * expPartial 48 z - TM ≤ scale * ((1:Rat)/(2^100 : Nat)) := by grind
      by_cases hx0 : 0 ≤ TM - scale * expPartial 48 z
      · have hs : scale * expPartial 48 z - TM ≤ 0 := by grind
        rw [Rat.abs_of_nonpos hs]; grind
      · have hxn : TM - scale * expPartial 48 z ≤ 0 := rat_le_neg_of_not_le hx0
        have hs : 0 ≤ scale * expPartial 48 z - TM := by grind
        rw [Rat.abs_of_nonneg hs]; exact h4
    have ha := Rat.add_le_add_right (c := (scale * expPartial 48 z - TM).abs) |>.mpr hbound48
    have hb := Rat.add_le_add_left (c := scale * expPartial 48 z * ((1:Rat)/2^44)) |>.mpr h2
    exact Rat.le_trans h1 (Rat.le_trans ha hb)
  -- combine to target
  have hfinal : scale * expPartial 48 z * ((1:Rat)/2^44) + scale * ((1:Rat)/(2^100 : Nat)) ≤
      TM * (((1 : Rat)/2^44) + ((1 : Rat)/2^97)) := by
    have hmul : scale * expPartial 48 z * ((1:Rat)/2^44) ≤
        (TM + scale * ((1:Rat)/(2^100 : Nat))) * ((1:Rat)/2^44) :=
      Rat.mul_le_mul_of_nonneg_right hT48le (by grind)
    have hstep1 : (TM + scale * ((1:Rat)/(2^100 : Nat))) * ((1:Rat)/2^44) =
        TM * ((1:Rat)/2^44) + (scale * ((1:Rat)/(2^100 : Nat))) * ((1:Rat)/2^44) := by grind
    have hsmallterm : (scale * ((1:Rat)/(2^100 : Nat))) * ((1:Rat)/2^44) ≤ TM * ((1:Rat)/2^97) / 2 := by
      have hst := hsmalltail
      have hmul2 := Rat.mul_le_mul_of_nonneg_right hst (by grind : (0:Rat) ≤ ((1:Rat)/2^44))
      calc (scale * ((1:Rat)/(2^100 : Nat))) * ((1:Rat)/2^44)
          ≤ (TM * ((1:Rat)/2^98)) * ((1:Rat)/2^44) := hmul2
        _ ≤ TM * ((1:Rat)/2^97) / 2 := by
            rw [Rat.div_def, Rat.div_def]
            have hcoeff : ((1:Rat)/2^98) * ((1:Rat)/2^44) ≤ ((1:Rat)/2^97) * ((1:Rat)/2) := by grind
            have := Rat.mul_le_mul_of_nonneg_left hcoeff (by exact Rat.le_of_lt hTM_pos)
            grind
    calc scale * expPartial 48 z * ((1:Rat)/2^44) + scale * ((1:Rat)/(2^100 : Nat))
        ≤ TM * ((1:Rat)/2^44) + (scale * ((1:Rat)/(2^100 : Nat))) * ((1:Rat)/2^44) +
            scale * ((1:Rat)/(2^100 : Nat)) := by grind
      _ ≤ TM * ((1:Rat)/2^44) + TM * ((1:Rat)/2^97) / 2 + TM * ((1:Rat)/2^98) := by
          have h3 := Rat.add_le_add_left (c := TM * ((1:Rat)/2^44)) |>.mpr hsmallterm
          have h4 := hsmalltail
          grind
      _ ≤ TM * (((1 : Rat)/2^44) + ((1 : Rat)/2^97)) := by
          have : TM * ((1:Rat)/2^98) ≤ TM * ((1:Rat)/2^97) / 2 := by
            rw [Rat.div_def, Rat.div_def]
            have hcoeff : (1:Rat)/2^98 ≤ ((1:Rat)/2^97) * ((1:Rat)/2) := by grind
            have := Rat.mul_le_mul_of_nonneg_left hcoeff (by exact Rat.le_of_lt hTM_pos)
            grind
          grind
  exact Rat.le_trans htri1 hfinal

end FixedPoint

namespace FixedPoint

theorem approxExpP63_cut_bracket_tight
    (x ccs : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) :
    let z := zOf x
    let scale := ((ccs : Rat)/2)
    let a : Rat := ((approxExpP63 x ccs : Nat) : Rat)
    ExpNegScaledCut z scale (((1 : Rat) - ((1 : Rat)/2^43)) * a) ∧
      ¬ ExpNegScaledCut z scale (((1 : Rat) + ((1 : Rat)/2^43)) * a) := by
  intro z scale a
  have hz0 : 0 ≤ z := zOf_nonneg x
  have hzL : z ≤ (7 : Rat)/10 := zOf_le_of_hx x hx
  have hscale_pos : 0 < scale := by
    have hpos : (0 : Rat) < (ccs : Rat) := by
      have : (0 : Nat) < ccs := by omega
      exact_mod_cast this
    dsimp [scale]; grind
  let delta : Rat := (1 : Rat)/2^43
  let eps : Rat := ((1 : Rat)/2^44) + ((1 : Rat)/2^97)
  have heps_lt : eps < delta := by
    dsimp [eps, delta]; grind
  have hprod_lt : (1 - delta) * (1 + eps) < 1 := by
    have h1 : 0 < 1 - delta := by dsimp [delta]; grind
    have h2 : eps < delta := heps_lt
    grind
  have hprod_gt : (1 + delta) * (1 - eps) > 1 := by
    have h1 : 0 < 1 - eps := by dsimp [eps]; grind
    have h2 : eps < delta := heps_lt
    grind
  refine ⟨?_, ?_⟩
  · refine ⟨49, by decide, by decide, ?_⟩
    have hE49 : (1 : Rat)/4 ≤ expPartial 49 z :=
      expPartial_ge_quarter 49 (by decide) z hz0 hzL
    have hTpos : 0 < scale * expPartial 49 z :=
      Rat.mul_pos hscale_pos (by grind)
    have herr := approxExpP63_closeM_tight x ccs 49 hx hcc_lo hcc_hi (by decide)
    have hmg : a - scale * expPartial 49 z ≤ (scale * expPartial 49 z) * eps := by
      have h0 := Rat.le_trans (rat_le_abs (a - scale * expPartial 49 z)) herr
      simpa [eps] using h0
    have ha_le : a ≤ (scale * expPartial 49 z) * (1 + eps) := by grind
    have hnonneg : 0 ≤ 1 - delta := Rat.le_of_lt (by dsimp [delta]; grind)
    have hmul := Rat.mul_le_mul_of_nonneg_left ha_le hnonneg
    have hq_le : (1 - delta) * a ≤ ((1 - delta) * (1 + eps)) * (scale * expPartial 49 z) := by
      calc (1 - delta) * a ≤ (1 - delta) * ((scale * expPartial 49 z) * (1 + eps)) := hmul
        _ = ((1 - delta) * (1 + eps)) * (scale * expPartial 49 z) := by grind
    have hltT : ((1 - delta) * (1 + eps)) * (scale * expPartial 49 z) <
        scale * expPartial 49 z := by
      have hm := Rat.mul_lt_mul_of_pos_right hprod_lt hTpos
      simpa using hm
    grind
  · intro hcut
    rcases hcut with ⟨M, hM, hmod, hlt⟩
    have hE := expPartial_ge_quarter M hM z hz0 hzL
    have hTpos : 0 < scale * expPartial M z :=
      Rat.mul_pos hscale_pos (by grind)
    have herr := approxExpP63_closeM_tight x ccs M hx hcc_lo hcc_hi hM
    have hmg : scale * expPartial M z - a ≤ (scale * expPartial M z) * eps := by
      have hle := rat_le_abs (scale * expPartial M z - a)
      have hcomm : (scale * expPartial M z - a).abs =
          (a - scale * expPartial M z).abs := Rat.abs_sub_comm
      rw [hcomm] at hle
      exact Rat.le_trans hle herr
    have ha_ge : a ≥ (scale * expPartial M z) * (1 - eps) := by grind
    have hnonneg : 0 ≤ 1 + delta := by dsimp [delta]; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left ha_ge hnonneg
    have hgt : scale * expPartial M z < (1 + delta) * a := by
      have hm := Rat.mul_lt_mul_of_pos_right hprod_gt hTpos
      have h1 : (1 + delta) * a ≥ ((1 + delta) * (1 - eps)) * (scale * expPartial M z) := by
        calc (1 + delta) * a ≥ (1 + delta) * ((scale * expPartial M z) * (1 - eps)) := hmul
          _ = ((1 + delta) * (1 - eps)) * (scale * expPartial M z) := by grind
      have h2 : ((1 + delta) * (1 - eps)) * (scale * expPartial M z) >
          scale * expPartial M z := by simpa using hm
      grind
    grind

end FixedPoint
