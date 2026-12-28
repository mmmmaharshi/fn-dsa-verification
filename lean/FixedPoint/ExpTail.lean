import FixedPoint.ApproxExpError

namespace FixedPoint

theorem approxExpP63_close_series48
    (x ccs : Nat) (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) :
    let z := zOf x
    let E48 := expPartial 48 z
    let T := ((ccs : Rat)/2) * E48
    0 < T ∧
    (((approxExpP63 x ccs : Nat) : Rat) - T).abs ≤ T * ((1 : Rat)/2^43) := by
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
      T48 * ((1 : Rat)/2^43) + ((ccs : Rat)/2) * absTerm z 49 := by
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
  have h2 := Rat.add_le_add_left (c := T48 * ((1 : Rat)/2^43)) |>.mpr hscaled
  have h3 : (((approxExpP63 x ccs : Nat) : Rat) - T48).abs + (T48 - TM).abs ≤
      T48 * ((1 : Rat)/2^43) + ((ccs : Rat)/2) * absTerm z 49 :=
    Rat.le_trans h1 h2
  exact Rat.le_trans htri h3

end FixedPoint

