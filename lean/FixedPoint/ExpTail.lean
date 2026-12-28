import FixedPoint.ApproxExpError

namespace FixedPoint

def factNatT : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNatT n

def expCoeffT (k : Nat) : Rat :=
  if k % 2 = 0 then (1 : Rat) / (factNatT k : Nat) else -((1 : Rat) / (factNatT k : Nat))

def ePrefix (N : Nat) : List Rat := (List.range (N+1)).map expCoeffT

def expPartial (N : Nat) (z : Rat) : Rat := polyEval (ePrefix N) z

def absTerm (z : Rat) (k : Nat) : Rat := z^k / (factNatT k : Nat)

theorem factNatT_pos (n : Nat) : 0 < factNatT n := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [factNatT]
      exact Nat.mul_pos (Nat.succ_pos n) ih

theorem polyEval_append_single (p : List Rat) (c z : Rat) :
    polyEval (p ++ [c]) z = polyEval p z + z ^ p.length * c := by
  induction p with
  | nil => simp [polyEval]; grind
  | cons a rest ih =>
      simp only [List.cons_append, polyEval, List.length_cons]
      rw [ih]
      rw [Rat.pow_succ]
      grind

theorem ePrefix_succ (N : Nat) :
    ePrefix (N+1) = ePrefix N ++ [expCoeffT (N+1)] := by
  unfold ePrefix
  rw [List.range_succ, List.map_append]
  simp

theorem ePrefix_length (N : Nat) : (ePrefix N).length = N+1 := by
  unfold ePrefix
  simp

theorem expPartial_succ (N : Nat) (z : Rat) :
    expPartial (N+1) z = expPartial N z + z^(N+1) * expCoeffT (N+1) := by
  unfold expPartial
  rw [ePrefix_succ, polyEval_append_single, ePrefix_length]

theorem absTerm_nonneg {z : Rat} (hz : 0 ≤ z) (k : Nat) : 0 ≤ absTerm z k := by
  unfold absTerm
  have hnum : 0 ≤ z^k := Rat.pow_nonneg hz
  have hden : (0 : Rat) < (factNatT k : Nat) := by
    exact_mod_cast factNatT_pos k
  rw [Rat.div_def]
  exact Rat.mul_nonneg hnum (Rat.le_of_lt (Rat.inv_pos.mpr hden))

theorem rat_div_le_of_le {a d : Rat} (hd : 0 < d) (h : a ≤ d) : a/d ≤ 1 := by
  have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  rw [Rat.div_def]
  have he : d * d⁻¹ = 1 := Rat.mul_inv_cancel d (Rat.ne_of_gt hd)
  have hm' : a * d⁻¹ ≤ 1 := by simpa [he] using hm
  exact hm'

-- test monotonic
theorem absTerm_succ_le {z : Rat} (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) (k : Nat) :
    absTerm z (k+1) ≤ absTerm z k := by
  unfold absTerm
  have hfac : factNatT (k+1) = (k+1) * factNatT k := rfl
  have hden : (0 : Rat) < (factNatT k : Nat) := by exact_mod_cast factNatT_pos k
  have hkpos : (0 : Rat) < ((k+1 : Nat) : Rat) := by
    have : 0 < (k+1 : Nat) := Nat.succ_pos k
    exact_mod_cast this
  have hzle : z ≤ ((k+1 : Nat) : Rat) := by
    have : ((1 : Nat) : Rat) ≤ ((k+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    grind
  have hratio : z / ((k+1 : Nat) : Rat) ≤ 1 := rat_div_le_of_le hkpos hzle
  have hratio0 : 0 ≤ z / ((k+1 : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hz0 (Rat.le_of_lt (Rat.inv_pos.mpr hkpos))
  have heq : absTerm z (k+1) = absTerm z k * (z / ((k+1 : Nat) : Rat)) := by
    unfold absTerm
    have hfacR : ((factNatT (k+1) : Nat) : Rat) =
        ((k+1 : Nat) : Rat) * ((factNatT k : Nat) : Rat) := by
      rw [hfac, Rat.natCast_mul]
    rw [Rat.pow_succ, hfacR]
    grind
  calc absTerm z (k+1) = absTerm z k * (z / ((k+1 : Nat) : Rat)) := heq
    _ ≤ absTerm z k * 1 := Rat.mul_le_mul_of_nonneg_left hratio (absTerm_nonneg hz0 k)
    _ = absTerm z k := Rat.mul_one _


def altSum (T : Nat → Rat) (k : Nat) : Nat → Rat
  | 0 => T k
  | m+1 => altSum T k m + (if (m+1) % 2 = 0 then (1 : Rat) else -1) * T (k + (m+1))

theorem altSum_bounds (T : Nat → Rat)
    (hnonneg : ∀ i, 0 ≤ T i) (hmono : ∀ i, T (i+1) ≤ T i)
    (k : Nat) : ∀ m : Nat,
    (m % 2 = 0 → T (k+m) ≤ altSum T k m ∧ altSum T k m ≤ T k) ∧
    (m % 2 = 1 → 0 ≤ altSum T k m ∧ altSum T k m ≤ T k - T (k+m)) := by
  intro m
  induction m with
  | zero =>
      constructor
      · intro _
        simp [altSum]
      · intro h; omega
  | succ m ih =>
      by_cases hm : m % 2 = 0
      · have hm1 : (m+1) % 2 = 1 := by omega
        have hm1ne : ¬ ((m+1) % 2 = 0) := by omega
        have hprev := ih.1 hm
        have hstep : altSum T k (m+1) = altSum T k m - T (k + (m+1)) := by
          simp [altSum, hm1ne]
          grind
        constructor
        · intro h; omega
        · intro _
          constructor
          · rw [hstep]
            have hle := hmono (k+m)
            grind
          · rw [hstep]
            grind
      · have hm1 : m % 2 = 1 := by omega
        have hm1e : (m+1) % 2 = 0 := by omega
        have hprev := ih.2 hm1
        have hstep : altSum T k (m+1) = altSum T k m + T (k + (m+1)) := by
          simp [altSum, hm1e]
        have hm1ne : ¬ ((m+1) % 2 = 1) := by omega
        constructor
        · intro _
          constructor
          · rw [hstep]; grind
          · rw [hstep]
            have hle := hmono (k+m)
            have hnon := hnonneg (k + (m+1))
            grind
        · intro h; omega

theorem expPartial_term_sign (k : Nat) (z : Rat) :
    z^k * expCoeffT k =
      if k % 2 = 0 then absTerm z k else -absTerm z k := by
  unfold expCoeffT absTerm
  by_cases hk : k % 2 = 0
  · simp [hk]
    grind
  · have hk1 : k % 2 = 1 := by omega
    simp [hk]
    grind


theorem rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Rat.pow_succ, Rat.pow_succ]
      have hb0 : 0 ≤ b := Rat.le_trans ha hab
      have hbn : 0 ≤ b^n := Rat.pow_nonneg hb0
      have h1 : a^n * a ≤ b^n * a := Rat.mul_le_mul_of_nonneg_right ih ha
      have h2 : b^n * a ≤ b^n * b := Rat.mul_le_mul_of_nonneg_left hab hbn
      exact Rat.le_trans h1 h2

theorem expPartial_sub_general (k d : Nat) (z : Rat) :
    expPartial (k + 1 + d) z - expPartial k z =
      (if (k+1) % 2 = 0 then (1 : Rat) else -1) * altSum (absTerm z) (k+1) d := by
  induction d with
  | zero =>
      rw [show k + 1 + 0 = k + 1 by omega, expPartial_succ k z]
      simp only [altSum]
      have hterm := expPartial_term_sign (k+1) z
      by_cases hk : (k+1) % 2 = 0
      · simp only [hk, ite_true] at hterm ⊢
        rw [hterm]
        grind
      · simp only [hk, ite_false] at hterm ⊢
        rw [hterm]
        grind
  | succ d ih =>
      have hidx : k + 1 + (d+1) = (k + 1 + d) + 1 := by omega
      rw [hidx, expPartial_succ (k+1+d) z]
      have hterm := expPartial_term_sign (k+1+d+1) z
      have harg : k + 1 + (d+1) = k + 1 + d + 1 := by omega
      have hstep : altSum (absTerm z) (k+1) (d+1) =
          altSum (absTerm z) (k+1) d +
            (if (d+1) % 2 = 0 then (1 : Rat) else -1) * absTerm z (k+1+d+1) := by
        simp only [altSum]
        rw [harg]
      have hsplit : expPartial (k+1+d) z + z^(k+1+d+1) * expCoeffT (k+1+d+1) - expPartial k z =
          (expPartial (k+1+d) z - expPartial k z) +
            z^(k+1+d+1) * expCoeffT (k+1+d+1) := by grind
      rw [hsplit, ih, hstep]
      -- compare signs
      have hmodadd : (k+1+d+1)%2 = ((k+1)%2 + (d+1)%2) % 2 := by
        have := Nat.add_mod (k+1) (d+1) 2
        simpa [Nat.add_assoc] using this
      by_cases hk : (k+1) % 2 = 0 <;> by_cases hd : (d+1) % 2 = 0
      · have hkm : (k+1+d+1) % 2 = 0 := by simp [hmodadd, hk, hd]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = absTerm z (k+1+d+1) := by
          simp only [hkm, ite_true] at hterm; exact hterm
        simp only [hk, hd, ite_true]
        rw [htk]; grind
      · have hd1 : (d+1) % 2 = 1 := by omega
        have hkm : (k+1+d+1) % 2 = 1 := by simp [hmodadd, hk, hd1]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = -absTerm z (k+1+d+1) := by
          simp only [hkm, ite_false] at hterm; exact hterm
        simp only [hk, hd, ite_true, ite_false]
        rw [htk]; grind
      · have hk1 : (k+1) % 2 = 1 := by omega
        have hkm : (k+1+d+1) % 2 = 1 := by simp [hmodadd, hk1, hd]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = -absTerm z (k+1+d+1) := by
          simp only [hkm, ite_false] at hterm; exact hterm
        simp only [hk, hd, ite_true, ite_false]
        rw [htk]; grind
      · have hk1 : (k+1) % 2 = 1 := by omega
        have hd1 : (d+1) % 2 = 1 := by omega
        have hkm : (k+1+d+1) % 2 = 0 := by simp [hmodadd, hk1, hd1]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = absTerm z (k+1+d+1) := by
          simp only [hkm, ite_true] at hterm; exact hterm
        simp only [hk, hd, ite_false]
        rw [htk]; grind

theorem expPartial_sub_48 (d : Nat) (z : Rat) :
    expPartial (49 + d) z - expPartial 48 z =
      - altSum (absTerm z) 49 d := by
  have h := expPartial_sub_general 48 d z
  have h49 : (48+1) % 2 = 1 := by decide
  rw [show 48 + 1 + d = 49 + d by omega, h49] at h
  have hne : ¬ ((1 : Nat) = 0) := by decide
  simp only [hne, ite_false] at h
  have hmul : (-1 : Rat) * altSum (absTerm z) 49 d = - altSum (absTerm z) 49 d := by grind
  rwa [hmul] at h

theorem expPartial_tail_bound (M : Nat) (hM : 49 ≤ M) (z : Rat)
    (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (expPartial M z - expPartial 48 z).abs ≤ absTerm z 49 := by
  let d := M - 49
  have hMd : M = 49 + d := by omega
  rw [hMd, expPartial_sub_48 d z, Rat.abs_neg]
  have hb := altSum_bounds (absTerm z) (absTerm_nonneg hz0)
    (absTerm_succ_le hz0 hzL) 49 d
  by_cases hd : d % 2 = 0
  · have h := hb.1 hd
    have hT0 := absTerm_nonneg hz0 (49 + d)
    have hnn : 0 ≤ altSum (absTerm z) 49 d := by grind
    rw [Rat.abs_of_nonneg hnn]
    exact h.2
  · have hd1 : d % 2 = 1 := by omega
    have h := hb.2 hd1
    have hT0 := absTerm_nonneg hz0 (49 + d)
    have hnn : 0 ≤ altSum (absTerm z) 49 d := h.1
    rw [Rat.abs_of_nonneg hnn]
    grind

theorem expPartial_tail_bound_const (M : Nat) (hM : 49 ≤ M) (z : Rat)
    (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (expPartial M z - expPartial 48 z).abs ≤
      ((7 : Rat)/10)^49 / (factNatT 49 : Nat) := by
  have h := expPartial_tail_bound M hM z hz0 hzL
  have hzpow : z^49 ≤ ((7:Rat)/10)^49 := rat_pow_le_pow hz0 hzL 49
  have hden : (0 : Rat) < (factNatT 49 : Nat) := by exact_mod_cast factNatT_pos 49
  unfold absTerm at h
  calc (expPartial M z - expPartial 48 z).abs
      ≤ z^49 / (factNatT 49 : Nat) := h
    _ = z^49 * ((factNatT 49 : Nat) : Rat)⁻¹ := by rw [Rat.div_def]
    _ ≤ ((7 : Rat)/10)^49 * ((factNatT 49 : Nat) : Rat)⁻¹ :=
        Rat.mul_le_mul_of_nonneg_right hzpow (Rat.le_of_lt (Rat.inv_pos.mpr hden))
    _ = ((7 : Rat)/10)^49 / (factNatT 49 : Nat) :=
        (Rat.div_def _ ((factNatT 49 : Nat) : Rat)).symm


theorem ePrefix48_eq_eList48 : ePrefix 48 = eList48 := by native_decide

theorem expPartial48_eq_eList48 (z : Rat) :
    expPartial 48 z = polyEval eList48 z := by
  unfold expPartial
  rw [ePrefix48_eq_eList48]

theorem expPartial_one (z : Rat) : expPartial 1 z = 1 - z := by
  unfold expPartial ePrefix
  rw [show List.range 2 = [0, 1] by decide]
  simp [expCoeffT, factNatT, polyEval]
  grind

theorem expPartial48_ge (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (3 : Rat)/10 ≤ expPartial 48 z := by
  have hdiff := expPartial_sub_general 1 46 z
  have hidx : 1 + 1 + 46 = 48 := by decide
  have hmod : (1 + 1) % 2 = 0 := by decide
  rw [hidx, hmod] at hdiff
  simp only [ite_true] at hdiff
  have h041 : (46 : Nat) % 2 = 0 := by decide
  have hb := altSum_bounds (absTerm z) (absTerm_nonneg hz0)
    (absTerm_succ_le hz0 hzL) 2 46
  have h16 := hb.1 h041
  have hT0 := absTerm_nonneg hz0 48
  have hS : 0 ≤ altSum (absTerm z) 2 46 := by grind
  have hE1 := expPartial_one z
  have hE48 : expPartial 48 z = (1 - z) + altSum (absTerm z) 2 46 := by
    rw [hE1] at hdiff
    grind
  rw [hE48]
  grind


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

