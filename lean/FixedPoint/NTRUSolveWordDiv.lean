/-
  FixedPoint/NTRUSolveWordDiv.lean

  Bit-loop model of the compiled modular division mp_div in kgen_mp31.c
  (62 binary extended-GCD iterations on 31-bit words).  The loop invariant
  tracks the cross-multiplied congruences
    a*x == u*y (mod p),   b*x == v*y (mod p),
  the ranges 0 <= a,b, 0 <= u,v < p, and odd b.  If the final gcd word b
  is 1, the returned value v is the modular quotient x/y.
-/

import FixedPoint.NTRUSolveWordArith

namespace FixedPoint

theorem dvd_of_dvd_two_mul_odd {p z : Int} (hpodd : p % 2 = 1)
    (h : p ∣ 2 * z) : p ∣ z := by
  rcases h with ⟨w, hw⟩
  have h2 : (2 * z) % 2 = 0 := by
    rw [Int.mul_emod 2 z 2, show (2 : Int) % 2 = 0 by decide]
    simp
  have hmodw_lt : w % 2 < 2 := Int.emod_lt_of_pos w (by decide : (0 : Int) < 2)
  have hmodw_nonneg : 0 ≤ w % 2 := Int.emod_nonneg w (by decide : (2 : Int) ≠ 0)
  have hpw : (p * w) % 2 = w % 2 := by
    rw [Int.mul_emod p w 2, hpodd, Int.one_mul]
    exact Int.emod_eq_of_lt hmodw_nonneg hmodw_lt
  have hw2 : w % 2 = 0 := by
    rw [hw] at h2
    rwa [hpw] at h2
  have hdvd : (2 : Int) ∣ w := Int.dvd_iff_emod_eq_zero.mpr hw2
  rcases hdvd with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [hr] at hw
  have hEq : 2 * z = 2 * (p * r) := by rw [hw]; grind
  omega

structure DivState where
  a : Int
  b : Int
  u : Int
  v : Int

def mpDivInit (x y p : Int) : DivState := ⟨y, p, x, 0⟩

def mpDivStep (p : Int) (st : DivState) : DivState :=
  let odd := st.a % 2 = 1
  let swap := st.a < st.b ∧ odd
  let a1 := if swap then st.b else st.a
  let b1 := if swap then st.a else st.b
  let u1 := if swap then st.v else st.u
  let v1 := if swap then st.u else st.v
  let a2 := if odd then a1 - b1 else a1
  let u2 := if odd then mpSubModel u1 v1 p else u1
  let a3 := Int.fdiv a2 2
  let u3 := mpHalfModel u2 p
  ⟨a3, b1, u3, v1⟩

def mpDivLoop (p x y : Int) : Nat → DivState
  | 0 => mpDivInit x y p
  | n + 1 => mpDivStep p (mpDivLoop p x y n)

def divInv (p x y : Int) (st : DivState) : Prop :=
  0 ≤ st.a ∧ 0 ≤ st.b ∧ st.b % 2 = 1 ∧
  0 ≤ st.u ∧ st.u < p ∧ 0 ≤ st.v ∧ st.v < p ∧
  p ∣ st.a * x - st.u * y ∧ p ∣ st.b * x - st.v * y

theorem div_half_step {p a2 u2 x y : Int}
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (ha2 : 0 ≤ a2) (heven : a2 % 2 = 0)
    (hu20 : 0 ≤ u2) (hu2p : u2 < p)
    (hinv : p ∣ a2 * x - u2 * y) :
    0 ≤ Int.fdiv a2 2 ∧
      0 ≤ mpHalfModel u2 p ∧ mpHalfModel u2 p < p ∧
      p ∣ Int.fdiv a2 2 * x - mpHalfModel u2 p * y := by
  have hfmod : Int.fmod a2 2 = 0 := by
    rw [Int.fmod_eq_emod_of_nonneg a2 (by decide : (0 : Int) ≤ 2)]
    exact heven
  have hdec := Int.fdiv_mul_add_fmod a2 2
  rw [hfmod] at hdec
  have h2a : a2 = 2 * Int.fdiv a2 2 := by omega
  have hq0 : 0 ≤ Int.fdiv a2 2 := by omega
  have hhalf := mpHalf_range hu20 hu2p hp
  have hhalfc := mpHalf_congruence hu20 hu2p hp hpodd
  have hdvd2 : p ∣ 2 * (Int.fdiv a2 2 * x - mpHalfModel u2 p * y) := by
    rcases hinv with ⟨wa, hwa⟩
    rcases hhalfc with ⟨wc, hwc⟩
    refine ⟨wa - wc * y, ?_⟩
    grind
  exact ⟨hq0, hhalf.1, hhalf.2, dvd_of_dvd_two_mul_odd hpodd hdvd2⟩

theorem mpDivStep_preserves {p x y : Int} (st : DivState)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (h : divInv p x y st) : divInv p x y (mpDivStep p st) := by
  rcases h with ⟨ha0, hb0, hbodd, hu0, hup, hv0, hvp, hinva, hinvb⟩
  dsimp [mpDivStep]
  by_cases hodd : st.a % 2 = 1
  · by_cases hswap : st.a < st.b
    · -- swap and subtract: a2 = b-a, u2 = v-u
      have hdiff0 : 0 ≤ st.b - st.a := by omega
      have hdiffeven : (st.b - st.a) % 2 = 0 := by
        rw [Int.sub_emod st.b st.a 2, hbodd, hodd]
        decide
      have hu2_range := mpSub_range hv0 hvp hu0 hup
      have hu2_cong := mpSub_congruence st.v st.u p
      have hinv2 : p ∣ (st.b - st.a) * x - mpSubModel st.v st.u p * y := by
        rcases hinva with ⟨wa, hwa⟩
        rcases hinvb with ⟨wb, hwb⟩
        rcases hu2_cong with ⟨wc, hwc⟩
        refine ⟨wb - wa - wc * y, ?_⟩
        grind
      have hhalf := div_half_step hp hpodd hdiff0 hdiffeven
        hu2_range.1 hu2_range.2 hinv2
      simp [hodd, hswap]
      refine ⟨hhalf.1, by simpa using ha0, by simpa using hodd,
        hhalf.2.1, hhalf.2.2.1, by simpa using hu0, by simpa using hup, ?_, ?_⟩
      · exact hhalf.2.2.2
      · -- b1=x relation: old a*x - old u*y
        rcases hinva with ⟨wa, hwa⟩
        refine ⟨wa, ?_⟩
        grind
    · -- no swap, odd: a2 = a-b, u2 = u-v
      have hdiff0 : 0 ≤ st.a - st.b := by omega
      have hdiffeven : (st.a - st.b) % 2 = 0 := by
        rw [Int.sub_emod st.a st.b 2, hodd, hbodd]
        decide
      have hu2_range := mpSub_range hu0 hup hv0 hvp
      have hu2_cong := mpSub_congruence st.u st.v p
      have hinv2 : p ∣ (st.a - st.b) * x - mpSubModel st.u st.v p * y := by
        rcases hinva with ⟨wa, hwa⟩
        rcases hinvb with ⟨wb, hwb⟩
        rcases hu2_cong with ⟨wc, hwc⟩
        refine ⟨wa - wb - wc * y, ?_⟩
        grind
      have hhalf := div_half_step hp hpodd hdiff0 hdiffeven
        hu2_range.1 hu2_range.2 hinv2
      simp [hodd, hswap]
      refine ⟨hhalf.1, hb0, hbodd, hhalf.2.1, hhalf.2.2.1, hv0, hvp, ?_, ?_⟩
      · exact hhalf.2.2.2
      · rcases hinvb with ⟨wb, hwb⟩
        refine ⟨wb, ?_⟩
        grind
  · -- even a: no swap, no subtract, halve a and u directly
    have hswapfalse : ¬ (st.a < st.b ∧ st.a % 2 = 1) := by
      intro hs; exact hodd hs.2
    have haven : st.a % 2 = 0 := by
      have hlt := Int.emod_lt_of_pos st.a (by decide : (0 : Int) < 2)
      have hnn := Int.emod_nonneg st.a (by decide : (2 : Int) ≠ 0)
      omega
    have hhalf := div_half_step hp hpodd ha0 haven hu0 hup hinva
    simp [hodd]
    refine ⟨hhalf.1, hb0, hbodd, hhalf.2.1, hhalf.2.2.1, hv0, hvp, ?_, ?_⟩
    · exact hhalf.2.2.2
    · rcases hinvb with ⟨wb, hwb⟩
      refine ⟨wb, ?_⟩
      grind

theorem mpDivLoop_invariant {p x y : Int}
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hx0 : 0 ≤ x) (hxp : x < p) (hy0 : 0 ≤ y) :
    ∀ n : Nat, divInv p x y (mpDivLoop p x y n) := by
  intro n
  induction n with
  | zero =>
      unfold mpDivLoop mpDivInit divInv
      dsimp
      refine ⟨hy0, Int.le_of_lt hp, hpodd, hx0, hxp, by decide,
        hp, ?_, ?_⟩
      · refine ⟨0, ?_⟩
        rw [Int.mul_comm y x]
        omega
      · refine ⟨x, ?_⟩
        grind
  | succ n ih =>
      rw [mpDivLoop]
      exact mpDivStep_preserves (mpDivLoop p x y n) hp hpodd ih

def mpDivModel (p x y : Int) : Int :=
  let st := mpDivLoop p x y 62
  if st.b = 1 then st.v else 0

theorem mpDivModel_congruence {p x y : Int}
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hx0 : 0 ≤ x) (hxp : x < p) (hy0 : 0 ≤ y)
    (hfinal : (mpDivLoop p x y 62).b = 1) :
    p ∣ mpDivModel p x y * y - x := by
  have hinv := mpDivLoop_invariant hp hpodd hx0 hxp hy0 62
  rcases hinv with ⟨_, _, _, _, _, _, _, _, hinvb⟩
  unfold mpDivModel
  dsimp only
  rw [hfinal, if_pos rfl]
  rcases hinvb with ⟨w, hw⟩
  refine ⟨-w, ?_⟩
  rw [hfinal] at hw
  grind

theorem mpDivModel_range {p x y : Int}
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hx0 : 0 ≤ x) (hxp : x < p) (hy0 : 0 ≤ y)
    (hfinal : (mpDivLoop p x y 62).b = 1) :
    0 ≤ mpDivModel p x y ∧ mpDivModel p x y < p := by
  have hinv := mpDivLoop_invariant hp hpodd hx0 hxp hy0 62
  rcases hinv with ⟨_, _, _, _, _, hv0, hvp, _, _⟩
  unfold mpDivModel
  dsimp only
  rw [hfinal, if_pos rfl]
  exact ⟨hv0, hvp⟩

end FixedPoint
