import FixedPoint.CorrectionLoop
import FixedPoint.ShrRn96Exact

namespace FixedPoint

theorem or_one_eq_add_even {x : Nat} (heven : x % 2 = 0) (hx : x < limbBase) :
    cOr x 1 = x + 1 := by
  have hxeq : x = 2 * (x / 2) := by
    have h := Nat.div_add_mod x 2
    omega
  have hdiv : (x + 1) / 2 = x / 2 := by
    rw [hxeq]
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    dsimp [cOr]
    rw [Nat.testBit_or]
    have hxbit : x.testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp [heven]
    have h1bit : (1 : Nat).testBit 0 = true := Nat.testBit_one_zero
    rw [hxbit, h1bit]
    have hx1mod : (x + 1) % 2 = 1 := by omega
    rw [Nat.testBit_zero]
    simp [hx1mod]
  | succ j =>
    dsimp [cOr]
    have h1bit : (1 : Nat).testBit (j + 1) = false := by
      apply Nat.testBit_lt_two_pow
      have : (1 : Nat) < 2 ^ (j + 1) := by
        have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < 2)
        have hp : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
        omega
      exact this
    rw [Nat.testBit_or, h1bit, Bool.or_false,
      Nat.testBit_succ x j, Nat.testBit_succ (x + 1) j, hdiv]

theorem cShr31_le_one {x : Nat} (hx : x < limbBase) : cShr x 31 ≤ 1 := by
  rw [cShr_eq]
  have hB : limbBase = 2 ^ 31 * 2 := by decide
  have hlt : x / 2 ^ 31 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 31)]
    rw [hB] at hx
    exact hx
  omega

theorem cDoubleDigit (prev y : Nat) (hp : prev < limbBase) (hy : y < limbBase) :
    (cShr prev 31 + y + y) % limbBase = cOr (cShl y 1) (cShr prev 31) ∧
      (cShr prev 31 + y + y) / limbBase = cShr y 31 := by
  have hb : cShr prev 31 ≤ 1 := cShr31_le_one hp
  have hshl : cShl y 1 = (2 * y) % limbBase := by
    rw [cShl_eq]
    rw [show (2 : Nat) ^ 1 = 2 by decide, Nat.mul_comm]
    rfl
  let x := (2 * y) % limbBase
  have hxlt : x < limbBase := Nat.mod_lt _ limbBase_pos
  have hxeven : x % 2 = 0 := by
    dsimp [x]
    have hdvd : 2 ∣ limbBase := ⟨2 ^ 31, by decide⟩
    rw [Nat.mod_mod_of_dvd (2 * y) hdvd]
    omega
  have hxle : x ≤ limbBase - 2 := by
    have : x ≠ limbBase - 1 := by
      intro heq
      have hodd : (limbBase - 1) % 2 = 1 := by decide
      rw [heq] at hxeven
      omega
    omega
  have hadd : cShr prev 31 + y + y = 2 * y + cShr prev 31 := by omega
  constructor
  · rw [hadd]
    by_cases hc0 : cShr prev 31 = 0
    · rw [hc0, Nat.add_zero]
      rw [hshl]
      dsimp [cOr]
      exact (Nat.or_zero _).symm
    · have hc1 : cShr prev 31 = 1 := by omega
      rw [hc1]
      have hmod : (2 * y + 1) % limbBase = x + 1 := by
        dsimp [x]
        rw [Nat.add_mod (2 * y) 1 limbBase]
        have h1 : 1 % limbBase = 1 := Nat.mod_eq_of_lt (by decide : 1 < limbBase)
        rw [h1]
        have hxle' : (2 * y) % limbBase ≤ limbBase - 2 := by
          simpa [x] using hxle
        have hle1 : (2 * y) % limbBase + 1 ≤ limbBase - 2 + 1 :=
          Nat.add_le_add_right hxle' 1
        have hconst : limbBase - 2 + 1 < limbBase := by decide
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle1 hconst)
      rw [hmod, hshl]
      exact (or_one_eq_add_even hxeven hxlt).symm
  · rw [hadd]
    have hdiv : (2 * y + cShr prev 31) / limbBase = y / 2 ^ 31 := by
      have hBhalf : limbBase = 2 * 2 ^ 31 := by decide
      by_cases hyhalf : y < 2 ^ 31
      · have hyq : y / 2 ^ 31 = 0 := Nat.div_eq_of_lt hyhalf
        have hlt : 2 * y + cShr prev 31 < limbBase := by
          have : y ≤ 2 ^ 31 - 1 := by omega
          omega
        rw [Nat.div_eq_of_lt hlt, hyq]
      · have hyq : y / 2 ^ 31 = 1 := by
          apply Nat.div_eq_of_lt_le (k := 1)
          · omega
          · have : y < 2 * 2 ^ 31 := by rw [← hBhalf]; exact hy
            simpa using this
        rw [hyq]
        have hge : limbBase ≤ 2 * y + cShr prev 31 := by
          have : y ≥ 2 ^ 31 := by omega
          omega
        have hlt : 2 * y + cShr prev 31 < 2 * limbBase := by
          have : y < limbBase := hy
          omega
        exact Nat.div_eq_of_lt_le (k := 1) (by simpa using hge) (by simpa using hlt)
    rw [hdiv, cShr_eq]

end FixedPoint

namespace FixedPoint

def doubleScanC : List Nat → Nat → List Nat × Nat
  | [], prev => ([], cShr prev 31)
  | y :: ys, prev =>
    let c := cShr prev 31
    let d := cOr (cShl y 1) c
    let r := doubleScanC ys y
    (d :: r.1, r.2)

def doubleLimbsC (q : List Nat) : List Nat := (doubleScanC q 0).1

theorem doubleScanC_eq (q : List Nat) (prev : Nat) (hp : prev < limbBase)
    (hq : ∀ y ∈ q, y < limbBase) :
    addScan q q (cShr prev 31) = doubleScanC q prev := by
  induction q generalizing prev with
  | nil => simp [addScan, doubleScanC]
  | cons y ys ih =>
    have hy : y < limbBase := hq y (by simp)
    have hqtail : ∀ z ∈ ys, z < limbBase := by
      intro z hz; exact hq z (by simp [hz])
    have ih' := ih y hy hqtail
    have hstep := cDoubleDigit prev y hp hy
    dsimp [addScan, doubleScanC]
    rw [hstep.1, hstep.2, ih']

theorem doubleLimbs_eq_C (q : List Nat) (hq : ∀ y ∈ q, y < limbBase) :
    doubleLimbs q = doubleLimbsC q := by
  have hzero : cShr 0 31 = 0 := by
    rw [cShr_eq]
  have h := doubleScanC_eq q 0 (by decide) hq
  rw [hzero] at h
  dsimp [doubleLimbs, doubleLimbsC]
  exact congrArg Prod.fst h

end FixedPoint
