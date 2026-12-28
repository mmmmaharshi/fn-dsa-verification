import FixedPoint.CorrectionFlags
import FixedPoint.LimbOps

namespace FixedPoint

def addScan : List Nat → List Nat → Nat → List Nat × Nat
  | a :: as, b :: bs, c =>
    let s := c + a + b
    let r := addScan as bs (s / limbBase)
    (s % limbBase :: r.1, r.2)
  | [], [], c => ([], c)
  | _, _, c => ([], c)

def subScan : List Nat → List Nat → Nat → List Nat × Nat
  | a :: as, b :: bs, br =>
    let br' := if a < b + br then 1 else 0
    let d := (a + limbBase - b - br) % limbBase
    let r := subScan as bs br'
    (d :: r.1, r.2)
  | [], [], br => ([], br)
  | _, _, br => ([], br)

theorem limbVal_lt_pow : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < limbBase) → limbVal xs < limbBase ^ xs.length
  | [], _ => by decide
  | x :: xs, h => by
    have hx : x < limbBase := h x (by simp)
    have hxs : ∀ y ∈ xs, y < limbBase := by
      intro y hy; exact h y (by simp [hy])
    have ih := limbVal_lt_pow xs hxs
    have hle : x ≤ limbBase - 1 := by omega
    have hpowpos : 0 < limbBase ^ xs.length := Nat.pow_pos (by decide : 0 < limbBase)
    have hxle : x ≤ limbBase - 1 := by omega
    have hvle : limbVal xs ≤ limbBase ^ xs.length - 1 := by omega
    have hmul : limbBase * limbVal xs ≤ limbBase * (limbBase ^ xs.length - 1) :=
      Nat.mul_le_mul_left limbBase hvle
    have hpospow : 0 < limbBase ^ xs.length := Nat.pow_pos (by decide : 0 < limbBase)
    have hsub : limbBase ^ xs.length - 1 + 1 = limbBase ^ xs.length :=
      Nat.sub_add_cancel (by omega)
    have hEq : limbBase * (limbBase ^ xs.length - 1) + limbBase =
        limbBase * limbBase ^ xs.length := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hsub]
    change x + limbBase * limbVal xs < limbBase ^ (xs.length + 1)
    rw [Nat.pow_succ]
    rw [Nat.mul_comm (limbBase ^ xs.length) limbBase]
    omega

theorem addScan_value (as bs : List Nat) (c : Nat) (hlen : as.length = bs.length)
    (hc : c ≤ 1) (ha : ∀ x ∈ as, x < limbBase)
    (hb : ∀ x ∈ bs, x < limbBase) :
    let r := addScan as bs c
    limbVal as + limbVal bs + c =
      limbVal r.1 + r.2 * limbBase ^ as.length := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addScan, limbVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < limbBase := ha a (by simp)
      have hb0 : b < limbBase := hb b (by simp)
      have hresta : ∀ x ∈ as, x < limbBase := by intro x hx; exact ha x (by simp [hx])
      have hrestb : ∀ x ∈ bs, x < limbBase := by intro x hx; exact hb x (by simp [hx])
      have hlen' : as.length = bs.length := by simpa using hlen
      let s := c + a + b
      have hsumlt : s < 2 * limbBase := by dsimp [s]; omega
      have hc' : s / limbBase ≤ 1 := by
        have hlt : s / limbBase < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < limbBase)).2 (by
          simpa [Nat.mul_comm] using hsumlt)
        omega
      have hmod := Nat.div_add_mod s limbBase
      have hval := ih bs (s / limbBase) hlen' hc' hresta hrestb
      dsimp [addScan]
      change limbVal (a :: as) + limbVal (b :: bs) + c =
        limbVal ((s % limbBase) :: (addScan as bs (s / limbBase)).1) +
          (addScan as bs (s / limbBase)).2 * limbBase ^ (as.length + 1)
      dsimp [limbVal] at hval ⊢
      rw [Nat.pow_succ]
      have hm : s % limbBase + limbBase * (s / limbBase) = s := by
        rw [Nat.add_comm]; exact hmod
      let vo := (addScan as bs (s / limbBase)).1
      let co := (addScan as bs (s / limbBase)).2
      have hv : limbVal as + limbVal bs + s / limbBase =
          limbVal vo + co * limbBase ^ as.length := hval
      have hcalc : s % limbBase + limbBase * limbVal vo +
          co * limbBase ^ (as.length + 1) =
          s + limbBase * (limbVal as + limbVal bs) := by
        rw [Nat.pow_succ]
        calc
          s % limbBase + limbBase * limbVal vo +
              co * (limbBase ^ as.length * limbBase)
              = s % limbBase + limbBase * limbVal vo +
                  limbBase * (co * limbBase ^ as.length) := by
                have hco : co * (limbBase ^ as.length * limbBase) =
                    limbBase * (co * limbBase ^ as.length) := by ac_rfl
                rw [hco]
          _ = s % limbBase + limbBase * (limbVal vo +
                  co * limbBase ^ as.length) := by
                rw [Nat.mul_add]
                ac_rfl
          _ = s % limbBase + limbBase * (limbVal as + limbVal bs +
                s / limbBase) := by rw [← hv]
          _ = s % limbBase + limbBase * (s / limbBase) +
                limbBase * (limbVal as + limbVal bs) := by
                rw [Nat.mul_add]; ac_rfl
          _ = s + limbBase * (limbVal as + limbVal bs) := by rw [hm]
      have hlhs : a + limbBase * limbVal as +
          (b + limbBase * limbVal bs) + c =
          s + limbBase * (limbVal as + limbVal bs) := by
        dsimp [s]
        rw [Nat.mul_add]
        ac_rfl
      rw [hlhs]
      exact hcalc.symm

end FixedPoint

namespace FixedPoint

theorem subStep_value (a b br : Nat) (ha : a < limbBase) (hb : b < limbBase)
    (hbr : br ≤ 1) :
    let br' := if a < b + br then 1 else 0
    let d := (a + limbBase - b - br) % limbBase
    a + limbBase * br' = b + d + br := by
  intro br' d
  by_cases h : a < b + br
  · have hdlt : a + limbBase - b - br < limbBase := by omega
    have hd : d = a + limbBase - b - br := by
      dsimp [d]; exact Nat.mod_eq_of_lt hdlt
    have hbr' : br' = 1 := by dsimp [br']; rw [if_pos h]
    rw [hbr', hd]
    omega
  · have hle : b + br ≤ a := by omega
    have hdge : a - b - br < limbBase := by omega
    have hrewrite : a + limbBase - b - br = (a - b - br) + limbBase := by omega
    have hd : d = a - b - br := by
      dsimp [d]
      rw [hrewrite]
      calc
        ((a - b - br) + limbBase) % limbBase =
            ((a - b - br) % limbBase + limbBase % limbBase) % limbBase :=
              Nat.add_mod _ _ _
        _ = a - b - br := by
              rw [Nat.mod_eq_of_lt hdge, Nat.mod_self, Nat.add_zero,
                Nat.mod_eq_of_lt hdge]
    have hbr' : br' = 0 := by dsimp [br']; rw [if_neg h]
    rw [hbr', hd]
    omega

end FixedPoint

namespace FixedPoint

theorem subScan_value (as bs : List Nat) (br : Nat)
    (hlen : as.length = bs.length) (hbr : br ≤ 1)
    (ha : ∀ x ∈ as, x < limbBase) (hb : ∀ x ∈ bs, x < limbBase) :
    let r := subScan as bs br
    limbVal as + limbBase ^ as.length * r.2 =
      limbVal bs + limbVal r.1 + br := by
  induction as generalizing bs br with
  | nil =>
    cases bs with
    | nil => simp [subScan, limbVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < limbBase := ha a (by simp)
      have hb0 : b < limbBase := hb b (by simp)
      have hresta : ∀ x ∈ as, x < limbBase := by intro x hx; exact ha x (by simp [hx])
      have hrestb : ∀ x ∈ bs, x < limbBase := by intro x hx; exact hb x (by simp [hx])
      have hlen' : as.length = bs.length := by simpa using hlen
      let br' := if a < b + br then 1 else 0
      have hbr' : br' ≤ 1 := by
        dsimp [br']; by_cases h : a < b + br <;> simp [h]
      let d := (a + limbBase - b - br) % limbBase
      have hstep := subStep_value a b br ha0 hb0 hbr
      have hval := ih bs br' hlen' hbr' hresta hrestb
      dsimp [subScan]
      change limbVal (a :: as) +
          limbBase ^ (as.length + 1) * (subScan as bs br').2 =
        limbVal (b :: bs) + limbVal (d :: (subScan as bs br').1) + br
      dsimp [limbVal] at hval ⊢
      have hp : limbBase ^ (as.length + 1) = limbBase * limbBase ^ as.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      have hL : a + limbBase * limbVal as +
          (limbBase * limbBase ^ as.length) * (subScan as bs br').2 =
          a + limbBase * (limbVal as +
            limbBase ^ as.length * (subScan as bs br').2) := by
            rw [Nat.mul_add]; ac_rfl
      rw [hL, hval]
      have hR : limbBase * (limbVal bs + limbVal (subScan as bs br').1 + br') =
          limbBase * limbVal bs + limbBase * limbVal (subScan as bs br').1 +
            limbBase * br' := by rw [Nat.mul_add, Nat.mul_add]
      rw [hR]
      have hs := hstep
      dsimp [br', d] at hs
      calc
        a + (limbBase * limbVal bs + limbBase * limbVal (subScan as bs br').1 +
            limbBase * br') =
            (a + limbBase * br') + limbBase * limbVal bs +
              limbBase * limbVal (subScan as bs br').1 := by ac_rfl
        _ = (b + (a + limbBase - b - br) % limbBase + br) +
              limbBase * limbVal bs + limbBase * limbVal (subScan as bs br').1 := by
            rw [hs]
        _ = b + limbBase * limbVal bs +
              ((a + limbBase - b - br) % limbBase +
                limbBase * limbVal (subScan as bs br').1) + br := by ac_rfl

end FixedPoint

namespace FixedPoint

theorem subScan_digits_lt (as bs : List Nat) (br : Nat)
    (hlen : as.length = bs.length) :
    ∀ x ∈ (subScan as bs br).1, x < limbBase := by
  induction as generalizing bs br with
  | nil =>
    cases bs with
    | nil => simp [subScan]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      intro x hx
      dsimp [subScan] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.mod_lt _ (by decide : 0 < limbBase)
      · exact ih bs (if a < b + br then 1 else 0) hlen' x hx

theorem subScan_borrow_le_one (as bs : List Nat) (br : Nat) (hbr : br ≤ 1)
    (hlen : as.length = bs.length) :
    (subScan as bs br).2 ≤ 1 := by
  induction as generalizing bs br with
  | nil =>
    cases bs with
    | nil => simpa [subScan] using hbr
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      let br' := if a < b + br then 1 else 0
      have hbr' : br' ≤ 1 := by
        dsimp [br']; by_cases h : a < b + br <;> simp [h]
      dsimp [subScan]
      exact ih bs br' hbr' hlen'

theorem subScan_fst_length (as bs : List Nat) (br : Nat)
    (hlen : as.length = bs.length) :
    (subScan as bs br).1.length = as.length := by
  induction as generalizing bs br with
  | nil =>
    cases bs with
    | nil => simp [subScan]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      dsimp [subScan]
      simp [ih bs (if a < b + br then 1 else 0) hlen']

def borrowScan (as bs : List Nat) : Nat := (subScan as bs 0).2

theorem borrowScan_eq (as bs : List Nat) (hlen : as.length = bs.length)
    (ha : ∀ x ∈ as, x < limbBase) (hb : ∀ x ∈ bs, x < limbBase) :
    borrowScan as bs = if limbVal as < limbVal bs then 1 else 0 := by
  have hval := subScan_value as bs 0 hlen (by decide) ha hb
  dsimp [borrowScan]
  have hval' : limbVal as + limbBase ^ as.length * (subScan as bs 0).2 =
      limbVal bs + limbVal (subScan as bs 0).1 := by
    simpa [Nat.add_zero] using hval
  have hble := subScan_borrow_le_one as bs 0 (by decide) hlen
  have hdigits := subScan_digits_lt as bs 0 hlen
  have hlenr := subScan_fst_length as bs 0 hlen
  have hRlt : limbVal (subScan as bs 0).1 < limbBase ^ as.length := by
    have h := limbVal_lt_pow (subScan as bs 0).1 hdigits
    rwa [hlenr] at h
  by_cases hlt : limbVal as < limbVal bs
  · rw [if_pos hlt]
    have hbo : (subScan as bs 0).2 = 1 := by
      by_cases h0 : (subScan as bs 0).2 = 0
      · rw [h0] at hval'; omega
      · omega
    exact hbo
  · rw [if_neg hlt]
    have hbo : (subScan as bs 0).2 = 0 := by
      by_cases h1 : (subScan as bs 0).2 = 1
      · rw [h1] at hval'; omega
      · omega
    exact hbo

end FixedPoint

namespace FixedPoint

theorem addScan_fst_length (as bs : List Nat) (c : Nat)
    (hlen : as.length = bs.length) :
    (addScan as bs c).1.length = as.length := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addScan]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      dsimp [addScan]
      simp [ih bs ((c + a + b) / limbBase) hlen']

theorem addScan_digits_lt (as bs : List Nat) (c : Nat)
    (hlen : as.length = bs.length) :
    ∀ x ∈ (addScan as bs c).1, x < limbBase := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addScan]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      intro x hx
      dsimp [addScan] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.mod_lt _ (by decide : 0 < limbBase)
      · exact ih bs ((c + a + b) / limbBase) hlen' x hx

def corrConstLimbs : List Nat := [0, 0, 0, 0, 2, 0]

theorem corrConstLimbs_value :
    limbVal corrConstLimbs = 2 * limbBase ^ 4 := by
  dsimp [corrConstLimbs, limbVal]
  rw [Nat.pow_succ]
  rw [show limbBase ^ 3 = limbBase * (limbBase * limbBase) by
    rw [show (3 : Nat) = 1 + 2 by decide, Nat.pow_add, Nat.pow_one, Nat.pow_two]]
  ac_rfl

theorem corrConstLimbs_bound : ∀ x ∈ corrConstLimbs, x < limbBase := by
  intro x hx
  simp [corrConstLimbs] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end FixedPoint

namespace FixedPoint

theorem corrLimbFlags_eq_nat (x d : Nat) (t xs : List Nat)
    (hlen : t.length = xs.length) (hlen6 : t.length = 6)
    (ht : ∀ z ∈ t, z < limbBase) (hx : ∀ z ∈ xs, z < limbBase)
    (hT : limbVal t = 2 * (x * d)) (hX : limbVal xs = x)
    (hsumlt : 2 * (x * d) + x < limbBase ^ 6)
    (hsuble : x ≤ 2 * (x * d)) :
    let a := (addScan t xs 0).1
    let b := (subScan t xs 0).1
    (borrowScan a corrConstLimbs, borrowScan corrConstLimbs b) =
      (if 2 * (x * d) + x < 2 * limbBase ^ 4 then 1 else 0,
        if 2 * limbBase ^ 4 < 2 * (x * d) - x then 1 else 0) := by
  let a := (addScan t xs 0).1
  let b := (subScan t xs 0).1
  have ha_digits : ∀ z ∈ a, z < limbBase :=
    addScan_digits_lt t xs 0 hlen
  have hb_digits : ∀ z ∈ b, z < limbBase :=
    subScan_digits_lt t xs 0 hlen
  have ha_len : a.length = 6 := by
    dsimp [a]
    rw [addScan_fst_length t xs 0 hlen, hlen6]
  have hb_len : b.length = 6 := by
    dsimp [b]
    rw [subScan_fst_length t xs 0 hlen, hlen6]
  have hAlen : a.length = corrConstLimbs.length := by simp [ha_len, corrConstLimbs]
  have hClen : corrConstLimbs.length = b.length := by simp [hb_len, corrConstLimbs]
  have hadd := addScan_value t xs 0 hlen (by decide) ht hx
  have hsub := subScan_value t xs 0 hlen (by decide) ht hx
  dsimp [a, b]
  have hval_a : limbVal (addScan t xs 0).1 = 2 * (x * d) + x := by
    have hltA : limbVal (addScan t xs 0).1 < limbBase ^ 6 := by
      have h := limbVal_lt_pow (addScan t xs 0).1
        (addScan_digits_lt t xs 0 hlen)
      rwa [addScan_fst_length t xs 0 hlen, hlen6] at h
    have hcarry : (addScan t xs 0).2 = 0 := by
      by_cases h0 : (addScan t xs 0).2 = 0
      · exact h0
      · have := hadd
        dsimp at this
        rw [hT, hX, hlen6] at this
        have hpos : 1 ≤ (addScan t xs 0).2 := by omega
        have hge : limbBase ^ 6 ≤
            limbVal (addScan t xs 0).1 + (addScan t xs 0).2 * limbBase ^ 6 := by
          have h1 : limbBase ^ 6 ≤ (addScan t xs 0).2 * limbBase ^ 6 :=
            Nat.le_mul_of_pos_left (limbBase ^ 6) (by omega : 0 < (addScan t xs 0).2)
          omega
        omega
    have := hadd
    dsimp at this
    rw [hT, hX, hlen6, hcarry] at this
    omega
  have hval_b : limbVal (subScan t xs 0).1 = 2 * (x * d) - x := by
    have hltB : limbVal (subScan t xs 0).1 < limbBase ^ 6 := by
      have h := limbVal_lt_pow (subScan t xs 0).1
        (subScan_digits_lt t xs 0 hlen)
      rwa [subScan_fst_length t xs 0 hlen, hlen6] at h
    have hborrow : (subScan t xs 0).2 = 0 := by
      have hble := subScan_borrow_le_one t xs 0 (by decide) hlen
      by_cases h0 : (subScan t xs 0).2 = 0
      · exact h0
      · have h1 : (subScan t xs 0).2 = 1 := by omega
        have hval := hsub
        dsimp at hval
        rw [hT, hX, h1, hlen6] at hval
        omega
    have := hsub
    dsimp at this
    rw [hT, hX, hlen6, hborrow] at this
    omega
  rw [borrowScan_eq a corrConstLimbs hAlen ha_digits corrConstLimbs_bound]
  rw [borrowScan_eq corrConstLimbs b hClen corrConstLimbs_bound hb_digits]
  rw [corrConstLimbs_value]
  rw [hval_a, hval_b]

end FixedPoint

namespace FixedPoint

theorem corrLimbFlags_eq_flags (x d : Nat) (t xs : List Nat)
    (hlen : t.length = xs.length) (hlen6 : t.length = 6)
    (ht : ∀ z ∈ t, z < limbBase) (hx : ∀ z ∈ xs, z < limbBase)
    (hT : limbVal t = 2 * (x * d)) (hX : limbVal xs = x)
    (hsumlt : 2 * (x * d) + x < limbBase ^ 6)
    (hsuble : x ≤ 2 * (x * d)) :
    let a := (addScan t xs 0).1
    let b := (subScan t xs 0).1
    (((borrowScan a corrConstLimbs : Nat) : Int),
      ((borrowScan corrConstLimbs b : Nat) : Int)) =
      (corrUpFlag (x : Int) (d : Int), corrDnFlag (x : Int) (d : Int)) := by
  have h := corrLimbFlags_eq_nat x d t xs hlen hlen6 ht hx hT hX hsumlt hsuble
  dsimp [corrUpFlag, corrDnFlag]
  dsimp only at h ⊢
  have hInt := congrArg (fun p : Nat × Nat => ((p.1 : Int), (p.2 : Int))) h
  dsimp only at hInt
  rw [hInt]
  have hB4 : limbBase ^ 4 = 2 ^ 128 := by decide
  have hpow : ((2 * limbBase ^ 4 : Nat) : Int) = pow2 129 := by
    rw [hB4]
    change ((2 ^ 129 : Nat) : Int) = (2 : Int) ^ 129
    exact Int.natCast_pow 2 129
  have hL1 : ((2 * (x * d) + x : Nat) : Int) =
      2 * ((x : Int) * (d : Int)) + (x : Int) := by omega
  have hR2 : ((2 * (x * d) - x : Nat) : Int) =
      2 * ((x : Int) * (d : Int)) - (x : Int) := by omega
  have e1 : (2 * (x * d) + x < 2 * limbBase ^ 4) ↔
      (2 * ((x : Int) * (d : Int)) + (x : Int) < pow2 129) := by
    constructor
    · intro hc
      have hcI : ((2 * (x * d) + x : Nat) : Int) <
          ((2 * limbBase ^ 4 : Nat) : Int) := Int.ofNat_lt.mpr hc
      rwa [hL1, hpow] at hcI
    · intro hI
      have hc : ((2 * (x * d) + x : Nat) : Int) <
          ((2 * limbBase ^ 4 : Nat) : Int) := by rwa [hL1, hpow]
      exact Int.ofNat_lt.mp hc
  have e2 : (2 * limbBase ^ 4 < 2 * (x * d) - x) ↔
      (pow2 129 < 2 * ((x : Int) * (d : Int)) - (x : Int)) := by
    constructor
    · intro hc
      have hcI : ((2 * limbBase ^ 4 : Nat) : Int) <
          ((2 * (x * d) - x : Nat) : Int) := Int.ofNat_lt.mpr hc
      rwa [hpow, hR2] at hcI
    · intro hI
      have hc : ((2 * limbBase ^ 4 : Nat) : Int) <
          ((2 * (x * d) - x : Nat) : Int) := by rwa [hpow, hR2]
      exact Int.ofNat_lt.mp hc
  by_cases hc1 : 2 * (x * d) + x < 2 * limbBase ^ 4
  · have hc1' := e1.mp hc1
    by_cases hc2 : 2 * limbBase ^ 4 < 2 * (x * d) - x
    · have hc2' := e2.mp hc2
      rw [if_pos hc1, if_pos hc1', if_pos hc2, if_pos hc2']
      rfl
    · have hc2' : ¬ (pow2 129 < 2 * ((x : Int) * (d : Int)) - (x : Int)) :=
        fun h => hc2 (e2.mpr h)
      rw [if_neg hc2, if_neg hc2', if_pos hc1, if_pos hc1']
      rfl
  · have hc1' : ¬ (2 * ((x : Int) * (d : Int)) + (x : Int) < pow2 129) :=
      fun h => hc1 (e1.mpr h)
    by_cases hc2 : 2 * limbBase ^ 4 < 2 * (x * d) - x
    · have hc2' := e2.mp hc2
      rw [if_neg hc1, if_neg hc1', if_pos hc2, if_pos hc2']
      rfl
    · have hc2' : ¬ (pow2 129 < 2 * ((x : Int) * (d : Int)) - (x : Int)) :=
        fun h => hc2 (e2.mpr h)
      rw [if_neg hc1, if_neg hc1', if_neg hc2, if_neg hc2']
      rfl

end FixedPoint
