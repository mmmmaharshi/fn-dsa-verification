/-
  FixedPoint/ShrRn96Exact.lean

  Exact 32-bit limb model of `u192_shr_rn96_ct` from
  `fpr/fxp32.64/ops_c.c`: constant-time mask selection, 32-bit shifts
  and ORs, round/sticky bit extraction, and the carry into the three
  output limbs.
-/

import FixedPoint.ShrRn96

namespace FixedPoint

/-- 32-bit unsigned wrap modulus. -/
def u32Mod : Nat := 2 ^ 32

/-- 32-bit all-ones mask. -/
def u32All := u32Mod - 1

def cU32 (x : Nat) : Nat := x % u32Mod
def cAnd (x y : Nat) : Nat := x &&& y
def cOr (x y : Nat) : Nat := x ||| y
def cXor (x y : Nat) : Nat := x ^^^ y
def cNot (x : Nat) : Nat := u32All ^^^ cU32 x
def cShl (x k : Nat) : Nat := (x <<< k) % u32Mod
def cShr (x k : Nat) : Nat := x >>> k
def cAdd (x y : Nat) : Nat := (x + y) % u32Mod
def cSub (x y : Nat) : Nat := (u32Mod + x - y) % u32Mod
def cNeg (x : Nat) : Nat := cSub 0 x

/-- Constant-time nonzero mask as in `ct_mask_nonzero32`. -/
def ctMaskNonzero32 (x : Nat) : Nat :=
  cNeg (cShr (cOr (cU32 x) (cNeg x)) 31)

/-- Constant-time equality mask as in `ct_mask_eq32`. -/
def ctMaskEq32 (x y : Nat) : Nat :=
  cNot (ctMaskNonzero32 (cXor x y))

/-- Mask-selected limb from the three shifted limb candidates. -/
def maskSelect (w x y z : Nat) : Nat :=
  cOr (cOr (cAnd x (ctMaskEq32 w 1)) (cAnd y (ctMaskEq32 w 2)))
    (cAnd z (cNot (cOr (ctMaskEq32 w 1) (ctMaskEq32 w 2))))

/-- One shifted pair of adjacent 32-bit limbs used by the C routine. -/
def qTerm (x y bsh : Nat) : Nat :=
  cOr (cShr x bsh) (cShl (cShl y 1) (31 - bsh))

/-- Selected quotient limbs before addition of the rounding increment. -/
def cQ0 (w bsh a1 a2 a3 a4 : Nat) : Nat :=
  maskSelect w (qTerm a1 a2 bsh) (qTerm a2 a3 bsh) (qTerm a3 a4 bsh)

def cQ1 (w bsh a2 a3 a4 a5 : Nat) : Nat :=
  maskSelect w (qTerm a2 a3 bsh) (qTerm a3 a4 bsh) (qTerm a4 a5 bsh)

def cQ2 (w bsh a3 a4 a5 : Nat) : Nat :=
  maskSelect w (qTerm a3 a4 bsh) (qTerm a4 a5 bsh) (cShr a5 bsh)


/-- Exact C round-bit extraction: selected bit from limbs 1, 2, or 3. -/
def cRbExact (w rr a1 a2 a3 : Nat) : Nat :=
  let m1 := ctMaskEq32 w 1
  let m2 := ctMaskEq32 w 2
  let m3 := cNot (cOr m1 m2)
  let rb1 := cAnd (cShr a1 rr) 1
  let rb2 := cAnd (cShr a2 rr) 1
  let rb3 := cAnd (cShr a3 rr) 1
  cOr (cOr (cAnd rb1 (cAnd m1 1)) (cAnd rb2 (cAnd m2 1)))
    (cAnd rb3 (cAnd m3 1))

/-- Low `rr`-bit mask `(1u << rr) - 1`. -/
def pmMask (rr : Nat) : Nat := cU32 ((1 <<< rr) - 1)

/-- Sticky OR candidates for limbs below the round bit. -/
def cSt1 (rr a0 a1 : Nat) : Nat := cOr a0 (cAnd a1 (pmMask rr))
def cSt2 (rr a0 a1 a2 : Nat) : Nat := cOr (cOr a0 a1) (cAnd a2 (pmMask rr))
def cSt3 (rr a0 a1 a2 a3 : Nat) : Nat :=
  cOr (cOr (cOr a0 a1) a2) (cAnd a3 (pmMask rr))

/-- Raw sticky OR before the constant-time nonzero normalization. -/
def cStickyRaw (w rr a0 a1 a2 a3 : Nat) : Nat :=
  maskSelect w (cSt1 rr a0 a1) (cSt2 rr a0 a1 a2)
    (cSt3 rr a0 a1 a2 a3)

/-- Sticky bit normalized to 0 or 1 as in the C routine. -/
def cStickyExact (w rr a0 a1 a2 a3 : Nat) : Nat :=
  cShr (cOr (cStickyRaw w rr a0 a1 a2 a3)
    (cNeg (cStickyRaw w rr a0 a1 a2 a3))) 31

/-- Exact C ties-to-even rounding increment `rb & (st | odd)`. -/
def cIncExact (w rr a0 a1 a2 a3 q0 : Nat) : Nat :=
  cAnd (cRbExact w rr a1 a2 a3)
    (cOr (cStickyExact w rr a0 a1 a2 a3) (cAnd q0 1))

/-- Final rounded output limbs from the quotient limbs and increment. -/
def cRoundCarry (q0 q1 q2 inc : Nat) : List Nat :=
  let cc0 := q0 + inc
  let cc1 := q1 + cShr cc0 32
  [cU32 cc0, cU32 cc1, cU32 (q2 + cShr cc1 32)]

/-- Exact limb-level model of the C routine `u192_shr_rn96_ct`
    (ties-to-even configuration, `FNDSA_FXP_TIES_UP = 0`). -/
def u192ShrRn96Ct (a0 a1 a2 a3 a4 a5 n : Nat) : List Nat :=
  let wsh := cShr n 5
  let bsh := n % 32
  let q0 := cQ0 wsh bsh a1 a2 a3 a4
  let q1 := cQ1 wsh bsh a2 a3 a4 a5
  let q2 := cQ2 wsh bsh a3 a4 a5
  let rbw := cShr (n - 1) 5
  let rbb := (n - 1) % 32
  let inc := cIncExact rbw rbb a0 a1 a2 a3 q0
  cRoundCarry q0 q1 q2 inc


theorem cShl_eq (x k : Nat) : cShl x k = (x * 2 ^ k) % 2 ^ 32 := by
  dsimp [cShl, u32Mod]
  rw [Nat.shiftLeft_eq]

theorem cShr_eq (x k : Nat) : cShr x k = x / 2 ^ k := by
  dsimp [cShr]
  exact Nat.shiftRight_eq_div_pow x k

theorem cShl_cShl (x a b : Nat) :
    cShl (cShl x a) b = cShl x (a + b) := by
  dsimp [cShl, u32Mod]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]

theorem cShl_shift_eq (y bsh : Nat) (hb : bsh < 32) :
    cShl y (32 - bsh) = (y % 2 ^ bsh) * 2 ^ (32 - bsh) := by
  dsimp [cShl, u32Mod]
  rw [Nat.shiftLeft_eq]
  let q := y / 2 ^ bsh
  let r := y % 2 ^ bsh
  have hq : y = 2 ^ bsh * q + r := (Nat.div_add_mod y (2 ^ bsh)).symm
  have hpow : 2 ^ bsh * 2 ^ (32 - bsh) = 2 ^ 32 := by
    rw [← Nat.pow_add, show bsh + (32 - bsh) = 32 by omega]
  have hrlt : r < 2 ^ bsh := Nat.mod_lt y (Nat.pow_pos (by decide : 0 < 2))
  have hmul : y * 2 ^ (32 - bsh) = 2 ^ 32 * q + r * 2 ^ (32 - bsh) := by
    calc
      y * 2 ^ (32 - bsh) = (2 ^ bsh * q + r) * 2 ^ (32 - bsh) :=
        congrArg (fun t => t * 2 ^ (32 - bsh)) hq
      _ = (2 ^ bsh * q) * 2 ^ (32 - bsh) + r * 2 ^ (32 - bsh) :=
        Nat.add_mul _ _ _
      _ = 2 ^ bsh * (q * 2 ^ (32 - bsh)) + r * 2 ^ (32 - bsh) := by
        rw [Nat.mul_assoc]
      _ = 2 ^ bsh * (2 ^ (32 - bsh) * q) + r * 2 ^ (32 - bsh) := by
        rw [Nat.mul_comm q (2 ^ (32 - bsh))]
      _ = (2 ^ bsh * 2 ^ (32 - bsh)) * q + r * 2 ^ (32 - bsh) := by
        rw [← Nat.mul_assoc]
      _ = 2 ^ 32 * q + r * 2 ^ (32 - bsh) := by rw [hpow]
  rw [hmul]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by
    have := Nat.mul_lt_mul_of_pos_right hrlt
      (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (32 - bsh))
    rw [hpow] at this
    exact this)

theorem cShl_two_31 (y bsh : Nat) (hb : bsh < 32) :
    cShl (cShl y 1) (31 - bsh) = cShl y (32 - bsh) := by
  rw [cShl_cShl]
  congr 1
  omega

theorem shiftPair_eq (x y bsh : Nat) (hx : x < 2 ^ 32)
    (hb : bsh < 32) :
    cOr (cShr x bsh) (cShl (cShl y 1) (31 - bsh)) =
      ((x + y * 2 ^ 32) / 2 ^ bsh) % 2 ^ 32 := by
  let H := 2 ^ bsh
  let K := 2 ^ (32 - bsh)
  let low := x / H
  let r := y % H
  let high := r * K
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hKpos : 0 < K := Nat.pow_pos (by decide : 0 < 2)
  have hHK : H * K = 2 ^ 32 := by
    dsimp [H, K]
    rw [← Nat.pow_add, show bsh + (32 - bsh) = 32 by omega]
  have hlow_lt : low < K := by
    dsimp [low]
    rw [Nat.div_lt_iff_lt_mul hHpos]
    rw [Nat.mul_comm K H, hHK]
    exact hx
  have hhigh_eq : cShl (cShl y 1) (31 - bsh) = high := by
    rw [cShl_two_31 y bsh hb]
    dsimp [high, r, H, K]
    exact cShl_shift_eq y bsh hb
  have hsh : cShr x bsh = low := by
    dsimp [cShr, low, H]
    rw [Nat.shiftRight_eq_div_pow]
  have hor : cOr low high = low + high := by
    dsimp [cOr]
    have hmain : K * r + low = K * r ||| low :=
      Nat.two_pow_add_eq_or_of_lt (a := r) (b := low) (i := 32 - bsh) hlow_lt
    have hKreq : K * r = high := by
      dsimp [high]
      rw [Nat.mul_comm]
    rw [Nat.or_comm (K * r) low, hKreq, Nat.add_comm high low] at hmain
    exact hmain.symm
  have hsum_lt : low + high < 2 ^ 32 := by
    have hr : r < H := Nat.mod_lt y hHpos
    have : high ≤ (H - 1) * K := by
      dsimp [high]
      have hrle : r ≤ H - 1 := by omega
      exact Nat.mul_le_mul_right K hrle
    have hconst : (H - 1) * K + K = 2 ^ 32 := by
      have hsub : H - 1 + 1 = H := Nat.sub_add_cancel (by omega)
      have hmul : (H - 1) * K + K = (H - 1 + 1) * K := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, hsub, hHK]
    omega
  have hdiv : (x + y * 2 ^ 32) / H = low + y * K := by
    have hyk : y * 2 ^ 32 = H * (y * K) := by
      calc
        y * 2 ^ 32 = y * (H * K) := by rw [hHK]
        _ = (y * H) * K := (Nat.mul_assoc y H K).symm
        _ = (H * y) * K := by rw [Nat.mul_comm y H]
        _ = H * (y * K) := Nat.mul_assoc H y K
    have hxy : x + y * 2 ^ 32 = x + H * (y * K) := by rw [hyk]
    rw [hxy]
    dsimp [low]
    exact Nat.add_mul_div_left x (y * K) hHpos
  have hmod : (low + y * K) % 2 ^ 32 = low + high := by
    have hydecomp : y = H * (y / H) + r := (Nat.div_add_mod y H).symm
    have hyK : y * K = H * (y / H) * K + r * K := by
      calc
        y * K = (H * (y / H) + r) * K :=
          congrArg (fun t => t * K) hydecomp
        _ = H * (y / H) * K + r * K := Nat.add_mul _ _ _
    have h32mul : H * (y / H) * K = 2 ^ 32 * (y / H) := by
      rw [Nat.mul_assoc H (y / H) K]
      rw [Nat.mul_comm (y / H) K]
      rw [← Nat.mul_assoc H K (y / H)]
      rw [hHK]
    have hsum : low + y * K = 2 ^ 32 * (y / H) + (low + high) := by
      rw [hyK, h32mul]
      dsimp [high]
      omega
    rw [hsum, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hsum_lt
  rw [hsh, hhigh_eq, hor]
  rw [hdiv, hmod]

theorem u32Mod_pos : 0 < u32Mod := by decide
theorem cShl_lt (x k : Nat) : cShl x k < u32Mod := by
  dsimp [cShl, u32Mod]
  exact Nat.mod_lt _ (by decide)
theorem cOr_lt {x y : Nat} (hx : x < u32Mod) (hy : y < u32Mod) :
    cOr x y < u32Mod := by
  dsimp [cOr, u32Mod] at hx hy ⊢
  exact Nat.or_lt_two_pow (n := 32) hx hy
theorem cShr_lt {x : Nat} (hx : x < u32Mod) (k : Nat) :
    cShr x k < u32Mod := by
  dsimp [cShr, u32Mod] at hx ⊢
  rw [Nat.shiftRight_eq_div_pow]
  have hle : x / 2 ^ k ≤ x := Nat.div_le_self x (2 ^ k)
  omega
theorem cAnd_all_right (x : Nat) (hx : x < 2 ^ 32) :
    cAnd x u32All = x := by
  dsimp [cAnd, u32All, u32Mod]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hx
theorem cAnd_all_left (x : Nat) (hx : x < 2 ^ 32) :
    cAnd u32All x = x := by
  dsimp [cAnd]
  rw [Nat.and_comm]
  exact cAnd_all_right x hx
theorem cNot_all : cNot u32All = 0 := by decide
theorem cNot_zero : cNot 0 = u32All := by decide

theorem mask_11 : ctMaskEq32 1 1 = u32All := by decide
theorem mask_12 : ctMaskEq32 1 2 = 0 := by decide
theorem mask_13 : ctMaskEq32 1 3 = 0 := by decide
theorem mask_21 : ctMaskEq32 2 1 = 0 := by decide
theorem mask_22 : ctMaskEq32 2 2 = u32All := by decide
theorem mask_23 : ctMaskEq32 2 3 = 0 := by decide
theorem mask_31 : ctMaskEq32 3 1 = 0 := by decide
theorem mask_32 : ctMaskEq32 3 2 = 0 := by decide
theorem mask_33 : ctMaskEq32 3 3 = u32All := by decide


theorem maskSelect_1 (x y z : Nat) (hx : x < 2 ^ 32) :
    maskSelect 1 x y z = x := by
  dsimp [maskSelect, cOr, cAnd]
  rw [mask_11, mask_12]
  have hnot : cNot (u32All ||| 0) = 0 := by
    rw [Nat.or_zero]
    exact cNot_all
  rw [hnot]
  rw [Nat.and_zero, Nat.and_zero]
  dsimp [u32All, u32Mod]
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow hx]
  rw [Nat.or_zero, Nat.or_zero]

theorem maskSelect_2 (x y z : Nat) (hy : y < 2 ^ 32) :
    maskSelect 2 x y z = y := by
  dsimp [maskSelect, cOr, cAnd]
  rw [mask_21, mask_22]
  have hnot : cNot (0 ||| u32All) = 0 := by
    rw [Nat.zero_or]
    exact cNot_all
  rw [hnot, Nat.and_zero, Nat.and_zero]
  dsimp [u32All, u32Mod]
  rw [Nat.zero_or, Nat.and_two_pow_sub_one_of_lt_two_pow hy]
  rw [Nat.or_zero]

theorem maskSelect_3 (x y z : Nat) (hz : z < 2 ^ 32) :
    maskSelect 3 x y z = z := by
  dsimp [maskSelect, cOr, cAnd]
  rw [mask_31, mask_32]
  have hnot : cNot (0 ||| 0) = u32All := by
    rw [Nat.zero_or]
    exact cNot_zero
  rw [hnot, Nat.and_zero, Nat.and_zero]
  rw [Nat.zero_or, Nat.zero_or]
  dsimp [u32All, u32Mod]
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow hz]

theorem shiftedSuffix_mod (x y bsh : Nat) (tail : List Nat) (hb : bsh < 32) :
    ((limbVal (x :: y :: tail) / 2 ^ bsh) % limbBase) =
      ((x + y * limbBase) / 2 ^ bsh) % limbBase := by
  let B := limbBase
  let T := limbVal tail
  have hBpow : B = 2 ^ 32 := by dsimp [B, limbBase]
  have hval : limbVal (x :: y :: tail) = x + y * B + B * B * T := by
    dsimp [B, T]
    change x + limbBase * (y + limbBase * limbVal tail) =
      x + y * limbBase + limbBase * limbBase * limbVal tail
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm limbBase y, ← Nat.add_assoc]
  let K := B * 2 ^ (32 - bsh) * T
  have hB2 : B * B * T = 2 ^ bsh * K := by
    dsimp [K]
    rw [hBpow]
    have hpow : 2 ^ bsh * 2 ^ (32 - bsh) = 2 ^ 32 := by
      rw [← Nat.pow_add, show bsh + (32 - bsh) = 32 by omega]
    have hR : 2 ^ bsh * (2 ^ 32 * 2 ^ (32 - bsh) * T) =
        (2 ^ bsh * 2 ^ (32 - bsh)) * 2 ^ 32 * T := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hR, hpow]
  have hsum : limbVal (x :: y :: tail) =
      (x + y * B) + 2 ^ bsh * K := by
    rw [hval, hB2]
  have hdiv : limbVal (x :: y :: tail) / 2 ^ bsh =
      (x + y * B) / 2 ^ bsh + K := by
    rw [hsum]
    exact Nat.add_mul_div_left (x + y * B) K (Nat.pow_pos (by decide : 0 < 2))
  rw [hdiv]
  have hKB : K = limbBase * (2 ^ (32 - bsh) * T) := by
    dsimp [K, B]
    rw [Nat.mul_assoc]
  rw [hKB, Nat.add_mul_mod_self_left]

theorem limbVal_div_base (x : Nat) (xs : List Nat) (hx : x < limbBase) :
    limbVal (x :: xs) / limbBase = limbVal xs := by
  dsimp [limbVal]
  rw [Nat.add_mul_div_left x (limbVal xs) (by decide : 0 < limbBase)]
  rw [Nat.div_eq_of_lt hx, Nat.zero_add]

theorem limbVal_drop_div (xs : List Nat) (m : Nat)
    (h : ∀ x ∈ xs.take m, x < limbBase) :
    limbVal (xs.drop m) = limbVal xs / limbBase ^ m := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    cases xs with
    | nil => simp [limbVal]
    | cons x rest =>
      have hx : x < limbBase := h x (by simp)
      have hrest : ∀ y ∈ rest.take m, y < limbBase := by
        intro y hy
        apply h y
        simp [hy]
      have hdiv := limbVal_div_base x rest hx
      have hpow : limbBase ^ (m + 1) = limbBase * limbBase ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [List.drop_succ_cons]
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      exact ih rest hrest


theorem limbVal_shift_div (xs : List Nat) (m bsh : Nat)
    (hall : ∀ x ∈ xs, x < limbBase) :
    limbVal xs / 2 ^ (32 * m + bsh) =
      limbVal (xs.drop m) / 2 ^ bsh := by
  have hpow : 2 ^ (32 * m) = limbBase ^ m := by
    dsimp [limbBase]
    exact Nat.pow_mul 2 32 m
  have hdrop := limbVal_drop_div xs m
    (fun x hx => hall x (List.mem_of_mem_take hx))
  calc
    limbVal xs / 2 ^ (32 * m + bsh) =
        (limbVal xs / 2 ^ (32 * m)) / 2 ^ bsh := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    _ = (limbVal xs / limbBase ^ m) / 2 ^ bsh := by rw [hpow]
    _ = limbVal (xs.drop m) / 2 ^ bsh := by rw [← hdrop]

theorem qTerm_lt {x y bsh : Nat} (hx : x < 2 ^ 32) :
    qTerm x y bsh < 2 ^ 32 := by
  dsimp [qTerm]
  apply cOr_lt
  · exact cShr_lt hx bsh
  · exact cShl_lt (cShl y 1) (31 - bsh)

theorem qTerm_eq_shift_mod (x y bsh : Nat) (tail : List Nat)
    (hx : x < 2 ^ 32) (hb : bsh < 32) :
    qTerm x y bsh = ((limbVal (x :: y :: tail) / 2 ^ bsh) % limbBase) := by
  dsimp [qTerm]
  rw [shiftPair_eq x y bsh hx hb]
  exact (shiftedSuffix_mod x y bsh tail hb).symm

theorem cShr_eq_single_mod (x bsh : Nat) (hx : x < limbBase) :
    cShr x bsh = ((limbVal [x] / 2 ^ bsh) % limbBase) := by
  rw [cShr_eq]
  dsimp [limbVal]
  rw [Nat.mod_eq_of_lt]
  have hle : x / 2 ^ bsh ≤ x := Nat.div_le_self x (2 ^ bsh)
  omega

theorem all6_bound (a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase) :
    ∀ x ∈ [a0, a1, a2, a3, a4, a5], x < limbBase := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

theorem cQ0_eq_shift_mod (w bsh a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hb : bsh < 32) :
    cQ0 w bsh a1 a2 a3 a4 =
      ((limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * w + bsh)) %
        limbBase) := by
  have hall := all6_bound a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
  rcases hw with rfl | rfl | rfl
  · dsimp [cQ0]
    rw [maskSelect_1 _ _ _ (qTerm_lt ha1)]
    rw [qTerm_eq_shift_mod a1 a2 bsh [a3, a4, a5] ha1 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 1 bsh hall
    rw [hshift]
    rfl
  · dsimp [cQ0]
    rw [maskSelect_2 _ _ _ (qTerm_lt ha2)]
    rw [qTerm_eq_shift_mod a2 a3 bsh [a4, a5] ha2 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 2 bsh hall
    rw [hshift]
    rfl
  · dsimp [cQ0]
    rw [maskSelect_3 _ _ _ (qTerm_lt ha3)]
    rw [qTerm_eq_shift_mod a3 a4 bsh [a5] ha3 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 3 bsh hall
    rw [hshift]
    rfl

theorem cQ1_eq_shift_mod (w bsh a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hb : bsh < 32) :
    cQ1 w bsh a2 a3 a4 a5 =
      ((limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * (w + 1) + bsh)) %
        limbBase) := by
  have hall := all6_bound a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
  rcases hw with rfl | rfl | rfl
  · dsimp [cQ1]
    rw [maskSelect_1 _ _ _ (qTerm_lt ha2)]
    rw [qTerm_eq_shift_mod a2 a3 bsh [a4, a5] ha2 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 2 bsh hall
    rw [hshift]
    rfl
  · dsimp [cQ1]
    rw [maskSelect_2 _ _ _ (qTerm_lt ha3)]
    rw [qTerm_eq_shift_mod a3 a4 bsh [a5] ha3 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 3 bsh hall
    rw [hshift]
    rfl
  · dsimp [cQ1]
    rw [maskSelect_3 _ _ _ (qTerm_lt ha4)]
    rw [qTerm_eq_shift_mod a4 a5 bsh [] ha4 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 4 bsh hall
    rw [hshift]
    rfl

theorem cQ2_eq_shift_mod (w bsh a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hb : bsh < 32) :
    cQ2 w bsh a3 a4 a5 =
      ((limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * (w + 2) + bsh)) %
        limbBase) := by
  have hall := all6_bound a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
  rcases hw with rfl | rfl | rfl
  · dsimp [cQ2]
    rw [maskSelect_1 _ _ _ (qTerm_lt ha3)]
    rw [qTerm_eq_shift_mod a3 a4 bsh [a5] ha3 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 3 bsh hall
    rw [hshift]
    rfl
  · dsimp [cQ2]
    rw [maskSelect_2 _ _ _ (qTerm_lt ha4)]
    rw [qTerm_eq_shift_mod a4 a5 bsh [] ha4 hb]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 4 bsh hall
    rw [hshift]
    rfl
  · dsimp [cQ2]
    rw [maskSelect_3 _ _ _ ?_]
    · rw [cShr_eq_single_mod a5 bsh ha5]
      have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 5 bsh hall
      rw [hshift]
      rfl
    · exact cShr_lt ha5 bsh

theorem cQ_list_eq_splitLow96 (w bsh a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hb : bsh < 32) :
    [cQ0 w bsh a1 a2 a3 a4, cQ1 w bsh a2 a3 a4 a5,
      cQ2 w bsh a3 a4 a5] =
      splitLow96 (limbVal [a0, a1, a2, a3, a4, a5] /
        2 ^ (32 * w + bsh)) := by
  have hq1 : limbVal [a0, a1, a2, a3, a4, a5] /
      2 ^ (32 * (w + 1) + bsh) =
      (limbVal [a0, a1, a2, a3, a4, a5] /
        2 ^ (32 * w + bsh)) / limbBase := by
    have hexp : 32 * (w + 1) + bsh = (32 * w + bsh) + 32 := by omega
    rw [hexp, Nat.pow_add]
    rw [← Nat.div_div_eq_div_mul]
    rfl
  have hq2 : limbVal [a0, a1, a2, a3, a4, a5] /
      2 ^ (32 * (w + 2) + bsh) =
      (limbVal [a0, a1, a2, a3, a4, a5] /
        2 ^ (32 * w + bsh)) / limbBase ^ 2 := by
    have hexp : 32 * (w + 2) + bsh = (32 * w + bsh) + 32 * 2 := by omega
    rw [hexp, Nat.pow_add]
    have h64 : 2 ^ (32 * 2) = limbBase ^ 2 := by
      dsimp [limbBase]
    rw [h64, ← Nat.div_div_eq_div_mul]
  rw [cQ0_eq_shift_mod w bsh a0 a1 a2 a3 a4 a5 hw ha0 ha1 ha2 ha3 ha4 ha5 hb]
  rw [cQ1_eq_shift_mod w bsh a0 a1 a2 a3 a4 a5 hw ha0 ha1 ha2 ha3 ha4 ha5 hb]
  rw [cQ2_eq_shift_mod w bsh a0 a1 a2 a3 a4 a5 hw ha0 ha1 ha2 ha3 ha4 ha5 hb]
  rw [hq1, hq2]
  rfl

theorem limbVal_shift_mod2 (x : Nat) (rest : List Nat) (rr : Nat) (hr : rr < 32) :
    ((limbVal (x :: rest) / 2 ^ rr) % 2) = ((x / 2 ^ rr) % 2) := by
  dsimp [limbVal]
  let T := limbVal rest
  let K := 2 ^ (32 - rr) * T
  have hBmul : limbBase * T = 2 ^ rr * K := by
    dsimp [K, limbBase]
    have hpow : 2 ^ rr * 2 ^ (32 - rr) = 2 ^ 32 := by
      rw [← Nat.pow_add, show rr + (32 - rr) = 32 by omega]
    calc
      2 ^ 32 * T = (2 ^ rr * 2 ^ (32 - rr)) * T := by rw [hpow]
      _ = 2 ^ rr * (2 ^ (32 - rr) * T) := Nat.mul_assoc _ _ _
  have hval : x + limbBase * T = x + 2 ^ rr * K := by rw [hBmul]
  rw [hval]
  rw [Nat.add_mul_div_left x K (Nat.pow_pos (by decide : 0 < 2))]
  have hK : K = 2 * (2 ^ (31 - rr) * T) := by
    dsimp [K]
    have hexp : 32 - rr = 1 + (31 - rr) := by omega
    rw [hexp, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  rw [hK]
  exact Nat.add_mul_mod_self_left (x / 2 ^ rr) 2 (2 ^ (31 - rr) * T)

theorem cAnd_one_eval (x : Nat) : cAnd x 1 = x % 2 := by
  dsimp [cAnd]
  exact Nat.and_one_is_mod x

theorem cAnd_one_lt2 (x : Nat) : cAnd x 1 < 2 := by
  rw [cAnd_one_eval]
  exact Nat.mod_lt x (by decide)

theorem cAnd_one_of_lt2 {x : Nat} (hx : x < 2) : cAnd x 1 = x := by
  rw [cAnd_one_eval, Nat.mod_eq_of_lt hx]

theorem cAnd_one_all : cAnd u32All 1 = 1 := by decide
theorem cAnd_one_zero : cAnd 0 1 = 0 := by decide

theorem cAnd_one_mask_zero (x : Nat) : cAnd x 0 = 0 := by
  dsimp [cAnd]
  exact Nat.and_zero x

theorem cAnd_one_of_mask_all {x : Nat} (hx : x < 2) :
    cAnd (cAnd x (cAnd u32All 1)) 1 = x := by
  rw [cAnd_one_all, cAnd_one_of_lt2 (cAnd_one_lt2 x)]
  exact cAnd_one_of_lt2 hx

end FixedPoint

namespace FixedPoint

theorem cAnd_zero (x : Nat) : cAnd x 0 = 0 := by
  dsimp [cAnd]
  exact Nat.and_zero x

theorem cOr_zero_right (x : Nat) : cOr x 0 = x := by
  dsimp [cOr]
  exact Nat.or_zero x

theorem cOr_zero_left (x : Nat) : cOr 0 x = x := by
  dsimp [cOr]
  exact Nat.zero_or x

theorem cRbExact_w1 (rr a1 a2 a3 : Nat) :
    cRbExact 1 rr a1 a2 a3 = cAnd (cShr a1 rr) 1 := by
  dsimp [cRbExact]
  rw [mask_11, mask_12]
  have hnot : cNot (cOr u32All 0) = 0 := by
    rw [show cOr u32All 0 = u32All by dsimp [cOr]; exact Nat.or_zero u32All]
    exact cNot_all
  rw [hnot, cAnd_one_all, cAnd_one_zero]
  rw [cAnd_zero, cAnd_zero, cOr_zero_right, cOr_zero_right]
  exact cAnd_one_of_lt2 (cAnd_one_lt2 (cShr a1 rr))

theorem cRbExact_w2 (rr a1 a2 a3 : Nat) :
    cRbExact 2 rr a1 a2 a3 = cAnd (cShr a2 rr) 1 := by
  dsimp [cRbExact]
  rw [mask_21, mask_22]
  have hnot : cNot (cOr 0 u32All) = 0 := by
    rw [show cOr 0 u32All = u32All by dsimp [cOr]; exact Nat.zero_or u32All]
    exact cNot_all
  rw [hnot, cAnd_one_zero, cAnd_one_all]
  rw [cAnd_zero, cAnd_zero, cOr_zero_left, cOr_zero_right]
  exact cAnd_one_of_lt2 (cAnd_one_lt2 (cShr a2 rr))

theorem cRbExact_w3 (rr a1 a2 a3 : Nat) :
    cRbExact 3 rr a1 a2 a3 = cAnd (cShr a3 rr) 1 := by
  dsimp [cRbExact]
  rw [mask_31, mask_32]
  have hnot : cNot (cOr 0 0) = u32All := by
    rw [show cOr 0 0 = 0 by dsimp [cOr]]
    exact cNot_zero
  rw [hnot, cAnd_one_zero, cAnd_one_all]
  rw [cAnd_zero, cAnd_zero, cOr_zero_left, cOr_zero_left]
  exact cAnd_one_of_lt2 (cAnd_one_lt2 (cShr a3 rr))

end FixedPoint

namespace FixedPoint

theorem cRbExact_eq_bit (w rr a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hr : rr < 32) :
    cRbExact w rr a1 a2 a3 =
      ((limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * w + rr)) % 2) := by
  have hall := all6_bound a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
  rcases hw with rfl | rfl | rfl
  · rw [cRbExact_w1, cShr_eq, cAnd_one_eval]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 1 rr hall
    rw [hshift]
    change ((a1 / 2 ^ rr) % 2) =
      ((limbVal [a1, a2, a3, a4, a5] / 2 ^ rr) % 2)
    rw [limbVal_shift_mod2 a1 [a2, a3, a4, a5] rr hr]
  · rw [cRbExact_w2, cShr_eq, cAnd_one_eval]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 2 rr hall
    rw [hshift]
    change ((a2 / 2 ^ rr) % 2) =
      ((limbVal [a2, a3, a4, a5] / 2 ^ rr) % 2)
    rw [limbVal_shift_mod2 a2 [a3, a4, a5] rr hr]
  · rw [cRbExact_w3, cShr_eq, cAnd_one_eval]
    have hshift := limbVal_shift_div [a0, a1, a2, a3, a4, a5] 3 rr hall
    rw [hshift]
    change ((a3 / 2 ^ rr) % 2) =
      ((limbVal [a3, a4, a5] / 2 ^ rr) % 2)
    rw [limbVal_shift_mod2 a3 [a4, a5] rr hr]

theorem limbVal_cons2 (x y : Nat) (tail : List Nat) :
    limbVal (x :: y :: tail) = x + y * limbBase + limbBase * limbBase * limbVal tail := by
  dsimp [limbVal]
  change x + limbBase * (y + limbBase * limbVal tail) =
    x + y * limbBase + limbBase * limbBase * limbVal tail
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm limbBase y, ← Nat.add_assoc]

theorem stage_remainder_generic (G low x T rr : Nat)
    (hGpos : 0 < G) (hlow : low < G) (hr : rr < 32) :
    (low + G * x + G * limbBase * T) % (G * 2 ^ rr) =
      low + G * (x % 2 ^ rr) := by
  let M := G * 2 ^ rr
  let r := x % 2 ^ rr
  let q := x / 2 ^ rr
  have hBpow : limbBase = 2 ^ 32 := by dsimp [limbBase]
  have hq : x = 2 ^ rr * q + r := (Nat.div_add_mod x (2 ^ rr)).symm
  have hrlt : r < 2 ^ rr := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 2))
  have hmulB : 2 ^ rr * G = M := by
    dsimp [M]
    rw [Nat.mul_comm]
  have hmulM : 2 ^ rr * q * G = M * q := by
    rw [Nat.mul_assoc, Nat.mul_comm q G, ← Nat.mul_assoc, hmulB]
  have hRlt : low + r * G < M := by
    have hrle : r ≤ 2 ^ rr - 1 := by omega
    have hmul : r * G ≤ (2 ^ rr - 1) * G := Nat.mul_le_mul_right G hrle
    have hconst : (2 ^ rr - 1) * G + G = M := by
      have hsub : 2 ^ rr - 1 + 1 = 2 ^ rr :=
        Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2))
      have hm : (2 ^ rr - 1) * G + G = (2 ^ rr - 1 + 1) * G := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hm, hsub, hmulB]
    omega
  have hGB : G * limbBase * T = M * (2 ^ (32 - rr) * T) := by
    have hB2 : G * limbBase = M * 2 ^ (32 - rr) := by
      dsimp [M]
      rw [hBpow]
      rw [show G * 2 ^ 32 = G * 2 ^ rr * 2 ^ (32 - rr) from by
        rw [Nat.mul_assoc G (2 ^ rr) (2 ^ (32 - rr))]
        rw [← Nat.pow_add, show rr + (32 - rr) = 32 by omega]]
    rw [hB2, Nat.mul_assoc]
  have hA : low + G * x + G * limbBase * T =
      M * (q + 2 ^ (32 - rr) * T) + (low + r * G) := by
    rw [hq, Nat.mul_add G (2 ^ rr * q) r]
    have hm : G * (2 ^ rr * q) = 2 ^ rr * q * G := by ac_rfl
    rw [hm, hmulM, hGB, Nat.mul_add]
    ac_rfl
  have hm := mod_eq_of_mul_add hA hRlt
  dsimp [M, r] at hm
  calc
    (low + G * x + G * limbBase * T) % (G * 2 ^ rr) =
        low + (x % 2 ^ rr) * G := hm
    _ = low + G * (x % 2 ^ rr) := by rw [Nat.mul_comm]

theorem stage_rem_w1 (rr a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hr : rr < 32) :
    limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 + rr) =
      a0 + (a1 % 2 ^ rr) * limbBase := by
  have hA : limbVal [a0, a1, a2, a3, a4, a5] =
      a0 + limbBase * a1 + limbBase * limbBase * limbVal [a2, a3, a4, a5] := by
    rw [limbVal_cons2]
    rw [Nat.mul_comm a1 limbBase]
  rw [hA]
  have hM : 2 ^ (32 + rr) = limbBase * 2 ^ rr := by
    dsimp [limbBase]
    rw [Nat.pow_add]
  rw [hM]
  rw [stage_remainder_generic limbBase a0 a1 (limbVal [a2, a3, a4, a5])
    rr (by decide) ha0 hr]
  rw [Nat.mul_comm limbBase (a1 % 2 ^ rr)]

theorem stage_rem_w2 (rr a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hr : rr < 32) :
    limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (64 + rr) =
      (a0 + a1 * limbBase) + (a2 % 2 ^ rr) * (limbBase * limbBase) := by
  have hlow : a0 + a1 * limbBase < limbBase * limbBase := by
    have h1 : a1 ≤ limbBase - 1 := by omega
    have hm : a1 * limbBase ≤ (limbBase - 1) * limbBase :=
      Nat.mul_le_mul_right limbBase h1
    have hconst : (limbBase - 1) * limbBase + limbBase = limbBase * limbBase := by
      have hs : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide : 0 < limbBase)
      calc
        (limbBase - 1) * limbBase + limbBase =
            (limbBase - 1) * limbBase + 1 * limbBase := by rw [Nat.one_mul]
        _ = (limbBase - 1 + 1) * limbBase := by rw [Nat.add_mul]
        _ = limbBase * limbBase := by rw [hs]
    omega
  have hA : limbVal [a0, a1, a2, a3, a4, a5] =
      (a0 + a1 * limbBase) + (limbBase * limbBase) * a2 +
        (limbBase * limbBase) * limbBase * limbVal [a3, a4, a5] := by
    rw [limbVal_cons2]
    rw [show limbVal [a2, a3, a4, a5] =
      a2 + limbBase * limbVal [a3, a4, a5] from rfl]
    rw [Nat.mul_add]
    ac_rfl
  have hM : 2 ^ (64 + rr) = (limbBase * limbBase) * 2 ^ rr := by
    dsimp [limbBase]
    rw [show 64 + rr = 32 + 32 + rr by omega]
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  rw [hA, hM]
  rw [stage_remainder_generic (limbBase * limbBase) (a0 + a1 * limbBase) a2
    (limbVal [a3, a4, a5]) rr (by decide) hlow hr]
  rw [Nat.mul_comm (limbBase * limbBase) (a2 % 2 ^ rr)]

theorem stage_rem_w3 (rr a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hr : rr < 32) :
    limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (96 + rr) =
      (a0 + a1 * limbBase + a2 * (limbBase * limbBase)) +
        (a3 % 2 ^ rr) * (limbBase * limbBase * limbBase) := by
  let B2 := limbBase * limbBase
  let B3 := B2 * limbBase
  have hlow2 : a0 + a1 * limbBase < B2 := by
    have h1 : a1 ≤ limbBase - 1 := by omega
    have hm : a1 * limbBase ≤ (limbBase - 1) * limbBase :=
      Nat.mul_le_mul_right limbBase h1
    have hconst : (limbBase - 1) * limbBase + limbBase = B2 := by
      dsimp [B2]
      have hs : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide : 0 < limbBase)
      calc
        (limbBase - 1) * limbBase + limbBase =
            (limbBase - 1) * limbBase + 1 * limbBase := by rw [Nat.one_mul]
        _ = (limbBase - 1 + 1) * limbBase := by rw [Nat.add_mul]
        _ = limbBase * limbBase := by rw [hs]
    omega
  have hlow : a0 + a1 * limbBase + a2 * B2 < B3 := by
    have h2 : a2 ≤ limbBase - 1 := by omega
    have hm : a2 * B2 ≤ (limbBase - 1) * B2 :=
      Nat.mul_le_mul_right B2 h2
    have hconst : (limbBase - 1) * B2 + B2 = B3 := by
      dsimp [B3]
      have hs : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide : 0 < limbBase)
      calc
        (limbBase - 1) * B2 + B2 = (limbBase - 1) * B2 + 1 * B2 := by rw [Nat.one_mul]
        _ = (limbBase - 1 + 1) * B2 := by rw [Nat.add_mul]
        _ = limbBase * B2 := by rw [hs]
        _ = B2 * limbBase := by rw [Nat.mul_comm]
    omega
  have hA : limbVal [a0, a1, a2, a3, a4, a5] =
      (a0 + a1 * limbBase + a2 * B2) + B3 * a3 +
        B3 * limbBase * limbVal [a4, a5] := by
    rw [limbVal_cons2]
    rw [show limbVal [a2, a3, a4, a5] =
      a2 + limbBase * limbVal [a3, a4, a5] from rfl]
    rw [show limbVal [a3, a4, a5] =
      a3 + limbBase * limbVal [a4, a5] from rfl]
    simp only [Nat.mul_add]
    dsimp [B2, B3]
    ac_rfl
  have hB3 : B3 = 2 ^ 96 := by
    dsimp [B3, B2]
    have hB : limbBase = 2 ^ 32 := rfl
    rw [hB, ← Nat.pow_add]
  have hM : 2 ^ (96 + rr) = B3 * 2 ^ rr := by
    rw [Nat.pow_add, hB3]
  rw [hA, hM]
  rw [stage_remainder_generic B3 (a0 + a1 * limbBase + a2 * B2) a3
    (limbVal [a4, a5]) rr (by dsimp [B3, B2]; decide) hlow hr]
  rw [Nat.mul_comm B3 (a3 % 2 ^ rr)]

theorem pmMask_eq (rr : Nat) (hr : rr < 32) :
    pmMask rr = 2 ^ rr - 1 := by
  dsimp [pmMask, cU32, u32Mod]
  rw [Nat.shiftLeft_eq]
  simp only [Nat.one_mul]
  apply Nat.mod_eq_of_lt
  have hle : 2 ^ rr ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

theorem cAnd_mask_eq_mod (x rr : Nat) (hr : rr < 32) :
    cAnd x (pmMask rr) = x % 2 ^ rr := by
  rw [pmMask_eq rr hr]
  dsimp [cAnd]
  exact Nat.and_two_pow_sub_one_eq_mod x rr

theorem cSt1_eq (rr a0 a1 : Nat) (hr : rr < 32) :
    cSt1 rr a0 a1 = cOr a0 (a1 % 2 ^ rr) := by
  dsimp [cSt1]
  rw [cAnd_mask_eq_mod a1 rr hr]

theorem cSt1_zero_iff (rr a0 a1 : Nat) (hr : rr < 32) :
    cSt1 rr a0 a1 = 0 ↔ a0 = 0 ∧ a1 % 2 ^ rr = 0 := by
  rw [cSt1_eq rr a0 a1 hr]
  dsimp [cOr]
  exact Nat.or_eq_zero_iff

theorem limbBase_pos : 0 < limbBase := by decide

theorem add_mul_zero_iff (a r G : Nat) (hG : 0 < G) :
    a + r * G = 0 ↔ a = 0 ∧ r = 0 := by
  constructor
  · intro h
    have ha : a = 0 := by
      have hnonneg : 0 ≤ r * G := Nat.zero_le _
      omega
    have hprod : r * G = 0 := by omega
    have hr : r = 0 := by
      rcases Nat.mul_eq_zero.mp hprod with h | h
      · exact h
      · omega
    exact ⟨ha, hr⟩
  · intro h
    rcases h with ⟨ha, hr⟩
    rw [ha, hr]
    simp

theorem cSt2_zero_iff (rr a0 a1 a2 : Nat) (hr : rr < 32) :
    cSt2 rr a0 a1 a2 = 0 ↔ a0 = 0 ∧ a1 = 0 ∧ a2 % 2 ^ rr = 0 := by
  dsimp [cSt2]
  rw [cAnd_mask_eq_mod a2 rr hr]
  dsimp [cOr]
  rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1⟩, h2⟩

theorem cSt3_zero_iff (rr a0 a1 a2 a3 : Nat) (hr : rr < 32) :
    cSt3 rr a0 a1 a2 a3 = 0 ↔
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 % 2 ^ rr = 0 := by
  dsimp [cSt3]
  rw [cAnd_mask_eq_mod a3 rr hr]
  dsimp [cOr]
  rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩

theorem cSt1_lt (rr a0 a1 : Nat) (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) :
    cSt1 rr a0 a1 < limbBase := by
  dsimp [cSt1]
  apply cOr_lt
  · exact ha0
  · have hle : cAnd a1 (pmMask rr) ≤ a1 := Nat.and_le_left
    exact Nat.lt_of_le_of_lt hle ha1

theorem cSt2_lt (rr a0 a1 a2 : Nat) (ha0 : a0 < limbBase)
    (ha1 : a1 < limbBase) (ha2 : a2 < limbBase) :
    cSt2 rr a0 a1 a2 < limbBase := by
  dsimp [cSt2]
  apply cOr_lt
  · apply cOr_lt
    · exact ha0
    · exact ha1
  · have hle : cAnd a2 (pmMask rr) ≤ a2 := Nat.and_le_left
    exact Nat.lt_of_le_of_lt hle ha2

theorem cSt3_lt (rr a0 a1 a2 a3 : Nat) (ha0 : a0 < limbBase)
    (ha1 : a1 < limbBase) (ha2 : a2 < limbBase) (ha3 : a3 < limbBase) :
    cSt3 rr a0 a1 a2 a3 < limbBase := by
  dsimp [cSt3]
  apply cOr_lt
  · apply cOr_lt
    · apply cOr_lt
      · exact ha0
      · exact ha1
    · exact ha2
  · have hle : cAnd a3 (pmMask rr) ≤ a3 := Nat.and_le_left
    exact Nat.lt_of_le_of_lt hle ha3

theorem cStickyRaw_w1 (rr a0 a1 a2 a3 : Nat) (ha0 : a0 < limbBase)
    (ha1 : a1 < limbBase) :
    cStickyRaw 1 rr a0 a1 a2 a3 = cSt1 rr a0 a1 := by
  dsimp [cStickyRaw]
  exact maskSelect_1 _ _ _ (cSt1_lt rr a0 a1 ha0 ha1)

theorem cStickyRaw_w2 (rr a0 a1 a2 a3 : Nat) (ha0 : a0 < limbBase)
    (ha1 : a1 < limbBase) (ha2 : a2 < limbBase) :
    cStickyRaw 2 rr a0 a1 a2 a3 = cSt2 rr a0 a1 a2 := by
  dsimp [cStickyRaw]
  exact maskSelect_2 _ _ _ (cSt2_lt rr a0 a1 a2 ha0 ha1 ha2)

theorem cStickyRaw_w3 (rr a0 a1 a2 a3 : Nat) (ha0 : a0 < limbBase)
    (ha1 : a1 < limbBase) (ha2 : a2 < limbBase) (ha3 : a3 < limbBase) :
    cStickyRaw 3 rr a0 a1 a2 a3 = cSt3 rr a0 a1 a2 a3 := by
  dsimp [cStickyRaw]
  exact maskSelect_3 _ _ _ (cSt3_lt rr a0 a1 a2 a3 ha0 ha1 ha2 ha3)


theorem cStickyRaw_w1_zero_iff (rr a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase) (hr : rr < 32) :
    cStickyRaw 1 rr a0 a1 a2 a3 = 0 ↔
      limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 + rr) = 0 := by
  rw [cStickyRaw_w1 rr a0 a1 a2 a3 ha0 ha1]
  rw [cSt1_zero_iff rr a0 a1 hr]
  rw [stage_rem_w1 rr a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hr]
  exact (add_mul_zero_iff a0 (a1 % 2 ^ rr) limbBase limbBase_pos).symm

theorem cStickyRaw_w2_zero_iff (rr a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase) (hr : rr < 32) :
    cStickyRaw 2 rr a0 a1 a2 a3 = 0 ↔
      limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (64 + rr) = 0 := by
  rw [cStickyRaw_w2 rr a0 a1 a2 a3 ha0 ha1 ha2]
  rw [cSt2_zero_iff rr a0 a1 a2 hr]
  rw [stage_rem_w2 rr a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hr]
  have hB2pos : 0 < limbBase * limbBase := Nat.mul_pos limbBase_pos limbBase_pos
  have hsum := add_mul_zero_iff (a0 + a1 * limbBase) (a2 % 2 ^ rr)
    (limbBase * limbBase) hB2pos
  have hlow := add_mul_zero_iff a0 a1 limbBase limbBase_pos
  rw [hsum, hlow]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩

theorem cStickyRaw_w3_zero_iff (rr a0 a1 a2 a3 a4 a5 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase) (hr : rr < 32) :
    cStickyRaw 3 rr a0 a1 a2 a3 = 0 ↔
      limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (96 + rr) = 0 := by
  rw [cStickyRaw_w3 rr a0 a1 a2 a3 ha0 ha1 ha2 ha3]
  rw [cSt3_zero_iff rr a0 a1 a2 a3 hr]
  rw [stage_rem_w3 rr a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hr]
  have hB2pos : 0 < limbBase * limbBase := Nat.mul_pos limbBase_pos limbBase_pos
  have hB3pos : 0 < limbBase * limbBase * limbBase := Nat.mul_pos hB2pos limbBase_pos
  have hsum := add_mul_zero_iff (a0 + a1 * limbBase + a2 * (limbBase * limbBase))
    (a3 % 2 ^ rr) (limbBase * limbBase * limbBase) hB3pos
  have hlow2 := add_mul_zero_iff (a0 + a1 * limbBase) a2
    (limbBase * limbBase) hB2pos
  have hlow1 := add_mul_zero_iff a0 a1 limbBase limbBase_pos
  rw [hsum]
  constructor
  · intro h
    have h0 : a0 = 0 := h.1
    have h1 : a1 = 0 := h.2.1
    have h2 : a2 = 0 := h.2.2.1
    have h3 : a3 % 2 ^ rr = 0 := h.2.2.2
    have h01 : a0 + a1 * limbBase = 0 := hlow1.mpr ⟨h0, h1⟩
    have h012 : a0 + a1 * limbBase + a2 * (limbBase * limbBase) = 0 :=
      hlow2.mpr ⟨h01, h2⟩
    exact ⟨h012, h3⟩
  · intro h
    have h012 : a0 + a1 * limbBase + a2 * (limbBase * limbBase) = 0 := h.1
    have h3 : a3 % 2 ^ rr = 0 := h.2
    have h2 : a2 = 0 := (hlow2.mp h012).2
    have h01 : a0 + a1 * limbBase = 0 := (hlow2.mp h012).1
    have h0 : a0 = 0 := (hlow1.mp h01).1
    have h1 : a1 = 0 := (hlow1.mp h01).2
    exact ⟨h0, h1, h2, h3⟩

theorem cNeg_pos {x : Nat} (hx0 : 0 < x) (hx : x < 2 ^ 32) :
    cNeg x = 2 ^ 32 - x := by
  have hlt : 2 ^ 32 - x < 2 ^ 32 := by omega
  dsimp [cNeg, cSub, u32Mod]
  rw [show 2 ^ 32 + 0 - x = 2 ^ 32 - x by omega]
  exact Nat.mod_eq_of_lt hlt

theorem stickyNormalize_eq (x : Nat) (hx : x < 2 ^ 32) :
    cShr (cOr x (cNeg x)) 31 = if x = 0 then 0 else 1 := by
  by_cases h0 : x = 0
  · subst x
    rw [if_pos rfl]
    decide
  · rw [if_neg h0]
    have hxpos : 0 < x := by omega
    have hneg := cNeg_pos hxpos hx
    have hneg_lt : cNeg x < 2 ^ 32 := by rw [hneg]; omega
    have hor_lt : cOr x (cNeg x) < 2 ^ 32 := cOr_lt hx hneg_lt
    have hor_ge : 2 ^ 31 ≤ cOr x (cNeg x) := by
      by_cases hlarge : 2 ^ 31 ≤ x
      · have hle : x ≤ cOr x (cNeg x) := Nat.left_le_or
        omega
      · have hxle : x ≤ 2 ^ 31 - 1 := by omega
        have hneg_ge : 2 ^ 31 ≤ cNeg x := by rw [hneg]; omega
        have hle : cNeg x ≤ cOr x (cNeg x) := Nat.right_le_or
        omega
    rw [cShr_eq]
    exact Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ 31) (m := cOr x (cNeg x))
      (by simpa using hor_ge) (by simpa using hor_lt)


theorem cStickyExact_eq_indicator (w rr a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hr : rr < 32) :
    cStickyExact w rr a0 a1 a2 a3 =
      if limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 * w + rr) = 0
        then 0 else 1 := by
  have hlt : cStickyRaw w rr a0 a1 a2 a3 < 2 ^ 32 := by
    rcases hw with rfl | rfl | rfl
    · rw [cStickyRaw_w1 rr a0 a1 a2 a3 ha0 ha1]
      exact cSt1_lt rr a0 a1 ha0 ha1
    · rw [cStickyRaw_w2 rr a0 a1 a2 a3 ha0 ha1 ha2]
      exact cSt2_lt rr a0 a1 a2 ha0 ha1 ha2
    · rw [cStickyRaw_w3 rr a0 a1 a2 a3 ha0 ha1 ha2 ha3]
      exact cSt3_lt rr a0 a1 a2 a3 ha0 ha1 ha2 ha3
  have hzero : cStickyRaw w rr a0 a1 a2 a3 = 0 ↔
      limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 * w + rr) = 0 := by
    rcases hw with rfl | rfl | rfl
    · exact cStickyRaw_w1_zero_iff rr a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hr
    · exact cStickyRaw_w2_zero_iff rr a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hr
    · exact cStickyRaw_w3_zero_iff rr a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5 hr
  have hnorm := stickyNormalize_eq (cStickyRaw w rr a0 a1 a2 a3) hlt
  dsimp [cStickyExact]
  rw [hnorm]
  by_cases h : limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 * w + rr) = 0
  · have hr0 : cStickyRaw w rr a0 a1 a2 a3 = 0 := hzero.mpr h
    rw [if_pos hr0, if_pos h]
  · have hr0 : cStickyRaw w rr a0 a1 a2 a3 ≠ 0 := fun hr => h (hzero.mp hr)
    rw [if_neg hr0, if_neg h]


theorem bit_and_or (r s o : Nat) (hr : r < 2) (hs : s < 2) (ho : o < 2) :
    cAnd r (cOr s o) =
      if r = 1 ∧ (s = 1 ∨ o = 1) then 1 else 0 := by
  have hr01 : r = 0 ∨ r = 1 := by omega
  have hs01 : s = 0 ∨ s = 1 := by omega
  have ho01 : o = 0 ∨ o = 1 := by omega
  rcases hr01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;>
    rcases ho01 with rfl | rfl <;> decide

theorem mod32_mod2 (x : Nat) : x % 2 ^ 32 % 2 = x % 2 := by
  have hdvd : 2 ∣ 2 ^ 32 := ⟨2 ^ 31, by decide⟩
  exact Nat.mod_mod_of_dvd x hdvd

theorem cQ0_and_one_eq_parity (w bsh a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hb : bsh < 32) :
    cAnd (cQ0 w bsh a1 a2 a3 a4) 1 =
      (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * w + bsh)) % 2 := by
  rw [cAnd_one_eval]
  rw [cQ0_eq_shift_mod w bsh a0 a1 a2 a3 a4 a5 hw ha0 ha1 ha2 ha3 ha4 ha5 hb]
  exact mod32_mod2 _

theorem cIncExact_eq_roundIncrement (wsh bsh rw rr a0 a1 a2 a3 a4 a5 : Nat)
    (hwsh : wsh = 1 ∨ wsh = 2 ∨ wsh = 3)
    (hrw : rw = 1 ∨ rw = 2 ∨ rw = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hbsh : bsh < 32) (hrr : rr < 32)
    (hn : 32 * wsh + bsh = 32 * rw + rr + 1) :
    cIncExact rw rr a0 a1 a2 a3 (cQ0 wsh bsh a1 a2 a3 a4) =
      cRoundIncrement (32 * wsh + bsh)
        (limbVal [a0, a1, a2, a3, a4, a5]) := by
  let A := limbVal [a0, a1, a2, a3, a4, a5]
  let n := 32 * wsh + bsh
  let m := 32 * rw + rr
  have hnm : m = n - 1 := by omega
  have hrb : cRbExact rw rr a1 a2 a3 = (A / 2 ^ (n - 1)) % 2 := by
    rw [← hnm]
    exact cRbExact_eq_bit rw rr a0 a1 a2 a3 a4 a5 hrw ha0 ha1 ha2 ha3 ha4 ha5 hrr
  have hst : cStickyExact rw rr a0 a1 a2 a3 =
      if A % 2 ^ (n - 1) = 0 then 0 else 1 := by
    rw [← hnm]
    exact cStickyExact_eq_indicator rw rr a0 a1 a2 a3 a4 a5 hrw
      ha0 ha1 ha2 ha3 ha4 ha5 hrr
  have hodd : cAnd (cQ0 wsh bsh a1 a2 a3 a4) 1 = (A / 2 ^ n) % 2 := by
    exact cQ0_and_one_eq_parity wsh bsh a0 a1 a2 a3 a4 a5 hwsh
      ha0 ha1 ha2 ha3 ha4 ha5 hbsh
  unfold cIncExact cRoundIncrement
  rw [hrb, hst, hodd]
  have hrb2 : (A / 2 ^ (n - 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hodd2 : (A / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hst2 : (if A % 2 ^ (n - 1) = 0 then (0 : Nat) else 1) < 2 := by
    by_cases h : A % 2 ^ (n - 1) = 0 <;> simp [h]
  rw [bit_and_or _ _ _ hrb2 hst2 hodd2]
  have hst_one : ((if A % 2 ^ (n - 1) = 0 then (0 : Nat) else 1) = 1) ↔
      A % 2 ^ (n - 1) ≠ 0 := by
    by_cases h : A % 2 ^ (n - 1) = 0 <;> simp [h]
  simp only [hst_one]
  change (if (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * wsh + bsh - 1) % 2 = 1 ∧
      (limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 * wsh + bsh - 1) ≠ 0 ∨
        limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * wsh + bsh) % 2 = 1)) then 1 else 0) =
    (if (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * wsh + bsh - 1) % 2 = 1 ∧
      (limbVal [a0, a1, a2, a3, a4, a5] % 2 ^ (32 * wsh + bsh - 1) ≠ 0 ∨
        limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * wsh + bsh) % 2 = 1)) then 1 else 0)
  rfl

theorem cRoundCarry_eq_splitLow96 (q0 q1 q2 inc : Nat)
    (h0 : q0 < limbBase) (h1 : q1 < limbBase) (h2 : q2 < limbBase) :
    cRoundCarry q0 q1 q2 inc =
      splitLow96 (limbVal [q0, q1, q2] + inc) := by
  let B := limbBase
  let cc0 := q0 + inc
  let cc1 := q1 + cc0 / B
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hQ : limbVal [q0, q1, q2] + inc = cc0 + B * (q1 + B * q2) := by
    dsimp [limbVal, cc0]
    ac_rfl
  have hout0 : cU32 cc0 = (limbVal [q0, q1, q2] + inc) % B := by
    rw [hQ]
    dsimp [cU32, u32Mod]
    rw [Nat.add_mul_mod_self_left]
    rfl
  have hQdiv : (limbVal [q0, q1, q2] + inc) / B = cc1 + B * q2 := by
    rw [hQ]
    rw [Nat.add_mul_div_left cc0 (q1 + B * q2) hBpos]
    dsimp [cc1]
    ac_rfl
  have hout1 : cU32 cc1 = ((limbVal [q0, q1, q2] + inc) / B) % B := by
    rw [hQdiv]
    dsimp [cU32, u32Mod]
    rw [Nat.add_mul_mod_self_left]
    rfl
  have hout2 : cU32 (q2 + cShr cc1 32) =
      ((limbVal [q0, q1, q2] + inc) / B ^ 2) % B := by
    dsimp [cShr]
    rw [Nat.shiftRight_eq_div_pow]
    change cU32 (q2 + cc1 / 2 ^ 32) = _
    have hB32 : 2 ^ 32 = B := by dsimp [B, limbBase]
    rw [hB32]
    rw [show B ^ 2 = B * B by rw [Nat.pow_two]]
    rw [← Nat.div_div_eq_div_mul]
    rw [hQdiv]
    rw [Nat.add_mul_div_left cc1 q2 hBpos]
    rw [Nat.add_comm (cc1 / B) q2]
    dsimp [cU32, u32Mod]
    rfl
  have hB32 : (2 : Nat) ^ 32 = B := by dsimp [B, limbBase]
  rw [cShr_eq, hB32] at hout2
  dsimp [cRoundCarry, splitLow96]
  rw [cShr_eq, cShr_eq, hB32]
  change [cU32 cc0, cU32 cc1, cU32 (q2 + cc1 / B)] =
    [(limbVal [q0, q1, q2] + inc) % B,
      (limbVal [q0, q1, q2] + inc) / B % B,
      (limbVal [q0, q1, q2] + inc) / B ^ 2 % B]
  rw [hout0, hout1, hout2]

theorem splitLow96_modB3' (x : Nat) :
    splitLow96 x = splitLow96 (x % limbBase ^ 3) := by
  let B := limbBase
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB3 : B ^ 3 = B * B ^ 2 := by
    rw [show (3 : Nat) = 2 + 1 by decide, Nat.pow_add, Nat.pow_one]
    rw [Nat.mul_comm]
  have hB2eq : B ^ 2 = B * B := by rw [Nat.pow_two]
  have hdvd : B ∣ B ^ 3 := ⟨B ^ 2, hB3⟩
  have hmod0 : (x % B ^ 3) % B = x % B := Nat.mod_mod_of_dvd x hdvd
  let q := x / B ^ 3
  let r := x % B ^ 3
  have hx : B ^ 3 * q + r = x := Nat.div_add_mod x (B ^ 3)
  have hx2 : x = r + B * (B ^ 2 * q) := by
    rw [← hx, hB3]
    rw [Nat.mul_assoc, Nat.add_comm]
  have hdiv1 : x / B = r / B + B ^ 2 * q := by
    calc
      x / B = (r + B * (B ^ 2 * q)) / B := congrArg (fun t => t / B) hx2
      _ = r / B + B ^ 2 * q := Nat.add_mul_div_left r (B ^ 2 * q) hBpos
  have hmod1 : (r / B) % B = (x / B) % B := by
    rw [hdiv1]
    have hB2mul : B ^ 2 * q = B * (B * q) := by
      rw [hB2eq, Nat.mul_assoc]
    rw [hB2mul, Nat.add_mul_mod_self_left]
  have hx3 : x = r + B ^ 2 * (B * q) := by
    rw [← hx, hB3]
    rw [show B * B ^ 2 * q = B ^ 2 * (B * q) by ac_rfl]
    rw [Nat.add_comm]
  have hdiv2 : x / B ^ 2 = r / B ^ 2 + B * q := by
    calc
      x / B ^ 2 = (r + B ^ 2 * (B * q)) / B ^ 2 :=
        congrArg (fun t => t / B ^ 2) hx3
      _ = r / B ^ 2 + B * q := by
        rw [hB2eq]
        exact Nat.add_mul_div_left r (B * q) (Nat.mul_pos hBpos hBpos)
  have hmod2 : (r / B ^ 2) % B = (x / B ^ 2) % B := by
    rw [hdiv2, Nat.add_mul_mod_self_left]
  dsimp [splitLow96]
  rw [hmod0, hmod1, hmod2]

theorem cRoundIncrement_le_one (n A : Nat) : cRoundIncrement n A ≤ 1 := by
  unfold cRoundIncrement
  by_cases h : ((A / 2 ^ (n - 1)) % 2 = 1 ∧
      (A % 2 ^ (n - 1) ≠ 0 ∨ A / 2 ^ n % 2 = 1))
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem u192ShrRn96Ct_eq (a0 a1 a2 a3 a4 a5 n : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96Ct a0 a1 a2 a3 a4 a5 n =
      splitLow96 (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n +
        cRoundIncrement n (limbVal [a0, a1, a2, a3, a4, a5])) := by
  let A := limbVal [a0, a1, a2, a3, a4, a5]
  let wsh := cShr n 5
  let bsh := n % 32
  let rbw := cShr (n - 1) 5
  let rbb := (n - 1) % 32
  have hshr5 : cShr n 5 = n / 32 := by
    rw [cShr_eq, show (2 : Nat) ^ 5 = 32 by decide]
  have hshr_m5 : cShr (n - 1) 5 = (n - 1) / 32 := by
    rw [cShr_eq, show (2 : Nat) ^ 5 = 32 by decide]
  have hmodn : n = 32 * (n / 32) + n % 32 := (Nat.div_add_mod n 32).symm
  have hm : n - 1 = 32 * ((n - 1) / 32) + (n - 1) % 32 :=
    (Nat.div_add_mod (n - 1) 32).symm
  have hwsh : wsh = 1 ∨ wsh = 2 ∨ wsh = 3 := by
    dsimp [wsh]
    rw [hshr5]
    omega
  have hbsh : bsh < 32 := by
    dsimp [bsh]
    exact Nat.mod_lt n (by decide)
  have hrw : rbw = 1 ∨ rbw = 2 ∨ rbw = 3 := by
    dsimp [rbw]
    rw [hshr_m5]
    omega
  have hrr : rbb < 32 := by
    dsimp [rbb]
    exact Nat.mod_lt (n - 1) (by decide)
  have hrel : 32 * wsh + bsh = 32 * rbw + rbb + 1 := by
    dsimp [wsh, bsh, rbw, rbb]
    rw [hshr5, hshr_m5]
    omega
  have hq0lt : cQ0 wsh bsh a1 a2 a3 a4 < limbBase := by
    rw [cQ0_eq_shift_mod wsh bsh a0 a1 a2 a3 a4 a5 hwsh ha0 ha1 ha2 ha3 ha4 ha5 hbsh]
    exact Nat.mod_lt _ limbBase_pos
  have hq1lt : cQ1 wsh bsh a2 a3 a4 a5 < limbBase := by
    rw [cQ1_eq_shift_mod wsh bsh a0 a1 a2 a3 a4 a5 hwsh ha0 ha1 ha2 ha3 ha4 ha5 hbsh]
    exact Nat.mod_lt _ limbBase_pos
  have hq2lt : cQ2 wsh bsh a3 a4 a5 < limbBase := by
    rw [cQ2_eq_shift_mod wsh bsh a0 a1 a2 a3 a4 a5 hwsh ha0 ha1 ha2 ha3 ha4 ha5 hbsh]
    exact Nat.mod_lt _ limbBase_pos
  have hlist : [cQ0 wsh bsh a1 a2 a3 a4, cQ1 wsh bsh a2 a3 a4 a5,
      cQ2 wsh bsh a3 a4 a5] = splitLow96 (A / 2 ^ n) := by
    have h := cQ_list_eq_splitLow96 wsh bsh a0 a1 a2 a3 a4 a5 hwsh
      ha0 ha1 ha2 ha3 ha4 ha5 hbsh
    have hexp : 32 * wsh + bsh = n := by
      dsimp [wsh, bsh]
      rw [hshr5]
      exact hmodn.symm
    dsimp [A]
    rw [hexp] at h
    exact h
  have hval : limbVal [cQ0 wsh bsh a1 a2 a3 a4, cQ1 wsh bsh a2 a3 a4 a5,
      cQ2 wsh bsh a3 a4 a5] = (A / 2 ^ n) % limbBase ^ 3 := by
    rw [hlist]
    exact splitLow96_value (A / 2 ^ n)
  have hinc : cIncExact rbw rbb a0 a1 a2 a3 (cQ0 wsh bsh a1 a2 a3 a4) =
      cRoundIncrement n A := by
    have hexp : 32 * wsh + bsh = n := by
      dsimp [wsh, bsh]
      rw [hshr5]
      exact hmodn.symm
    have h := cIncExact_eq_roundIncrement wsh bsh rbw rbb a0 a1 a2 a3 a4 a5
      hwsh hrw ha0 ha1 ha2 ha3 ha4 ha5 hbsh hrr hrel
    dsimp [A]
    rw [hexp] at h
    exact h
  have hinc_le : cRoundIncrement n A ≤ 1 := cRoundIncrement_le_one n A
  have hB3pos : 0 < limbBase ^ 3 := Nat.pow_pos limbBase_pos
  have hB3gt1 : 1 < limbBase ^ 3 := by decide
  have hinc_lt : cRoundIncrement n A < limbBase ^ 3 := by omega
  have hinc_lt_raw : cRoundIncrement n (limbVal [a0, a1, a2, a3, a4, a5]) <
      limbBase ^ 3 := by simpa [A] using hinc_lt
  change cRoundCarry (cQ0 wsh bsh a1 a2 a3 a4)
    (cQ1 wsh bsh a2 a3 a4 a5) (cQ2 wsh bsh a3 a4 a5)
    (cIncExact rbw rbb a0 a1 a2 a3 (cQ0 wsh bsh a1 a2 a3 a4)) =
    splitLow96 (A / 2 ^ n + cRoundIncrement n A)
  rw [cRoundCarry_eq_splitLow96 _ _ _ _ hq0lt hq1lt hq2lt]
  rw [hinc]
  dsimp [A]
  rw [splitLow96_modB3' (limbVal [cQ0 wsh bsh a1 a2 a3 a4, cQ1 wsh bsh a2 a3 a4 a5,
      cQ2 wsh bsh a3 a4 a5] + cRoundIncrement n A)]
  rw [hval]
  have hmod : ((limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n) % limbBase ^ 3 +
      cRoundIncrement n (limbVal [a0, a1, a2, a3, a4, a5])) % limbBase ^ 3 =
      (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n +
        cRoundIncrement n (limbVal [a0, a1, a2, a3, a4, a5])) % limbBase ^ 3 := by
    rw [Nat.add_mod (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n)
      (cRoundIncrement n (limbVal [a0, a1, a2, a3, a4, a5])) (limbBase ^ 3),
      Nat.mod_eq_of_lt hinc_lt_raw]
  rw [hmod]
  rw [← splitLow96_modB3' (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n +
    cRoundIncrement n (limbVal [a0, a1, a2, a3, a4, a5]))]


/-- Exact C ties-up rounding increment `rb & 1` (`FNDSA_FXP_TIES_UP = 1`). -/
def cIncExactTiesUp (w rr a1 a2 a3 : Nat) : Nat :=
  cAnd (cRbExact w rr a1 a2 a3) 1

/-- Ties-up rounding increment for a non-negative integer quotient. -/
def roundIncrementTiesUp (n A : Nat) : Nat :=
  (A / 2 ^ (n - 1)) % 2

/-- Exact limb-level model of `u192_shr_rn96_ct` in the ties-up
    configuration (`FNDSA_FXP_TIES_UP = 1`). -/
def u192ShrRn96CtTiesUp (a0 a1 a2 a3 a4 a5 n : Nat) : List Nat :=
  let wsh := cShr n 5
  let bsh := n % 32
  let q0 := cQ0 wsh bsh a1 a2 a3 a4
  let q1 := cQ1 wsh bsh a2 a3 a4 a5
  let q2 := cQ2 wsh bsh a3 a4 a5
  let rbw := cShr (n - 1) 5
  let rbb := (n - 1) % 32
  let inc := cIncExactTiesUp rbw rbb a1 a2 a3
  cRoundCarry q0 q1 q2 inc

theorem roundIncrementTiesUp_le_one (n A : Nat) : roundIncrementTiesUp n A ≤ 1 := by
  dsimp [roundIncrementTiesUp]
  have h := Nat.mod_lt (A / 2 ^ (n - 1)) (by decide : 0 < 2)
  omega

theorem cIncExactTiesUp_eq (w rr a0 a1 a2 a3 a4 a5 : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hr : rr < 32) :
    cIncExactTiesUp w rr a1 a2 a3 =
      (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ (32 * w + rr)) % 2 := by
  dsimp [cIncExactTiesUp]
  rw [cAnd_one_eval, cRbExact_eq_bit w rr a0 a1 a2 a3 a4 a5 hw
    ha0 ha1 ha2 ha3 ha4 ha5 hr]
  exact Nat.mod_mod _ 2

theorem u192ShrRn96CtTiesUp_eq (a0 a1 a2 a3 a4 a5 n : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96CtTiesUp a0 a1 a2 a3 a4 a5 n =
      splitLow96 (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n +
        roundIncrementTiesUp n (limbVal [a0, a1, a2, a3, a4, a5])) := by
  let A := limbVal [a0, a1, a2, a3, a4, a5]
  let wsh := cShr n 5
  let bsh := n % 32
  let rbw := cShr (n - 1) 5
  let rbb := (n - 1) % 32
  have hshr5 : cShr n 5 = n / 32 := by
    rw [cShr_eq, show (2 : Nat) ^ 5 = 32 by decide]
  have hshr_m5 : cShr (n - 1) 5 = (n - 1) / 32 := by
    rw [cShr_eq, show (2 : Nat) ^ 5 = 32 by decide]
  have hmodn : n = 32 * (n / 32) + n % 32 := (Nat.div_add_mod n 32).symm
  have hm : n - 1 = 32 * ((n - 1) / 32) + (n - 1) % 32 :=
    (Nat.div_add_mod (n - 1) 32).symm
  have hwsh : wsh = 1 ∨ wsh = 2 ∨ wsh = 3 := by
    dsimp [wsh]
    rw [hshr5]
    omega
  have hbsh : bsh < 32 := by
    dsimp [bsh]
    exact Nat.mod_lt n (by decide)
  have hrw : rbw = 1 ∨ rbw = 2 ∨ rbw = 3 := by
    dsimp [rbw]
    rw [hshr_m5]
    omega
  have hrr : rbb < 32 := by
    dsimp [rbb]
    exact Nat.mod_lt (n - 1) (by decide)
  have hrm : 32 * rbw + rbb = n - 1 := by
    dsimp [rbw, rbb]
    rw [hshr_m5]
    exact hm.symm
  have hq0lt : cQ0 wsh bsh a1 a2 a3 a4 < limbBase := by
    rw [cQ0_eq_shift_mod wsh bsh a0 a1 a2 a3 a4 a5 hwsh ha0 ha1 ha2 ha3 ha4 ha5 hbsh]
    exact Nat.mod_lt _ limbBase_pos
  have hq1lt : cQ1 wsh bsh a2 a3 a4 a5 < limbBase := by
    rw [cQ1_eq_shift_mod wsh bsh a0 a1 a2 a3 a4 a5 hwsh ha0 ha1 ha2 ha3 ha4 ha5 hbsh]
    exact Nat.mod_lt _ limbBase_pos
  have hq2lt : cQ2 wsh bsh a3 a4 a5 < limbBase := by
    rw [cQ2_eq_shift_mod wsh bsh a0 a1 a2 a3 a4 a5 hwsh ha0 ha1 ha2 ha3 ha4 ha5 hbsh]
    exact Nat.mod_lt _ limbBase_pos
  have hlist : [cQ0 wsh bsh a1 a2 a3 a4, cQ1 wsh bsh a2 a3 a4 a5,
      cQ2 wsh bsh a3 a4 a5] = splitLow96 (A / 2 ^ n) := by
    have h := cQ_list_eq_splitLow96 wsh bsh a0 a1 a2 a3 a4 a5 hwsh
      ha0 ha1 ha2 ha3 ha4 ha5 hbsh
    have hexp : 32 * wsh + bsh = n := by
      dsimp [wsh, bsh]
      rw [hshr5]
      exact hmodn.symm
    dsimp [A]
    rw [hexp] at h
    exact h
  have hval : limbVal [cQ0 wsh bsh a1 a2 a3 a4, cQ1 wsh bsh a2 a3 a4 a5,
      cQ2 wsh bsh a3 a4 a5] = (A / 2 ^ n) % limbBase ^ 3 := by
    rw [hlist]
    exact splitLow96_value (A / 2 ^ n)
  have hinc : cIncExactTiesUp rbw rbb a1 a2 a3 = roundIncrementTiesUp n A := by
    have h := cIncExactTiesUp_eq rbw rbb a0 a1 a2 a3 a4 a5 hrw
      ha0 ha1 ha2 ha3 ha4 ha5 hrr
    dsimp [roundIncrementTiesUp]
    rw [h, hrm]
  have hinc_le : roundIncrementTiesUp n A ≤ 1 := roundIncrementTiesUp_le_one n A
  have hB3pos : 0 < limbBase ^ 3 := Nat.pow_pos limbBase_pos
  have hB3gt1 : 1 < limbBase ^ 3 := by decide
  have hinc_lt : roundIncrementTiesUp n A < limbBase ^ 3 := by omega
  have hinc_lt_raw : roundIncrementTiesUp n (limbVal [a0, a1, a2, a3, a4, a5]) <
      limbBase ^ 3 := by simpa [A] using hinc_lt
  change cRoundCarry (cQ0 wsh bsh a1 a2 a3 a4)
    (cQ1 wsh bsh a2 a3 a4 a5) (cQ2 wsh bsh a3 a4 a5)
    (cIncExactTiesUp rbw rbb a1 a2 a3) =
    splitLow96 (A / 2 ^ n + roundIncrementTiesUp n A)
  rw [cRoundCarry_eq_splitLow96 _ _ _ _ hq0lt hq1lt hq2lt]
  rw [hinc]
  dsimp [A]
  rw [splitLow96_modB3' (limbVal [cQ0 wsh bsh a1 a2 a3 a4, cQ1 wsh bsh a2 a3 a4 a5,
      cQ2 wsh bsh a3 a4 a5] + roundIncrementTiesUp n A)]
  rw [hval]
  have hmod : ((limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n) % limbBase ^ 3 +
      roundIncrementTiesUp n (limbVal [a0, a1, a2, a3, a4, a5])) % limbBase ^ 3 =
      (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n +
        roundIncrementTiesUp n (limbVal [a0, a1, a2, a3, a4, a5])) % limbBase ^ 3 := by
    rw [Nat.add_mod (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n)
      (roundIncrementTiesUp n (limbVal [a0, a1, a2, a3, a4, a5])) (limbBase ^ 3),
      Nat.mod_eq_of_lt hinc_lt_raw]
  rw [hmod]
  rw [← splitLow96_modB3' (limbVal [a0, a1, a2, a3, a4, a5] / 2 ^ n +
    roundIncrementTiesUp n (limbVal [a0, a1, a2, a3, a4, a5]))]


/-- Natural-number ties-up rounded quotient for right shifts. -/
def roundShiftUp (n A : Nat) : Nat :=
  A / 2 ^ n + roundIncrementTiesUp n A

theorem u192ShrRn96Ct_roundShiftEven (a0 a1 a2 a3 a4 a5 n : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96Ct a0 a1 a2 a3 a4 a5 n =
      splitLow96 (Int.toNat (roundShiftEven n
        ((limbVal [a0, a1, a2, a3, a4, a5] : Nat) : Int))) := by
  rw [u192ShrRn96Ct_eq a0 a1 a2 a3 a4 a5 n ha0 ha1 ha2 ha3 ha4 ha5 hn63 hn110]
  have hn1 : 1 ≤ n := by omega
  rw [roundShiftEven_nat_eq (limbVal [a0, a1, a2, a3, a4, a5]) n hn1]
  exact congrArg splitLow96 (Int.toNat_natCast _)

theorem u192ShrRn96CtTiesUp_roundShiftUp (a0 a1 a2 a3 a4 a5 n : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase)
    (ha2 : a2 < limbBase) (ha3 : a3 < limbBase)
    (ha4 : a4 < limbBase) (ha5 : a5 < limbBase)
    (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96CtTiesUp a0 a1 a2 a3 a4 a5 n =
      splitLow96 (roundShiftUp n (limbVal [a0, a1, a2, a3, a4, a5])) := by
  rw [u192ShrRn96CtTiesUp_eq a0 a1 a2 a3 a4 a5 n ha0 ha1 ha2 ha3 ha4 ha5 hn63 hn110]
  rfl

end FixedPoint
