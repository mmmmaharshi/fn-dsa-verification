import FixedPoint.A2SqrtContract

namespace FixedPoint

theorem splitLow96_sum (X : Nat) :
    X % limbBase + ((X / limbBase) % limbBase) * limbBase +
        ((X / limbBase ^ 2) % limbBase) * limbBase ^ 2 =
      limbVal (splitLow96 X) := by
  dsimp [splitLow96, limbVal]
  have h1 : ((X / limbBase) % limbBase) * limbBase =
      limbBase * ((X / limbBase) % limbBase) := Nat.mul_comm _ _
  have h2 : ((X / limbBase ^ 2) % limbBase) * limbBase ^ 2 =
      limbBase * (limbBase * ((X / limbBase ^ 2) % limbBase)) := by
    rw [show limbBase ^ 2 = limbBase * limbBase by decide]
    ac_rfl
  rw [h1, h2, Nat.mul_add]
  omega

theorem rsqrtFinal96_lt_pow2_96 {m r : Int}
    (hm94 : pow2 94 ≤ m)
    (hres : -(pow2 206 + pow2 199) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199) :
    r < pow2 96 := by
  by_cases h : r < pow2 96
  · exact h
  · have hrge : pow2 96 ≤ r := by omega
    have hr0 : 0 ≤ r := by
      have hp : (0 : Int) < pow2 96 := pow2_pos 96
      omega
    have hm0 : 0 ≤ m := by
      have hp : (0 : Int) < pow2 94 := pow2_pos 94
      omega
    have hsq : pow2 192 ≤ r * r := by
      have h := Int.mul_le_mul hrge hrge (Int.le_of_lt (pow2_pos 96)) hr0
      have hp : pow2 96 * pow2 96 = pow2 192 := by rw [pow2_mul_pow2 96 96]
      rwa [hp] at h
    have hmul : pow2 286 ≤ m * r * r := by
      have h := Int.mul_le_mul hm94 hsq (Int.le_of_lt (pow2_pos 192)) hm0
      have hp : pow2 94 * pow2 192 = pow2 286 := by rw [pow2_mul_pow2 94 192]
      rw [hp] at h
      simpa [Int.mul_assoc] using h
    have hle : m * r * r ≤ pow2 284 + (pow2 206 + pow2 199) := by omega
    have hp : pow2 284 + (pow2 206 + pow2 199) < pow2 286 := by decide
    omega

theorem fprSqrt_compiled_tail_eq_model {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let t := fprSqrtT x
    let m := x * pow2 t
    let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
    let r := rsqrtFinal96 m y
    let X := x.toNat
    let R := r.toNat
    let sx0 := X % limbBase
    let sx1 := (X / limbBase) % limbBase
    let sx2 := (X / limbBase ^ 2) % limbBase
    let y0 := R % limbBase
    let y1 := (R / limbBase) % limbBase
    let y2 := (R / limbBase ^ 2) % limbBase
    let sh := fprSqrtShift t
    u192ShrRn96Ct
      (row0Of sx0 y0 y1 y2).q0
      (row1Of sx0 sx1 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q1
      (row2Of sx0 sx1 sx2 y0 y1 y2).q2
      (row2Of sx0 sx1 sx2 y0 y1 y2).carry sh =
      splitLow96 (Int.toNat (fprSqrtModel x)) := by
  intro t m y r X R sx0 sx1 sx2 y0 y1 y2 sh
  have hprops : t % 2 = 0 ∧ t ≤ 30 ∧
      pow2 94 ≤ m ∧ m < pow2 96 := by
    dsimp [t, m]
    exact fprSqrtT_props hxlo hxhi
  have ht_le : t ≤ 30 := hprops.2.1
  have hm94 : pow2 94 ≤ m := hprops.2.2.1
  have hm96 : m < pow2 96 := hprops.2.2.2
  have hm0 : 0 ≤ m := by
    have hp : (0 : Int) < pow2 94 := pow2_pos 94
    omega
  have hy_b := rsqrtAfter64_bounds (Int.fdiv m (pow2 32))
  have hy0 : 0 ≤ y := by dsimp [y]; exact hy_b.1
  have hpre : RsqrtPreBound m y := by
    dsimp [y]
    exact rsqrtPreBound_of_normalized hm94 hm96
  have hres : -(pow2 206 + pow2 199) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199 := by
    dsimp [r, y]
    exact rsqrtFinal96_Q94_error_bound_normalized hm94 hm96
  have hr96 : r < pow2 96 := by
    dsimp [r, y] at hres ⊢
    exact rsqrtFinal96_lt_pow2_96 hm94 hres
  have hsh63 : 63 ≤ sh := by
    have hdiv : t / 2 ≤ 15 :=
      Nat.div_le_of_le_mul (by omega : t ≤ 15 * 2)
    dsimp [sh, fprSqrtShift]
    omega
  have hsh110 : sh ≤ 110 := by
    dsimp [sh, fprSqrtShift]
    omega
  have hsx0 : sx0 < limbBase := Nat.mod_lt _ (by decide : 0 < limbBase)
  have hsx1 : sx1 < limbBase := Nat.mod_lt _ (by decide : 0 < limbBase)
  have hsx2 : sx2 < limbBase := Nat.mod_lt _ (by decide : 0 < limbBase)
  have hy0lt : y0 < limbBase := Nat.mod_lt _ (by decide : 0 < limbBase)
  have hy1lt : y1 < limbBase := Nat.mod_lt _ (by decide : 0 < limbBase)
  have hy2lt : y2 < limbBase := Nat.mod_lt _ (by decide : 0 < limbBase)
  have hX_lt : X < limbBase ^ 3 := by
    have hx0 : 0 ≤ x := by
      have hp : (0 : Int) < pow2 64 := pow2_pos 64
      omega
    have hcast95 : ((2 ^ 95 : Nat) : Int) = pow2 95 := by
      simp [pow2]
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by rwa [hcast95]
    have hX : X < 2 ^ 95 := (Int.toNat_lt hx0).2 htmp
    have hB : limbBase ^ 3 = 2 ^ 96 := by decide
    omega
  have hR_lt : R < limbBase ^ 3 := by
    have hr0 : 0 ≤ r := by
      dsimp [r, y]
      exact rsqrtFinal96_nonneg_of_pre hm0 hy0 hpre
    have hcast : ((2 ^ 96 : Nat) : Int) = pow2 96 := by simp [pow2]
    have htmp : r < ((2 ^ 96 : Nat) : Int) := by rwa [hcast]
    have hR : R < 2 ^ 96 := (Int.toNat_lt hr0).2 htmp
    have hB : limbBase ^ 3 = 2 ^ 96 := by decide
    omega
  have hXsum : sx0 + sx1 * limbBase + sx2 * limbBase ^ 2 = X := by
    have h := splitLow96_sum X
    have hval : limbVal (splitLow96 X) = X := by
      rw [splitLow96_value]
      exact Nat.mod_eq_of_lt hX_lt
    dsimp [sx0, sx1, sx2]
    omega
  have hRsum : y0 + y1 * limbBase + y2 * limbBase ^ 2 = R := by
    have h := splitLow96_sum R
    have hval : limbVal (splitLow96 R) = R := by
      rw [splitLow96_value]
      exact Nat.mod_eq_of_lt hR_lt
    dsimp [y0, y1, y2]
    omega
  have hpost := fprSqrt_post_u192_eq sx0 sx1 sx2 y0 y1 y2 sh
    hsx0 hsx1 hsx2 hy0lt hy1lt hy2lt hsh63 hsh110
  rw [hXsum, hRsum] at hpost
  have hmod := fprSqrtModel_eq_postModel hxlo hxhi
  have hmod' : fprSqrtPostModel x.toNat r.toNat sh = fprSqrtModel x := by
    dsimp [sh, t, m, y, r] at hmod ⊢
    exact hmod.symm
  rw [hmod'] at hpost
  exact hpost


theorem fprSqrtModel_bounds {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    0 ≤ fprSqrtModel x ∧ fprSqrtModel x < pow2 96 := by
  have hc := fprSqrtModel_satisfies_contract x hxlo hxhi
  dsimp at hc
  rcases hc with ⟨hy0, hylo, _⟩
  refine ⟨hy0, ?_⟩
  by_cases h : fprSqrtModel x < pow2 96
  · exact h
  · have hyge : pow2 96 ≤ fprSqrtModel x := by omega
    have hym2 : pow2 96 - 2 ≤ fprSqrtModel x - 2 := by omega
    have hbase0 : 0 ≤ pow2 96 - 2 := by decide
    have hs := Int.mul_le_mul hym2 hym2 hbase0 (by omega)
    have hbig : (pow2 96 - 2) * (pow2 96 - 2) > pow2 159 := by decide
    have hxprod : x * pow2 64 < pow2 159 := by
      have hp : (0 : Int) < pow2 64 := pow2_pos 64
      have h := Int.mul_lt_mul_of_pos_right hxhi hp
      have heq : pow2 95 * pow2 64 = pow2 159 := by rw [pow2_mul_pow2 95 64]
      rwa [heq] at h
    omega

theorem fprSqrt_compiled_tail_value_eq_model {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let t := fprSqrtT x
    let m := x * pow2 t
    let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
    let r := rsqrtFinal96 m y
    let X := x.toNat
    let R := r.toNat
    let sx0 := X % limbBase
    let sx1 := (X / limbBase) % limbBase
    let sx2 := (X / limbBase ^ 2) % limbBase
    let y0 := R % limbBase
    let y1 := (R / limbBase) % limbBase
    let y2 := (R / limbBase ^ 2) % limbBase
    let sh := fprSqrtShift t
    limbVal (u192ShrRn96Ct
      (row0Of sx0 y0 y1 y2).q0
      (row1Of sx0 sx1 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q1
      (row2Of sx0 sx1 sx2 y0 y1 y2).q2
      (row2Of sx0 sx1 sx2 y0 y1 y2).carry sh) =
      fprSqrtModel x := by
  intro t m y r X R sx0 sx1 sx2 y0 y1 y2 sh
  have htail := fprSqrt_compiled_tail_eq_model hxlo hxhi
  dsimp only at htail ⊢
  rw [htail]
  have hb := fprSqrtModel_bounds hxlo hxhi
  have hmod : Int.toNat (fprSqrtModel x) % limbBase ^ 3 =
      Int.toNat (fprSqrtModel x) := by
    apply Nat.mod_eq_of_lt
    have hB : limbBase ^ 3 = 2 ^ 96 := by decide
    have hcast : ((2 ^ 96 : Nat) : Int) = pow2 96 := by simp [pow2]
    have htmp : fprSqrtModel x < ((2 ^ 96 : Nat) : Int) := by
      rw [hcast]
      exact hb.2
    have hto : Int.toNat (fprSqrtModel x) < 2 ^ 96 :=
      (Int.toNat_lt hb.1).2 htmp
    omega
  rw [splitLow96_value, hmod]
  exact Int.toNat_of_nonneg hb.1


def fprSqrtCompiledModel (x : Int) : Int :=
  let t := fprSqrtT x
  let m := x * pow2 t
  let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
  let r := rsqrtFinal96 m y
  let X := x.toNat
  let R := r.toNat
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let y0 := R % limbBase
  let y1 := (R / limbBase) % limbBase
  let y2 := (R / limbBase ^ 2) % limbBase
  limbVal (u192ShrRn96Ct
    (row0Of sx0 y0 y1 y2).q0
    (row1Of sx0 sx1 y0 y1 y2).q0
    (row2Of sx0 sx1 sx2 y0 y1 y2).q0
    (row2Of sx0 sx1 sx2 y0 y1 y2).q1
    (row2Of sx0 sx1 sx2 y0 y1 y2).q2
    (row2Of sx0 sx1 sx2 y0 y1 y2).carry (fprSqrtShift t))

theorem fprSqrtCompiledModel_eq {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    fprSqrtCompiledModel x = fprSqrtModel x := by
  dsimp [fprSqrtCompiledModel]
  exact fprSqrt_compiled_tail_value_eq_model hxlo hxhi

theorem fprSqrtCompiledModel_satisfies_contract :
    SqrtContract fprSqrtCompiledModel := by
  intro x hxlo hxhi
  have heq := fprSqrtCompiledModel_eq hxlo hxhi
  have hc := fprSqrtModel_satisfies_contract x hxlo hxhi
  dsimp at hc ⊢
  rw [heq]
  exact hc


def bitlen32 (w : Nat) : Nat :=
  if w = 0 then 0 else Nat.log2 w + 1

def fxpBitlen96C (a0 a1 a2 : Nat) : Nat :=
  if a2 ≠ 0 then 64 + bitlen32 a2
  else if a1 ≠ 0 then 32 + bitlen32 a1
  else bitlen32 a0

theorem bitlen32_eq_log2_add_one {w : Nat} (hw : w ≠ 0) :
    bitlen32 w = Nat.log2 w + 1 := by
  dsimp [bitlen32]
  rw [if_neg hw]

theorem fxpBitlen96C_eq_log2_of_top {X : Nat}
    (hXlo : 2 ^ 64 ≤ X) (hXhi : X < 2 ^ 95) :
    fxpBitlen96C (X % limbBase) ((X / limbBase) % limbBase)
        ((X / limbBase ^ 2) % limbBase) = Nat.log2 X + 1 := by
  let a0 := X % limbBase
  let a1 := (X / limbBase) % limbBase
  let a2 := (X / limbBase ^ 2) % limbBase
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by decide
  have ha2eq : a2 = X / 2 ^ 64 := by
    dsimp [a2]
    rw [hB2]
    have hlt : X / 2 ^ 64 < limbBase := by
      apply Nat.div_lt_of_lt_mul (m := X) (n := 2 ^ 64) (k := limbBase)
      have hB : limbBase = 2 ^ 32 := by decide
      rw [hB]
      have hp : 2 ^ 32 * 2 ^ 64 = 2 ^ 96 := by rw [← Nat.pow_add]
      rw [hp]
      omega
    exact Nat.mod_eq_of_lt hlt
  have ha2pos : 0 < a2 := by
    rw [ha2eq]
    exact Nat.div_pos hXlo (by decide : 0 < 2 ^ 64)
  have ha2ne : a2 ≠ 0 := by omega
  have hXne : X ≠ 0 := by omega
  have hmod : X % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt X (by decide : 0 < 2 ^ 64)
  have hdec : 2 ^ 64 * (X / 2 ^ 64) + X % 2 ^ 64 = X :=
    Nat.div_add_mod X (2 ^ 64)
  have ha2split : X = 2 ^ 64 * a2 + X % 2 ^ 64 := by
    rw [ha2eq]
    omega
  let b := Nat.log2 a2
  have hloglow : 2 ^ b ≤ a2 := Nat.log2_self_le ha2ne
  have hloghigh : a2 < 2 ^ (b + 1) :=
    (Nat.log2_lt (n := a2) (k := b + 1) ha2ne).1 (Nat.lt_succ_self b)
  have hpow1 : 2 ^ b * 2 ^ 64 = 2 ^ (b + 64) := by rw [← Nat.pow_add]
  have hpow2 : 2 ^ (b + 1) * 2 ^ 64 = 2 ^ (b + 65) := by
    rw [← Nat.pow_add]
  have hlow : 2 ^ (b + 64) ≤ X := by
    rw [← hpow1]
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 64) hloglow)
      (by omega : a2 * 2 ^ 64 ≤ X)
  have hhigh : X < 2 ^ (b + 65) := by
    rw [← hpow2]
    have h1 : X < (a2 + 1) * 2 ^ 64 := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right (2 ^ 64) (by omega))
  have hlogXlow : b + 64 ≤ Nat.log2 X :=
    (Nat.le_log2 (n := X) (k := b + 64) hXne).2 hlow
  have hlogXhigh : Nat.log2 X < b + 65 :=
    (Nat.log2_lt (n := X) (k := b + 65) hXne).2 hhigh
  dsimp [fxpBitlen96C]
  rw [if_pos ha2ne]
  have hbl : bitlen32 a2 = b + 1 := by
    dsimp [b, bitlen32]
    rw [if_neg ha2ne]
  rw [hbl]
  omega

theorem fxpNormT_eq_fprSqrtT {p : Nat} (hp : p ≤ 95) :
    let t0 := 95 - p
    t0 + t0 % 2 = 2 * ((96 - p) / 2) := by
  intro t0
  have h1 := Nat.div_add_mod t0 2
  have h2 := Nat.div_add_mod (t0 + 1) 2
  have r1 := Nat.mod_two_eq_zero_or_one t0
  have r2 := Nat.mod_two_eq_zero_or_one (t0 + 1)
  have hsub : 96 - p = t0 + 1 := by omega
  rw [hsub]
  omega

theorem fprSqrtNormT_eq {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let X := x.toNat
    let p := fxpBitlen96C (X % limbBase) ((X / limbBase) % limbBase)
        ((X / limbBase ^ 2) % limbBase)
    let t0 := 95 - p
    t0 + t0 % 2 = fprSqrtT x := by
  intro X p t0
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hcast64 : ((2 ^ 64 : Nat) : Int) = pow2 64 := by simp [pow2]
  have hcast95 : ((2 ^ 95 : Nat) : Int) = pow2 95 := by simp [pow2]
  have hXlo : 2 ^ 64 ≤ X := by
    have htmp : ((2 ^ 64 : Nat) : Int) ≤ x := by rwa [hcast64]
    exact (Int.le_toNat (n := 2 ^ 64) hx0).2 htmp
  have hXhi : X < 2 ^ 95 := by
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by rwa [hcast95]
    exact (Int.toNat_lt hx0).2 htmp
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by decide
  have hX96 : X < limbBase ^ 3 := by omega
  have hp_eq : p = Nat.log2 X + 1 := by
    dsimp [p]
    exact fxpBitlen96C_eq_log2_of_top hXlo hXhi
  have hp_le : p ≤ 95 := by
    rw [hp_eq]
    have hlog : Nat.log2 X < 95 :=
      (Nat.log2_lt (n := X) (k := 95) (by omega : X ≠ 0)).2 hXhi
    omega
  have hnorm := fxpNormT_eq_fprSqrtT (p := p) hp_le
  dsimp [t0]
  rw [hnorm]
  dsimp [fprSqrtT]
  rw [hp_eq]

def fxpShl96Lt96C (a0 a1 a2 n : Nat) : List Nat :=
  let bsh := n % 32
  let w0 := cShl a0 bsh
  let w1 := cOr (cShl a1 bsh) (cShr (cShr a0 1) (31 - bsh))
  let w2 := cOr (cShl a2 bsh) (cShr (cShr a1 1) (31 - bsh))
  let m1 := cNeg (cAnd (cShr n 5) 1)
  let w2a := cXor w2 (cAnd (cXor w2 w1) m1)
  let w1a := cXor w1 (cAnd (cXor w1 w0) m1)
  let w0a := cAnd w0 (cNot m1)
  let m2 := cNeg (cAnd (cShr n 6) 1)
  let w2b := cXor w2a (cAnd (cXor w2a w0a) m2)
  let w1b := cAnd w1a (cNot m2)
  let w0b := cAnd w0a (cNot m2)
  [w0b, w1b, w2b]

theorem fxpShl96Lt96C_eq_lt32 {a0 a1 a2 n : Nat}
    (ha0 : a0 < u32Mod) (ha1 : a1 < u32Mod) (ha2 : a2 < u32Mod)
    (hn : n < 32) :
    fxpShl96Lt96C a0 a1 a2 n =
      [cShl a0 n,
        cOr (cShl a1 n) (cShr (cShr a0 1) (31 - n)),
        cOr (cShl a2 n) (cShr (cShr a1 1) (31 - n))] := by
  have hn32 : n % 32 = n := Nat.mod_eq_of_lt hn
  have hn5 : cShr n 5 = 0 := by
    rw [cShr_eq]
    exact Nat.div_eq_of_lt (by omega : n < 2 ^ 5)
  have hn6 : cShr n 6 = 0 := by
    rw [cShr_eq]
    exact Nat.div_eq_of_lt (by omega : n < 2 ^ 6)
  have hm1 : cNeg (cAnd (cShr n 5) 1) = 0 := by
    rw [hn5]
    decide
  have hm2 : cNeg (cAnd (cShr n 6) 1) = 0 := by
    rw [hn6]
    decide
  have hnot0 : cNot 0 = u32All := by
    decide
  have hw0lt : cShl a0 n < u32Mod := by
    dsimp [cShl]
    exact Nat.mod_lt _ (by decide : 0 < u32Mod)
  have hw1lt : cOr (cShl a1 n) (cShr (cShr a0 1) (31 - n)) < u32Mod := by
    apply cOr_lt
    · dsimp [cShl]
      exact Nat.mod_lt _ (by decide : 0 < u32Mod)
    · rw [cShr_eq, cShr_eq]
      have h1 : a0 / 2 ^ 1 / 2 ^ (31 - n) = a0 / 2 ^ (32 - n) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have hsub : 1 + (31 - n) = 32 - n := by omega
        rw [hsub]
      rw [h1]
      have hle : a0 / 2 ^ (32 - n) ≤ a0 := Nat.div_le_self _ _
      omega
  have hw2lt : cOr (cShl a2 n) (cShr (cShr a1 1) (31 - n)) < u32Mod := by
    apply cOr_lt
    · dsimp [cShl]
      exact Nat.mod_lt _ (by decide : 0 < u32Mod)
    · rw [cShr_eq, cShr_eq]
      have h1 : a1 / 2 ^ 1 / 2 ^ (31 - n) = a1 / 2 ^ (32 - n) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have hsub : 1 + (31 - n) = 32 - n := by omega
        rw [hsub]
      rw [h1]
      have hle : a1 / 2 ^ (32 - n) ≤ a1 := Nat.div_le_self _ _
      omega
  dsimp [fxpShl96Lt96C]
  rw [hn32, hm1, hm2, hnot0]
  simp only [cAnd_zero, cXor, Nat.xor_zero]
  rw [cAnd_all_right _ hw0lt, cAnd_all_right _ hw0lt,
      cAnd_all_right _ hw1lt]

theorem cShl_eq_pow_mul_mod (a n : Nat) (hn : n < 32) :
    cShl a n = 2 ^ n * (a % 2 ^ (32 - n)) := by
  let H := 2 ^ n
  let K := 2 ^ (32 - n)
  let B := 2 ^ 32
  have hHK : H * K = B := by
    dsimp [H, K, B]
    rw [← Nat.pow_add]
    have hsum : n + (32 - n) = 32 := by omega
    rw [hsum]
  have hKH : K * H = B := by rw [Nat.mul_comm, hHK]
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hKpos : 0 < K := Nat.pow_pos (by decide : 0 < 2)
  have hBpos : 0 < B := Nat.pow_pos (by decide : 0 < 2)
  have hdecomp : a = K * (a / K) + a % K := (Nat.div_add_mod a K).symm
  have hmul : a * H = B * (a / K) + (a % K) * H := by
    calc
      a * H = (K * (a / K) + a % K) * H := congrArg (fun t => t * H) hdecomp
      _ = K * (a / K) * H + (a % K) * H := Nat.add_mul _ _ _
      _ = (K * H) * (a / K) + (a % K) * H := by ac_rfl
      _ = B * (a / K) + (a % K) * H := by rw [hKH]
  have hrlt : a % K < K := Nat.mod_lt a hKpos
  have hrestlt : (a % K) * H < B := by
    have := Nat.mul_lt_mul_of_pos_right hrlt hHpos
    rw [hKH] at this
    exact this
  have hmod : (a * H) % B = (a % K) * H := by
    rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hrestlt
  have hc : cShl a n = (a * H) % B := by
    dsimp [H, B]
    exact cShl_eq a n
  rw [hc]
  dsimp [H, K, B] at hmod
  rw [hmod]
  rw [Nat.mul_comm]

theorem cShr_cShr_one (x n : Nat) (hn : n < 32) :
    cShr (cShr x 1) (31 - n) = cShr x (32 - n) := by
  rw [cShr_eq, cShr_eq, cShr_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hsub : 1 + (31 - n) = 32 - n := by omega
  rw [hsub]

theorem leftPair_eq (x y n : Nat)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hn : n < 32) :
    cOr (cShl y n) (cShr (cShr x 1) (31 - n)) =
      2 ^ n * (y % 2 ^ (32 - n)) + x / 2 ^ (32 - n) := by
  let H := 2 ^ n
  let K := 2 ^ (32 - n)
  let B := 2 ^ 32
  have hHK : H * K = B := by
    dsimp [H, K, B]
    rw [← Nat.pow_add]
    have hsum : n + (32 - n) = 32 := by omega
    rw [hsum]
  have hKH : K * H = B := by rw [Nat.mul_comm, hHK]
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hKpos : 0 < K := Nat.pow_pos (by decide : 0 < 2)
  have hlow : cShl y n = H * (y % K) := by
    dsimp [H, K]
    exact cShl_eq_pow_mul_mod y n hn
  have hhigh : cShr (cShr x 1) (31 - n) = x / K := by
    rw [cShr_cShr_one x n hn, cShr_eq]
  have hhighlt : x / K < H := by
    rw [Nat.div_lt_iff_lt_mul hKpos]
    rw [hHK]
    exact hx
  have hxsplit : cOr (cShl y n) (cShr (cShr x 1) (31 - n)) =
      cOr (H * (y % K)) (x / K) := by rw [hlow, hhigh]
  rw [hxsplit]
  have hor : H * (y % K) + x / K = H * (y % K) ||| (x / K) :=
    Nat.two_pow_add_eq_or_of_lt (i := n) hhighlt (y % K)
  dsimp [cOr]
  exact hor.symm

theorem fxpShl96Lt96C_formula_lt32 {a0 a1 a2 n : Nat}
    (ha0 : a0 < u32Mod) (ha1 : a1 < u32Mod) (ha2 : a2 < u32Mod)
    (hn : n < 32) :
    fxpShl96Lt96C a0 a1 a2 n =
      [2 ^ n * (a0 % 2 ^ (32 - n)),
        2 ^ n * (a1 % 2 ^ (32 - n)) + a0 / 2 ^ (32 - n),
        2 ^ n * (a2 % 2 ^ (32 - n)) + a1 / 2 ^ (32 - n)] := by
  rw [fxpShl96Lt96C_eq_lt32 ha0 ha1 ha2 hn]
  rw [cShl_eq_pow_mul_mod a0 n hn]
  rw [leftPair_eq a0 a1 n ha0 ha1 hn]
  rw [leftPair_eq a1 a2 n ha1 ha2 hn]

theorem fxpShl96Lt96C_value {X n : Nat}
    (hXlt : X < limbBase ^ 3) (hn : n < 32)
    (hnoover : X * 2 ^ n < limbBase ^ 3) :
    limbVal (fxpShl96Lt96C (X % limbBase) ((X / limbBase) % limbBase)
        ((X / limbBase ^ 2) % limbBase) n) = X * 2 ^ n := by
  let B := limbBase
  let H := 2 ^ n
  let K := 2 ^ (32 - n)
  let a0 := X % B
  let a1 := (X / B) % B
  let a2 := (X / B ^ 2) % B
  have hHK : H * K = B := by
    dsimp [H, K, B, limbBase]
    rw [← Nat.pow_add]
    have hsum : n + (32 - n) = 32 := by omega
    rw [hsum]
  have ha0lt : a0 < u32Mod :=
    Nat.mod_lt X (by decide : 0 < u32Mod)
  have ha1lt : a1 < u32Mod :=
    Nat.mod_lt _ (by decide : 0 < u32Mod)
  have ha2lt : a2 < u32Mod :=
    Nat.mod_lt _ (by decide : 0 < u32Mod)
  have hXsplit : a0 + B * a1 + B ^ 2 * a2 = X := by
    have hsum := splitLow96_sum X
    have hval := splitLow96_value X
    have hmod : X % limbBase ^ 3 = X := Nat.mod_eq_of_lt hXlt
    have h1 : a0 + a1 * B + a2 * B ^ 2 = X := by
      have h2 : a0 + a1 * B + a2 * B ^ 2 = limbVal (splitLow96 X) := by
        dsimp [a0, a1, a2, B]
        exact hsum
      rw [h2, hval, hmod]
    calc a0 + B * a1 + B ^ 2 * a2
        = a0 + a1 * B + a2 * B ^ 2 := by
          rw [Nat.mul_comm B a1, Nat.mul_comm (B ^ 2) a2]
      _ = X := h1
  have hnoover' : X * H < B ^ 3 := by
    dsimp [H, B]
    exact hnoover
  have hB2a2le : B ^ 2 * a2 ≤ X := by omega
  have hmul : B ^ 2 * (a2 * H) ≤ X * H := by
    calc B ^ 2 * (a2 * H) = (B ^ 2 * a2) * H := by ac_rfl
      _ ≤ X * H := Nat.mul_le_mul_right H hB2a2le
  have hB3 : B ^ 3 = B ^ 2 * (K * H) := by
    calc B ^ 3 = B ^ 2 * B := by
          rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, Nat.pow_one]
      _ = B ^ 2 * (K * H) := by rw [Nat.mul_comm K H, hHK]
  have ha2ltK : a2 < K := by
    have hlt1 : B ^ 2 * (a2 * H) < B ^ 2 * (K * H) := by
      rw [← hB3]
      exact Nat.lt_of_le_of_lt hmul hnoover'
    have hlt2 : a2 * H < K * H := Nat.lt_of_mul_lt_mul_left hlt1
    exact Nat.lt_of_mul_lt_mul_right hlt2
  have hr2eq : a2 % K = a2 := Nat.mod_eq_of_lt ha2ltK
  have hformula := fxpShl96Lt96C_formula_lt32
    (a0 := a0) (a1 := a1) (a2 := a2) (n := n) ha0lt ha1lt ha2lt hn
  have hfxp : fxpShl96Lt96C (X % limbBase) ((X / limbBase) % limbBase)
      ((X / limbBase ^ 2) % limbBase) n =
      [H * (a0 % K), H * (a1 % K) + a0 / K, H * (a2 % K) + a1 / K] := by
    dsimp [a0, a1, a2, B, H, K] at hformula ⊢
    exact hformula
  rw [hfxp]
  dsimp [limbVal]
  change H * (a0 % K) + B * (H * (a1 % K) + a0 / K + B * (H * (a2 % K) + a1 / K)) = X * H
  let q0 := a0 / K
  let r0 := a0 % K
  let q1 := a1 / K
  let r1 := a1 % K
  let r2 := a2 % K
  have ha0d : K * q0 + r0 = a0 := Nat.div_add_mod a0 K
  have ha1d : K * q1 + r1 = a1 := Nat.div_add_mod a1 K
  have hH0 : H * a0 = B * q0 + H * r0 := by
    calc H * a0 = H * (K * q0 + r0) := by rw [ha0d]
      _ = H * (K * q0) + H * r0 := Nat.mul_add _ _ _
      _ = (H * K) * q0 + H * r0 := by rw [Nat.mul_assoc]
      _ = B * q0 + H * r0 := by rw [hHK]
  have hH1 : H * a1 = B * q1 + H * r1 := by
    calc H * a1 = H * (K * q1 + r1) := by rw [ha1d]
      _ = H * (K * q1) + H * r1 := Nat.mul_add _ _ _
      _ = (H * K) * q1 + H * r1 := by rw [Nat.mul_assoc]
      _ = B * q1 + H * r1 := by rw [hHK]
  have hr2 : r2 = a2 := hr2eq
  change H * r0 + B * (H * r1 + q0 + B * (H * r2 + q1)) = X * H
  have hexp : H * r0 + B * (H * r1 + q0 + B * (H * r2 + q1))
      = (H * r0 + B * q0) + (B * (H * r1) + B * (B * q1)) + B * (B * (H * r2)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [hexp]
  have hg0 : H * r0 + B * q0 = H * a0 := by rw [Nat.add_comm, hH0]
  have hg1 : B * (H * r1) + B * (B * q1) = B * (H * a1) := by
    rw [← Nat.mul_add, Nat.add_comm (H * r1), hH1]
  have hg2 : B * (B * (H * r2)) = B * (B * (H * a2)) := by rw [hr2]
  rw [hg0, hg1, hg2]
  have hstep : H * a0 + B * (H * a1) + B * (B * (H * a2))
      = H * (a0 + B * a1 + B ^ 2 * a2) := by
    calc H * a0 + B * (H * a1) + B * (B * (H * a2))
        = H * a0 + H * (B * a1) + H * (B * (B * a2)) := by
          have e1 : B * (H * a1) = H * (B * a1) := by ac_rfl
          have e2 : B * (B * (H * a2)) = H * (B * (B * a2)) := by ac_rfl
          rw [e1, e2]
      _ = H * (a0 + B * a1 + B * (B * a2)) := by
          rw [← Nat.mul_add, ← Nat.mul_add]
      _ = H * (a0 + B * a1 + B ^ 2 * a2) := by
          rw [Nat.pow_two]
          ac_rfl
  rw [hstep]
  rw [hXsplit, Nat.mul_comm]

end FixedPoint
