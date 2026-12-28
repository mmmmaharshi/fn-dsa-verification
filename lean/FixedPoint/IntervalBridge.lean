/-
  FixedPoint/IntervalBridge.lean

  Formal bridge from certificate interval boxes (lo, hi lanes) to the Rep5
  and Safe5 predicates used by completePinnedChain_width_independent.
-/

import FixedPoint.Chain

namespace FixedPoint

/-- Lane-wise membership in a box [lo, hi] of two State5 endpoints. -/
def InBox (lo hi s : State5) : Prop :=
  lo.c0 ≤ s.c0 ∧ s.c0 ≤ hi.c0 ∧
  lo.c1 ≤ s.c1 ∧ s.c1 ≤ hi.c1 ∧
  lo.c2 ≤ s.c2 ∧ s.c2 ≤ hi.c2 ∧
  lo.c3 ≤ s.c3 ∧ s.c3 ≤ hi.c3 ∧
  lo.c4 ≤ s.c4 ∧ s.c4 ≤ hi.c4

/-- A box is inside signed w-bit range when its low endpoints are at or
    above -2^(w-1) and its high endpoints are below 2^(w-1). -/
def BoxWithin (w : Nat) (lo hi : State5) : Prop :=
  -(pow2 (w - 1)) ≤ lo.c0 ∧ hi.c0 < pow2 (w - 1) ∧
  -(pow2 (w - 1)) ≤ lo.c1 ∧ hi.c1 < pow2 (w - 1) ∧
  -(pow2 (w - 1)) ≤ lo.c2 ∧ hi.c2 < pow2 (w - 1) ∧
  -(pow2 (w - 1)) ≤ lo.c3 ∧ hi.c3 < pow2 (w - 1) ∧
  -(pow2 (w - 1)) ≤ lo.c4 ∧ hi.c4 < pow2 (w - 1)

theorem rep5_of_inBox {w : Nat} {lo hi s : State5}
    (hs : InBox lo hi s) (hb : BoxWithin w lo hi) : Rep5 w s := by
  rcases hs with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  dsimp [Rep5, Representable]
  omega

/-- If a step's output lies in a certificate box that is inside signed w-bit
    range, the Safe5 cons obligation is discharged by bounds alone. -/
theorem Safe5_cons_of_box {w : Nat} {lo hi s : State5}
    {f : State5 → State5} {fs : List (State5 → State5)}
    (hf : InBox lo hi (f s)) (hb : BoxWithin w lo hi)
    (hrest : Safe5 w (f s) fs) : Safe5 w s (f :: fs) :=
  Safe5.cons (rep5_of_inBox hf hb) hrest

/-- A box trace certificate: each step maps any state in the input box into
    the next box, and every box is representable at width w. -/
def BoxTrace (w : Nat) : List (State5 × State5) → List (State5 → State5) → Prop
  | [], [] => True
  | (lo, hi) :: boxes, f :: fs =>
      BoxWithin w lo hi ∧
      (∀ s, InBox lo hi s → ∃ lo' hi', (lo', hi') ∈ boxes ∧ InBox lo' hi' (f s)) ∧
      BoxTrace w boxes fs
  | _, _ => False


/-- One step of the box-transition bridge: if a step maps every state in an
    input box into an output box inside signed w-bit range, then it discharges
    the Safe5 cons obligation for all states in the input box. -/
def BoxStep (lo hi : State5) (f : State5 → State5) (lo' hi' : State5) : Prop :=
  ∀ s : State5, InBox lo hi s → InBox lo' hi' (f s)

theorem Safe5_cons_of_box_step {w : Nat} {lo hi lo' hi' : State5}
    {f : State5 → State5} {s : State5} {fs : List (State5 → State5)}
    (hstep : BoxStep lo hi f lo' hi')
    (hb : BoxWithin w lo' hi')
    (hs : InBox lo hi s)
    (hrest : Safe5 w (f s) fs) : Safe5 w s (f :: fs) :=
  Safe5.cons (rep5_of_inBox (hstep s hs) hb) hrest

/-- Concrete input and output boxes for one SamplerZ step with z0=18, b=false
    (the sampler subtracts 18 from lane c0 and leaves the other lanes). -/
def samplerBoxLo : State5 :=
  { c0 := -100, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def samplerBoxHi : State5 :=
  { c0 := 100, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

def samplerOutLo : State5 :=
  { c0 := -118, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def samplerOutHi : State5 :=
  { c0 := 82, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

theorem samplerStep_box_transition :
    BoxStep samplerBoxLo samplerBoxHi (samplerStep 18 false)
      samplerOutLo samplerOutHi := by
  intro s hs
  dsimp [InBox, samplerBoxLo, samplerBoxHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp [samplerStep, liftScalar, samplerzIntegerOut, baseSamplerSigned,
    samplerOutLo, samplerOutHi, InBox]
  constructor
  · omega
  · constructor
    · omega
    · constructor
      · omega
      · constructor
        · omega
        · constructor
          · omega
          · constructor
            · omega
            · constructor
              · omega
              · constructor
                · omega
                · omega

theorem samplerOutBox_within_96 :
    BoxWithin 96 samplerOutLo samplerOutHi := by
  unfold BoxWithin
  decide

theorem samplerOutBox_within_128 :
    BoxWithin 128 samplerOutLo samplerOutHi := by
  unfold BoxWithin
  decide

/-- The SamplerZ step discharges its Safe5 obligation for every state in the
    concrete input box, at both widths. -/
theorem samplerStep_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox samplerBoxLo samplerBoxHi s)
    (hrest : Safe5 96 (samplerStep 18 false s) fs) :
    Safe5 96 s (samplerStep 18 false :: fs) :=
  Safe5_cons_of_box_step samplerStep_box_transition samplerOutBox_within_96 hs hrest

theorem samplerStep_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox samplerBoxLo samplerBoxHi s)
    (hrest : Safe5 128 (samplerStep 18 false s) fs) :
    Safe5 128 s (samplerStep 18 false :: fs) :=
  Safe5_cons_of_box_step samplerStep_box_transition samplerOutBox_within_128 hs hrest


/-- Floor-division monotonicity: a <= b and d > 0 imply a.fdiv d <= b.fdiv d. -/
theorem fdiv_le_fdiv {a b d : Int} (hd : 0 < d) (h : a ≤ b) :
    a.fdiv d ≤ b.fdiv d := by
  by_cases hcon : a.fdiv d ≤ b.fdiv d
  · exact hcon
  · have hlt : b.fdiv d + 1 ≤ a.fdiv d := by omega
    have hstep : (b.fdiv d + 1) * d ≤ a.fdiv d * d :=
      Int.mul_le_mul_of_nonneg_right hlt (by omega)
    have hb : b < (b.fdiv d + 1) * d := Int.lt_fdiv_add_one_mul_self b hd
    have ha : a.fdiv d * d ≤ a := by
      have hle := Int.mul_fdiv_self_le (x := a) (k := d) hd
      rwa [Int.mul_comm] at hle
    have hfalse : False := by omega
    exact hfalse.elim

theorem divQRaw_mono {x y : Int} (h : x ≤ y) : divQRaw x ≤ divQRaw y := by
  dsimp [divQRaw, roundShift]
  apply fdiv_le_fdiv (pow2_pos 77)
  have hC : (0 : Int) ≤ INV_Q_Q77 := by decide
  have hm := Int.mul_le_mul_of_nonneg_right h hC
  have hadd := Int.add_le_add_right hm (pow2 76)
  exact hadd

/-- Concrete boxes for the first target step `liftScalar divQRaw`. -/
def divQOutLo : State5 :=
  { c0 := divQRaw (-100), c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def divQOutHi : State5 :=
  { c0 := divQRaw 100, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

theorem divQRaw_box_transition :
    BoxStep samplerBoxLo samplerBoxHi (liftScalar divQRaw)
      divQOutLo divQOutHi := by
  intro s hs
  dsimp [InBox, samplerBoxLo, samplerBoxHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp [BoxStep, liftScalar, divQOutLo, divQOutHi, InBox]
  constructor
  · exact divQRaw_mono h0
  · constructor
    · exact divQRaw_mono h1
    · constructor
      · exact h2
      · constructor
        · exact h3
        · constructor
          · exact h4
          · constructor
            · exact h5
            · constructor
              · exact h6
              · constructor
                · exact h7
                · constructor
                  · exact h8
                  · exact h9

theorem divQOutBox_within_96 :
    BoxWithin 96 divQOutLo divQOutHi := by
  unfold BoxWithin divQOutLo divQOutHi
  decide

theorem divQOutBox_within_128 :
    BoxWithin 128 divQOutLo divQOutHi := by
  unfold BoxWithin divQOutLo divQOutHi
  decide

theorem divQRaw_step_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox samplerBoxLo samplerBoxHi s)
    (hrest : Safe5 96 (liftScalar divQRaw s) fs) :
    Safe5 96 s (liftScalar divQRaw :: fs) :=
  Safe5_cons_of_box_step divQRaw_box_transition divQOutBox_within_96 hs hrest

theorem divQRaw_step_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox samplerBoxLo samplerBoxHi s)
    (hrest : Safe5 128 (liftScalar divQRaw s) fs) :
    Safe5 128 s (liftScalar divQRaw :: fs) :=
  Safe5_cons_of_box_step divQRaw_box_transition divQOutBox_within_128 hs hrest

/-- Monotonicity of Q64 multiplication in its first argument for a
    non-negative constant multiplier. -/
theorem mulQ64_mono_const {F : Int} (hF : 0 ≤ F) {x y : Int} (h : x ≤ y) :
    mulQ64 x F ≤ mulQ64 y F := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  apply fdiv_le_fdiv (pow2_pos 64)
  have hm := Int.mul_le_mul_of_nonneg_right h hF
  have hadd := Int.add_le_add_right hm (pow2 (64 - 1))
  exact hadd

/-- A concrete positive F_hat budget and box transition for the second
    scale-first target step multiply-by-F. -/
def targetF : Int := 3500 * pow2 64

def targetOutLo : State5 :=
  { c0 := mulQ64 (divQRaw (-100)) targetF,
    c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def targetOutHi : State5 :=
  { c0 := mulQ64 (divQRaw 100) targetF,
    c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

theorem mulQ64_targetF_box_transition :
    BoxStep divQOutLo divQOutHi
      (liftScalar (fun v => mulQ64 v targetF)) targetOutLo targetOutHi := by
  intro s hs
  dsimp [InBox, divQOutLo, divQOutHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hF : (0 : Int) ≤ targetF := by
    dsimp [targetF]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 3500)
      (by have := pow2_pos 64; omega)
  dsimp [BoxStep, liftScalar, targetOutLo, targetOutHi, InBox]
  constructor
  · exact mulQ64_mono_const hF h0
  · constructor
    · exact mulQ64_mono_const hF h1
    · constructor
      · exact h2
      · constructor
        · exact h3
        · constructor
          · exact h4
          · constructor
            · exact h5
            · constructor
              · exact h6
              · constructor
                · exact h7
                · constructor
                  · exact h8
                  · exact h9

theorem targetOutBox_within_96 :
    BoxWithin 96 targetOutLo targetOutHi := by
  unfold BoxWithin targetOutLo targetOutHi
  decide

theorem targetOutBox_within_128 :
    BoxWithin 128 targetOutLo targetOutHi := by
  unfold BoxWithin targetOutLo targetOutHi
  decide

theorem mulQ64_targetF_step_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox divQOutLo divQOutHi s)
    (hrest : Safe5 96 (liftScalar (fun v => mulQ64 v targetF) s) fs) :
    Safe5 96 s (liftScalar (fun v => mulQ64 v targetF) :: fs) :=
  Safe5_cons_of_box_step mulQ64_targetF_box_transition
    targetOutBox_within_96 hs hrest

theorem mulQ64_targetF_step_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox divQOutLo divQOutHi s)
    (hrest : Safe5 128 (liftScalar (fun v => mulQ64 v targetF) s) fs) :
    Safe5 128 s (liftScalar (fun v => mulQ64 v targetF) :: fs) :=
  Safe5_cons_of_box_step mulQ64_targetF_box_transition
    targetOutBox_within_128 hs hrest

/-- `mulQ64` is monotone in its second argument for a non-negative first
    argument. -/
theorem mulQ64_mono_right {C : Int} (hC : 0 ≤ C) {a b : Int} (h : a ≤ b) :
    mulQ64 C a ≤ mulQ64 C b := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  apply fdiv_le_fdiv (pow2_pos 64)
  have hm := Int.mul_le_mul_of_nonneg_left h hC
  exact Int.add_le_add_right hm (pow2 (64 - 1))

/-- Multiplying by raw Q64 1 (2^64) is the identity on raw integers under
    ties-up rounding. -/
theorem mulQ64_pow2_64 (y : Int) : mulQ64 (pow2 64) y = y := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  have hb : (0 : Int) < pow2 64 := pow2_pos 64
  have hr0 : (0 : Int) ≤ pow2 63 := by have := pow2_pos 63; omega
  have hrle : pow2 63 < pow2 64 := by
    have h2 : pow2 64 = 2 * pow2 63 := by
      have h := pow2_succ_eq 64 (by decide : 1 ≤ 64)
      simpa using h
    omega
  have hiff := (Int.fdiv_fmod_unique (a := y * pow2 64 + pow2 63)
    (b := pow2 64) (r := pow2 63) (q := y) hb).mpr ?_
  · simpa [Int.mul_comm] using hiff.1
  · constructor
    · rw [Int.mul_comm (pow2 64) y, Int.add_comm]
    · constructor
      · exact hr0
      · exact hrle

theorem mulQ64_zero_left_bound (r : Int) :
    mulQ64 0 r = 0 := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  -- floor((0 + 2^63)/2^64) = 0
  have hb : (0 : Int) < pow2 64 := pow2_pos 64
  have hr0 : (0 : Int) ≤ pow2 63 := by have := pow2_pos 63; omega
  have hrle : pow2 63 < pow2 64 := by
    have h2 : pow2 64 = 2 * pow2 63 := by
      have h := pow2_succ_eq 64 (by decide : 1 ≤ 64)
      simpa using h
    omega
  have hiff := (Int.fdiv_fmod_unique (a := pow2 63) (b := pow2 64)
    (r := pow2 63) (q := 0) hb).mpr ?_
  · simpa using hiff.1
  · constructor
    · omega
    · constructor
      · exact hr0
      · exact hrle

theorem mulQ64_pow2_62_twoRaw :
    mulQ 64 (pow2 62) (2 * pow2 64) = pow2 63 := by
  decide

/-- Concrete box transition for the Newton reciprocal step at x = 2^64
    (real x = 1), with input lane c0 in [0, 2^62] (real [0, 1/4]). -/
def recipBoxLo : State5 :=
  { c0 := 0, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def recipBoxHi : State5 :=
  { c0 := pow2 62, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

def recipOutLo : State5 :=
  { c0 := 0, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def recipOutHi : State5 :=
  { c0 := pow2 63, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

theorem newtonRecip_box_transition :
    BoxStep recipBoxLo recipBoxHi
      (liftScalar (newtonRecipStep (pow2 64))) recipOutLo recipOutHi := by
  intro s hs
  dsimp [InBox, recipBoxLo, recipBoxHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hy0 : 0 ≤ s.c0 := h0
  have hyB : s.c0 ≤ pow2 62 := h1
  -- exact reciprocal product and residual interval
  have hxy : mulQ64 (pow2 64) s.c0 = s.c0 := mulQ64_pow2_64 s.c0
  have h64 : pow2 64 = 4 * pow2 62 := by decide
  have h2raw : 2 * pow2 64 = 8 * pow2 62 := by rw [h64]; omega
  have hrlo : 7 * pow2 62 ≤ twoRaw - s.c0 := by
    dsimp [twoRaw]; rw [h2raw]; omega
  have hrhi : twoRaw - s.c0 ≤ 2 * pow2 64 := by
    dsimp [twoRaw]; omega
  have hrnonneg : 0 ≤ twoRaw - s.c0 := by
    have hp : 0 ≤ pow2 62 := by have := pow2_pos 62; omega
    omega
  have hBnonneg : 0 ≤ pow2 62 := by have := pow2_pos 62; omega
  have h7nonneg : 0 ≤ 7 * pow2 62 := by
    have hp : 0 ≤ pow2 62 := by have := pow2_pos 62; omega
    omega
  have h2nonneg : 0 ≤ 2 * pow2 64 := by
    have hp : 0 ≤ pow2 64 := by have := pow2_pos 64; omega
    omega
  have hlower1 : mulQ64 0 (7 * pow2 62) ≤ mulQ64 s.c0 (7 * pow2 62) :=
    mulQ64_mono_const h7nonneg hy0
  have hlower2 : mulQ64 s.c0 (7 * pow2 62) ≤ mulQ64 s.c0 (twoRaw - s.c0) :=
    mulQ64_mono_right hy0 hrlo
  have hupper1 : mulQ64 s.c0 (twoRaw - s.c0) ≤ mulQ64 (pow2 62) (twoRaw - s.c0) :=
    mulQ64_mono_const hrnonneg hyB
  have hupper2 : mulQ64 (pow2 62) (twoRaw - s.c0) ≤ mulQ64 (pow2 62) (2 * pow2 64) :=
    mulQ64_mono_right hBnonneg hrhi
  have hzeroEval : mulQ64 0 (7 * pow2 62) = 0 := mulQ64_zero_left_bound _
  -- rewrite the Newton step into the bounded product
  dsimp [mulQ64] at hxy hlower1 hlower2 hupper1 hupper2 hzeroEval
  dsimp [BoxStep, liftScalar, newtonRecipStep, recipOutLo, recipOutHi, InBox]
  rw [hxy]
  constructor
  · -- lower bound on output c0
    have := Int.le_trans hlower1 hlower2
    rw [hzeroEval] at this
    exact this
  · constructor
    · -- upper bound on output c0
      have := Int.le_trans hupper1 hupper2
      rw [mulQ64_pow2_62_twoRaw] at this
      exact this
    · constructor
      · exact h2
      · constructor
        · exact h3
        · constructor
          · exact h4
          · constructor
            · exact h5
            · constructor
              · exact h6
              · constructor
                · exact h7
                · constructor
                  · exact h8
                  · exact h9

theorem recipOutBox_within_96 :
    BoxWithin 96 recipOutLo recipOutHi := by
  unfold BoxWithin recipOutLo recipOutHi
  decide

theorem recipOutBox_within_128 :
    BoxWithin 128 recipOutLo recipOutHi := by
  unfold BoxWithin recipOutLo recipOutHi
  decide

theorem newtonRecip_step_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox recipBoxLo recipBoxHi s)
    (hrest : Safe5 96 (liftScalar (newtonRecipStep (pow2 64)) s) fs) :
    Safe5 96 s (liftScalar (newtonRecipStep (pow2 64)) :: fs) :=
  Safe5_cons_of_box_step newtonRecip_box_transition
    recipOutBox_within_96 hs hrest

theorem newtonRecip_step_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox recipBoxLo recipBoxHi s)
    (hrest : Safe5 128 (liftScalar (newtonRecipStep (pow2 64)) s) fs) :
    Safe5 128 s (liftScalar (newtonRecipStep (pow2 64)) :: fs) :=
  Safe5_cons_of_box_step newtonRecip_box_transition
    recipOutBox_within_128 hs hrest

theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  dsimp [pow2]
  have hnat : (2 : Nat) ^ a ≤ (2 : Nat) ^ b :=
    Nat.pow_le_pow_right (by decide) h
  exact_mod_cast hnat

theorem pow2_eq_two_mul {j : Nat} (hj : 1 ≤ j) :
    pow2 j = 2 * pow2 (j - 1) := pow2_succ_eq j hj

/-- One Newton square-root step maps y in [2^63, 2^70] to
    [floor(y/2), 2^70] for x in [1, 2^69]. -/
theorem sqrtNewtonStep_subbox {x y : Int}
    (hx1 : 0 ≤ x) (hxU : x ≤ pow2 69)
    (hyL : pow2 63 ≤ y) (hyU : y ≤ pow2 70) :
    y.fdiv 2 ≤ sqrtNewtonStep x y ∧ sqrtNewtonStep x y ≤ pow2 70 := by
  have hypos : 0 < y := by
    have hp := pow2_pos 63
    omega
  have hp64 : 0 ≤ pow2 64 := by have := pow2_pos 64; omega
  have hp70 : 0 < pow2 70 := pow2_pos 70
  have hq_nonneg : 0 ≤ (x * pow2 64).fdiv y :=
    Int.fdiv_nonneg (Int.mul_nonneg (by omega) hp64) (by omega)
  have hq_le_mul : (x * pow2 64).fdiv y * y ≤ x * pow2 64 := by
    have h := Int.mul_fdiv_self_le (x := x * pow2 64) (k := y) hypos
    rwa [Int.mul_comm] at h
  have hnum_le : x * pow2 64 ≤ pow2 69 * pow2 64 :=
    Int.mul_le_mul_of_nonneg_right hxU hp64
  have hq_upper : (x * pow2 64).fdiv y ≤ pow2 70 := by
    by_cases hq : (x * pow2 64).fdiv y ≤ pow2 70
    · exact hq
    · have hqge : pow2 70 + 1 ≤ (x * pow2 64).fdiv y := by omega
      have h1 : (pow2 70 + 1) * y ≤ (x * pow2 64).fdiv y * y :=
        Int.mul_le_mul_of_nonneg_right hqge (by omega)
      have h2 : (pow2 70 + 1) * pow2 63 ≤ (pow2 70 + 1) * y :=
        Int.mul_le_mul_of_nonneg_left hyL (by omega)
      have hnum_lt : pow2 69 * pow2 64 < (pow2 70 + 1) * pow2 63 := by decide
      have hq_le_mul' := hq_le_mul
      omega
  have h_lower : y.fdiv 2 ≤ (y + (x * pow2 64).fdiv y).fdiv 2 := by
    apply fdiv_le_fdiv (by decide : (0 : Int) < 2)
    omega
  have h_upper : (y + (x * pow2 64).fdiv y).fdiv 2 ≤ pow2 70 := by
    have hyq_le : y + (x * pow2 64).fdiv y ≤ pow2 70 + pow2 70 := by omega
    have hmono := fdiv_le_fdiv (by decide : (0 : Int) < 2) hyq_le
    have heval : (pow2 70 + pow2 70).fdiv 2 = pow2 70 := by decide
    rwa [heval] at hmono
  dsimp [sqrtNewtonStep]
  exact ⟨h_lower, h_upper⟩

theorem sqrtNewtonIter_bounds (x : Int) (hx1 : 0 ≤ x) (hxU : x ≤ pow2 69) :
    ∀ k j : Nat, k ≤ 8 → 62 + k ≤ j → j ≤ 70 →
      ∀ y : Int, pow2 j ≤ y → y ≤ pow2 70 →
        pow2 (j - k) ≤ sqrtNewtonIter k x y ∧
          sqrtNewtonIter k x y ≤ pow2 70 := by
  intro k
  induction k with
  | zero =>
      intro j hk hj1 hj2 y hylo hyhi
      dsimp [sqrtNewtonIter]
      exact ⟨by simpa using hylo, hyhi⟩
  | succ k ih =>
      intro j hk hj1 hj2 y hylo hyhi
      have hk8 : k ≤ 8 := by omega
      have hj63 : 63 ≤ j := by omega
      have hy63 : pow2 63 ≤ y := by
        have hpow := pow2_le_pow2 (by omega : 63 ≤ j)
        omega
      have hstep := sqrtNewtonStep_subbox hx1 hxU hy63 hyhi
      have hstepL : pow2 (j - 1) ≤ sqrtNewtonStep x y := by
        have hp : pow2 j = 2 * pow2 (j - 1) :=
          pow2_eq_two_mul (by omega : 1 ≤ j)
        have hmono := fdiv_le_fdiv (by decide : (0 : Int) < 2) hylo
        have hydiv : pow2 (j - 1) ≤ y.fdiv 2 := by
          simpa [hp] using hmono
        omega
      have hstepU : sqrtNewtonStep x y ≤ pow2 70 := hstep.2
      have hj1' : 62 + k ≤ j - 1 := by omega
      have hpred := ih (j - 1) hk8 hj1' (by omega)
        (sqrtNewtonStep x y) hstepL hstepU
      have hsubeq : j - 1 - k = j - (k + 1) := by omega
      dsimp [sqrtNewtonIter]
      constructor
      · rw [← hsubeq]
        exact hpred.1
      · exact hpred.2

theorem sqrtNewtonModel_bounds {x : Int}
    (hx1 : 0 ≤ x) (hxU : x ≤ pow2 69) :
    pow2 62 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  have h := sqrtNewtonIter_bounds x hx1 hxU 8 70 (by decide) (by decide)
    (by decide) (pow2 70) (Int.le_refl _) (Int.le_refl _)
  simpa [sqrtNewtonModel] using h

/-- Symbolic box transition for `liftScalar sqrtNewtonModel` on lane c0 in
    the newtonRecip output box [0, 2^63]. -/
def sqrtBoxLo : State5 := recipOutLo

def sqrtBoxHi : State5 := recipOutHi

def sqrtOutLo : State5 :=
  { c0 := pow2 62, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def sqrtOutHi : State5 :=
  { c0 := pow2 70, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

theorem sqrtNewtonModel_box_transition :
    BoxStep sqrtBoxLo sqrtBoxHi (liftScalar sqrtNewtonModel)
      sqrtOutLo sqrtOutHi := by
  intro s hs
  dsimp [InBox, sqrtBoxLo, sqrtBoxHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hU : s.c0 ≤ pow2 69 := by
    have hp := pow2_le_pow2 (by decide : 63 ≤ 69)
    dsimp [sqrtBoxHi, recipOutHi] at h1
    omega
  have hsqrt := sqrtNewtonModel_bounds h0 hU
  dsimp [BoxStep, liftScalar, sqrtOutLo, sqrtOutHi, InBox]
  constructor
  · exact hsqrt.1
  · constructor
    · exact hsqrt.2
    · constructor
      · exact h2
      · constructor
        · exact h3
        · constructor
          · exact h4
          · constructor
            · exact h5
            · constructor
              · exact h6
              · constructor
                · exact h7
                · constructor
                  · exact h8
                  · exact h9

theorem sqrtOutBox_within_96 :
    BoxWithin 96 sqrtOutLo sqrtOutHi := by
  unfold BoxWithin sqrtOutLo sqrtOutHi
  decide

theorem sqrtOutBox_within_128 :
    BoxWithin 128 sqrtOutLo sqrtOutHi := by
  unfold BoxWithin sqrtOutLo sqrtOutHi
  decide

theorem sqrtNewtonModel_step_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox sqrtBoxLo sqrtBoxHi s)
    (hrest : Safe5 96 (liftScalar sqrtNewtonModel s) fs) :
    Safe5 96 s (liftScalar sqrtNewtonModel :: fs) :=
  Safe5_cons_of_box_step sqrtNewtonModel_box_transition
    sqrtOutBox_within_96 hs hrest

theorem sqrtNewtonModel_step_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox sqrtBoxLo sqrtBoxHi s)
    (hrest : Safe5 128 (liftScalar sqrtNewtonModel s) fs) :
    Safe5 128 s (liftScalar sqrtNewtonModel :: fs) :=
  Safe5_cons_of_box_step sqrtNewtonModel_box_transition
    sqrtOutBox_within_128 hs hrest

/-- Fused leaf inverse-sigma multiplier and its concrete box transition
    from the sqrt output box c0 in [2^62, 2^70]. -/
def invSigmaConst : Int := pow2 58

theorem mulQ64_invSigma_lower :
    mulQ64 (pow2 62) invSigmaConst = pow2 56 := by decide

theorem mulQ64_invSigma_upper :
    mulQ64 (pow2 70) invSigmaConst = pow2 64 := by decide

def invSigmaOutLo : State5 :=
  { c0 := pow2 56, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def invSigmaOutHi : State5 :=
  { c0 := pow2 64, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

theorem invSigma_box_transition :
    BoxStep sqrtOutLo sqrtOutHi
      (liftScalar (fun v => mulQ64 v invSigmaConst))
      invSigmaOutLo invSigmaOutHi := by
  intro s hs
  dsimp [InBox, sqrtOutLo, sqrtOutHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hF : (0 : Int) ≤ invSigmaConst := by
    dsimp [invSigmaConst]
    have := pow2_pos 58
    omega
  dsimp [BoxStep, liftScalar, invSigmaOutLo, invSigmaOutHi, InBox]
  constructor
  · have hlow := mulQ64_mono_const hF h0
    rw [mulQ64_invSigma_lower] at hlow
    exact hlow
  · constructor
    · have hhigh := mulQ64_mono_const hF h1
      rw [mulQ64_invSigma_upper] at hhigh
      exact hhigh
    · constructor
      · exact h2
      · constructor
        · exact h3
        · constructor
          · exact h4
          · constructor
            · exact h5
            · constructor
              · exact h6
              · constructor
                · exact h7
                · constructor
                  · exact h8
                  · exact h9

theorem invSigmaOutBox_within_96 :
    BoxWithin 96 invSigmaOutLo invSigmaOutHi := by
  unfold BoxWithin invSigmaOutLo invSigmaOutHi
  decide

theorem invSigmaOutBox_within_128 :
    BoxWithin 128 invSigmaOutLo invSigmaOutHi := by
  unfold BoxWithin invSigmaOutLo invSigmaOutHi
  decide

theorem invSigma_step_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox sqrtOutLo sqrtOutHi s)
    (hrest : Safe5 96 (liftScalar (fun v => mulQ64 v invSigmaConst) s) fs) :
    Safe5 96 s (liftScalar (fun v => mulQ64 v invSigmaConst) :: fs) :=
  Safe5_cons_of_box_step invSigma_box_transition
    invSigmaOutBox_within_96 hs hrest

theorem invSigma_step_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox sqrtOutLo sqrtOutHi s)
    (hrest : Safe5 128 (liftScalar (fun v => mulQ64 v invSigmaConst) s) fs) :
    Safe5 128 s (liftScalar (fun v => mulQ64 v invSigmaConst) :: fs) :=
  Safe5_cons_of_box_step invSigma_box_transition
    invSigmaOutBox_within_128 hs hrest

/-- Butterfly box transition for the concrete unit twiddle (wr=1, wi=0). -/
theorem cmulRe_unit_twiddle (dr di : Int) :
    cmulRe 64 dr di (pow2 64) 0 = dr := by
  have h := mulQ64_pow2_64 dr
  dsimp [mulQ64, mulQ, roundTiesUp] at h
  dsimp [cmulRe, roundTiesUp]
  simpa [Int.mul_comm, Int.zero_mul] using h

theorem cmulIm_unit_twiddle (dr di : Int) :
    cmulIm 64 dr di (pow2 64) 0 = di := by
  have h := mulQ64_pow2_64 di
  dsimp [mulQ64, mulQ, roundTiesUp] at h
  dsimp [cmulIm, roundTiesUp]
  simpa [Int.mul_comm, Int.zero_mul, Int.zero_add] using h

def butterflyBoxLo : State5 :=
  { c0 := -100, c1 := -100, c2 := -100, c3 := -100, c4 := -100 }

def butterflyBoxHi : State5 :=
  { c0 := 100, c1 := 100, c2 := 100, c3 := 100, c4 := 100 }

def butterflyOutLo : State5 :=
  { c0 := -200, c1 := -200, c2 := -200, c3 := -200, c4 := -100 }

def butterflyOutHi : State5 :=
  { c0 := 200, c1 := 200, c2 := 200, c3 := 200, c4 := 100 }

theorem butterfly_unit_box_transition :
    BoxStep butterflyBoxLo butterflyBoxHi (butterflyStep (pow2 64) 0)
      butterflyOutLo butterflyOutHi := by
  intro s hs
  dsimp [InBox, butterflyBoxLo, butterflyBoxHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw,
    butterflyOutLo, butterflyOutHi, InBox]
  dsimp [cmulTwiddleRe, cmulTwiddleIm]
  rw [cmulRe_unit_twiddle, cmulIm_unit_twiddle]
  constructor
  · omega
  · constructor
    · omega
    · constructor
      · omega
      · constructor
        · omega
        · constructor
          · omega
          · constructor
            · omega
            · constructor
              · omega
              · constructor
                · omega
                · omega

theorem butterflyOutBox_within_96 :
    BoxWithin 96 butterflyOutLo butterflyOutHi := by
  unfold BoxWithin butterflyOutLo butterflyOutHi
  decide

theorem butterflyOutBox_within_128 :
    BoxWithin 128 butterflyOutLo butterflyOutHi := by
  unfold BoxWithin butterflyOutLo butterflyOutHi
  decide

theorem butterfly_unit_step_safe5_96 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox butterflyBoxLo butterflyBoxHi s)
    (hrest : Safe5 96 (butterflyStep (pow2 64) 0 s) fs) :
    Safe5 96 s (butterflyStep (pow2 64) 0 :: fs) :=
  Safe5_cons_of_box_step butterfly_unit_box_transition
    butterflyOutBox_within_96 hs hrest

theorem butterfly_unit_step_safe5_128 {s : State5} {fs : List (State5 → State5)}
    (hs : InBox butterflyBoxLo butterflyBoxHi s)
    (hrest : Safe5 128 (butterflyStep (pow2 64) 0 s) fs) :
    Safe5 128 s (butterflyStep (pow2 64) 0 :: fs) :=
  Safe5_cons_of_box_step butterfly_unit_box_transition
    butterflyOutBox_within_128 hs hrest

/-- Right-hand multiplication by raw Q64 one is the identity. -/
theorem mulQ64_right_pow2_64 (y : Int) : mulQ64 y (pow2 64) = y := by
  have h := mulQ64_pow2_64 y
  dsimp [mulQ64, mulQ, roundTiesUp] at h ⊢
  simpa [Int.mul_comm] using h

/-! ### One continuous chain of boxes for the complete pinned chain -/

def chain0Lo : State5 :=
  { c0 := 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def chain0Hi : State5 :=
  { c0 := 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def chain1Lo : State5 :=
  { c0 := divQRaw 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def chain1Hi : State5 :=
  { c0 := divQRaw 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

theorem chain_divQ_transition :
    BoxStep chain0Lo chain0Hi (liftScalar divQRaw) chain1Lo chain1Hi := by
  intro s hs
  dsimp [InBox, chain0Lo, chain0Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  dsimp [BoxStep, liftScalar, chain1Lo, chain1Hi, InBox]
  constructor
  · exact divQRaw_mono h0
  · constructor
    · exact divQRaw_mono h1
    · constructor
      · omega
      · constructor
        · omega
        · constructor
          · omega
          · constructor
            · omega
            · constructor
              · omega
              · constructor
                · omega
                · omega

theorem chain_mul_one_transition :
    BoxStep chain1Lo chain1Hi (liftScalar (fun v => mulQ64 v (pow2 64)))
      chain1Lo chain1Hi := by
  intro s hs
  dsimp [InBox, chain1Lo, chain1Hi] at hs ⊢
  simpa [liftScalar, mulQ64_right_pow2_64] using hs

def chain3Lo : State5 :=
  { c0 := divQRaw 20000, c1 := 0, c2 := divQRaw 20000,
    c3 := 0, c4 := 0 }

def chain3Hi : State5 :=
  { c0 := divQRaw 40000, c1 := 0, c2 := divQRaw 40000,
    c3 := 0, c4 := 0 }

theorem chain_butterfly_transition :
    BoxStep chain1Lo chain1Hi (butterflyStep (pow2 64) 0)
      chain3Lo chain3Hi := by
  intro s hs
  dsimp [InBox, chain1Lo, chain1Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw,
    chain3Lo, chain3Hi, InBox]
  dsimp [cmulTwiddleRe, cmulTwiddleIm]
  rw [cmulRe_unit_twiddle, cmulIm_unit_twiddle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem chain3_subset_recip :
    ∀ s : State5, InBox chain3Lo chain3Hi s → InBox recipBoxLo recipBoxHi s := by
  intro s hs
  dsimp [InBox, chain3Lo, chain3Hi, recipBoxLo, recipBoxHi] at hs ⊢
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hlow : 0 ≤ divQRaw 20000 := by decide
  have hhigh : divQRaw 40000 ≤ pow2 62 := by decide
  have hhigh100 : divQRaw 40000 ≤ 100 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem chain4_transition :
    BoxStep chain3Lo chain3Hi
      (liftScalar (newtonRecipStep (pow2 64))) recipOutLo recipOutHi := by
  intro s hs
  exact newtonRecip_box_transition s (chain3_subset_recip s hs)

def samplerFinalLo : State5 :=
  { c0 := invSigmaOutLo.c0 - 18, c1 := -100, c2 := -100,
    c3 := -100, c4 := -100 }

def samplerFinalHi : State5 :=
  { c0 := invSigmaOutHi.c0 - 18, c1 := 100, c2 := 100,
    c3 := 100, c4 := 100 }

theorem chain_sampler_transition :
    BoxStep invSigmaOutLo invSigmaOutHi (samplerStep 18 false)
      samplerFinalLo samplerFinalHi := by
  intro s hs
  dsimp [InBox, invSigmaOutLo, invSigmaOutHi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut,
    baseSamplerSigned, samplerFinalLo, samplerFinalHi, invSigmaOutLo,
    invSigmaOutHi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem chain1Box_within_96 : BoxWithin 96 chain1Lo chain1Hi := by
  unfold BoxWithin chain1Lo chain1Hi
  decide

theorem chain3Box_within_96 : BoxWithin 96 chain3Lo chain3Hi := by
  unfold BoxWithin chain3Lo chain3Hi
  decide

theorem samplerFinalBox_within_96 : BoxWithin 96 samplerFinalLo samplerFinalHi := by
  unfold BoxWithin samplerFinalLo samplerFinalHi
  decide

theorem chain1Box_within_128 : BoxWithin 128 chain1Lo chain1Hi := by
  unfold BoxWithin chain1Lo chain1Hi
  decide

theorem chain3Box_within_128 : BoxWithin 128 chain3Lo chain3Hi := by
  unfold BoxWithin chain3Lo chain3Hi
  decide

theorem samplerFinalBox_within_128 : BoxWithin 128 samplerFinalLo samplerFinalHi := by
  unfold BoxWithin samplerFinalLo samplerFinalHi
  decide

theorem chain_box_within_96 :
    BoxWithin 96 chain1Lo chain1Hi ∧ BoxWithin 96 chain3Lo chain3Hi ∧
      BoxWithin 96 recipOutLo recipOutHi ∧ BoxWithin 96 sqrtOutLo sqrtOutHi ∧
      BoxWithin 96 invSigmaOutLo invSigmaOutHi ∧
      BoxWithin 96 samplerFinalLo samplerFinalHi :=
  ⟨chain1Box_within_96, chain3Box_within_96, recipOutBox_within_96,
    sqrtOutBox_within_96, invSigmaOutBox_within_96, samplerFinalBox_within_96⟩

theorem chain_box_within_128 :
    BoxWithin 128 chain1Lo chain1Hi ∧ BoxWithin 128 chain3Lo chain3Hi ∧
      BoxWithin 128 recipOutLo recipOutHi ∧ BoxWithin 128 sqrtOutLo sqrtOutHi ∧
      BoxWithin 128 invSigmaOutLo invSigmaOutHi ∧
      BoxWithin 128 samplerFinalLo samplerFinalHi :=
  ⟨chain1Box_within_128, chain3Box_within_128, recipOutBox_within_128,
    sqrtOutBox_within_128, invSigmaOutBox_within_128, samplerFinalBox_within_128⟩

theorem full_chain_safe5 {w : Nat} {s0 : State5}
    (hs0 : InBox chain0Lo chain0Hi s0)
    (hw1 : BoxWithin w chain1Lo chain1Hi)
    (hw3 : BoxWithin w chain3Lo chain3Hi)
    (hw4 : BoxWithin w recipOutLo recipOutHi)
    (hw5 : BoxWithin w sqrtOutLo sqrtOutHi)
    (hw6 : BoxWithin w invSigmaOutLo invSigmaOutHi)
    (hw7 : BoxWithin w samplerFinalLo samplerFinalHi) :
    Safe5 w s0
      [liftScalar divQRaw,
       liftScalar (fun v => mulQ64 v (pow2 64)),
       butterflyStep (pow2 64) 0,
       liftScalar (newtonRecipStep (pow2 64)),
       liftScalar sqrtNewtonModel,
       liftScalar (fun v => mulQ64 v invSigmaConst),
       samplerStep 18 false] := by
  have hs1 : InBox chain1Lo chain1Hi (liftScalar divQRaw s0) :=
    chain_divQ_transition s0 hs0
  have hs2 : InBox chain1Lo chain1Hi
      (liftScalar (fun v => mulQ64 v (pow2 64)) (liftScalar divQRaw s0)) :=
    chain_mul_one_transition _ hs1
  have hs3 : InBox chain3Lo chain3Hi
      (butterflyStep (pow2 64) 0
        (liftScalar (fun v => mulQ64 v (pow2 64)) (liftScalar divQRaw s0))) :=
    chain_butterfly_transition _ hs2
  have hs4 : InBox recipOutLo recipOutHi
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep (pow2 64) 0
          (liftScalar (fun v => mulQ64 v (pow2 64)) (liftScalar divQRaw s0)))) :=
    chain4_transition _ hs3
  have hs5 : InBox sqrtOutLo sqrtOutHi
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep (pow2 64) 0
            (liftScalar (fun v => mulQ64 v (pow2 64)) (liftScalar divQRaw s0))))) :=
    sqrtNewtonModel_box_transition _ hs4
  have hs6 : InBox invSigmaOutLo invSigmaOutHi
      (liftScalar (fun v => mulQ64 v invSigmaConst)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep (pow2 64) 0
              (liftScalar (fun v => mulQ64 v (pow2 64)) (liftScalar divQRaw s0)))))) :=
    invSigma_box_transition _ hs5
  have hs7 : InBox samplerFinalLo samplerFinalHi
      (samplerStep 18 false
        (liftScalar (fun v => mulQ64 v invSigmaConst)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep (pow2 64) 0
                (liftScalar (fun v => mulQ64 v (pow2 64)) (liftScalar divQRaw s0))))))) :=
    chain_sampler_transition _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v (pow2 64)) x1
  let x3 := butterflyStep (pow2 64) 0 x2
  let x4 := liftScalar (newtonRecipStep (pow2 64)) x3
  let x5 := liftScalar sqrtNewtonModel x4
  let x6 := liftScalar (fun v => mulQ64 v invSigmaConst) x5
  let x7 := samplerStep 18 false x6
  have h1 : Rep5 w x1 := rep5_of_inBox hs1 hw1
  have h3 : Rep5 w x3 := rep5_of_inBox hs3 hw3
  have h4 : Rep5 w x4 := rep5_of_inBox hs4 hw4
  have h5 : Rep5 w x5 := rep5_of_inBox hs5 hw5
  have h6 : Rep5 w x6 := rep5_of_inBox hs6 hw6
  have h7 : Rep5 w x7 := rep5_of_inBox hs7 hw7
  -- x2 is representable because it equals x1 (mul by 1)
  have h2eq : x2 = x1 := by
    dsimp [x2, x1, liftScalar]
    rw [mulQ64_right_pow2_64]
  have h2 : Rep5 w x2 := by rw [h2eq]; exact h1
  have H7 : Safe5 w x7 [] := Safe5.nil h7
  have H6 : Safe5 w x6 [samplerStep 18 false] := Safe5.cons h7 H7
  have H5 : Safe5 w x5 [liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h6 H6
  have H4 : Safe5 w x4 [liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h5 H5
  have H3 : Safe5 w x3 [liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h4 H4
  have H2 : Safe5 w x2 [butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v (pow2 64)),
      butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem full_chain_step_safe5_96 {s0 : State5}
    (hs0 : InBox chain0Lo chain0Hi s0) :
    Safe5 96 s0
      (completePinnedChainSteps (pow2 64) (pow2 64) invSigmaConst (pow2 64) 0 18 false) := by
  have hb := chain_box_within_96
  have h := full_chain_safe5 (w := 96) hs0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2
  simpa [completePinnedChainSteps, invSigmaConst] using h

theorem full_chain_step_safe5_128 {s0 : State5}
    (hs0 : InBox chain0Lo chain0Hi s0) :
    Safe5 128 s0
      (completePinnedChainSteps (pow2 64) (pow2 64) invSigmaConst (pow2 64) 0 18 false) := by
  have hb := chain_box_within_128
  have h := full_chain_safe5 (w := 128) hs0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2
  simpa [completePinnedChainSteps, invSigmaConst] using h

theorem full_chain_box_width_independent {s0 : State5}
    (hs0 : InBox chain0Lo chain0Hi s0) :
    runWrapped5 96
        (completePinnedChainSteps (pow2 64) (pow2 64) invSigmaConst
          (pow2 64) 0 18 false) s0 =
      runWrapped5 128
        (completePinnedChainSteps (pow2 64) (pow2 64) invSigmaConst
          (pow2 64) 0 18 false) s0 :=
  completePinnedChain_width_independent
    (full_chain_step_safe5_96 hs0) (full_chain_step_safe5_128 hs0)
end FixedPoint
