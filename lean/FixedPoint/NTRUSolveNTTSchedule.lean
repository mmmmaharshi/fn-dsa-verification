/-
  FixedPoint/NTRUSolveNTTSchedule.lean

  Full outer-loop schedule of the compiled forward NTT `mp_NTT` in
  `kgen_mp31.c`.

  An `n = m0 * 4^S` buffer is viewed as `m0` blocks with `S` base-4
  digits.  `Arr m d` carries a block index `Fin m`, the current quarter
  digit `Fin 4`, and `d` remaining offset digits (`DigitIdx d`).  A fused
  radix-4 stage keeps `(m, d)`; `reshapeArr` then combines the old block
  index and old quarter digit into the next block index (`m -> 4*m`,
  `d -> d-1`).  The last stage has `d = 0`.

  `runWord` and `runPlain` apply the full `d+1`-stage fused schedule.
  `run_cong` proves their congruence modulo `p` from the stage-twiddle
  Montgomery relations.  Odd `logn` additionally starts with the literal
  radix-2 half-buffer stage (`oddInitialWord` / `oddInitialPlain`).
-/

import FixedPoint.NTRUSolveRevNTT

namespace FixedPoint

-- A tuple of `d` base-4 digits.
def DigitIdx : Nat → Type
  | 0 => Unit
  | d + 1 => Fin 4 × DigitIdx d

-- Array at a schedule point: block index, current quarter, remaining digits.
abbrev Arr (m d : Nat) := Fin m → Fin 4 → DigitIdx d → Int

-- Array congruence modulo `p`.
def ArrCong (p : Int) {m d : Nat} (a b : Arr m d) : Prop :=
  ∀ (i : Fin m) (q : Fin 4) (r : DigitIdx d), p ∣ a i q r - b i q r

theorem ArrCong.refl (p : Int) {m d : Nat} (a : Arr m d) : ArrCong p a a := by
  intro i q r
  exact ⟨0, by grind⟩

theorem ArrCong.symm {p : Int} {m d : Nat} {a b : Arr m d}
    (h : ArrCong p a b) : ArrCong p b a := by
  intro i q r
  have hi := h i q r
  rcases hi with ⟨k, hk⟩
  exact ⟨-k, by grind⟩

theorem ArrCong.trans {p : Int} {m d : Nat} {a b c : Arr m d}
    (h1 : ArrCong p a b) (h2 : ArrCong p b c) : ArrCong p a c := by
  intro i q r
  rcases h1 i q r with ⟨x, hx⟩
  rcases h2 i q r with ⟨y, hy⟩
  exact ⟨x + y, by grind⟩

-- Fused 4-point stage on `Arr m d`.
def fusedStageArrPlain {m d : Nat}
    (tw : Fin m → Int × Int × Int) (a : Arr m d) : Arr m d :=
  fun i q r =>
    let x0 := a i (0 : Fin 4) r
    let x1 := a i (1 : Fin 4) r
    let x2 := a i (2 : Fin 4) r
    let x3 := a i (3 : Fin 4) r
    let T := tw i
    let Y := fused4Plain T.1 T.2.1 T.2.2 x0 x1 x2 x3
    if q = (0 : Fin 4) then Y.q0
    else if q = (1 : Fin 4) then Y.q1
    else if q = (2 : Fin 4) then Y.q2
    else Y.q3

def fusedStageArrWord (p p0i : Int) {m d : Nat}
    (tw : Fin m → Int × Int × Int) (a : Arr m d) : Arr m d :=
  fun i q r =>
    let x0 := a i (0 : Fin 4) r
    let x1 := a i (1 : Fin 4) r
    let x2 := a i (2 : Fin 4) r
    let x3 := a i (3 : Fin 4) r
    let T := tw i
    let Y := fused4Word p p0i T.1 T.2.1 T.2.2 x0 x1 x2 x3
    if q = (0 : Fin 4) then Y.q0
    else if q = (1 : Fin 4) then Y.q1
    else if q = (2 : Fin 4) then Y.q2
    else Y.q3

theorem fusedStageArrWord_sameInput_cong {p p0i : Int} {m d : Nat}
    {sw sp : Fin m → Int × Int × Int} {a : Arr m d}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (htw : ∀ i, p ∣ R32 * (sp i).1 - (sw i).1 ∧
      p ∣ R32 * (sp i).2.1 - (sw i).2.1 ∧
      p ∣ R32 * (sp i).2.2 - (sw i).2.2) :
    ArrCong p (fusedStageArrWord p p0i sw a) (fusedStageArrPlain sp a) := by
  intro i q r
  unfold fusedStageArrWord fusedStageArrPlain
  have h := fused4Word_cong (p := p) (p0i := p0i)
    (s := (sw i).1) (s0 := (sw i).2.1) (s1 := (sw i).2.2)
    (w := (sp i).1) (w0 := (sp i).2.1) (w1 := (sp i).2.2)
    (x0 := a i (0 : Fin 4) r) (x1 := a i (1 : Fin 4) r)
    (x2 := a i (2 : Fin 4) r) (x3 := a i (3 : Fin 4) r)
    hp0 hpodd hp0i (htw i).1 (htw i).2.1 (htw i).2.2
  dsimp only at h
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by
    have := q.isLt; omega
  rcases hq with hq | hq | hq | hq
  · have hq0 : q = (0 : Fin 4) := Fin.ext hq
    simp [hq0, h.1]
  · have hq1 : q = (1 : Fin 4) := Fin.ext hq
    simp [hq1, h.2.1]
  · have hq2 : q = (2 : Fin 4) := Fin.ext hq
    simp [hq2, h.2.2.1]
  · have hq3 : q = (3 : Fin 4) := Fin.ext hq
    simp [hq3, h.2.2.2]

-- Plain linearity of the fused block in its inputs.
theorem fused4Plain_cong {p w w0 w1 x0 x1 x2 x3 y0 y1 y2 y3 : Int}
    (h0 : p ∣ x0 - y0) (h1 : p ∣ x1 - y1)
    (h2 : p ∣ x2 - y2) (h3 : p ∣ x3 - y3) :
    let X := fused4Plain w w0 w1 x0 x1 x2 x3
    let Y := fused4Plain w w0 w1 y0 y1 y2 y3
    p ∣ X.q0 - Y.q0 ∧ p ∣ X.q1 - Y.q1 ∧
      p ∣ X.q2 - Y.q2 ∧ p ∣ X.q3 - Y.q3 := by
  unfold fused4Plain
  dsimp only
  have hA0 := dvd_lin_add (w := w) h0 h2
  have hA2 := dvd_lin_sub (w := w) h0 h2
  have hA1 := dvd_lin_add (w := w) h1 h3
  have hA3 := dvd_lin_sub (w := w) h1 h3
  have hB0 := dvd_lin_add (w := w0) hA0 hA1
  have hB1 := dvd_lin_sub (w := w0) hA0 hA1
  have hB2 := dvd_lin_add (w := w1) hA2 hA3
  have hB3 := dvd_lin_sub (w := w1) hA2 hA3
  exact ⟨hB0, hB1, hB2, hB3⟩

theorem fusedStageArrPlain_cong {p : Int} {m d : Nat}
    (tw : Fin m → Int × Int × Int) {a b : Arr m d}
    (h : ArrCong p a b) :
    ArrCong p (fusedStageArrPlain tw a) (fusedStageArrPlain tw b) := by
  intro i q r
  unfold fusedStageArrPlain
  have hb := fused4Plain_cong (w := (tw i).1) (w0 := (tw i).2.1)
    (w1 := (tw i).2.2)
    (x0 := a i (0 : Fin 4) r) (x1 := a i (1 : Fin 4) r)
    (x2 := a i (2 : Fin 4) r) (x3 := a i (3 : Fin 4) r)
    (y0 := b i (0 : Fin 4) r) (y1 := b i (1 : Fin 4) r)
    (y2 := b i (2 : Fin 4) r) (y3 := b i (3 : Fin 4) r)
    (h i (0 : Fin 4) r) (h i (1 : Fin 4) r)
    (h i (2 : Fin 4) r) (h i (3 : Fin 4) r)
  dsimp only at hb
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by
    have := q.isLt; omega
  rcases hq with hq | hq | hq | hq
  · have hq0 : q = (0 : Fin 4) := Fin.ext hq
    simp [hq0, hb.1]
  · have hq1 : q = (1 : Fin 4) := Fin.ext hq
    simp [hq1, hb.2.1]
  · have hq2 : q = (2 : Fin 4) := Fin.ext hq
    simp [hq2, hb.2.2.1]
  · have hq3 : q = (3 : Fin 4) := Fin.ext hq
    simp [hq3, hb.2.2.2]

theorem fusedStageArr_cong {p p0i : Int} {m d : Nat}
    {sw sp : Fin m → Int × Int × Int} {a b : Arr m d}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (htw : ∀ i, p ∣ R32 * (sp i).1 - (sw i).1 ∧
      p ∣ R32 * (sp i).2.1 - (sw i).2.1 ∧
      p ∣ R32 * (sp i).2.2 - (sw i).2.2)
    (h : ArrCong p a b) :
    ArrCong p (fusedStageArrWord p p0i sw a) (fusedStageArrPlain sp b) := by
  have h1 := fusedStageArrWord_sameInput_cong (p := p) (p0i := p0i)
    (sw := sw) (sp := sp) (a := a) hp0 hpodd hp0i htw
  have h2 := fusedStageArrPlain_cong (p := p) (tw := sp) h
  exact ArrCong.trans h1 h2

-- Concrete cast helper.
def castArr {m m' d : Nat} (hm : m = m') (a : Arr m d) : Arr m' d :=
  hm ▸ a

theorem castArr_cong {p : Int} {m m' d : Nat} (hm : m = m')
    {a b : Arr m d} (h : ArrCong p a b) :
    ArrCong p (castArr hm a) (castArr hm b) := by
  cases hm
  exact h

-- Reshape: combine the old block index and old quarter digit into the
-- next block index, and drop one remaining digit.  Only division by the
-- constant 4 is needed.
def reshapeArr {m d : Nat} (a : Arr m (d + 1)) : Arr (4 * m) d :=
  fun i' q' r =>
    let oldBlock : Fin m :=
      ⟨i'.val / 4, by
        have hi : i'.val < 4 * m := by
          have h := i'.isLt
          have hcomm : 4 * m = m * 4 := Nat.mul_comm 4 m
          omega
        exact Nat.div_lt_of_lt_mul hi⟩
    let oldQuarter : Fin 4 := ⟨i'.val % 4, Nat.mod_lt _ (by decide)⟩
    a oldBlock oldQuarter (q', r)

theorem reshapeArr_cong {p : Int} {m d : Nat} {a b : Arr m (d + 1)}
    (h : ArrCong p a b) :
    ArrCong p (reshapeArr a) (reshapeArr b) := by
  intro i q r
  exact h _ _ _


theorem mul4_pow4_succ (m d : Nat) :
    (4 * m) * 4 ^ d = m * 4 ^ (d + 1) := by
  rw [Nat.pow_succ]
  calc
    (4 * m) * 4 ^ d = 4 * (m * 4 ^ d) := by rw [Nat.mul_assoc]
    _ = (m * 4 ^ d) * 4 := by rw [Nat.mul_comm 4 (m * 4 ^ d)]
    _ = m * (4 ^ d * 4) := by rw [Nat.mul_assoc]

-- Full fused schedule: `d+1` stages, ending at `d = 0`.
def runPlain (tw : (m d : Nat) → Fin m → Int × Int × Int) :
    (m d : Nat) → Arr m d → Arr (m * 4 ^ d) 0
  | m, 0, a =>
      castArr (by rw [Nat.pow_zero, Nat.mul_one])
        (fusedStageArrPlain (tw m 0) a)
  | m, d + 1, a =>
      let a1 := fusedStageArrPlain (tw m (d + 1)) a
      let a2 := reshapeArr a1
      castArr (mul4_pow4_succ m d) (runPlain tw (4 * m) d a2)

def runWord (p p0i : Int)
    (tw : (m d : Nat) → Fin m → Int × Int × Int) :
    (m d : Nat) → Arr m d → Arr (m * 4 ^ d) 0
  | m, 0, a =>
      castArr (by rw [Nat.pow_zero, Nat.mul_one])
        (fusedStageArrWord p p0i (tw m 0) a)
  | m, d + 1, a =>
      let a1 := fusedStageArrWord p p0i (tw m (d + 1)) a
      let a2 := reshapeArr a1
      castArr (mul4_pow4_succ m d) (runWord p p0i tw (4 * m) d a2)

theorem run_cong {p p0i : Int}
    {sw sp : (m d : Nat) → Fin m → Int × Int × Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (htw : ∀ m d i, p ∣ R32 * (sp m d i).1 - (sw m d i).1 ∧
      p ∣ R32 * (sp m d i).2.1 - (sw m d i).2.1 ∧
      p ∣ R32 * (sp m d i).2.2 - (sw m d i).2.2) :
    ∀ (m d : Nat) (aw ap : Arr m d),
      ArrCong p aw ap →
      ArrCong p (runWord p p0i sw m d aw) (runPlain sp m d ap) := by
  intro m d
  induction d generalizing m with
  | zero =>
      intro aw ap h
      rw [runWord, runPlain]
      exact castArr_cong (by rw [Nat.pow_zero, Nat.mul_one])
        (fusedStageArr_cong hp0 hpodd hp0i (htw m 0) h)
  | succ d ih =>
      intro aw ap h
      have hStage := fusedStageArr_cong (m := m) (d := d + 1)
        (sw := sw m (d + 1)) (sp := sp m (d + 1))
        hp0 hpodd hp0i (htw m (d + 1)) h
      have hReshape := reshapeArr_cong hStage
      have hRec := ih (4 * m) _ _ hReshape
      exact castArr_cong (mul4_pow4_succ m d) hRec


-- Odd-log initial radix-2 stage across the two half-buffers.
def oddInitialPlain (w1 : Int) {d : Nat} (a : Arr 2 d) : Arr 2 d :=
  fun i q r =>
    let x0 := a (0 : Fin 2) q r
    let x1 := a (1 : Fin 2) q r
    if i = (0 : Fin 2) then x0 + w1 * x1 else x0 - w1 * x1

def oddInitialWord (p p0i : Int) (s1 : Int) {d : Nat}
    (a : Arr 2 d) : Arr 2 d :=
  fun i q r =>
    let x0 := a (0 : Fin 2) q r
    let x1 := a (1 : Fin 2) q r
    let Y := wordBflyForward p p0i s1 x0 x1
    if i = (0 : Fin 2) then Y.1 else Y.2

theorem oddInitialPlain_cong {p w1 : Int} {d : Nat} {a b : Arr 2 d}
    (h : ArrCong p a b) :
    ArrCong p (oddInitialPlain w1 a) (oddInitialPlain w1 b) := by
  intro i q r
  unfold oddInitialPlain
  have h0 := h (0 : Fin 2) q r
  have h1 := h (1 : Fin 2) q r
  have hadd := dvd_lin_add (w := w1) h0 h1
  have hsub := dvd_lin_sub (w := w1) h0 h1
  by_cases hi : i = (0 : Fin 2)
  · simp [hi]
    simpa using hadd
  · simp [hi]
    simpa using hsub

theorem oddInitialWord_cong {p p0i w1 s1 : Int} {d : Nat}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hs1 : p ∣ R32 * w1 - s1) (a : Arr 2 d) :
    ArrCong p (oddInitialWord p p0i s1 a) (oddInitialPlain w1 a) := by
  intro i q r
  unfold oddInitialWord oddInitialPlain
  have h := wordBflyForward_cong (a := a (0 : Fin 2) q r)
    (b := a (1 : Fin 2) q r) hp0 hpodd hp0i hs1
  have hi : i.val = 0 ∨ i.val = 1 := by
    have := i.isLt; omega
  rcases hi with hi0 | hi1
  · have hieq : i = (0 : Fin 2) := Fin.ext hi0
    simp only [hieq, if_true]
    simpa using dvd_neg_sub h.1
  · have hieq : i = (1 : Fin 2) := Fin.ext hi1
    simp only [hieq, if_false, if_true]
    simpa using dvd_neg_sub h.2

theorem oddInitial_cong {p p0i w1 s1 : Int} {d : Nat}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hs1 : p ∣ R32 * w1 - s1) {aw ap : Arr 2 d}
    (h : ArrCong p aw ap) :
    ArrCong p (oddInitialWord p p0i s1 aw) (oddInitialPlain w1 ap) := by
  have h1 := oddInitialWord_cong hp0 hpodd hp0i hs1 aw
  have h2 := oddInitialPlain_cong (w1 := w1) h
  exact ArrCong.trans h1 h2

-- Even logn = 2*S: the buffer is one block with S base-4 digits, so
-- `S-1` remaining offset digits and `S` fused stages.
theorem mpNTT_even_cong {p p0i : Int}
    {sw sp : (m d : Nat) → Fin m → Int × Int × Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (htw : ∀ m d i, p ∣ R32 * (sp m d i).1 - (sw m d i).1 ∧
      p ∣ R32 * (sp m d i).2.1 - (sw m d i).2.1 ∧
      p ∣ R32 * (sp m d i).2.2 - (sw m d i).2.2)
    (S : Nat) (hS : 1 ≤ S) (aw ap : Arr 1 (S - 1))
    (h : ArrCong p aw ap) :
    ArrCong p (runWord p p0i sw 1 (S - 1) aw)
      (runPlain sp 1 (S - 1) ap) :=
  run_cong hp0 hpodd hp0i htw 1 (S - 1) aw ap h

-- Odd logn = 2*S+1 with S >= 1: first the half-buffer radix-2 stage,
-- then two blocks with S base-4 digits (`S` fused stages).
theorem mpNTT_odd_cong {p p0i w1 s1 : Int}
    {sw sp : (m d : Nat) → Fin m → Int × Int × Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hs1 : p ∣ R32 * w1 - s1)
    (htw : ∀ m d i, p ∣ R32 * (sp m d i).1 - (sw m d i).1 ∧
      p ∣ R32 * (sp m d i).2.1 - (sw m d i).2.1 ∧
      p ∣ R32 * (sp m d i).2.2 - (sw m d i).2.2)
    (S : Nat) (hS : 1 ≤ S) (aw ap : Arr 2 (S - 1))
    (h : ArrCong p aw ap) :
    ArrCong p
      (runWord p p0i sw 2 (S - 1) (oddInitialWord p p0i s1 aw))
      (runPlain sp 2 (S - 1) (oddInitialPlain w1 ap)) := by
  apply run_cong hp0 hpodd hp0i htw 2 (S - 1)
  exact oddInitial_cong hp0 hpodd hp0i hs1 h

end FixedPoint
