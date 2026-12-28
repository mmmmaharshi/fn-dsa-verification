/-
  FixedPoint/NTRUSolveRevNTT.lean

  Literal `REV10` bit-reversal scatter for twiddle arrays and the fused
  radix-4 butterfly schedule of `mp_NTT` / `mp_iNTT`.

  * `revBits` is the b-bit reversal permutation, with test-bit, bound, and
    involution theorems.  `revArray` scatters a sequence into bit-reversed
    positions and is self-inverse.
  * `fused4Plain` / `fused4Word` model the 4-point block of `mp_NTT`,
    with the word version using `mp_add`, `mp_sub`, `mp_mmul`.
  * `fusedStagePlain` / `fusedStageWord` lift the 4-point map to a full
    fused two-layer stage on `m` blocks of four quarters, and
    `fusedStagePlain_eq_layers` shows it is two radix-2 layers.
-/

import FixedPoint.NTRUSolveTwiddleGen

namespace FixedPoint

-- Bit reversal on `b` bits, built from low bits.
def revBits : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => (x % 2) * 2 ^ b + revBits b (x / 2)

def rev10 (x : Nat) : Nat := revBits 10 x

theorem revBits_lt_two_pow : ∀ (b x : Nat), revBits b x < 2 ^ b := by
  intro b
  induction b with
  | zero =>
      intro x
      simp [revBits]
  | succ b ih =>
      intro x
      have hlow := ih (x / 2)
      have hbit : x % 2 = 0 ∨ x % 2 = 1 := by
        have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
        omega
      rw [revBits]
      rcases hbit with h | h
      · rw [h, Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
        omega
      · rw [h, Nat.one_mul, Nat.pow_succ]
        omega

theorem testBit_div2 (x k : Nat) :
    (x / 2).testBit k = x.testBit (k + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x / 2 / 2 ^ k = x / 2 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
  rw [hdiv]

theorem revBits_testBit {b x j : Nat} (hj : j < b) :
    (revBits b x).testBit j = x.testBit (b - 1 - j) := by
  induction b generalizing x j with
  | zero => omega
  | succ b ih =>
      have hlow := revBits_lt_two_pow b (x / 2)
      have hcomm : (x % 2) * 2 ^ b + revBits b (x / 2) =
          2 ^ b * (x % 2) + revBits b (x / 2) := by
        rw [Nat.mul_comm]
      rw [revBits, hcomm]
      rw [Nat.testBit_two_pow_mul_add (x % 2) hlow j]
      by_cases hlt : j < b
      · rw [if_pos hlt]
        rw [ih (x := x / 2) (j := j) hlt]
        rw [testBit_div2 x (b - 1 - j)]
        have hexp : b - 1 - j + 1 = b + 1 - 1 - j := by omega
        rw [hexp]
      · have hjeq : j = b := by omega
        subst j
        rw [if_neg (by omega)]
        have hexp : b + 1 - 1 - b = 0 := by omega
        rw [hexp, Nat.sub_self, Nat.testBit_zero, Nat.testBit_zero]
        have hmod : (x % 2) % 2 = x % 2 := Nat.mod_eq_of_lt (Nat.mod_lt x (by decide))
        rw [hmod]

theorem revBits_involutive {b x : Nat} (hx : x < 2 ^ b) :
    revBits b (revBits b x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < b
  · rw [revBits_testBit hj]
    have hj2 : b - 1 - j < b := by omega
    rw [revBits_testBit hj2]
    have hexp : b - 1 - (b - 1 - j) = j := by omega
    rw [hexp]
  · have hle : b ≤ j := by omega
    have hL : (revBits b (revBits b x)).testBit j = false := by
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (revBits_lt_two_pow b (revBits b x))
          (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hR : x.testBit j = false := by
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    rw [hL, hR]

theorem revBits_involutive_fin {b : Nat} (i : Fin (2 ^ b)) :
    revBits b (revBits b i.val) = i.val :=
  revBits_involutive i.isLt

-- Array view of the `gm`/`igm` buffers after the `REV10` scatter.
def revArray {b : Nat} (seq : Fin (2 ^ b) → Int) : Fin (2 ^ b) → Int :=
  fun j => seq ⟨revBits b j.val, revBits_lt_two_pow b j.val⟩

theorem revArray_involutive {b : Nat} (seq : Fin (2 ^ b) → Int) :
    revArray (revArray seq) = seq := by
  funext j
  unfold revArray
  congr 1
  apply Fin.ext
  exact revBits_involutive_fin j

theorem revArray_write {b : Nat} (seq : Fin (2 ^ b) → Int) (i : Fin (2 ^ b)) :
    revArray seq ⟨revBits b i.val, revBits_lt_two_pow b i.val⟩ = seq i := by
  unfold revArray
  congr 1
  apply Fin.ext
  exact revBits_involutive i.isLt

-- Fused 4-point butterfly from the inner body of `mp_NTT`.
structure Quad where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int

def fused4Plain (w w0 w1 x0 x1 x2 x3 : Int) : Quad :=
  let a0 := x0 + w * x2
  let a2 := x0 - w * x2
  let a1 := x1 + w * x3
  let a3 := x1 - w * x3
  { q0 := a0 + w0 * a1
    q1 := a0 - w0 * a1
    q2 := a2 + w1 * a3
    q3 := a2 - w1 * a3 }

def fused4Word (p p0i s s0 s1 x0 x1 x2 x3 : Int) : Quad :=
  let a := wordBflyForward p p0i s x0 x2
  let b := wordBflyForward p p0i s x1 x3
  let c := wordBflyForward p p0i s0 a.1 b.1
  let d := wordBflyForward p p0i s1 a.2 b.2
  { q0 := c.1
    q1 := c.2
    q2 := d.1
    q3 := d.2 }

theorem dvd_neg_sub {p x y : Int} (h : p ∣ y - x) : p ∣ x - y := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  grind

theorem dvd_sub_trans {p x y z : Int}
    (h1 : p ∣ x - y) (h2 : p ∣ y - z) : p ∣ x - z := by
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  grind

theorem dvd_lin_add {p A a B b w : Int}
    (hA : p ∣ A - a) (hB : p ∣ B - b) :
    p ∣ (A + w * B) - (a + w * b) := by
  rcases hA with ⟨x, hx⟩
  rcases hB with ⟨y, hy⟩
  refine ⟨x + w * y, ?_⟩
  grind

theorem dvd_lin_sub {p A a B b w : Int}
    (hA : p ∣ A - a) (hB : p ∣ B - b) :
    p ∣ (A - w * B) - (a - w * b) := by
  rcases hA with ⟨x, hx⟩
  rcases hB with ⟨y, hy⟩
  refine ⟨x - w * y, ?_⟩
  grind

theorem fused4Word_cong {p p0i s s0 s1 w w0 w1 x0 x1 x2 x3 : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : p ∣ R32 * w - s)
    (hw0 : p ∣ R32 * w0 - s0)
    (hw1 : p ∣ R32 * w1 - s1) :
    let W := fused4Word p p0i s s0 s1 x0 x1 x2 x3
    let P := fused4Plain w w0 w1 x0 x1 x2 x3
    p ∣ W.q0 - P.q0 ∧ p ∣ W.q1 - P.q1 ∧
      p ∣ W.q2 - P.q2 ∧ p ∣ W.q3 - P.q3 := by
  unfold fused4Word fused4Plain
  dsimp only
  have hA0 := (wordBflyForward_cong (a := x0) (b := x2)
    hp0 hpodd hp0i hw).1
  have hA2 := (wordBflyForward_cong (a := x0) (b := x2)
    hp0 hpodd hp0i hw).2
  have hA1 := (wordBflyForward_cong (a := x1) (b := x3)
    hp0 hpodd hp0i hw).1
  have hA3 := (wordBflyForward_cong (a := x1) (b := x3)
    hp0 hpodd hp0i hw).2
  have hB0 := (wordBflyForward_cong
    (a := (wordBflyForward p p0i s x0 x2).1)
    (b := (wordBflyForward p p0i s x1 x3).1)
    hp0 hpodd hp0i hw0).1
  have hB1 := (wordBflyForward_cong
    (a := (wordBflyForward p p0i s x0 x2).1)
    (b := (wordBflyForward p p0i s x1 x3).1)
    hp0 hpodd hp0i hw0).2
  have hB2 := (wordBflyForward_cong
    (a := (wordBflyForward p p0i s x0 x2).2)
    (b := (wordBflyForward p p0i s x1 x3).2)
    hp0 hpodd hp0i hw1).1
  have hB3 := (wordBflyForward_cong
    (a := (wordBflyForward p p0i s x0 x2).2)
    (b := (wordBflyForward p p0i s x1 x3).2)
    hp0 hpodd hp0i hw1).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_sub_trans (dvd_neg_sub hB0)
      (dvd_neg_sub (dvd_lin_add (w := w0) hA0 hA1))
  · exact dvd_sub_trans (dvd_neg_sub hB1)
      (dvd_neg_sub (dvd_lin_sub (w := w0) hA0 hA1))
  · exact dvd_sub_trans (dvd_neg_sub hB2)
      (dvd_neg_sub (dvd_lin_add (w := w1) hA2 hA3))
  · exact dvd_sub_trans (dvd_neg_sub hB3)
      (dvd_neg_sub (dvd_lin_sub (w := w1) hA2 hA3))

-- A fixed-size array viewed as `m` blocks, each with four quarters of
-- length `qt`.
abbrev B4 (m qt : Nat) := Fin m → Fin 4 → Fin qt → Int

def fusedStagePlain {m qt : Nat}
    (w w0 w1 : Fin m → Int) (a : B4 m qt) : B4 m qt :=
  fun i q j =>
    let x0 := a i (0 : Fin 4) j
    let x1 := a i (1 : Fin 4) j
    let x2 := a i (2 : Fin 4) j
    let x3 := a i (3 : Fin 4) j
    let Y := fused4Plain (w i) (w0 i) (w1 i) x0 x1 x2 x3
    if q = (0 : Fin 4) then Y.q0
    else if q = (1 : Fin 4) then Y.q1
    else if q = (2 : Fin 4) then Y.q2
    else Y.q3

def fusedStageWord (p p0i : Int) {m qt : Nat}
    (s s0 s1 : Fin m → Int) (a : B4 m qt) : B4 m qt :=
  fun i q j =>
    let x0 := a i (0 : Fin 4) j
    let x1 := a i (1 : Fin 4) j
    let x2 := a i (2 : Fin 4) j
    let x3 := a i (3 : Fin 4) j
    let Y := fused4Word p p0i (s i) (s0 i) (s1 i) x0 x1 x2 x3
    if q = (0 : Fin 4) then Y.q0
    else if q = (1 : Fin 4) then Y.q1
    else if q = (2 : Fin 4) then Y.q2
    else Y.q3

theorem fusedStageWord_cong {p p0i : Int} {m qt : Nat}
    {s s0 s1 w w0 w1 : Fin m → Int} {a : B4 m qt}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : ∀ i, p ∣ R32 * w i - s i)
    (hw0 : ∀ i, p ∣ R32 * w0 i - s0 i)
    (hw1 : ∀ i, p ∣ R32 * w1 i - s1 i) :
    ∀ (i : Fin m) (q : Fin 4) (j : Fin qt),
      p ∣ fusedStageWord p p0i s s0 s1 a i q j -
        fusedStagePlain w w0 w1 a i q j := by
  intro i q j
  unfold fusedStageWord fusedStagePlain
  have h := fused4Word_cong (p := p) (p0i := p0i)
    (s := s i) (s0 := s0 i) (s1 := s1 i)
    (w := w i) (w0 := w0 i) (w1 := w1 i)
    (x0 := a i 0 j) (x1 := a i 1 j)
    (x2 := a i 2 j) (x3 := a i 3 j)
    hp0 hpodd hp0i (hw i) (hw0 i) (hw1 i)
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

def layerA {m qt : Nat} (w : Fin m → Int) (a : B4 m qt) : B4 m qt :=
  fun i q j =>
    let x0 := a i (0 : Fin 4) j
    let x1 := a i (1 : Fin 4) j
    let x2 := a i (2 : Fin 4) j
    let x3 := a i (3 : Fin 4) j
    if q = (0 : Fin 4) then x0 + w i * x2
    else if q = (1 : Fin 4) then x1 + w i * x3
    else if q = (2 : Fin 4) then x0 - w i * x2
    else x1 - w i * x3

def layerB {m qt : Nat} (w0 w1 : Fin m → Int) (a : B4 m qt) : B4 m qt :=
  fun i q j =>
    let y0 := a i (0 : Fin 4) j
    let y1 := a i (1 : Fin 4) j
    let y2 := a i (2 : Fin 4) j
    let y3 := a i (3 : Fin 4) j
    if q = (0 : Fin 4) then y0 + w0 i * y1
    else if q = (1 : Fin 4) then y0 - w0 i * y1
    else if q = (2 : Fin 4) then y2 + w1 i * y3
    else y2 - w1 i * y3

theorem fusedStagePlain_eq_layers {m qt : Nat}
    (w w0 w1 : Fin m → Int) (a : B4 m qt) :
    fusedStagePlain w w0 w1 a = layerB w0 w1 (layerA w a) := by
  funext i q j
  unfold fusedStagePlain layerB layerA fused4Plain
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by
    have := q.isLt; omega
  rcases hq with hq | hq | hq | hq
  · have hq0 : q = (0 : Fin 4) := Fin.ext hq
    simp [hq0]
  · have hq1 : q = (1 : Fin 4) := Fin.ext hq
    simp [hq1]
  · have hq2 : q = (2 : Fin 4) := Fin.ext hq
    simp [hq2]
  · have hq3 : q = (3 : Fin 4) := Fin.ext hq
    simp [hq3]

end FixedPoint
