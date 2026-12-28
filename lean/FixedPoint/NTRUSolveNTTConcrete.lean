/-
  FixedPoint/NTRUSolveNTTConcrete.lean

  Connects the schedule in `NTRUSolveNTTSchedule.lean` to the literal flat
  `uint32_t *a` buffer layout and to the concrete `revArray` twiddle
  scatter of `p0TwiddlesForward` / `p0PlainForward`.

  * `flatIdx` / `decodeIdx` implement the flat-buffer isomorphism between
    `Arr m d` and `Fin (m * 4^(d+1)) -> Int`; both round-trip laws are
    proved (`flatIdx_decodeIdx`, `decodeIdx_flatIdx`).
  * `p0ScatteredForward` / `p0ScatteredPlain` are the bit-reversed
    twiddle buffers; `p0Scattered_relation` gives the pointwise Montgomery
    relation from the generated twiddle lists.
  * `nttTwWord` / `nttTwPlain` extract the stage twiddles `gm[i+m]`,
    `gm[2(i+m)]`, `gm[2(i+m)+1]`; `nttTw_relation` proves their
    Montgomery relation.
  * `p0_mpNTT_even_cong` and `p0_mpNTT_odd_cong` instantiate the full
    schedule at `p0` with these concrete twiddles.
-/

import FixedPoint.NTRUSolveNTTSchedule

namespace FixedPoint

def finCast {n m : Nat} (h : n = m) (x : Fin n) : Fin m := h ▸ x

theorem finCast_val {n m : Nat} (h : n = m) (x : Fin n) :
    (finCast h x).val = x.val := by
  cases h
  rfl

-- Recursive base-4 flat index for `Arr m d`: the first pair of digits is
-- peeled from the most significant end, matching `reshapeArr`.
def flatIdx : (d : Nat) → {m : Nat} → Fin m → Fin 4 → DigitIdx d → Nat
  | 0, m, i, q, _ => i.val * 4 + q.val
  | d + 1, m, i, q0, (q1, r) =>
      let i' : Fin (4 * m) :=
        ⟨4 * i.val + q0.val, by
          have hi := i.isLt
          have hq := q0.isLt
          omega⟩
      flatIdx d i' q1 r

theorem flatIdx_lt : ∀ (d : Nat) {m : Nat} (i : Fin m) (q : Fin 4)
    (r : DigitIdx d), flatIdx d i q r < m * 4 ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
      intro m i q r
      have hi := i.isLt
      have hq := q.isLt
      have hk : i.val * 4 + q.val < 4 * m := by omega
      have hpow : m * 4 ^ (0 + 1) = 4 * m := by
        rw [Nat.pow_one, Nat.mul_comm]
      rw [hpow]
      exact hk
  | succ d ih =>
      intro m i q0 p
      rcases p with ⟨q1, r⟩
      have hi := i.isLt
      have hq := q0.isLt
      let i' : Fin (4 * m) := ⟨4 * i.val + q0.val, by omega⟩
      have h := ih (m := 4 * m) i' q1 r
      have hpow : (4 * m) * 4 ^ (d + 1) = m * 4 ^ ((d + 1) + 1) :=
        mul4_pow4_succ m (d + 1)
      rw [← hpow]
      simpa [flatIdx, i'] using h

-- Pure numeric decoder with Fin-4 digits: the first component is the
-- block index at that depth, the second the current quarter digit, and
-- the third the remaining digit tuple.
def decodeNat : (d : Nat) → Nat → Nat × Fin 4 × DigitIdx d
  | 0, x => (x / 4, ⟨x % 4, Nat.mod_lt _ (by decide)⟩, ())
  | d + 1, x =>
      let t := decodeNat d x
      let i' := t.1
      (i' / 4, (⟨i' % 4, Nat.mod_lt _ (by decide)⟩, (t.2.1, t.2.2)))

theorem decodeNat_block_lt : ∀ (d : Nat) {m x : Nat},
    x < m * 4 ^ (d + 1) → (decodeNat d x).1 < m := by
  intro d
  induction d with
  | zero =>
      intro m x hx
      have hx' : x < 4 * m := by
        calc x < m * 4 ^ (0 + 1) := hx
          _ = 4 * m := by rw [Nat.pow_one, Nat.mul_comm]
      exact Nat.div_lt_of_lt_mul hx'
  | succ d ih =>
      intro m x hx
      let t := decodeNat d x
      have hx' : x < (4 * m) * 4 ^ (d + 1) := by
        rw [mul4_pow4_succ m (d + 1)]
        exact hx
      have hile : t.1 < 4 * m := ih hx'
      dsimp [decodeNat, t]
      exact Nat.div_lt_of_lt_mul hile

def decodeIdx : (d : Nat) → {m : Nat} →
    Fin (m * 4 ^ (d + 1)) → Fin m × Fin 4 × DigitIdx d
  | d, m, x =>
      let t := decodeNat d x.val
      (⟨t.1, decodeNat_block_lt d x.isLt⟩, t.2.1, t.2.2)

theorem div4_add_mod (a q : Nat) (hq : q < 4) :
    (4 * a + q) / 4 = a ∧ (4 * a + q) % 4 = q := by
  constructor
  · rw [Nat.mul_add_div (by decide : 0 < 4) a q]
    have hzero : q / 4 = 0 := Nat.div_eq_of_lt hq
    rw [hzero, Nat.add_zero]
  · rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hq

theorem decodeNat_flatIdx : ∀ (d : Nat) {m : Nat} (i : Fin m) (q : Fin 4)
    (r : DigitIdx d),
    decodeNat d (flatIdx d i q r) = (i.val, q, r) := by
  intro d
  induction d with
  | zero =>
      intro m i q r
      rcases r with ⟨⟩
      dsimp [decodeNat, flatIdx]
      have hq := q.isLt
      have h := div4_add_mod i.val q.val hq
      have hdiv : (i.val * 4 + q.val) / 4 = i.val := by
        rw [Nat.mul_comm i.val 4]
        exact h.1
      have hmod : (i.val * 4 + q.val) % 4 = q.val := by
        rw [Nat.mul_comm i.val 4]
        exact h.2
      apply Prod.ext
      · exact hdiv
      · apply Prod.ext
        · exact Fin.ext hmod
        · rfl
  | succ d ih =>
      intro m i q0 p
      rcases p with ⟨q1, r⟩
      have hi := i.isLt
      have hq := q0.isLt
      let i' : Fin (4 * m) := ⟨4 * i.val + q0.val, by omega⟩
      have hrec := ih (m := 4 * m) i' q1 r
      have hval : flatIdx (d + 1) i q0 (q1, r) = flatIdx d i' q1 r := by
        dsimp [flatIdx, i']
      have htot : decodeNat d (flatIdx (d + 1) i q0 (q1, r)) =
          (i'.val, q1, r) :=
        (congrArg (decodeNat d) hval).trans hrec
      let X := flatIdx (d + 1) i q0 (q1, r)
      have ht1 : (decodeNat d X).1 = i'.val :=
        congrArg (fun z : Nat × Fin 4 × DigitIdx d => z.1) htot
      have ht21 : (decodeNat d X).2.1 = q1 :=
        congrArg (fun z : Nat × Fin 4 × DigitIdx d => z.2.1) htot
      have ht22 : (decodeNat d X).2.2 = r :=
        congrArg (fun z : Nat × Fin 4 × DigitIdx d => z.2.2) htot
      have hsplit := div4_add_mod i.val q0.val hq
      have hdiv0 : (decodeNat d X).1 / 4 = i.val := by
        calc (decodeNat d X).1 / 4 = i'.val / 4 := congrArg (fun n => n / 4) ht1
          _ = i.val := by dsimp [i']; exact hsplit.1
      have hmod0 : (decodeNat d X).1 % 4 = q0.val := by
        calc (decodeNat d X).1 % 4 = i'.val % 4 := congrArg (fun n => n % 4) ht1
          _ = q0.val := by dsimp [i']; exact hsplit.2
      dsimp [decodeNat]
      apply Prod.ext
      · exact hdiv0
      · apply Prod.ext
        · exact Fin.ext hmod0
        · apply Prod.ext
          · exact ht21
          · exact ht22

theorem decodeIdx_flatIdx : ∀ (d : Nat) {m : Nat} (i : Fin m) (q : Fin 4)
    (r : DigitIdx d),
    decodeIdx d (m := m) ⟨flatIdx d i q r, flatIdx_lt d i q r⟩ = (i, q, r) := by
  intro d
  induction d with
  | zero =>
      intro m i q r
      rcases r with ⟨⟩
      unfold decodeIdx
      dsimp only
      have h := decodeNat_flatIdx 0 i q ()
      apply Prod.ext
      · exact Fin.ext (congrArg (fun z : Nat × Fin 4 × DigitIdx 0 => z.1) h)
      · apply Prod.ext
        · exact congrArg (fun z : Nat × Fin 4 × DigitIdx 0 => z.2.1) h
        · exact congrArg (fun z : Nat × Fin 4 × DigitIdx 0 => z.2.2) h
  | succ d ih =>
      intro m i q0 p
      rcases p with ⟨q1, r⟩
      unfold decodeIdx
      dsimp only
      have h := decodeNat_flatIdx (d + 1) i q0 (q1, r)
      apply Prod.ext
      · exact Fin.ext (congrArg (fun z : Nat × Fin 4 × DigitIdx (d + 1) => z.1) h)
      · apply Prod.ext
        · exact congrArg (fun z : Nat × Fin 4 × DigitIdx (d + 1) => z.2.1) h
        · exact congrArg (fun z : Nat × Fin 4 × DigitIdx (d + 1) => z.2.2) h

theorem flatIdx_decodeNat : ∀ (d : Nat) {m x : Nat} (hx : x < m * 4 ^ (d + 1)),
    flatIdx d
      ⟨(decodeNat d x).1, decodeNat_block_lt d hx⟩
      (decodeNat d x).2.1
      (decodeNat d x).2.2 = x := by
  intro d
  induction d with
  | zero =>
      intro m x hx
      dsimp [decodeNat, flatIdx]
      have h := Nat.div_add_mod x 4
      rw [Nat.mul_comm (x / 4) 4]
      exact h
  | succ d ih =>
      intro m x hx
      let t := decodeNat d x
      have hx' : x < (4 * m) * 4 ^ (d + 1) := by
        rw [mul4_pow4_succ m (d + 1)]
        exact hx
      have hrec := ih (m := 4 * m) hx'
      have hcomb : 4 * (t.1 / 4) + t.1 % 4 = t.1 :=
        Nat.div_add_mod t.1 4
      have hile : t.1 < 4 * m := decodeNat_block_lt d hx'
      dsimp [decodeNat, flatIdx]
      have hfin : (⟨4 * (t.1 / 4) + t.1 % 4, by omega⟩ : Fin (4 * m)) =
          ⟨t.1, hile⟩ := by
        apply Fin.ext
        exact hcomb
      rw [hfin]
      exact hrec

theorem flatIdx_decodeIdx : ∀ (d : Nat) {m : Nat}
    (x : Fin (m * 4 ^ (d + 1))),
    flatIdx d (decodeIdx d x).1 (decodeIdx d x).2.1 (decodeIdx d x).2.2 = x.val := by
  intro d m x
  unfold decodeIdx
  dsimp only
  exact flatIdx_decodeNat d x.isLt

abbrev FlatArr (m d : Nat) := Fin (m * 4 ^ (d + 1)) → Int

def toArr {m d : Nat} (a : FlatArr m d) : Arr m d :=
  fun i q r => a ⟨flatIdx d i q r, flatIdx_lt d i q r⟩

def fromArr {m d : Nat} (v : Arr m d) : FlatArr m d :=
  fun x =>
    let t := decodeIdx d x
    v t.1 t.2.1 t.2.2

theorem toArr_fromArr {m d : Nat} (v : Arr m d) :
    toArr (fromArr v) = v := by
  funext i q r
  unfold toArr fromArr
  dsimp only
  have h := decodeIdx_flatIdx d i q r
  exact congrArg (fun t : Fin m × Fin 4 × DigitIdx d => v t.1 t.2.1 t.2.2) h

theorem fromArr_toArr {m d : Nat} (a : FlatArr m d) :
    fromArr (toArr a) = a := by
  funext x
  unfold fromArr toArr
  dsimp only
  have hfe : (⟨flatIdx d (decodeIdx d x).1 (decodeIdx d x).2.1
      (decodeIdx d x).2.2, flatIdx_lt d _ _ _⟩ : Fin (m * 4 ^ (d + 1))) = x :=
    Fin.ext (flatIdx_decodeIdx d x)
  rw [hfe]



-- Length of the Montgomery twiddle sequence.
theorem montSeq_length (p p0i step : Int) :
    ∀ (n : Nat) (start : Int), (montSeq p p0i step n start).length = n := by
  intro n
  induction n with
  | zero => intro start; rfl
  | succ n ih =>
      intro start
      simp [montSeq, ih]

theorem p0TwiddlesForward_length (logn : Nat) :
    (p0TwiddlesForward logn).length = 2 ^ logn := by
  unfold p0TwiddlesForward
  exact montSeq_length p0 p0i _ _ _

-- Pointwise projection of `TwiddleMont`.
theorem TwiddleMont_getD {p : Int} {ss ws : List Int}
    (h : TwiddleMont p ss ws) :
    ∀ i, i < ss.length → p ∣ R32 * ws.getD i 0 - ss.getD i 0 := by
  induction h with
  | nil =>
      intro i hi
      simp at hi
  | @cons s w ss ws hw htail ih =>
      intro i hi
      cases i with
      | zero =>
          simpa [List.getD] using hw
      | succ i =>
          simp only [List.length_cons] at hi
          simpa [List.getD] using ih i (by omega)

def listFun {b : Nat} (l : List Int) : Fin (2 ^ b) → Int :=
  fun i => l.getD i.val 0

theorem p0ListFun_relation (logn : Nat) (i : Fin (2 ^ logn)) :
    p0 ∣ R32 * listFun (b := logn) (p0PlainForward logn) i -
      listFun (b := logn) (p0TwiddlesForward logn) i := by
  have h := TwiddleMont_getD (p0TwiddlesForward_mont logn) i.val
    (by rw [p0TwiddlesForward_length]; exact i.isLt)
  simpa [listFun] using h

-- Bit-reversed concrete twiddle buffers.
def p0ScatteredForward (logn : Nat) : Fin (2 ^ logn) → Int :=
  revArray (listFun (b := logn) (p0TwiddlesForward logn))

def p0ScatteredPlain (logn : Nat) : Fin (2 ^ logn) → Int :=
  revArray (listFun (b := logn) (p0PlainForward logn))

theorem p0Scattered_relation (logn : Nat) (j : Fin (2 ^ logn)) :
    p0 ∣ R32 * p0ScatteredPlain logn j - p0ScatteredForward logn j := by
  unfold p0ScatteredPlain p0ScatteredForward revArray
  exact p0ListFun_relation logn
    ⟨revBits logn j.val, revBits_lt_two_pow logn j.val⟩

-- Literal stage twiddle extraction `gm[i+m]`, `gm[2(i+m)]`,
-- `gm[2(i+m)+1]`.  Out-of-range lookups fall back to zero, which keeps
-- the relation total on all parameters.
def scatGet {b : Nat} (scat : Fin (2 ^ b) → Int) (k : Nat) : Int :=
  if h : k < 2 ^ b then scat ⟨k, h⟩ else 0

theorem scatGet_relation (logn : Nat) (k : Nat) :
    p0 ∣ R32 * scatGet (p0ScatteredPlain logn) k -
      scatGet (p0ScatteredForward logn) k := by
  unfold scatGet
  by_cases hk : k < 2 ^ logn
  · simp only [hk, dif_pos]
    exact p0Scattered_relation logn ⟨k, hk⟩
  · simp only [hk, dif_neg, not_false_eq_true]
    exact ⟨0, by grind⟩

def p0TwWord (logn : Nat) (m d : Nat) (i : Fin m) : Int × Int × Int :=
  let base := i.val + m
  (scatGet (p0ScatteredForward logn) base,
   scatGet (p0ScatteredForward logn) (2 * base),
   scatGet (p0ScatteredForward logn) (2 * base + 1))

def p0TwPlain (logn : Nat) (m d : Nat) (i : Fin m) : Int × Int × Int :=
  let base := i.val + m
  (scatGet (p0ScatteredPlain logn) base,
   scatGet (p0ScatteredPlain logn) (2 * base),
   scatGet (p0ScatteredPlain logn) (2 * base + 1))

theorem nttTw_relation (logn : Nat) :
    ∀ m d (i : Fin m),
      p0 ∣ R32 * (p0TwPlain logn m d i).1 - (p0TwWord logn m d i).1 ∧
      p0 ∣ R32 * (p0TwPlain logn m d i).2.1 - (p0TwWord logn m d i).2.1 ∧
      p0 ∣ R32 * (p0TwPlain logn m d i).2.2 - (p0TwWord logn m d i).2.2 := by
  intro m d i
  unfold p0TwPlain p0TwWord
  dsimp only
  exact ⟨scatGet_relation logn _, scatGet_relation logn _,
    scatGet_relation logn _⟩

theorem p0_mpNTT_even_cong (S : Nat) (hS : 1 ≤ S)
    (aw ap : Arr 1 (S - 1)) (h : ArrCong p0 aw ap) :
    ArrCong p0
      (runWord p0 p0i (p0TwWord (2 * S)) 1 (S - 1) aw)
      (runPlain (p0TwPlain (2 * S)) 1 (S - 1) ap) :=
  mpNTT_even_cong p0_pos p0_odd p0_mont (nttTw_relation (2 * S))
    S hS aw ap h

theorem p0_mpNTT_odd_cong (S : Nat) (hS : 1 ≤ S)
    (aw ap : Arr 2 (S - 1)) (h : ArrCong p0 aw ap) :
    let logn := 2 * S + 1
    let w1 := scatGet (p0ScatteredPlain logn) 1
    let s1 := scatGet (p0ScatteredForward logn) 1
    ArrCong p0
      (runWord p0 p0i (p0TwWord logn) 2 (S - 1)
        (oddInitialWord p0 p0i s1 aw))
      (runPlain (p0TwPlain logn) 2 (S - 1)
        (oddInitialPlain w1 ap)) := by
  dsimp only
  have hs1 : p0 ∣ R32 * scatGet (p0ScatteredPlain (2 * S + 1)) 1 -
      scatGet (p0ScatteredForward (2 * S + 1)) 1 :=
    scatGet_relation (2 * S + 1) 1
  exact mpNTT_odd_cong (w1 := scatGet (p0ScatteredPlain (2 * S + 1)) 1)
    (s1 := scatGet (p0ScatteredForward (2 * S + 1)) 1)
    p0_pos p0_odd p0_mont hs1 (nttTw_relation (2 * S + 1))
    S hS aw ap h

-- Flat-buffer versions for the literal `uint32_t *a` layout.
theorem p0_mpNTT_even_flat_cong (S : Nat) (hS : 1 ≤ S)
    (aw ap : FlatArr 1 (S - 1))
    (h : ∀ x, p0 ∣ aw x - ap x) :
    ∀ x : Fin ((1 * 4 ^ (S - 1)) * 4 ^ (0 + 1)), p0 ∣
      fromArr (runWord p0 p0i (p0TwWord (2 * S)) 1 (S - 1) (toArr aw)) x -
      fromArr (runPlain (p0TwPlain (2 * S)) 1 (S - 1) (toArr ap)) x := by
  have hArr : ArrCong p0 (toArr aw) (toArr ap) := by
    intro i q r
    exact h _
  have hout := p0_mpNTT_even_cong S hS (toArr aw) (toArr ap) hArr
  intro x
  have hx := hout (decodeIdx 0 x).1
    (decodeIdx 0 x).2.1 (decodeIdx 0 x).2.2
  simpa [fromArr] using hx

theorem p0_mpNTT_odd_flat_cong (S : Nat) (hS : 1 ≤ S)
    (aw ap : FlatArr 2 (S - 1))
    (h : ∀ x, p0 ∣ aw x - ap x) :
    let logn := 2 * S + 1
    let w1 := scatGet (p0ScatteredPlain logn) 1
    let s1 := scatGet (p0ScatteredForward logn) 1
    ∀ x : Fin ((2 * 4 ^ (S - 1)) * 4 ^ (0 + 1)), p0 ∣
      fromArr (runWord p0 p0i (p0TwWord logn) 2 (S - 1)
        (oddInitialWord p0 p0i s1 (toArr aw))) x -
      fromArr (runPlain (p0TwPlain logn) 2 (S - 1)
        (oddInitialPlain w1 (toArr ap))) x := by
  dsimp only
  let logn := 2 * S + 1
  let w1 := scatGet (p0ScatteredPlain logn) 1
  let s1 := scatGet (p0ScatteredForward logn) 1
  have hArr : ArrCong p0 (toArr aw) (toArr ap) := by
    intro i q r
    exact h _
  have hout := p0_mpNTT_odd_cong S hS (toArr aw) (toArr ap) hArr
  intro x
  have hx := hout (decodeIdx 0 x).1
    (decodeIdx 0 x).2.1 (decodeIdx 0 x).2.2
  simpa [fromArr, w1, s1, logn] using hx

-- Stage-index bounds for valid schedules: all three `gm` lookups used by
-- a stage lie inside the twiddle array.
theorem nttTw_indices_lt {n m d : Nat} (hn : m * 4 ^ (d + 1) = n)
    (i : Fin m) :
    i.val + m < n ∧ 2 * (i.val + m) < n ∧ 2 * (i.val + m) + 1 < n := by
  have hi := i.isLt
  have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hpow : 4 ^ (d + 1) = 4 * 4 ^ d := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 4 ^ d := Nat.pow_pos (by decide)
  have hn' : n = (4 * m) * 4 ^ d := by
    rw [← hn, hpow]
    calc m * (4 * 4 ^ d) = (m * 4) * 4 ^ d := (Nat.mul_assoc m 4 (4 ^ d)).symm
      _ = (4 * m) * 4 ^ d := by rw [Nat.mul_comm m 4]
  have hle1 : 1 ≤ 4 ^ d := Nat.succ_le_of_lt hpos
  have hmul : (4 * m) * 1 ≤ (4 * m) * 4 ^ d :=
    Nat.mul_le_mul_left (4 * m) hle1
  rw [Nat.mul_one] at hmul
  have h4m : 4 * m ≤ n := by rw [hn']; exact hmul
  omega

def StageIndicesLt (logn m : Nat) : Prop :=
  ∀ i : Fin m,
    i.val + m < 2 ^ logn ∧ 2 * (i.val + m) < 2 ^ logn ∧
      2 * (i.val + m) + 1 < 2 ^ logn

def RunStagesInRange (logn : Nat) : (m d : Nat) → Prop
  | m, 0 => StageIndicesLt logn m
  | m, d + 1 => StageIndicesLt logn m ∧ RunStagesInRange logn (4 * m) d

theorem runStagesInRange_of_invariant (logn : Nat) :
    ∀ (m d : Nat), m * 4 ^ (d + 1) = 2 ^ logn →
      RunStagesInRange logn m d := by
  intro m d
  induction d generalizing m with
  | zero =>
      intro h
      dsimp [RunStagesInRange]
      intro i
      exact nttTw_indices_lt h i
  | succ d ih =>
      intro h
      dsimp [RunStagesInRange]
      constructor
      · intro i
        exact nttTw_indices_lt h i
      · apply ih (4 * m)
        rw [mul4_pow4_succ m (d + 1)]
        exact h

theorem four_pow_eq_two_pow (S : Nat) : 4 ^ S = 2 ^ (2 * S) := by
  rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.pow_mul]

theorem two_mul_four_pow_eq_two_pow_odd (S : Nat) :
    2 * 4 ^ S = 2 ^ (2 * S + 1) := by
  rw [four_pow_eq_two_pow, Nat.pow_succ, Nat.mul_comm]

theorem even_stage_invariant {S : Nat} (hS : 1 ≤ S) :
    1 * 4 ^ ((S - 1) + 1) = 2 ^ (2 * S) := by
  have hS' : (S - 1) + 1 = S := by omega
  rw [hS', Nat.one_mul, four_pow_eq_two_pow]

theorem odd_stage_invariant {S : Nat} (hS : 1 ≤ S) :
    2 * 4 ^ ((S - 1) + 1) = 2 ^ (2 * S + 1) := by
  have hS' : (S - 1) + 1 = S := by omega
  rw [hS', two_mul_four_pow_eq_two_pow_odd]

theorem p0_even_stages_in_range (S : Nat) (hS : 1 ≤ S) :
    RunStagesInRange (2 * S) 1 (S - 1) :=
  runStagesInRange_of_invariant (2 * S) 1 (S - 1) (even_stage_invariant hS)

theorem p0_odd_stages_in_range (S : Nat) (hS : 1 ≤ S) :
    RunStagesInRange (2 * S + 1) 2 (S - 1) :=
  runStagesInRange_of_invariant (2 * S + 1) 2 (S - 1) (odd_stage_invariant hS)

-- No zero fallback at a valid stage: all three lookups are direct.
theorem p0TwWord_eq_scattered {logn m d : Nat}
    (hn : m * 4 ^ (d + 1) = 2 ^ logn) (i : Fin m) :
    let b := i.val + m
    let hb := nttTw_indices_lt hn i
    p0TwWord logn m d i =
      (p0ScatteredForward logn ⟨b, hb.1⟩,
       p0ScatteredForward logn ⟨2 * b, hb.2.1⟩,
       p0ScatteredForward logn ⟨2 * b + 1, hb.2.2⟩) := by
  dsimp only
  unfold p0TwWord scatGet
  dsimp only
  have hb := nttTw_indices_lt hn i
  rw [dif_pos hb.1, dif_pos hb.2.1, dif_pos hb.2.2]

theorem p0TwPlain_eq_scattered {logn m d : Nat}
    (hn : m * 4 ^ (d + 1) = 2 ^ logn) (i : Fin m) :
    let b := i.val + m
    let hb := nttTw_indices_lt hn i
    p0TwPlain logn m d i =
      (p0ScatteredPlain logn ⟨b, hb.1⟩,
       p0ScatteredPlain logn ⟨2 * b, hb.2.1⟩,
       p0ScatteredPlain logn ⟨2 * b + 1, hb.2.2⟩) := by
  dsimp only
  unfold p0TwPlain scatGet
  dsimp only
  have hb := nttTw_indices_lt hn i
  rw [dif_pos hb.1, dif_pos hb.2.1, dif_pos hb.2.2]

-- The special `logn = 1` two-point case of `mp_NTT` on a flat buffer.
def ntt1Plain (w a0 a1 : Int) : Int × Int :=
  (a0 + w * a1, a0 - w * a1)

def ntt1Word (p p0i s a0 a1 : Int) : Int × Int :=
  let x1 := mpMmulModel a1 s p p0i
  (mpAddModel a0 x1 p, mpSubModel a0 x1 p)

theorem ntt1Word_cong {p p0i s w a0 a1 : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hs : p ∣ R32 * w - s) :
    p ∣ (ntt1Word p p0i s a0 a1).1 - (ntt1Plain w a0 a1).1 ∧
    p ∣ (ntt1Word p p0i s a0 a1).2 - (ntt1Plain w a0 a1).2 := by
  have h := wordBflyForward_cong (a := a0) (b := a1)
    hp0 hpodd hp0i hs
  dsimp [wordBflyForward, ntt1Word, ntt1Plain] at h
  exact ⟨dvd_neg_sub h.1, dvd_neg_sub h.2⟩

def ntt1FlatPlain (w : Int) (a : Fin 2 → Int) : Fin 2 → Int :=
  fun i =>
    let y := ntt1Plain w (a (0 : Fin 2)) (a (1 : Fin 2))
    if i = (0 : Fin 2) then y.1 else y.2

def ntt1FlatWord (p p0i s : Int) (a : Fin 2 → Int) : Fin 2 → Int :=
  fun i =>
    let y := ntt1Word p p0i s (a (0 : Fin 2)) (a (1 : Fin 2))
    if i = (0 : Fin 2) then y.1 else y.2

theorem p0_mpNTT_log1_cong (aw ap : Fin 2 → Int)
    (h : ∀ j, p0 ∣ aw j - ap j) :
    let w := scatGet (p0ScatteredPlain 1) 1
    let s := scatGet (p0ScatteredForward 1) 1
    ∀ j : Fin 2,
      p0 ∣ ntt1FlatWord p0 p0i s aw j - ntt1FlatPlain w ap j := by
  dsimp only
  let w := scatGet (p0ScatteredPlain 1) 1
  let s := scatGet (p0ScatteredForward 1) 1
  have hs : p0 ∣ R32 * w - s := scatGet_relation 1 1
  have hc := ntt1Word_cong (a0 := aw (0 : Fin 2)) (a1 := aw (1 : Fin 2))
    p0_pos p0_odd p0_mont hs
  have h0 := h (0 : Fin 2)
  have h1 := h (1 : Fin 2)
  have hpAdd := dvd_lin_add (w := w) h0 h1
  have hpSub := dvd_lin_sub (w := w) h0 h1
  intro j
  unfold ntt1FlatWord ntt1FlatPlain
  dsimp only
  have hj : j.val = 0 ∨ j.val = 1 := by
    have := j.isLt; omega
  rcases hj with hj | hj
  · have hjeq : j = (0 : Fin 2) := Fin.ext hj
    simp only [hjeq, if_true]
    exact dvd_sub_trans hc.1 hpAdd
  · have hjeq : j = (1 : Fin 2) := Fin.ext hj
    simp only [hjeq, if_false, if_true]
    exact dvd_sub_trans hc.2 hpSub

end FixedPoint
