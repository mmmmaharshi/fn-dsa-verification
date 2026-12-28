/-
  FixedPoint/TraceCheck.lean

  Executable Safe5 checker and a concrete discharged instance of the
  complete pinned-chain width-equivalence theorem.
-/

import FixedPoint.Chain

namespace FixedPoint

def repIntBool (w : Nat) (x : Int) : Bool :=
  decide (-(pow2 (w - 1)) ≤ x ∧ x < pow2 (w - 1))

def rep5Bool (w : Nat) (s : State5) : Bool :=
  repIntBool w s.c0 && repIntBool w s.c1 && repIntBool w s.c2 &&
    repIntBool w s.c3 && repIntBool w s.c4

def checkSafe5 (w : Nat) (s : State5) : List (State5 → State5) → Bool
  | [] => rep5Bool w s
  | f :: fs => rep5Bool w (f s) && checkSafe5 w (f s) fs

theorem rep5_of_bool {w : Nat} {s : State5} (h : rep5Bool w s = true) :
    Rep5 w s := by
  dsimp [rep5Bool] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  dsimp [repIntBool] at h0 h1 h2 h3 h4
  have p0 : -(pow2 (w - 1)) ≤ s.c0 ∧ s.c0 < pow2 (w - 1) := of_decide_eq_true h0
  have p1 : -(pow2 (w - 1)) ≤ s.c1 ∧ s.c1 < pow2 (w - 1) := of_decide_eq_true h1
  have p2 : -(pow2 (w - 1)) ≤ s.c2 ∧ s.c2 < pow2 (w - 1) := of_decide_eq_true h2
  have p3 : -(pow2 (w - 1)) ≤ s.c3 ∧ s.c3 < pow2 (w - 1) := of_decide_eq_true h3
  have p4 : -(pow2 (w - 1)) ≤ s.c4 ∧ s.c4 < pow2 (w - 1) := of_decide_eq_true h4
  exact ⟨p0, p1, p2, p3, p4⟩

theorem checkSafe5_sound {w : Nat} {s : State5}
    {steps : List (State5 → State5)} (h : checkSafe5 w s steps = true) :
    Safe5 w s steps := by
  induction steps generalizing s with
  | nil =>
      exact Safe5.nil (rep5_of_bool h)
  | cons f fs ih =>
      dsimp [checkSafe5] at h
      rw [Bool.and_eq_true] at h
      exact Safe5.cons (rep5_of_bool h.1) (ih h.2)

/-- A concrete sample state and parameter tuple for a fully discharged chain
    witness.  Values are raw Q64 integers in the certificate domains. -/
def sampleState : State5 :=
  { c0 := pow2 63, c1 := 0, c2 := pow2 63, c3 := 0, c4 := 0 }

def sampleSteps : List (State5 → State5) :=
  completePinnedChainSteps
    (F := pow2 64)
    (x := pow2 64)
    (invSigma := pow2 58)
    (wr := pow2 64) (wi := 0)
    (z0 := 18) (b := false)

theorem sample_check96 : checkSafe5 96 sampleState sampleSteps = true := by
  native_decide

theorem sample_check128 : checkSafe5 128 sampleState sampleSteps = true := by
  native_decide

theorem sample_safe96 : Safe5 96 sampleState sampleSteps :=
  checkSafe5_sound sample_check96

theorem sample_safe128 : Safe5 128 sampleState sampleSteps :=
  checkSafe5_sound sample_check128

/-- Fully discharged concrete instance of the complete pinned-chain theorem. -/
theorem sample_width_independent :
    runWrapped5 96 sampleSteps sampleState =
      runWrapped5 128 sampleSteps sampleState :=
  completePinnedChain_width_independent sample_safe96 sample_safe128


/-- Extreme certificate-range witness: c0/c2 at 2^66, F at the 3500
    gamma_FG budget, divisor at the 768 lower diagonal bound, and
    invSigma = round(2^64/165). -/
def extremeState : State5 :=
  { c0 := pow2 66, c1 := 0, c2 := pow2 66, c3 := 0, c4 := 0 }

def extremeSteps : List (State5 → State5) :=
  completePinnedChainSteps
    (F := 3500 * pow2 64)
    (x := 768 * pow2 64)
    (invSigma := 111798448931573040)
    (wr := pow2 64) (wi := 0)
    (z0 := 18) (b := false)

/-- Negative-lane witness exercising sign handling. -/
def negativeState : State5 :=
  { c0 := -(pow2 63), c1 := 0, c2 := pow2 63, c3 := 0, c4 := 0 }

theorem extreme_check96 : checkSafe5 96 extremeState extremeSteps = true := by
  native_decide

theorem extreme_check128 : checkSafe5 128 extremeState extremeSteps = true := by
  native_decide

theorem extreme_safe96 : Safe5 96 extremeState extremeSteps :=
  checkSafe5_sound extreme_check96

theorem extreme_safe128 : Safe5 128 extremeState extremeSteps :=
  checkSafe5_sound extreme_check128

theorem extreme_width_independent :
    runWrapped5 96 extremeSteps extremeState =
      runWrapped5 128 extremeSteps extremeState :=
  completePinnedChain_width_independent extreme_safe96 extreme_safe128

theorem negative_check96 : checkSafe5 96 negativeState sampleSteps = true := by
  native_decide

theorem negative_check128 : checkSafe5 128 negativeState sampleSteps = true := by
  native_decide

theorem negative_safe96 : Safe5 96 negativeState sampleSteps :=
  checkSafe5_sound negative_check96

theorem negative_safe128 : Safe5 128 negativeState sampleSteps :=
  checkSafe5_sound negative_check128

theorem negative_width_independent :
    runWrapped5 96 sampleSteps negativeState =
      runWrapped5 128 sampleSteps negativeState :=
  completePinnedChain_width_independent negative_safe96 negative_safe128
end FixedPoint
