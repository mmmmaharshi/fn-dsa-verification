/-
  FixedPoint/FipsParametricModels.lean

  FIPS-ready parametric interfaces for the two open model boundaries:

  * Blocker 1 (bit-level rejection predicate): `FipsSamplerSpec` packages
    any concrete predicate on the Table 5 outcomes with positive accepted
    weight.  Termination and geometric tail decay follow once and for all,
    so the final FIPS 206 predicate only has to supply `accepted_pos`.

  * Blocker 3 (keygen model): `FipsKeyGenCheckModel` is the black-box
    output-check model (degree plus NTRU key checks) used by NIST's
    validation approach (ePrint 2026/954).  It is equivalent to
    `FipsKeyGenModel`; no seed-distribution model is required.
-/

import FixedPoint.FipsRejectionWeights
import FixedPoint.NTRUSolveEndToEnd
import FixedPoint.ApproxExpError

namespace FixedPoint

/-! Blocker 1: portable rejection-predicate contract -/

structure FipsSamplerSpec where
  table : List (RejectionCandidate × Nat)
  reject : RejectionCandidate → Bool
  accepted_pos : 0 < acceptedWeight reject table

theorem FipsSamplerSpec_almostSureTermination (S : FipsSamplerSpec) :
    AlmostSureTermination S.reject S.table :=
  rejection_almost_sure_termination S.table S.reject S.accepted_pos

theorem FipsSamplerSpec_tail_tends_to_zero (S : FipsSamplerSpec) :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability S.reject S.table n <
        (1 : Rat) / (k : Rat) :=
  rejectionTail_tends_to_zero S.table S.reject S.accepted_pos

/-- The currently selected full bit-level predicate is an instance of the
    portable contract. -/
def fipsBerExpFullSamplerSpec : FipsSamplerSpec where
  table := fipsBerExpFullTable
  reject := fipsBerExpFullReject
  accepted_pos := fipsBerExpFullTable_accepted_pos

/-! Blocker 3: black-box keygen output-check model -/

def FipsKeyGenAccepted (n : Nat) (f g F G : List Int) : Bool :=
  decide (n = 512 ∨ n = 1024) && checkKeyGenOutput n f g F G

theorem fipsKeyGenAccepted_sound {n : Nat} {f g F G : List Int}
    (h : FipsKeyGenAccepted n f g F G = true) :
    FipsKeyGenModel n f g F G := by
  unfold FipsKeyGenAccepted at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, checkKeyGenOutput_sound h.2⟩

theorem fipsKeyGenAccepted_complete {n : Nat} {f g F G : List Int}
    (H : FipsKeyGenModel n f g F G) :
    FipsKeyGenAccepted n f g F G = true := by
  unfold FipsKeyGenAccepted
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true H.degree, checkKeyGenOutput_complete H.output⟩

structure FipsKeyGenCheckModel (n : Nat) (f g F G : List Int) : Prop where
  degree : n = 512 ∨ n = 1024
  outputCheck : checkKeyGenOutput n f g F G = true

theorem fipsKeyGenCheckModel_iff {n : Nat} {f g F G : List Int} :
    FipsKeyGenCheckModel n f g F G ↔ FipsKeyGenModel n f g F G := by
  constructor
  · intro H
    exact ⟨H.degree, checkKeyGenOutput_sound H.outputCheck⟩
  · intro H
    exact ⟨H.degree, checkKeyGenOutput_complete H.output⟩

theorem fipsKeyGenModel_iff_accepted {n : Nat} {f g F G : List Int} :
    FipsKeyGenModel n f g F G ↔ FipsKeyGenAccepted n f g F G = true :=
  ⟨fipsKeyGenAccepted_complete, fipsKeyGenAccepted_sound⟩

/-! Seed-derived keys are accepted by the black-box check (sample instances). -/

theorem maskSeedKey_fipsKeyGenAccepted_512 (seed : Nat) :
    FipsKeyGenAccepted 512 (maskSeedKey 512 seed).f (maskSeedKey 512 seed).g
      (maskSeedKey 512 seed).F (maskSeedKey 512 seed).G = true :=
  fipsKeyGenAccepted_complete (maskSeedKey_fipsKeyGenModel_512 seed)

theorem shiftSeedKey_fipsKeyGenAccepted_1024 (seed : Nat) :
    FipsKeyGenAccepted 1024 (shiftSeedKey 1024 seed).f (shiftSeedKey 1024 seed).g
      (shiftSeedKey 1024 seed).F (shiftSeedKey 1024 seed).G = true :=
  fipsKeyGenAccepted_complete (shiftSeedKey_fipsKeyGenModel_1024 seed)

end FixedPoint
