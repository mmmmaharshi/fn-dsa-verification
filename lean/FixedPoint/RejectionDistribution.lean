/-
  FixedPoint/RejectionDistribution.lean

  Explicit probabilistic model for repeated FIPS-style rejection trials.
  A finite weighted table with accepted weight `A > 0` and rejected weight
  `R` defines the one-trial rejection probability `R / (R + A)`.  The
  probability that `n` independent trials all reject is `(R/(R+A))^n`,
  represented as a rational `rejectionTailProbability`.  We prove the
  geometric Bernoulli bound and show this tail tends to zero for every
  positive rational threshold.  This formalizes unbounded almost-sure
  termination for independent trials from the weighted table, while the
  table itself remains the finite FIPS-style rejection model.
-/

import FixedPoint.SigningVerifierModel
open FixedPoint

namespace FixedPoint

theorem rat_lt_of_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  rcases h1 with ⟨hab, hnotba⟩
  constructor
  · exact Rat.le_trans hab h2
  · intro hca
    exact hnotba (Rat.le_trans h2 hca)

theorem pow_binomial_lower (R A n : Nat) :
    R ^ (n + 1) + (n + 1) * R ^ n * A ≤ (R + A) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul := Nat.mul_le_mul_right (R + A) ih
      have hpow : (R + A) ^ (n + 1 + 1) = (R + A) ^ (n + 1) * (R + A) :=
        Nat.pow_succ _ _
      rw [hpow]
      have hexp : (R ^ (n + 1) + (n + 1) * R ^ n * A) * (R + A) =
          R ^ (n + 1 + 1) + (n + 1 + 1) * R ^ (n + 1) * A +
            (n + 1) * R ^ n * A * A := by
        rw [Nat.pow_succ R (n + 1)]
        grind
      rw [hexp] at hmul
      have hextra : 0 ≤ (n + 1) * R ^ n * A * A := Nat.zero_le _
      omega

theorem pow_ratio_bound (R A n : Nat) (hn : 1 ≤ n) :
    R ^ n * (R + n * A) ≤ R * (R + A) ^ n := by
  have h := pow_binomial_lower R A (n - 1)
  have h' : R ^ n + n * R ^ (n - 1) * A ≤ (R + A) ^ n := by
    have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa [hidx] using h
  have hm := Nat.mul_le_mul_left R h'
  have hp : R ^ n = R ^ (n - 1) * R := by
    calc
      R ^ n = R ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = R ^ (n - 1) * R := Nat.pow_succ _ _
  have hEq : R * (R ^ n + n * R ^ (n - 1) * A) =
      R ^ n * (R + n * A) := by
    rw [hp]
    grind
  rw [hEq] at hm
  exact hm

theorem pow_ratio_eventually (R A k : Nat) (hA : 0 < A) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → R ^ n * k < (R + A) ^ n := by
  by_cases hR : R = 0
  · refine ⟨1, ?_⟩
    intro n hn
    have hAp : 0 < A ^ n := Nat.pow_pos (a := A) (n := n) hA
    subst hR
    rw [Nat.zero_pow (by omega : 0 < n)]
    simpa [Nat.zero_add] using hAp
  · have hRpos : 0 < R := Nat.pos_of_ne_zero hR
    let N := k * R / A + 1
    refine ⟨N, ?_⟩
    intro n hn
    have hlt : k * R < n * A := by
      dsimp [N] at hn
      have hdiv : k * R / A * A + k * R % A = k * R := by
        have h := Nat.div_add_mod (k * R) A
        rw [Nat.mul_comm A] at h
        exact h
      have hmod : k * R % A < A := Nat.mod_lt _ hA
      have hmul : (k * R / A + 1) * A ≤ n * A :=
        Nat.mul_le_mul_right A hn
      have hstep : (k * R / A + 1) * A = k * R / A * A + A := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hn1 : 1 ≤ n := by
      by_cases hn0 : n = 0
      · subst n
        simp at hlt
      · omega
    have hbound := pow_ratio_bound R A n hn1
    have hRpowpos : 0 < R ^ n := Nat.pow_pos (a := R) (n := n) hRpos
    have hstrict : R ^ n * (k * R) < R ^ n * (R + n * A) := by
      apply Nat.mul_lt_mul_of_pos_left _ hRpowpos
      omega
    have hle : R ^ n * (R + n * A) ≤ R * (R + A) ^ n := hbound
    have hcomb : R ^ n * k * R < (R + A) ^ n * R := by
      have h1 : R ^ n * (k * R) = R ^ n * k * R := by grind
      have h2 : R * (R + A) ^ n = (R + A) ^ n * R := Nat.mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_right hcomb

def totalWeight : List (RejectionCandidate × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + totalWeight rest

def rejectedWeight (reject : RejectionCandidate → Bool) :
    List (RejectionCandidate × Nat) → Nat
  | [] => 0
  | (c, w) :: rest =>
      (if reject c = true then w else 0) + rejectedWeight reject rest

theorem totalWeight_eq_accepted_add_rejected
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool) :
    totalWeight table = acceptedWeight reject table + rejectedWeight reject table := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨c, w⟩
      dsimp [totalWeight, acceptedWeight, rejectedWeight]
      cases reject c <;> simp <;> omega

def rejectionTailProbability (reject : RejectionCandidate → Bool)
    (table : List (RejectionCandidate × Nat)) (n : Nat) : Rat :=
  ((rejectedWeight reject table ^ n : Nat) : Rat) /
    ((totalWeight table ^ n : Nat) : Rat)

theorem rejectionTail_lt_inv_of_pow_mul_lt
    {R A k n : Nat} (hA : 0 < A) (hk : 0 < k)
    (h : R ^ n * k < (R + A) ^ n) :
    ((R ^ n : Nat) : Rat) / (((R + A) ^ n : Nat) : Rat) <
      (1 : Rat) / (k : Rat) := by
  have hTpos : 0 < R + A := by omega
  have hTpow : 0 < (R + A) ^ n := Nat.pow_pos (a := R + A) (n := n) hTpos
  have hden : (0 : Rat) < (((R + A) ^ n : Nat) : Rat) := Rat.natCast_pos.mpr hTpow
  have hkRat : (0 : Rat) < (k : Rat) := Rat.natCast_pos.mpr hk
  rw [Rat.div_lt_iff hden]
  have hstep : ((R ^ n : Nat) : Rat) * (k : Rat) <
      (((R + A) ^ n : Nat) : Rat) := by
    have hnat : ((R ^ n * k : Nat) : Rat) < (((R + A) ^ n : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr h
    simpa [Rat.natCast_mul] using hnat
  have hinvpos : (0 : Rat) < (1 : Rat) / (k : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hkRat
  have hmul := Rat.mul_lt_mul_of_pos_right hstep hinvpos
  have hleft : (((R ^ n : Nat) : Rat) * (k : Rat)) *
      ((1 : Rat) / (k : Rat)) = ((R ^ n : Nat) : Rat) := by
    rw [Rat.mul_assoc, Rat.div_def, Rat.one_mul]
    have hne : (k : Rat) ≠ 0 := Rat.ne_of_gt hkRat
    rw [Rat.mul_inv_cancel (k : Rat) hne, Rat.mul_one]
  have hright : ((((R + A) ^ n : Nat) : Rat) * ((1 : Rat) / (k : Rat))) =
      ((1 : Rat) / (k : Rat)) * (((R + A) ^ n : Nat) : Rat) :=
    Rat.mul_comm _ _
  rw [hleft, hright] at hmul
  exact hmul

theorem rejectionTail_tends_to_zero
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table) :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability reject table n < (1 : Rat) / (k : Rat) := by
  intro k hk
  let R := rejectedWeight reject table
  let A := acceptedWeight reject table
  have hA : 0 < A := hpos
  have hsplit := totalWeight_eq_accepted_add_rejected table reject
  have hT : totalWeight table = R + A := by
    dsimp [R, A]
    rw [hsplit, Nat.add_comm]
  rcases pow_ratio_eventually R A k hA with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hNat : R ^ n * k < (R + A) ^ n := hN n hn
  have hl := rejectionTail_lt_inv_of_pow_mul_lt (R := R) (A := A)
    (k := k) (n := n) hA hk hNat
  unfold rejectionTailProbability
  rw [show rejectedWeight reject table = R from rfl, hT]
  exact hl

theorem rejectionTail_tends_to_zero_rat
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table) :
    ∀ eps : Rat, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability reject table n < eps := by
  intro eps hposE
  have hnumPos : 0 < eps.num := by
    have h := (Rat.lt_iff (0 : Rat) eps).mp hposE
    simpa using h
  have hdenPos : 0 < eps.den := eps.den_pos
  rcases rejectionTail_tends_to_zero table reject hpos eps.den hdenPos with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have htail := hN n hn
  have hdenRatPos : (0 : Rat) < (eps.den : Rat) := Rat.natCast_pos.mpr hdenPos
  have hinvpos : (0 : Rat) < (1 : Rat) / (eps.den : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hdenRatPos
  have hnumGe : (1 : Rat) ≤ (eps.num : Rat) := by
    have h : (1 : Int) ≤ eps.num := by omega
    exact Rat.intCast_le_intCast.mpr h
  have hle1 : (1 : Rat) / (eps.den : Rat) ≤
      (eps.num : Rat) / (eps.den : Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_right hnumGe (Rat.le_of_lt hinvpos)
    -- h: 1 * (1/den) ≤ num * (1/den)
    calc
      (1 : Rat) / (eps.den : Rat) = (1 : Rat) * ((1 : Rat) / (eps.den : Rat)) :=
        (Rat.one_mul _).symm
      _ ≤ (eps.num : Rat) * ((1 : Rat) / (eps.den : Rat)) := h
      _ = (eps.num : Rat) / (eps.den : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  have hepsEq : (eps.num : Rat) / (eps.den : Rat) = eps := by
    have hcast : (((eps.den : Nat) : Int) : Rat) = (eps.den : Rat) := by norm_cast
    calc
      (eps.num : Rat) / (eps.den : Rat)
          = (eps.num : Rat) / (((eps.den : Nat) : Int) : Rat) := by rw [hcast]
      _ = Rat.divInt eps.num (eps.den : Int) :=
        (Rat.divInt_eq_div eps.num (eps.den : Int)).symm
      _ = eps := Rat.num_divInt_den eps
  have hle2 : (1 : Rat) / (eps.den : Rat) ≤ eps := calc
    (1 : Rat) / (eps.den : Rat) ≤ (eps.num : Rat) / (eps.den : Rat) := hle1
    _ = eps := hepsEq
  exact rat_lt_of_lt_le htail hle2

def AlmostSureTermination (reject : RejectionCandidate → Bool)
    (table : List (RejectionCandidate × Nat)) : Prop :=
  ∀ eps : Rat, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    rejectionTailProbability reject table n < eps

theorem rejection_almost_sure_termination
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table) :
    AlmostSureTermination reject table :=
  rejectionTail_tends_to_zero_rat table reject hpos

theorem WeightedFuelSigningPipelineModel_almostSureTermination
    {PublicKey Message Payload : Type}
    (M : WeightedFuelSigningPipelineModel PublicKey Message Payload) :
    AlmostSureTermination M.reject M.table :=
  rejection_almost_sure_termination M.table M.reject M.accepted_weight_pos

theorem WeightedFIPSPipelineModel_almostSureTermination
    (M : WeightedFIPSPipelineModel) :
    AlmostSureTermination M.reject M.table :=
  rejection_almost_sure_termination M.table M.reject M.accepted_weight_pos

theorem concreteRejection_almostSureTermination :
    AlmostSureTermination concreteFuelReject concreteWeightedTable :=
  rejection_almost_sure_termination concreteWeightedTable concreteFuelReject
    concreteWeightedTable_accepted_weight_pos

end FixedPoint
