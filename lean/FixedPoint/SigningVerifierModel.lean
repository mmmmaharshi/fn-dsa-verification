/-
  FixedPoint/SigningVerifierModel.lean

  Explicit model boundary for the remaining signing and verifier stages.
  The fixed-point Safe5 arithmetic is proved separately.  This module
  isolates the rejection-sampling transcript, signature encoding, and
  verifier acceptance relation, then composes them with the proved Safe5
  chain and sampler support bounds into one end-to-end theorem.
-/

import FixedPoint.NTRUSolveEndToEnd
import FixedPoint.Sampler
import FixedPoint.FipsNTTConv

namespace FixedPoint
open FipsQ

structure RejectionCandidate where
  z0 : Int
  b : Bool
  centre : Int
  invSigma2 : Rat := 0
  invSigma0Sq : Rat := 0
  ccs : Rat := 1
  u : Rat := 0
  expNegX : Rat := 1
  berThreshold : Nat := 0
  berWord : Nat := 0
  berBytes : List Nat := []
  berX : Nat := 0
  berCcs : Nat := 2^63
  berS : Nat := 0

structure RejectionLoopModel where
  sampleAt : Nat → RejectionCandidate
  reject : RejectionCandidate → Bool
  first : Nat
  first_not_rejected : reject (sampleAt first) = false
  prior_rejected : ∀ i : Nat, i < first → reject (sampleAt i) = true
  candidate_bounds : ∀ i : Nat,
    0 ≤ (sampleAt i).z0 ∧ (sampleAt i).z0 ≤ 18 ∧
      -(2 ^ 23 : Int) ≤ (sampleAt i).centre ∧
        (sampleAt i).centre ≤ (2 ^ 23 : Int)

def RejectionLoopModel.output (R : RejectionLoopModel) : Int :=
  let c := R.sampleAt R.first
  samplerzIntegerOut c.centre c.z0 c.b

theorem RejectionLoopModel.output_bound (R : RejectionLoopModel) :
    -(2 ^ 23 : Int) - 18 ≤ R.output ∧ R.output ≤ (2 ^ 23 : Int) + 19 := by
  dsimp [RejectionLoopModel.output]
  apply samplerzIntegerOut_bound
  · have h := R.candidate_bounds R.first
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have h := R.candidate_bounds R.first
    exact h.1
  · have h := R.candidate_bounds R.first
    exact h.2.1

structure SignatureEncoding (Payload : Type) where
  encode : Payload → List Nat
  decode : List Nat → Option Payload
  decode_encode : ∀ p : Payload, decode (encode p) = some p

structure VerifierModel (PublicKey Message Payload : Type) where
  encoding : SignatureEncoding Payload
  verify : PublicKey → Message → List Nat → Bool
  verify_encoded : ∀ pk msg p,
    verify pk msg (encoding.encode p) = true

structure SigningPipelineModel (PublicKey Message Payload : Type) where
  rejection : RejectionLoopModel
  verifier : VerifierModel PublicKey Message Payload
  publicKey : PublicKey
  message : Message
  payload : Payload

theorem signingVerifier_pipeline_endToEnd {PublicKey Message Payload : Type}
    (M : SigningPipelineModel PublicKey Message Payload) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (-(2 ^ 23 : Int) - 18 ≤ M.rejection.output ∧
      M.rejection.output ≤ (2 ^ 23 : Int) + 19) ∧
    (M.verifier.encoding.decode (M.verifier.encoding.encode M.payload) = some M.payload) ∧
    (M.verifier.verify M.publicKey M.message
      (M.verifier.encoding.encode M.payload) = true) ∧
    (M.rejection.reject (M.rejection.sampleAt M.rejection.first) = false) ∧
    (∀ i : Nat, i < M.rejection.first →
      M.rejection.reject (M.rejection.sampleAt i) = true) := by
  have h := avx2Safe5NTRU_endToEnd_512_candidate
  rcases h with ⟨h1, h2, h3, _⟩
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
  · exact M.rejection.output_bound
  · exact M.verifier.encoding.decode_encode M.payload
  · exact M.verifier.verify_encoded M.publicKey M.message M.payload
  · exact M.rejection.first_not_rejected
  · exact M.rejection.prior_rejected


theorem signingVerifier_pipeline_withMaskKey {PublicKey Message Payload : Type}
    (seed : Nat) (M : SigningPipelineModel PublicKey Message Payload) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (-(2 ^ 23 : Int) - 18 ≤ M.rejection.output ∧
      M.rejection.output ≤ (2 ^ 23 : Int) + 19) ∧
    (M.verifier.encoding.decode (M.verifier.encoding.encode M.payload) = some M.payload) ∧
    (M.verifier.verify M.publicKey M.message
      (M.verifier.encoding.encode M.payload) = true) ∧
    (M.rejection.reject (M.rejection.sampleAt M.rejection.first) = false) ∧
    (∀ i : Nat, i < M.rejection.first →
      M.rejection.reject (M.rejection.sampleAt i) = true) := by
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have he := maskSeedKey_512_exec seed
  dsimp only at hk he ⊢
  rcases hk with ⟨h1, h2, h3, h4, _⟩
  refine ⟨he, h4, h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
  · exact M.rejection.output_bound
  · exact M.verifier.encoding.decode_encode M.payload
  · exact M.verifier.verify_encoded M.publicKey M.message M.payload
  · exact M.rejection.first_not_rejected
  · exact M.rejection.prior_rejected

def unitSignatureEncoding : SignatureEncoding Unit :=
  { encode := fun _ => [],
    decode := fun b => if b = [] then some () else none,
    decode_encode := by intro p; cases p; rfl }

def unitVerifierModel : VerifierModel Unit Unit Unit :=
  { encoding := unitSignatureEncoding,
    verify := fun _ _ _ => true,
    verify_encoded := by intro pk msg p; rfl }

def unitRejectionLoop : RejectionLoopModel :=
  { sampleAt := fun _ => { z0 := 0, b := false, centre := 0 },
    reject := fun _ => false,
    first := 0,
    first_not_rejected := rfl,
    prior_rejected := by intro i hi; omega,
    candidate_bounds := by intro i; decide }

def unitSigningPipeline : SigningPipelineModel Unit Unit Unit :=
  { rejection := unitRejectionLoop,
    verifier := unitVerifierModel,
    publicKey := (),
    message := (),
    payload := () }

theorem signingVerifier_pipeline_unit :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (-(2 ^ 23 : Int) - 18 ≤ unitSigningPipeline.rejection.output ∧
      unitSigningPipeline.rejection.output ≤ (2 ^ 23 : Int) + 19) ∧
    (unitSigningPipeline.verifier.encoding.decode
      (unitSigningPipeline.verifier.encoding.encode unitSigningPipeline.payload) =
        some unitSigningPipeline.payload) ∧
    (unitSigningPipeline.verifier.verify unitSigningPipeline.publicKey
      unitSigningPipeline.message
      (unitSigningPipeline.verifier.encoding.encode unitSigningPipeline.payload) = true) ∧
    (unitSigningPipeline.rejection.reject
      (unitSigningPipeline.rejection.sampleAt unitSigningPipeline.rejection.first) = false) ∧
    (∀ i : Nat, i < unitSigningPipeline.rejection.first →
      unitSigningPipeline.rejection.reject
        (unitSigningPipeline.rejection.sampleAt i) = true) :=
  signingVerifier_pipeline_endToEnd unitSigningPipeline



def encodeSignedInt (z : Int) : List Nat :=
  if 0 ≤ z then [0, z.natAbs] else [1, z.natAbs]

def decodeSignedInt : List Nat → Option Int
  | [0, n] => some (n : Int)
  | [1, n] => some (-(n : Int))
  | _ => none

theorem decodeSignedInt_encode (z : Int) :
    decodeSignedInt (encodeSignedInt z) = some z := by
  unfold encodeSignedInt decodeSignedInt
  by_cases h : 0 ≤ z
  · rw [ite_eq_left h]
    have hna : (z.natAbs : Int) = z := Int.natAbs_of_nonneg h
    simp [hna]
  · rw [ite_eq_right h]
    have hneg : z ≤ 0 := by omega
    have hna : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos hneg
    have : -(z.natAbs : Int) = z := by omega
    simp [this]

def encodeSignedList : List Int → List Nat
  | [] => []
  | z :: zs => encodeSignedInt z ++ encodeSignedList zs

def decodeSignedList : List Nat → Option (List Int)
  | [] => some []
  | 0 :: n :: rest =>
      match decodeSignedList rest with
      | some xs => some ((n : Int) :: xs)
      | none => none
  | 1 :: n :: rest =>
      match decodeSignedList rest with
      | some xs => some ((-(n : Int)) :: xs)
      | none => none
  | _ => none

theorem decodeSignedList_encode (xs : List Int) :
    decodeSignedList (encodeSignedList xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
      unfold encodeSignedList
      unfold encodeSignedInt
      by_cases h : 0 ≤ z
      · rw [ite_eq_left h]
        have hna : (z.natAbs : Int) = z := Int.natAbs_of_nonneg h
        simp [decodeSignedList, ih, hna]
      · rw [ite_eq_right h]
        have hneg : z ≤ 0 := by omega
        have hna : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos hneg
        have hiz : -(z.natAbs : Int) = z := by omega
        simp [decodeSignedList, ih, hiz]

def concreteSignedListEncoding : SignatureEncoding (List Int) :=
  { encode := encodeSignedList,
    decode := decodeSignedList,
    decode_encode := decodeSignedList_encode }

def concreteSignedListVerifier : VerifierModel Unit Unit (List Int) :=
  { encoding := concreteSignedListEncoding,
    verify := fun _ _ bytes =>
      match decodeSignedList bytes with
      | some _ => true
      | none => false,
    verify_encoded := by
      intro pk msg p
      dsimp [concreteSignedListEncoding]
      rw [decodeSignedList_encode p] }

def concreteSignedListPipeline : SigningPipelineModel Unit Unit (List Int) :=
  { rejection := unitRejectionLoop,
    verifier := concreteSignedListVerifier,
    publicKey := (),
    message := (),
    payload := [] }

theorem concreteSignedList_pipeline_endToEnd :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (-(2 ^ 23 : Int) - 18 ≤ concreteSignedListPipeline.rejection.output ∧
      concreteSignedListPipeline.rejection.output ≤ (2 ^ 23 : Int) + 19) ∧
    (concreteSignedListPipeline.verifier.encoding.decode
      (concreteSignedListPipeline.verifier.encoding.encode concreteSignedListPipeline.payload) =
        some concreteSignedListPipeline.payload) ∧
    (concreteSignedListPipeline.verifier.verify concreteSignedListPipeline.publicKey
      concreteSignedListPipeline.message
      (concreteSignedListPipeline.verifier.encoding.encode concreteSignedListPipeline.payload) = true) ∧
    (concreteSignedListPipeline.rejection.reject
      (concreteSignedListPipeline.rejection.sampleAt concreteSignedListPipeline.rejection.first) = false) ∧
    (∀ i : Nat, i < concreteSignedListPipeline.rejection.first →
      concreteSignedListPipeline.rejection.reject
        (concreteSignedListPipeline.rejection.sampleAt i) = true) :=
  signingVerifier_pipeline_endToEnd concreteSignedListPipeline


def findAccepted : Nat → (Nat → RejectionCandidate) →
    (RejectionCandidate → Bool) → Option Nat
  | 0, _, _ => none
  | fuel + 1, sampleAt, reject =>
      if reject (sampleAt 0) = true then
        match findAccepted fuel (fun i => sampleAt (i + 1)) reject with
        | none => none
        | some k => some (k + 1)
      else some 0

theorem findAccepted_sound (fuel : Nat) (sampleAt : Nat → RejectionCandidate)
    (reject : RejectionCandidate → Bool) (k : Nat)
    (h : findAccepted fuel sampleAt reject = some k) :
    reject (sampleAt k) = false ∧
      ∀ i : Nat, i < k → reject (sampleAt i) = true := by
  induction fuel generalizing sampleAt reject k with
  | zero => simp [findAccepted] at h
  | succ fuel ih =>
      unfold findAccepted at h
      by_cases h0 : reject (sampleAt 0) = true
      · simp only [h0, ite_true] at h
        cases hrec : findAccepted fuel (fun i => sampleAt (i + 1)) reject with
        | none => simp [hrec] at h
        | some j =>
            simp only [hrec, Option.some.injEq] at h
            subst k
            have hs := ih (fun i => sampleAt (i + 1)) reject j hrec
            constructor
            · simpa using hs.1
            · intro i hi
              cases i with
              | zero => simpa using h0
              | succ i =>
                  have hi' : i < j := by omega
                  simpa using hs.2 i hi'
      · have h0f : reject (sampleAt 0) = false := by
          cases hb : reject (sampleAt 0) <;> simp_all
        simp only [h0f, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst k
        constructor
        · exact h0f
        · intro i hi
          omega

theorem fuelRejectionLoop_sound {fuel : Nat}
    {sampleAt : Nat → RejectionCandidate}
    {reject : RejectionCandidate → Bool} {k : Nat}
    (hfind : findAccepted fuel sampleAt reject = some k)
    (hbounds : ∀ i : Nat,
      0 ≤ (sampleAt i).z0 ∧ (sampleAt i).z0 ≤ 18 ∧
        -(2 ^ 23 : Int) ≤ (sampleAt i).centre ∧
          (sampleAt i).centre ≤ (2 ^ 23 : Int)) :
    ∃ R : RejectionLoopModel,
      R.sampleAt = sampleAt ∧ R.reject = reject ∧ R.first = k ∧
      R.output = samplerzIntegerOut (sampleAt k).centre (sampleAt k).z0
        (sampleAt k).b := by
  have hs := findAccepted_sound fuel sampleAt reject k hfind
  refine ⟨{ sampleAt := sampleAt,
            reject := reject,
            first := k,
            first_not_rejected := hs.1,
            prior_rejected := hs.2,
            candidate_bounds := hbounds }, rfl, rfl, rfl, rfl⟩

def concreteFuelSampleAt (i : Nat) : RejectionCandidate :=
  { z0 := if i = 0 then 1 else 0, b := false, centre := 0 }

def concreteFuelReject (c : RejectionCandidate) : Bool :=
  decide (c.z0 = 1)

theorem concreteFuel_findAccepted :
    findAccepted 2 concreteFuelSampleAt concreteFuelReject = some 1 := by
  native_decide

theorem concreteFuel_candidate_bounds :
    ∀ i : Nat,
      0 ≤ (concreteFuelSampleAt i).z0 ∧ (concreteFuelSampleAt i).z0 ≤ 18 ∧
        -(2 ^ 23 : Int) ≤ (concreteFuelSampleAt i).centre ∧
          (concreteFuelSampleAt i).centre ≤ (2 ^ 23 : Int) := by
  intro i
  dsimp [concreteFuelSampleAt]
  split <;> decide

theorem concreteFuel_rejectionLoop_sound :
    ∃ R : RejectionLoopModel,
      R.sampleAt = concreteFuelSampleAt ∧
      R.reject = concreteFuelReject ∧
      R.first = 1 ∧
      R.output = samplerzIntegerOut 0 0 false := by
  have h := fuelRejectionLoop_sound (fuel := 2)
    concreteFuel_findAccepted concreteFuel_candidate_bounds
  rcases h with ⟨R, h1, h2, h3, h4⟩
  refine ⟨R, h1, h2, h3, ?_⟩
  rw [h4]
  dsimp [concreteFuelSampleAt]

theorem concreteFuel_rejectionLoop_bound :
    ∃ R : RejectionLoopModel,
      R.first = 1 ∧
      -(2 ^ 23 : Int) - 18 ≤ R.output ∧
        R.output ≤ (2 ^ 23 : Int) + 19 := by
  rcases concreteFuel_rejectionLoop_sound with ⟨R, _, _, hfirst, _⟩
  exact ⟨R, hfirst, R.output_bound⟩


structure FuelSigningPipelineModel (PublicKey Message Payload : Type) where
  fuel : Nat
  sampleAt : Nat → RejectionCandidate
  reject : RejectionCandidate → Bool
  found : Nat
  found_spec : findAccepted fuel sampleAt reject = some found
  candidate_bounds : ∀ i : Nat,
    0 ≤ (sampleAt i).z0 ∧ (sampleAt i).z0 ≤ 18 ∧
      -(2 ^ 23 : Int) ≤ (sampleAt i).centre ∧
        (sampleAt i).centre ≤ (2 ^ 23 : Int)
  verifier : VerifierModel PublicKey Message Payload
  publicKey : PublicKey
  message : Message
  payload : Payload

theorem signingVerifier_fuelPipeline_endToEnd {PublicKey Message Payload : Type}
    (M : FuelSigningPipelineModel PublicKey Message Payload) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (M.reject (M.sampleAt M.found) = false) ∧
    (∀ i : Nat, i < M.found → M.reject (M.sampleAt i) = true) ∧
    (-(2 ^ 23 : Int) - 18 ≤
        samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ∧
      samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ≤ (2 ^ 23 : Int) + 19) ∧
    (M.verifier.encoding.decode (M.verifier.encoding.encode M.payload) = some M.payload) ∧
    (M.verifier.verify M.publicKey M.message
      (M.verifier.encoding.encode M.payload) = true) := by
  have hsnd := findAccepted_sound M.fuel M.sampleAt M.reject M.found M.found_spec
  have hR := fuelRejectionLoop_sound (fuel := M.fuel)
    (sampleAt := M.sampleAt) (reject := M.reject) (k := M.found)
    M.found_spec M.candidate_bounds
  rcases hR with ⟨R, hRs, hRrej, hRfirst, hRout⟩
  have hout := R.output_bound
  rw [hRout] at hout
  have hchain := avx2Safe5NTRU_endToEnd_512_candidate
  rcases hchain with ⟨h1, h2, h3, _⟩
  refine ⟨h1, h2, h3, hsnd.1, hsnd.2, hout, ?_, ?_⟩
  · exact M.verifier.encoding.decode_encode M.payload
  · exact M.verifier.verify_encoded M.publicKey M.message M.payload

def concreteFuelSigningPipeline : FuelSigningPipelineModel Unit Unit (List Int) :=
  { fuel := 2,
    sampleAt := concreteFuelSampleAt,
    reject := concreteFuelReject,
    found := 1,
    found_spec := concreteFuel_findAccepted,
    candidate_bounds := concreteFuel_candidate_bounds,
    verifier := concreteSignedListVerifier,
    publicKey := (),
    message := (),
    payload := [] }

theorem concreteFuelSigningPipeline_endToEnd :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (concreteFuelSigningPipeline.reject
      (concreteFuelSigningPipeline.sampleAt concreteFuelSigningPipeline.found) = false) ∧
    (∀ i : Nat, i < concreteFuelSigningPipeline.found →
      concreteFuelSigningPipeline.reject
        (concreteFuelSigningPipeline.sampleAt i) = true) ∧
    (-(2 ^ 23 : Int) - 18 ≤
        samplerzIntegerOut (concreteFuelSigningPipeline.sampleAt
            concreteFuelSigningPipeline.found).centre
          (concreteFuelSigningPipeline.sampleAt
            concreteFuelSigningPipeline.found).z0
          (concreteFuelSigningPipeline.sampleAt
            concreteFuelSigningPipeline.found).b ∧
      samplerzIntegerOut (concreteFuelSigningPipeline.sampleAt
            concreteFuelSigningPipeline.found).centre
          (concreteFuelSigningPipeline.sampleAt
            concreteFuelSigningPipeline.found).z0
          (concreteFuelSigningPipeline.sampleAt
            concreteFuelSigningPipeline.found).b ≤ (2 ^ 23 : Int) + 19) ∧
    (concreteFuelSigningPipeline.verifier.encoding.decode
      (concreteFuelSigningPipeline.verifier.encoding.encode
        concreteFuelSigningPipeline.payload) = some concreteFuelSigningPipeline.payload) ∧
    (concreteFuelSigningPipeline.verifier.verify concreteFuelSigningPipeline.publicKey
      concreteFuelSigningPipeline.message
      (concreteFuelSigningPipeline.verifier.encoding.encode
        concreteFuelSigningPipeline.payload) = true) :=
  signingVerifier_fuelPipeline_endToEnd concreteFuelSigningPipeline


theorem signingVerifier_fuelPipeline_withMaskKey {PublicKey Message Payload : Type}
    (seed : Nat) (M : FuelSigningPipelineModel PublicKey Message Payload) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (M.reject (M.sampleAt M.found) = false) ∧
    (∀ i : Nat, i < M.found → M.reject (M.sampleAt i) = true) ∧
    (-(2 ^ 23 : Int) - 18 ≤
        samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ∧
      samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ≤ (2 ^ 23 : Int) + 19) ∧
    (M.verifier.encoding.decode (M.verifier.encoding.encode M.payload) = some M.payload) ∧
    (M.verifier.verify M.publicKey M.message
      (M.verifier.encoding.encode M.payload) = true) := by
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have he := maskSeedKey_512_exec seed
  have hf := signingVerifier_fuelPipeline_endToEnd M
  dsimp only at hk he ⊢
  rcases hk with ⟨hk1, hk2, hk3, hk4, _⟩
  rcases hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩
  exact ⟨he, hk4, hk1, hk2, hk3, hf4, hf5, hf6, hf7, hf8⟩

structure MessageVerifierModel (PublicKey Message Payload : Type) where
  encoding : SignatureEncoding Payload
  signPayload : PublicKey → Message → Payload
  verify : PublicKey → Message → List Nat → Bool
  verify_encoded : ∀ pk msg,
    verify pk msg (encoding.encode (signPayload pk msg)) = true
  verify_sound : ∀ pk msg bytes,
    verify pk msg bytes = true →
      encoding.decode bytes = some (signPayload pk msg)

def signPayloadList (pk msg : List Int) : List Int := pk ++ msg

def verifySignedList (pk msg : List Int) (bytes : List Nat) : Bool :=
  match decodeSignedList bytes with
  | some p => decide (p = signPayloadList pk msg)
  | none => false

theorem verifySignedList_sound {pk msg : List Int} {bytes : List Nat}
    (h : verifySignedList pk msg bytes = true) :
    decodeSignedList bytes = some (signPayloadList pk msg) := by
  dsimp [verifySignedList] at h
  cases hd : decodeSignedList bytes with
  | none => simp [hd] at h
  | some p =>
      by_cases hp : p = signPayloadList pk msg
      · rw [← hp]
      · simp [hd, hp] at h

def concreteMessageVerifier :
    MessageVerifierModel (List Int) (List Int) (List Int) :=
  { encoding := concreteSignedListEncoding,
    signPayload := signPayloadList,
    verify := verifySignedList,
    verify_encoded := by
      intro pk msg
      dsimp [verifySignedList, concreteSignedListEncoding]
      rw [decodeSignedList_encode]
      simp,
    verify_sound := by
      intro pk msg bytes hbytes
      exact verifySignedList_sound hbytes }

theorem concreteMessageVerifier_accepts (pk msg : List Int) :
    concreteMessageVerifier.verify pk msg
      (concreteMessageVerifier.encoding.encode
        (concreteMessageVerifier.signPayload pk msg)) = true :=
  concreteMessageVerifier.verify_encoded pk msg

structure MessageFuelSigningPipelineModel (PublicKey Message Payload : Type) where
  fuel : Nat
  sampleAt : Nat → RejectionCandidate
  reject : RejectionCandidate → Bool
  found : Nat
  found_spec : findAccepted fuel sampleAt reject = some found
  candidate_bounds : ∀ i : Nat,
    0 ≤ (sampleAt i).z0 ∧ (sampleAt i).z0 ≤ 18 ∧
      -(2 ^ 23 : Int) ≤ (sampleAt i).centre ∧
        (sampleAt i).centre ≤ (2 ^ 23 : Int)
  verifier : MessageVerifierModel PublicKey Message Payload
  publicKey : PublicKey
  message : Message

theorem messageFuelSigningPipeline_endToEnd {PublicKey Message Payload : Type}
    (M : MessageFuelSigningPipelineModel PublicKey Message Payload) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (M.reject (M.sampleAt M.found) = false) ∧
    (∀ i : Nat, i < M.found → M.reject (M.sampleAt i) = true) ∧
    (-(2 ^ 23 : Int) - 18 ≤
        samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ∧
      samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ≤ (2 ^ 23 : Int) + 19) ∧
    (M.verifier.encoding.decode
      (M.verifier.encoding.encode
        (M.verifier.signPayload M.publicKey M.message)) =
      some (M.verifier.signPayload M.publicKey M.message)) ∧
    (M.verifier.verify M.publicKey M.message
      (M.verifier.encoding.encode
        (M.verifier.signPayload M.publicKey M.message)) = true) ∧
    (∀ bytes : List Nat,
      M.verifier.verify M.publicKey M.message bytes = true →
        M.verifier.encoding.decode bytes =
          some (M.verifier.signPayload M.publicKey M.message)) := by
  have hsnd := findAccepted_sound M.fuel M.sampleAt M.reject M.found M.found_spec
  have hR := fuelRejectionLoop_sound (fuel := M.fuel)
    (sampleAt := M.sampleAt) (reject := M.reject) (k := M.found)
    M.found_spec M.candidate_bounds
  rcases hR with ⟨R, hRs, hRrej, hRfirst, hRout⟩
  have hout := R.output_bound
  rw [hRout] at hout
  have hchain := avx2Safe5NTRU_endToEnd_512_candidate
  rcases hchain with ⟨h1, h2, h3, _⟩
  refine ⟨h1, h2, h3, hsnd.1, hsnd.2, hout, ?_, ?_, ?_⟩
  · exact M.verifier.encoding.decode_encode _
  · exact M.verifier.verify_encoded M.publicKey M.message
  · intro bytes hbytes
    exact M.verifier.verify_sound M.publicKey M.message bytes hbytes

def concreteMessageFuelSigningPipeline :
    MessageFuelSigningPipelineModel (List Int) (List Int) (List Int) :=
  { fuel := 2,
    sampleAt := concreteFuelSampleAt,
    reject := concreteFuelReject,
    found := 1,
    found_spec := concreteFuel_findAccepted,
    candidate_bounds := concreteFuel_candidate_bounds,
    verifier := concreteMessageVerifier,
    publicKey := [1, 2],
    message := [3, 4] }

theorem concreteMessageFuelSigningPipeline_accepts :
    concreteMessageVerifier.verify [1, 2] [3, 4]
      (concreteSignedListEncoding.encode
        (signPayloadList [1, 2] [3, 4])) = true :=
  concreteMessageVerifier_accepts [1, 2] [3, 4]



theorem polyMul_nil_right_zero (a : List Int) :
    polyMul a [] = List.replicate a.length (0 : Int) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      dsimp [polyMul]
      have hsc : scalarMul x [] = [] := rfl
      rw [hsc, ih]
      simp [polyAdd, shiftX, List.replicate]

theorem polyNeg_replicate_zero (m : Nat) :
    polyNeg (List.replicate m (0 : Int)) = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (-0 : Int) :: polyNeg (List.replicate m 0) =
        (0 : Int) :: List.replicate m 0
      rw [ih]
      rfl

theorem polySub_single_replicate_zero (c : Int) (m : Nat) :
    polySub [c] (List.replicate m (0 : Int)) =
      c :: List.replicate (m - 1) 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change polyAdd [c] (polyNeg (0 :: List.replicate m 0)) =
        c :: List.replicate m 0
      have hneg : polyNeg (List.replicate m 0) = List.replicate m 0 :=
        polyNeg_replicate_zero m
      have hneg' : polyNeg (0 :: List.replicate m (0 : Int)) =
          0 :: List.replicate m 0 := by
        change (-0 : Int) :: polyNeg (List.replicate m 0) =
          (0 : Int) :: List.replicate m 0
        rw [hneg]
        rfl
      rw [hneg']
      have hc0 : c + (0 : Int) = c := by omega
      change (c + (0 : Int)) :: List.replicate m 0 = c :: List.replicate m 0
      rw [hc0]

theorem getD_single_replicate (c : Int) (m j : Nat) :
    (c :: List.replicate m (0 : Int)).getD j 0 =
      if j = 0 then c else 0 := by
  cases j with
  | zero => rfl
  | succ j =>
      simpa [List.getD] using getD_replicate_zero m j

theorem foldMod_single_replicate_bound (c : Int) (m : Nat)
    (hc : c.natAbs ≤ 12289) :
    listAbsLe 12289 (foldMod 512 (c :: List.replicate m (0 : Int))) := by
  intro x hx
  unfold foldMod at hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  have hi' : i < 512 := List.mem_range.mp hi
  rw [getD_single_replicate, getD_single_replicate]
  have hne : i + 512 ≠ 0 := by omega
  by_cases h0 : i = 0
  · subst i
    simp only [ite_true, Nat.zero_add, hne, ite_false, Int.sub_zero]
    exact hc
  · simp [h0]

def messageHashCoeff (msg : List Int) : Nat :=
  msg.foldl (fun acc x => (acc * 131 + x.natAbs) % 12289) 0

theorem messageHashCoeff_lt (msg : List Int) : messageHashCoeff msg < 12289 := by
  unfold messageHashCoeff
  have hfold : ∀ (l : List Int) (acc : Nat), acc < 12289 →
      l.foldl (fun acc x => (acc * 131 + x.natAbs) % 12289) acc < 12289 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        exact ih _ (Nat.mod_lt _ (by decide : 0 < 12289))
  exact hfold msg 0 (by decide)

def messageHashPoly (msg : List Int) : List Int :=
  [(messageHashCoeff msg : Int)]

theorem messageHashPoly_bound (msg : List Int) : listAbsLe 12289 (messageHashPoly msg) := by
  intro x hx
  simp only [messageHashPoly, List.mem_singleton] at hx
  subst x
  have hlt : messageHashCoeff msg < 12289 := messageHashCoeff_lt msg
  have hnonneg : 0 ≤ (messageHashCoeff msg : Int) := Int.natCast_nonneg _
  have hle : (messageHashCoeff msg : Int) ≤ 12289 := by omega
  rw [Int.natAbs_natCast]
  omega

def hashNtruS2 (pk msg s1 : List Int) : List Int :=
  foldMod 512 (polySub (messageHashPoly msg) (polyMul pk s1))

def hashNtruS2N (n : Nat) (pk msg s1 : List Int) : List Int :=
  foldMod n (polySub (messageHashPoly msg) (polyMul pk s1))

theorem hashNtruS2_empty_bound (pk msg : List Int) :
    listAbsLe 12289 (hashNtruS2 pk msg []) := by
  dsimp [hashNtruS2]
  rw [messageHashPoly, polyMul_nil_right_zero, polySub_single_replicate_zero]
  exact foldMod_single_replicate_bound _ _ (by
    have hlt : messageHashCoeff msg < 12289 := messageHashCoeff_lt msg
    have hnonneg : 0 ≤ (messageHashCoeff msg : Int) := Int.natCast_nonneg _
    have hle : (messageHashCoeff msg : Int) ≤ 12289 := by omega
    rw [Int.natAbs_natCast]
    omega)

def hashNtruVerify (pk msg : List Int) (bytes : List Nat) : Bool :=
  match decodeSignedList bytes with
  | none => false
  | some s1 =>
      listAbsLeBool 12289 s1 && listAbsLeBool 12289 (hashNtruS2 pk msg s1)

theorem hashNtruVerify_sound {pk msg : List Int} {bytes : List Nat}
    (h : hashNtruVerify pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      listAbsLe 12289 s1 ∧ listAbsLe 12289 (hashNtruS2 pk msg s1) := by
  unfold hashNtruVerify at h
  cases hd : decodeSignedList bytes with
  | none => simp [hd] at h
  | some s1 =>
      simp only [hd, Bool.and_eq_true] at h
      exact ⟨s1, rfl, listAbsLeBool_sound h.1, listAbsLeBool_sound h.2⟩

theorem hashNtruVerify_accepts_empty (pk msg : List Int) :
    hashNtruVerify pk msg (encodeSignedList []) = true := by
  dsimp [hashNtruVerify, encodeSignedList]
  have hdec : decodeSignedList [] = some [] := rfl
  rw [hdec]
  have h1 : listAbsLeBool 12289 ([] : List Int) = true := rfl
  have h2 : listAbsLeBool 12289 (hashNtruS2 pk msg []) = true :=
    listAbsLeBool_complete (hashNtruS2_empty_bound pk msg)
  simp [h1, h2]

def hashNtruAccepted (pk msg s1 : List Int) : Prop :=
  listAbsLe 12289 s1 ∧ listAbsLe 12289 (hashNtruS2 pk msg s1)

theorem hashNtruVerify_complete_encoded {pk msg s1 : List Int}
    (h : hashNtruAccepted pk msg s1) :
    hashNtruVerify pk msg (encodeSignedList s1) = true := by
  dsimp [hashNtruVerify]
  rw [decodeSignedList_encode]
  have h1 : listAbsLeBool 12289 s1 = true :=
    listAbsLeBool_complete h.1
  have h2 : listAbsLeBool 12289 (hashNtruS2 pk msg s1) = true :=
    listAbsLeBool_complete h.2
  simp [h1, h2]

structure HashNTRUVerifierModel where
  verify : List Int → List Int → List Nat → Bool
  accepted : List Int → List Int → List Int → Prop
  verify_sound : ∀ pk msg bytes, verify pk msg bytes = true →
    ∃ s1, decodeSignedList bytes = some s1 ∧ accepted pk msg s1
  verify_complete : ∀ pk msg s1, accepted pk msg s1 →
    verify pk msg (encodeSignedList s1) = true
  verify_accepts_empty : ∀ pk msg, verify pk msg (encodeSignedList []) = true

def concreteHashNTRUVerifier : HashNTRUVerifierModel :=
  { verify := hashNtruVerify,
    accepted := hashNtruAccepted,
    verify_sound := by
      intro pk msg bytes h
      rcases hashNtruVerify_sound h with ⟨s1, hdec, hb1, hb2⟩
      exact ⟨s1, hdec, hb1, hb2⟩,
    verify_complete := by
      intro pk msg s1 h
      exact hashNtruVerify_complete_encoded h,
    verify_accepts_empty := hashNtruVerify_accepts_empty }

theorem concreteHashNTRUVerifier_withMaskKey (seed : Nat) (msg : List Int) :
    ExecKeyGenOutput 512 (maskSeedKey 512 seed).f (maskSeedKey 512 seed).g
      (maskSeedKey 512 seed).F (maskSeedKey 512 seed).G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub
        (polyMul (maskSeedKey 512 seed).f (maskSeedKey 512 seed).G)
        (polyMul (maskSeedKey 512 seed).g (maskSeedKey 512 seed).F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    concreteHashNTRUVerifier.verify (maskSeedKey 512 seed).G msg
      (encodeSignedList []) = true ∧
    ∃ s1 : List Int,
      decodeSignedList (encodeSignedList []) = some s1 ∧
      concreteHashNTRUVerifier.accepted (maskSeedKey 512 seed).G msg s1 := by
  have he := maskSeedKey_512_exec seed
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  dsimp only at he hk ⊢
  rcases hk with ⟨_, _, _, hrec, _⟩
  have hacc := concreteHashNTRUVerifier.verify_accepts_empty
    (maskSeedKey 512 seed).G msg
  have hsnd := concreteHashNTRUVerifier.verify_sound _ _ _ hacc
  exact ⟨he, hrec, hacc, hsnd⟩


theorem hashNtruVerify_accepts_nonempty :
    hashNtruVerify [1] [] (encodeSignedList [1]) = true := by
  native_decide

theorem listAbsLe_12289_singleton_one : listAbsLe 12289 ([1] : List Int) := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst x
  decide

theorem hashNtruVerify_nonempty_witness :
    decodeSignedList (encodeSignedList [1]) = some [1] ∧
    listAbsLe 12289 ([1] : List Int) ∧
    listAbsLe 12289 (hashNtruS2 [1] [] [1]) ∧
    hashNtruVerify [1] [] (encodeSignedList [1]) = true := by
  have hsnd := hashNtruVerify_sound hashNtruVerify_accepts_nonempty
  rcases hsnd with ⟨s1, hdec, hb1, hb2⟩
  have hdec1 : decodeSignedList (encodeSignedList [1]) = some [1] :=
    decodeSignedList_encode [1]
  rw [hdec1] at hdec
  have hval : [1] = s1 := by injection hdec
  have hs1 : s1 = [1] := hval.symm
  rw [hs1] at hb1 hb2
  exact ⟨hdec1, hb1, hb2, hashNtruVerify_accepts_nonempty⟩

theorem concreteHashNTRUVerifier_nonempty_witness :
    hashNtruVerify [1] [] (encodeSignedList [1]) = true ∧
    ∃ s1 : List Int,
      s1 ≠ [] ∧
      decodeSignedList (encodeSignedList [1]) = some s1 ∧
      hashNtruAccepted [1] [] s1 ∧
      hashNtruS2 [1] [] s1 ≠ [] ∧
      listAbsLe 12289 (hashNtruS2 [1] [] s1) := by
  have hacc := hashNtruVerify_accepts_nonempty
  have hsnd := hashNtruVerify_sound hacc
  rcases hsnd with ⟨s1, hdec, hb1, hb2⟩
  have hdec1 : decodeSignedList (encodeSignedList [1]) = some [1] :=
    decodeSignedList_encode [1]
  rw [hdec1] at hdec
  have hval : [1] = s1 := by injection hdec
  have hs1 : s1 = [1] := hval.symm
  have hne : s1 ≠ [] := by rw [hs1]; decide
  have hres_ne : hashNtruS2 [1] [] s1 ≠ [] := by rw [hs1]; native_decide
  have hdec_s1 : decodeSignedList (encodeSignedList [1]) = some s1 := by
    rw [hs1]; exact hdec1
  exact ⟨hacc, s1, hne, hdec_s1, ⟨hb1, hb2⟩, hres_ne, hb2⟩


structure HashNTRUMessageFuelPipelineModel where
  fuel : Nat
  sampleAt : Nat → RejectionCandidate
  reject : RejectionCandidate → Bool
  found : Nat
  found_spec : findAccepted fuel sampleAt reject = some found
  candidate_bounds : ∀ i : Nat,
    0 ≤ (sampleAt i).z0 ∧ (sampleAt i).z0 ≤ 18 ∧
      -(2 ^ 23 : Int) ≤ (sampleAt i).centre ∧
        (sampleAt i).centre ≤ (2 ^ 23 : Int)
  verifier : HashNTRUVerifierModel
  publicKey : List Int
  message : List Int
  payload : List Int
  accepted_payload : verifier.accepted publicKey message payload

theorem hashNTRUMessageFuelPipeline_endToEnd
    (M : HashNTRUMessageFuelPipelineModel) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (M.reject (M.sampleAt M.found) = false) ∧
    (∀ i : Nat, i < M.found → M.reject (M.sampleAt i) = true) ∧
    (-(2 ^ 23 : Int) - 18 ≤
        samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ∧
      samplerzIntegerOut (M.sampleAt M.found).centre (M.sampleAt M.found).z0
          (M.sampleAt M.found).b ≤ (2 ^ 23 : Int) + 19) ∧
    (M.verifier.verify M.publicKey M.message
      (encodeSignedList M.payload) = true) ∧
    (∃ s1 : List Int,
      decodeSignedList (encodeSignedList M.payload) = some s1 ∧
      M.verifier.accepted M.publicKey M.message s1) := by
  have hsnd := findAccepted_sound M.fuel M.sampleAt M.reject M.found M.found_spec
  have hR := fuelRejectionLoop_sound (fuel := M.fuel)
    (sampleAt := M.sampleAt) (reject := M.reject) (k := M.found)
    M.found_spec M.candidate_bounds
  rcases hR with ⟨R, hRs, hRrej, hRfirst, hRout⟩
  have hout := R.output_bound
  rw [hRout] at hout
  have hchain := avx2Safe5NTRU_endToEnd_512_candidate
  rcases hchain with ⟨h1, h2, h3, _⟩
  have hverify := M.verifier.verify_complete M.publicKey M.message M.payload
    M.accepted_payload
  have hvsound := M.verifier.verify_sound M.publicKey M.message
    (encodeSignedList M.payload) hverify
  refine ⟨h1, h2, h3, hsnd.1, hsnd.2, hout, hverify, hvsound⟩

def concreteHashNTRUMessageFuelPipeline :
    HashNTRUMessageFuelPipelineModel :=
  { fuel := 2,
    sampleAt := concreteFuelSampleAt,
    reject := concreteFuelReject,
    found := 1,
    found_spec := concreteFuel_findAccepted,
    candidate_bounds := concreteFuel_candidate_bounds,
    verifier := concreteHashNTRUVerifier,
    publicKey := [1],
    message := [],
    payload := [1],
    accepted_payload :=
      ⟨listAbsLe_12289_singleton_one, hashNtruVerify_nonempty_witness.2.2.1⟩ }

theorem concreteHashNTRUMessageFuelPipeline_endToEnd :
    concreteHashNTRUMessageFuelPipeline.reject
      (concreteHashNTRUMessageFuelPipeline.sampleAt
        concreteHashNTRUMessageFuelPipeline.found) = false ∧
    (∀ i : Nat, i < concreteHashNTRUMessageFuelPipeline.found →
      concreteHashNTRUMessageFuelPipeline.reject
        (concreteHashNTRUMessageFuelPipeline.sampleAt i) = true) ∧
    concreteHashNTRUVerifier.verify [1] [] (encodeSignedList [1]) = true ∧
    (∃ s1 : List Int,
      s1 ≠ [] ∧
      decodeSignedList (encodeSignedList [1]) = some s1 ∧
      concreteHashNTRUVerifier.accepted [1] [] s1) := by
  have h := hashNTRUMessageFuelPipeline_endToEnd concreteHashNTRUMessageFuelPipeline
  rcases h with ⟨_, _, _, hr0, hrp, _, hverify, hsound⟩
  rcases hsound with ⟨s1, hdec, hacc⟩
  have hdec' : decodeSignedList (encodeSignedList [1]) = some s1 := by
    simpa [concreteHashNTRUMessageFuelPipeline] using hdec
  have hverify' : concreteHashNTRUVerifier.verify [1] [] (encodeSignedList [1]) = true := by
    simpa [concreteHashNTRUMessageFuelPipeline] using hverify
  have hacc' : concreteHashNTRUVerifier.accepted [1] [] s1 := by
    simpa [concreteHashNTRUMessageFuelPipeline] using hacc
  have hdec1 : decodeSignedList (encodeSignedList [1]) = some [1] :=
    decodeSignedList_encode [1]
  have hs1 : s1 = [1] := by
    have htmp := hdec'
    rw [hdec1] at htmp
    cases htmp
    rfl
  have hne : s1 ≠ [] := by rw [hs1]; decide
  exact ⟨hr0, hrp, hverify', s1, hne, hdec', hacc'⟩


def validSamplerCandidate (c : RejectionCandidate) : Bool :=
  decide (0 ≤ c.z0 ∧ c.z0 ≤ 18 ∧
    -(2 ^ 23 : Int) ≤ c.centre ∧ c.centre ≤ (2 ^ 23 : Int))

def fipsSamplerCandidate (seed i : Nat) : RejectionCandidate :=
  { z0 := ((i % 19 : Nat) : Int),
    b := decide (i % 2 = 0),
    centre := ((i % 5 : Nat) : Int) - 2 }

def fipsSamplerReject (c : RejectionCandidate) : Bool :=
  !(validSamplerCandidate c)

theorem fipsSamplerCandidate_bounds (seed i : Nat) :
    0 ≤ (fipsSamplerCandidate seed i).z0 ∧
      (fipsSamplerCandidate seed i).z0 ≤ 18 ∧
      -(2 ^ 23 : Int) ≤ (fipsSamplerCandidate seed i).centre ∧
        (fipsSamplerCandidate seed i).centre ≤ (2 ^ 23 : Int) := by
  have h19 : i % 19 < 19 := Nat.mod_lt i (by decide : 0 < 19)
  have h5 : i % 5 < 5 := Nat.mod_lt i (by decide : 0 < 5)
  dsimp [fipsSamplerCandidate]
  omega

theorem fipsSamplerReject_candidate_zero (seed : Nat) :
    fipsSamplerReject (fipsSamplerCandidate seed 0) = false := by
  dsimp [fipsSamplerReject, validSamplerCandidate, fipsSamplerCandidate]
  decide

theorem fipsSamplerLoop_accepts (seed fuel : Nat) :
    findAccepted (fuel + 1) (fipsSamplerCandidate seed) fipsSamplerReject = some 0 := by
  unfold findAccepted
  rw [fipsSamplerReject_candidate_zero seed]
  rfl

theorem fipsSamplerLoop_sound (seed fuel : Nat) :
    ∃ R : RejectionLoopModel,
      R.first = 0 ∧
      -(2 ^ 23 : Int) - 18 ≤ R.output ∧
        R.output ≤ (2 ^ 23 : Int) + 19 := by
  have hfind := fipsSamplerLoop_accepts seed fuel
  have hR := fuelRejectionLoop_sound (fuel := fuel + 1)
    (sampleAt := fipsSamplerCandidate seed) (reject := fipsSamplerReject)
    (k := 0) hfind (fipsSamplerCandidate_bounds seed)
  rcases hR with ⟨R, _, _, hfirst, _⟩
  exact ⟨R, hfirst, R.output_bound⟩

def concreteFIPSSamplerLoop : RejectionLoopModel :=
  { sampleAt := fipsSamplerCandidate 0,
    reject := fipsSamplerReject,
    first := 0,
    first_not_rejected := fipsSamplerReject_candidate_zero 0,
    prior_rejected := by intro i hi; omega,
    candidate_bounds := fipsSamplerCandidate_bounds 0 }

theorem concreteFIPSSamplerLoop_output_bound :
    -(2 ^ 23 : Int) - 18 ≤ concreteFIPSSamplerLoop.output ∧
      concreteFIPSSamplerLoop.output ≤ (2 ^ 23 : Int) + 19 :=
  concreteFIPSSamplerLoop.output_bound


def concreteFIPSSamplerSigningPipeline :
    FuelSigningPipelineModel Unit Unit (List Int) :=
  { fuel := 1,
    sampleAt := fipsSamplerCandidate 0,
    reject := fipsSamplerReject,
    found := 0,
    found_spec := fipsSamplerLoop_accepts 0 0,
    candidate_bounds := fipsSamplerCandidate_bounds 0,
    verifier := concreteSignedListVerifier,
    publicKey := (),
    message := (),
    payload := [] }

def concreteFIPSSamplerSigningPipelineProof :=
  signingVerifier_fuelPipeline_endToEnd concreteFIPSSamplerSigningPipeline

theorem concreteFIPSSamplerSigningPipeline_endToEnd :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (concreteFIPSSamplerSigningPipeline.reject
      (concreteFIPSSamplerSigningPipeline.sampleAt
        concreteFIPSSamplerSigningPipeline.found) = false) ∧
    (-(2 ^ 23 : Int) - 18 ≤
        samplerzIntegerOut
          (concreteFIPSSamplerSigningPipeline.sampleAt
            concreteFIPSSamplerSigningPipeline.found).centre
          (concreteFIPSSamplerSigningPipeline.sampleAt
            concreteFIPSSamplerSigningPipeline.found).z0
          (concreteFIPSSamplerSigningPipeline.sampleAt
            concreteFIPSSamplerSigningPipeline.found).b ∧
      samplerzIntegerOut
          (concreteFIPSSamplerSigningPipeline.sampleAt
            concreteFIPSSamplerSigningPipeline.found).centre
          (concreteFIPSSamplerSigningPipeline.sampleAt
            concreteFIPSSamplerSigningPipeline.found).z0
          (concreteFIPSSamplerSigningPipeline.sampleAt
            concreteFIPSSamplerSigningPipeline.found).b ≤ (2 ^ 23 : Int) + 19) ∧
    (concreteFIPSSamplerSigningPipeline.verifier.verify
      concreteFIPSSamplerSigningPipeline.publicKey
      concreteFIPSSamplerSigningPipeline.message
      (concreteFIPSSamplerSigningPipeline.verifier.encoding.encode
        concreteFIPSSamplerSigningPipeline.payload) = true) := by
  have h := concreteFIPSSamplerSigningPipelineProof
  rcases h with ⟨h1, h2, _, h4, _, h6, _, h8⟩
  refine ⟨h1, h2, h4, h6, ?_⟩
  simpa [concreteFIPSSamplerSigningPipeline] using h8


theorem findAccepted_lt_fuel (fuel : Nat)
    (sampleAt : Nat → RejectionCandidate)
    (reject : RejectionCandidate → Bool) (k : Nat)
    (h : findAccepted fuel sampleAt reject = some k) : k < fuel := by
  induction fuel generalizing sampleAt reject k with
  | zero => simp [findAccepted] at h
  | succ fuel ih =>
      unfold findAccepted at h
      by_cases h0 : reject (sampleAt 0) = true
      · simp only [h0, ite_true] at h
        cases hrec : findAccepted fuel (fun i => sampleAt (i + 1)) reject with
        | none => simp [hrec] at h
        | some j =>
            simp only [hrec, Option.some.injEq] at h
            subst k
            have hj := ih (fun i => sampleAt (i + 1)) reject j hrec
            omega
      · have h0f : reject (sampleAt 0) = false := by
          cases hb : reject (sampleAt 0) <;> simp_all
        simp only [h0f, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst k
        omega

theorem findAccepted_complete_of_accepts (fuel : Nat)
    (sampleAt : Nat → RejectionCandidate)
    (reject : RejectionCandidate → Bool) (k : Nat)
    (hk : k < fuel) (hacc : reject (sampleAt k) = false) :
    ∃ j : Nat,
      findAccepted fuel sampleAt reject = some j ∧
      j ≤ k ∧ reject (sampleAt j) = false ∧
      ∀ i : Nat, i < j → reject (sampleAt i) = true := by
  induction fuel generalizing sampleAt reject k with
  | zero => omega
  | succ fuel ih =>
      unfold findAccepted
      by_cases h0 : reject (sampleAt 0) = true
      · simp only [h0, ite_true]
        cases k with
        | zero => rw [h0] at hacc; simp at hacc
        | succ k' =>
            have hk' : k' < fuel := by omega
            have hacc' : reject (sampleAt (k' + 1)) = false := by
              simpa [Nat.add_comm] using hacc
            have ih' := ih (fun i => sampleAt (i + 1)) reject k' hk' hacc'
            rcases ih' with ⟨j, hfind, hjle, hjacc, hjprior⟩
            refine ⟨j + 1, ?_, by omega, ?_, ?_⟩
            · simp [hfind]
            · simpa [Nat.add_comm] using hjacc
            · intro i hi
              cases i with
              | zero => exact h0
              | succ i =>
                  have hi' : i < j := by omega
                  simpa [Nat.add_comm] using hjprior i hi'
      · have h0f : reject (sampleAt 0) = false := by
          cases hb : reject (sampleAt 0) <;> simp_all
        simp only [h0f, Bool.false_eq_true, ite_false]
        refine ⟨0, rfl, by omega, h0f, ?_⟩
        intro i hi
        omega

theorem findAccepted_correct_and_bounded (fuel : Nat)
    (sampleAt : Nat → RejectionCandidate)
    (reject : RejectionCandidate → Bool) (k : Nat)
    (h : findAccepted fuel sampleAt reject = some k) :
    k < fuel ∧ reject (sampleAt k) = false ∧
      ∀ i : Nat, i < k → reject (sampleAt i) = true := by
  have hlt := findAccepted_lt_fuel fuel sampleAt reject k h
  have hsnd := findAccepted_sound fuel sampleAt reject k h
  exact ⟨hlt, hsnd.1, hsnd.2⟩


def acceptedWeight (reject : RejectionCandidate → Bool) :
    List (RejectionCandidate × Nat) → Nat
  | [] => 0
  | (c, w) :: rest =>
      (if reject c = false then w else 0) + acceptedWeight reject rest

theorem exists_accepted_of_acceptedWeight_pos
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table) :
    ∃ k : Nat, k < table.length ∧ reject (table.getD k
      ({ z0 := 0, b := false, centre := 0 }, 0)).1 = false := by
  induction table with
  | nil => simp [acceptedWeight] at hpos
  | cons entry rest ih =>
      rcases entry with ⟨c, w⟩
      simp only [acceptedWeight] at hpos
      by_cases hc : reject c = false
      · refine ⟨0, by simp, ?_⟩
        simpa [List.getD, hc]
      · have hzero : (if reject c = false then w else 0) = 0 := by simp [hc]
        have hrest : 0 < acceptedWeight reject rest := by omega
        rcases ih hrest with ⟨k, hk, hacc⟩
        refine ⟨k + 1, by simp [hk], ?_⟩
        simpa [List.getD] using hacc

def weightedSampleAt (table : List (RejectionCandidate × Nat)) (i : Nat) :
    RejectionCandidate :=
  (table.getD i ({ z0 := 0, b := false, centre := 0 }, 0)).1

theorem getD_pair_mem {table : List (RejectionCandidate × Nat)} {i : Nat}
    (hi : i < table.length) :
    table.getD i ({ z0 := 0, b := false, centre := 0 }, 0) ∈ table := by
  induction table generalizing i with
  | nil => simp at hi
  | cons entry rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.getD]
          exact List.mem_cons_of_mem entry (ih (by omega))

def candidateBoundsProp (c : RejectionCandidate) : Prop :=
  0 ≤ c.z0 ∧ c.z0 ≤ 18 ∧
    -(2 ^ 23 : Int) ≤ c.centre ∧ c.centre ≤ (2 ^ 23 : Int)

theorem getD_pair_eq_default_of_not_lt
    (table : List (RejectionCandidate × Nat)) {i : Nat}
    (hi : ¬ i < table.length) :
    table.getD i ({ z0 := 0, b := false, centre := 0 }, 0) =
      ({ z0 := 0, b := false, centre := 0 }, (0 : Nat)) := by
  induction table generalizing i with
  | nil => rfl
  | cons entry rest ih =>
      cases i with
      | zero => exfalso; apply hi; simp
      | succ i =>
          have hni : ¬ i < rest.length := by
            intro h; apply hi; simp [h]
          simp only [List.getD]
          exact ih hni

theorem weightedSampleAt_bounds (table : List (RejectionCandidate × Nat))
    (hbounds : ∀ entry ∈ table, candidateBoundsProp entry.1)
    (i : Nat) : candidateBoundsProp (weightedSampleAt table i) := by
  by_cases hi : i < table.length
  · have hmem := getD_pair_mem hi
    exact hbounds _ hmem
  · dsimp [weightedSampleAt]
    rw [getD_pair_eq_default_of_not_lt table hi]
    unfold candidateBoundsProp
    decide

theorem weightedTable_findAccepted
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table) :
    ∃ j : Nat,
      j < table.length ∧
      findAccepted table.length (weightedSampleAt table) reject = some j ∧
      reject (weightedSampleAt table j) = false ∧
      ∀ i : Nat, i < j → reject (weightedSampleAt table i) = true := by
  rcases exists_accepted_of_acceptedWeight_pos table reject hpos with ⟨k, hk, hacc⟩
  have hcomp := findAccepted_complete_of_accepts table.length
    (weightedSampleAt table) reject k hk hacc
  rcases hcomp with ⟨j, hfind, hjle, hjacc, hjprior⟩
  have hlt := findAccepted_lt_fuel table.length (weightedSampleAt table)
    reject j hfind
  exact ⟨j, hlt, hfind, hjacc, hjprior⟩

structure WeightedFuelSigningPipelineModel (PublicKey Message Payload : Type) where
  table : List (RejectionCandidate × Nat)
  reject : RejectionCandidate → Bool
  accepted_weight_pos : 0 < acceptedWeight reject table
  candidate_bounds : ∀ entry ∈ table, candidateBoundsProp entry.1
  verifier : MessageVerifierModel PublicKey Message Payload
  publicKey : PublicKey
  message : Message

theorem weightedFuelSigningPipeline_endToEnd
    {PublicKey Message Payload : Type}
    (M : WeightedFuelSigningPipelineModel PublicKey Message Payload) :
    ∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
      Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
      (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
        runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
      (M.reject (weightedSampleAt M.table j) = false) ∧
      (∀ i : Nat, i < j → M.reject (weightedSampleAt M.table i) = true) ∧
      (-(2 ^ 23 : Int) - 18 ≤
          samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0 (weightedSampleAt M.table j).b ∧
        samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0
            (weightedSampleAt M.table j).b ≤ (2 ^ 23 : Int) + 19) ∧
      (M.verifier.encoding.decode
        (M.verifier.encoding.encode
          (M.verifier.signPayload M.publicKey M.message)) =
        some (M.verifier.signPayload M.publicKey M.message)) ∧
      (M.verifier.verify M.publicKey M.message
        (M.verifier.encoding.encode
          (M.verifier.signPayload M.publicKey M.message)) = true) ∧
      (∀ bytes : List Nat,
        M.verifier.verify M.publicKey M.message bytes = true →
          M.verifier.encoding.decode bytes =
            some (M.verifier.signPayload M.publicKey M.message)) := by
  rcases weightedTable_findAccepted M.table M.reject M.accepted_weight_pos with
    ⟨j, hjlt, hfind, hjacc, hjprior⟩
  let Mfuel : MessageFuelSigningPipelineModel PublicKey Message Payload :=
    { fuel := M.table.length,
      sampleAt := weightedSampleAt M.table,
      reject := M.reject,
      found := j,
      found_spec := hfind,
      candidate_bounds := weightedSampleAt_bounds M.table M.candidate_bounds,
      verifier := M.verifier,
      publicKey := M.publicKey,
      message := M.message }
  have h := messageFuelSigningPipeline_endToEnd Mfuel
  rcases h with ⟨h1, h2, h3, hr0, hrp, hb, hdec, hver, hsound⟩
  exact ⟨j, hjlt, hfind, h1, h2, h3, hjacc, hjprior, hb, hdec, hver, hsound⟩

def concreteWeightedTable : List (RejectionCandidate × Nat) :=
  [(concreteFuelSampleAt 0, 1), (concreteFuelSampleAt 1, 3)]

theorem concreteWeightedTable_accepted_weight_pos :
    0 < acceptedWeight concreteFuelReject concreteWeightedTable := by
  native_decide

theorem concreteWeightedTable_findAccepted :
    findAccepted concreteWeightedTable.length
      (weightedSampleAt concreteWeightedTable) concreteFuelReject = some 1 := by
  native_decide


theorem concreteWeightedTable_candidate_bounds :
    ∀ entry ∈ concreteWeightedTable, candidateBoundsProp entry.1 := by
  intro entry hmem
  simp [concreteWeightedTable] at hmem
  rcases hmem with rfl | rfl
  · unfold candidateBoundsProp
    dsimp [concreteFuelSampleAt]
    decide
  · unfold candidateBoundsProp
    dsimp [concreteFuelSampleAt]
    decide

def concreteWeightedSigningPipeline :
    WeightedFuelSigningPipelineModel (List Int) (List Int) (List Int) :=
  { table := concreteWeightedTable,
    reject := concreteFuelReject,
    accepted_weight_pos := concreteWeightedTable_accepted_weight_pos,
    candidate_bounds := concreteWeightedTable_candidate_bounds,
    verifier := concreteMessageVerifier,
    publicKey := [1, 2],
    message := [3, 4] }

theorem concreteWeightedSigningPipeline_accepts :
    concreteWeightedSigningPipeline.verifier.verify
      concreteWeightedSigningPipeline.publicKey
      concreteWeightedSigningPipeline.message
      (concreteWeightedSigningPipeline.verifier.encoding.encode
        (concreteWeightedSigningPipeline.verifier.signPayload
          concreteWeightedSigningPipeline.publicKey
          concreteWeightedSigningPipeline.message)) = true := by
  have h := weightedFuelSigningPipeline_endToEnd concreteWeightedSigningPipeline
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hverify, _⟩
  exact hverify


theorem weightedFuelSigningPipeline_withMaskKey
    {PublicKey Message Payload : Type}
    (seed : Nat) (M : WeightedFuelSigningPipelineModel PublicKey Message Payload) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    (∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      M.verifier.verify M.publicKey M.message
        (M.verifier.encoding.encode
          (M.verifier.signPayload M.publicKey M.message)) = true) := by
  have he := maskSeedKey_512_exec seed
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have hw := weightedFuelSigningPipeline_endToEnd M
  dsimp only at he hk hw ⊢
  rcases hk with ⟨_, _, _, hrec, _⟩
  rcases hw with ⟨j, hjlt, hfind, _, _, _, _, _, _, _, hverify, _⟩
  exact ⟨he, hrec, j, hjlt, hfind, hverify⟩


structure WeightedHashNTRUPipelineModel where
  table : List (RejectionCandidate × Nat)
  reject : RejectionCandidate → Bool
  accepted_weight_pos : 0 < acceptedWeight reject table
  candidate_bounds : ∀ entry ∈ table, candidateBoundsProp entry.1
  verifier : HashNTRUVerifierModel
  publicKey : List Int
  message : List Int
  payload : List Int
  accepted_payload : verifier.accepted publicKey message payload

theorem weightedHashNTRUPipeline_endToEnd
    (M : WeightedHashNTRUPipelineModel) :
    ∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
      Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
      (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
        runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
      (M.reject (weightedSampleAt M.table j) = false) ∧
      (∀ i : Nat, i < j → M.reject (weightedSampleAt M.table i) = true) ∧
      (-(2 ^ 23 : Int) - 18 ≤
          samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0 (weightedSampleAt M.table j).b ∧
        samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0
            (weightedSampleAt M.table j).b ≤ (2 ^ 23 : Int) + 19) ∧
      (M.verifier.verify M.publicKey M.message
        (encodeSignedList M.payload) = true) ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList M.payload) = some s1 ∧
        M.verifier.accepted M.publicKey M.message s1) := by
  rcases weightedTable_findAccepted M.table M.reject M.accepted_weight_pos with
    ⟨j, hjlt, hfind, hjacc, hjprior⟩
  have hbounds := weightedSampleAt_bounds M.table M.candidate_bounds
  have hR := fuelRejectionLoop_sound (fuel := M.table.length)
    (sampleAt := weightedSampleAt M.table) (reject := M.reject)
    (k := j) hfind hbounds
  rcases hR with ⟨R, _, _, _, hRout⟩
  have hout := R.output_bound
  rw [hRout] at hout
  have hchain := avx2Safe5NTRU_endToEnd_512_candidate
  rcases hchain with ⟨h1, h2, h3, _⟩
  have hverify := M.verifier.verify_complete M.publicKey M.message M.payload
    M.accepted_payload
  have hvsound := M.verifier.verify_sound M.publicKey M.message
    (encodeSignedList M.payload) hverify
  exact ⟨j, hjlt, hfind, h1, h2, h3, hjacc, hjprior, hout, hverify, hvsound⟩

def concreteWeightedHashNTRUPipeline : WeightedHashNTRUPipelineModel :=
  { table := concreteWeightedTable,
    reject := concreteFuelReject,
    accepted_weight_pos := concreteWeightedTable_accepted_weight_pos,
    candidate_bounds := concreteWeightedTable_candidate_bounds,
    verifier := concreteHashNTRUVerifier,
    publicKey := [1],
    message := [],
    payload := [1],
    accepted_payload :=
      ⟨listAbsLe_12289_singleton_one, hashNtruVerify_nonempty_witness.2.2.1⟩ }

theorem concreteWeightedHashNTRUPipeline_endToEnd :
    hashNtruVerify [1] [] (encodeSignedList [1]) = true ∧
    findAccepted concreteWeightedTable.length
      (weightedSampleAt concreteWeightedTable) concreteFuelReject = some 1 ∧
    (∃ s1 : List Int,
      s1 ≠ [] ∧
      decodeSignedList (encodeSignedList [1]) = some s1 ∧
      hashNtruAccepted [1] [] s1) := by
  have h := weightedHashNTRUPipeline_endToEnd concreteWeightedHashNTRUPipeline
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hverify, _⟩
  have hverify' : hashNtruVerify [1] [] (encodeSignedList [1]) = true := by
    simpa [concreteWeightedHashNTRUPipeline, concreteHashNTRUVerifier] using hverify
  rcases concreteHashNTRUVerifier_nonempty_witness with
    ⟨_, s1, hne, hdec, hacc, _, _⟩
  exact ⟨hverify', concreteWeightedTable_findAccepted, s1, hne, hdec, hacc⟩


theorem weightedHashNTRUPipeline_withMaskKey
    (seed : Nat) (M : WeightedHashNTRUPipelineModel) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    (∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      M.verifier.verify M.publicKey M.message
        (encodeSignedList M.payload) = true ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList M.payload) = some s1 ∧
        M.verifier.accepted M.publicKey M.message s1)) := by
  have he := maskSeedKey_512_exec seed
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have hw := weightedHashNTRUPipeline_endToEnd M
  dsimp only at he hk hw ⊢
  rcases hk with ⟨_, _, _, hrec, _⟩
  rcases hw with ⟨j, hjlt, hfind, _, _, _, _, _, _, hverify, hsound⟩
  exact ⟨he, hrec, j, hjlt, hfind, hverify, hsound⟩


theorem keyGenOutput_exec {n : Nat} {f g F G : List Int}
    (H : KeyGenOutput n f g F G) :
    ExecKeyGenOutput n f g F G :=
  checkKeyGenOutput_complete H

def weightedHashPipelineOfKeyGenOutput
    {f g F G : List Int} (_H : KeyGenOutput 512 f g F G)
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table)
    (hbounds : ∀ entry ∈ table, candidateBoundsProp entry.1)
    (message : List Int) :
    WeightedHashNTRUPipelineModel :=
  { table := table,
    reject := reject,
    accepted_weight_pos := hpos,
    candidate_bounds := hbounds,
    verifier := concreteHashNTRUVerifier,
    publicKey := F,
    message := message,
    payload := [],
    accepted_payload := by
      show hashNtruAccepted F message []
      exact ⟨(by intro x hx; cases hx), hashNtruS2_empty_bound F message⟩ }

theorem weightedHashPipeline_from_keyGenOutput
    {f g F G : List Int} (H : KeyGenOutput 512 f g F G)
    (table : List (RejectionCandidate × Nat))
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject table)
    (hbounds : ∀ entry ∈ table, candidateBoundsProp entry.1)
    (message : List Int) :
    ExecKeyGenOutput 512 f g F G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    (∃ j : Nat,
      j < table.length ∧
      findAccepted table.length (weightedSampleAt table) reject = some j ∧
      hashNtruVerify F message (encodeSignedList []) = true ∧
      hashNtruAccepted F message []) := by
  have hexec := keyGenOutput_exec H
  let M := weightedHashPipelineOfKeyGenOutput H table reject hpos hbounds message
  have hpipe := weightedHashNTRUPipeline_endToEnd M
  rcases hpipe with ⟨j, hjlt, hfind, _, _, _, _, _, _, hverify, _⟩
  have hverify' : hashNtruVerify F message (encodeSignedList []) = true := by
    simpa [M, weightedHashPipelineOfKeyGenOutput, concreteHashNTRUVerifier] using hverify
  have hacc : hashNtruAccepted F message [] :=
    ⟨(by intro x hx; cases hx), hashNtruS2_empty_bound F message⟩
  exact ⟨hexec, H.hntru, j, hjlt, hfind, hverify', hacc⟩


theorem fullWeightedHashPipeline_maskSeedKey_endToEnd
    (seed : Nat) (M : WeightedHashNTRUPipelineModel) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      M.reject (weightedSampleAt M.table j) = false ∧
      (∀ i : Nat, i < j → M.reject (weightedSampleAt M.table i) = true) ∧
      (-(2 ^ 23 : Int) - 18 ≤
          samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0 (weightedSampleAt M.table j).b ∧
        samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0
            (weightedSampleAt M.table j).b ≤ (2 ^ 23 : Int) + 19) ∧
      M.verifier.verify M.publicKey M.message
        (encodeSignedList M.payload) = true ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList M.payload) = some s1 ∧
        M.verifier.accepted M.publicKey M.message s1)) ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have he := maskSeedKey_512_exec seed
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have hw := weightedHashNTRUPipeline_endToEnd M
  dsimp only at he hk hw ⊢
  rcases hk with ⟨h1, h2, h3, h4, h5⟩
  rcases hw with ⟨j, hjlt, hfind, _, _, _, hr0, hrp, hbound, hver, hsound⟩
  exact ⟨he, h4, h1, h2, h3,
    ⟨j, hjlt, hfind, hr0, hrp, hbound, hver, hsound⟩, h5⟩


def fipsL2Bound512 : Nat := 34034726

def fipsL2Bound1024 : Nat := 70265242

def nttResidual512Z (pk msg s1 : List Int) : List ZP :=
  (List.range 512).map (fun i =>
    zadd (zpOfInt ((messageHashPoly msg).getD i 0))
      (zneg ((nttMul512 pk s1).getD i zzero)))

def liftNttResidual512 (pk msg s1 : List Int) : List Int :=
  (nttResidual512Z pk msg s1).map zpLift

def nttResidual1024Z (pk msg s1 : List Int) : List ZP :=
  (List.range 1024).map (fun i =>
    zadd (zpOfInt ((messageHashPoly msg).getD i 0))
      (zneg ((nttMul1024 pk s1).getD i zzero)))

def liftNttResidual1024 (pk msg s1 : List Int) : List Int :=
  (nttResidual1024Z pk msg s1).map zpLift

theorem nttResidual512Z_length (pk msg s1 : List Int) :
    (nttResidual512Z pk msg s1).length = 512 := by
  simp [nttResidual512Z]

theorem nttResidual1024Z_length (pk msg s1 : List Int) :
    (nttResidual1024Z pk msg s1).length = 1024 := by
  simp [nttResidual1024Z]

theorem liftNttResidual512_length (pk msg s1 : List Int) :
    (liftNttResidual512 pk msg s1).length = 512 := by
  simp [liftNttResidual512, nttResidual512Z]

theorem liftNttResidual1024_length (pk msg s1 : List Int) :
    (liftNttResidual1024 pk msg s1).length = 1024 := by
  simp [liftNttResidual1024, nttResidual1024Z]

theorem map_zpLift_getD {l : List ZP} {i : Nat} (hi : i < l.length) :
    (l.map zpLift).getD i 0 = zpLift (l.getD i zzero) := by
  have hi_map : i < (l.map zpLift).length := by rw [List.length_map]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [List.getElem_map, Option.getD_some]

theorem getElem?_eq_some_getD {l : List Int} {i : Nat} (hi : i < l.length) :
    l[i]? = some (l.getD i 0) := by
  rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

theorem nttResidual512Z_getD (pk msg s1 : List Int)
    (hpk : pk.length ≤ 512) (hs1 : s1.length ≤ 512)
    (i : Nat) (hi : i < 512) :
    (nttResidual512Z pk msg s1).getD i zzero =
      zpOfInt ((hashNtruS2 pk msg s1).getD i 0) := by
  unfold nttResidual512Z
  rw [FipsQ.getD_range_map _ hi]
  unfold hashNtruS2
  rw [foldMod_polySub_getD]
  rw [zpOfInt_sub]
  rw [FipsQ.nttMul512_getD pk s1 hpk hs1 i hi]
  have hlen : (messageHashPoly msg).length ≤ 512 := by
    change [messageHashCoeff msg].length ≤ 512
    simp
  rw [foldMod_getD_of_length_le hlen hi]

theorem nttResidual1024Z_getD (pk msg s1 : List Int)
    (hpk : pk.length ≤ 1024) (hs1 : s1.length ≤ 1024)
    (i : Nat) (hi : i < 1024) :
    (nttResidual1024Z pk msg s1).getD i zzero =
      zpOfInt ((hashNtruS2N 1024 pk msg s1).getD i 0) := by
  unfold nttResidual1024Z
  rw [FipsQ.getD_range_map _ hi]
  unfold hashNtruS2N
  rw [foldMod_polySub_getD]
  rw [zpOfInt_sub]
  rw [FipsQ.nttMul1024_getD pk s1 hpk hs1 i hi]
  have hlen : (messageHashPoly msg).length ≤ 1024 := by
    change [messageHashCoeff msg].length ≤ 1024
    simp
  rw [foldMod_getD_of_length_le hlen hi]

theorem listAbsLe_getD_bounds {M : Nat} {a : List Int} (ha : listAbsLe M a)
    (i : Nat) : -(M : Int) ≤ a.getD i 0 ∧ a.getD i 0 ≤ M := by
  have h := listAbsLe_getD ha i
  have h1 : (a.getD i 0).natAbs ≥ -(a.getD i 0) := by
    omega
  have h2 : (a.getD i 0).natAbs ≥ a.getD i 0 := by
    cases a.getD i 0 <;> simp [Int.natAbs] <;> omega
  constructor <;> omega

theorem liftNttResidual512_eq_hash_of_centered (pk msg s1 : List Int)
    (hpk : pk.length ≤ 512) (hs1 : s1.length ≤ 512)
    (hcent : listAbsLe 6144 (hashNtruS2 pk msg s1)) :
    liftNttResidual512 pk msg s1 = hashNtruS2 pk msg s1 := by
  have hlen1 : (liftNttResidual512 pk msg s1).length = 512 :=
    liftNttResidual512_length pk msg s1
  have hlen2 : (hashNtruS2 pk msg s1).length = 512 := by
    unfold hashNtruS2
    exact FipsQ.foldMod_length 512 _
  apply List.ext_getElem?
  intro i
  by_cases h1 : i < (liftNttResidual512 pk msg s1).length
  · have h2 : i < (hashNtruS2 pk msg s1).length := by omega
    have hi : i < 512 := by rw [← hlen1]; exact h1
    have hlift : (liftNttResidual512 pk msg s1).getD i 0 =
        zpLift ((nttResidual512Z pk msg s1).getD i zzero) := by
      unfold liftNttResidual512
      exact map_zpLift_getD (by rw [nttResidual512Z_length]; exact hi)
    have hcong := nttResidual512Z_getD pk msg s1 hpk hs1 i hi
    have hbound := listAbsLe_getD_bounds hcent i
    have hzp := zpOfInt_zpLift ((nttResidual512Z pk msg s1).getD i zzero)
    rw [hcong] at hzp
    -- replace goal via getD equality of lists using getD_eq at element?
    have hval : (liftNttResidual512 pk msg s1).getD i 0 =
        (hashNtruS2 pk msg s1).getD i 0 := by
      rw [hlift, hcong]
      exact zpLift_zpOfInt_of_bounds hbound.1 hbound.2
    rw [getElem?_eq_some_getD h1, getElem?_eq_some_getD h2, hval]
  · have h1' : (liftNttResidual512 pk msg s1).length ≤ i := by omega
    have h2' : (hashNtruS2 pk msg s1).length ≤ i := by rw [hlen2, ← hlen1]; omega
    rw [List.getElem?_eq_none h1', List.getElem?_eq_none h2']

theorem liftNttResidual1024_eq_hash_of_centered (pk msg s1 : List Int)
    (hpk : pk.length ≤ 1024) (hs1 : s1.length ≤ 1024)
    (hcent : listAbsLe 6144 (hashNtruS2N 1024 pk msg s1)) :
    liftNttResidual1024 pk msg s1 = hashNtruS2N 1024 pk msg s1 := by
  have hlen1 : (liftNttResidual1024 pk msg s1).length = 1024 :=
    liftNttResidual1024_length pk msg s1
  have hlen2 : (hashNtruS2N 1024 pk msg s1).length = 1024 := by
    unfold hashNtruS2N
    exact FipsQ.foldMod_length 1024 _
  apply List.ext_getElem?
  intro i
  by_cases h1 : i < (liftNttResidual1024 pk msg s1).length
  · have h2 : i < (hashNtruS2N 1024 pk msg s1).length := by omega
    have hi : i < 1024 := by rw [← hlen1]; exact h1
    have hlift : (liftNttResidual1024 pk msg s1).getD i 0 =
        zpLift ((nttResidual1024Z pk msg s1).getD i zzero) := by
      unfold liftNttResidual1024
      exact map_zpLift_getD (by rw [nttResidual1024Z_length]; exact hi)
    have hcong := nttResidual1024Z_getD pk msg s1 hpk hs1 i hi
    have hbound := listAbsLe_getD_bounds hcent i
    have hval : (liftNttResidual1024 pk msg s1).getD i 0 =
        (hashNtruS2N 1024 pk msg s1).getD i 0 := by
      rw [hlift, hcong]
      exact zpLift_zpOfInt_of_bounds hbound.1 hbound.2
    rw [getElem?_eq_some_getD h1, getElem?_eq_some_getD h2, hval]
  · have h1' : (liftNttResidual1024 pk msg s1).length ≤ i := by omega
    have h2' : (hashNtruS2N 1024 pk msg s1).length ≤ i := by rw [hlen2, ← hlen1]; omega
    rw [List.getElem?_eq_none h1', List.getElem?_eq_none h2']

theorem hashNtruS2_witness_centered :
    listAbsLe 6144 (hashNtruS2 [1] [] [1]) := by
  apply listAbsLeBool_sound
  unfold hashNtruS2
  native_decide

theorem liftNttResidual512_witness :
    liftNttResidual512 [1] [] [1] = hashNtruS2 [1] [] [1] := by
  apply liftNttResidual512_eq_hash_of_centered
  · decide
  · decide
  · exact hashNtruS2_witness_centered

def sqNorm (xs : List Int) : Nat :=
  xs.foldl (fun acc x => acc + x.natAbs * x.natAbs) 0

theorem sqNorm_witness_bound512 :
    sqNorm [1] + sqNorm (liftNttResidual512 [1] [] [1]) ≤ fipsL2Bound512 := by
  rw [liftNttResidual512_witness]
  native_decide


theorem hashNtruS2N_1024_witness_centered :
    listAbsLe 6144 (hashNtruS2N 1024 [1] [] [1]) := by
  apply listAbsLeBool_sound
  unfold hashNtruS2N
  native_decide

theorem liftNttResidual1024_witness :
    liftNttResidual1024 [1] [] [1] = hashNtruS2N 1024 [1] [] [1] := by
  apply liftNttResidual1024_eq_hash_of_centered
  · decide
  · decide
  · exact hashNtruS2N_1024_witness_centered

theorem sqNorm_witness_bound1024 :
    sqNorm [1] + sqNorm (liftNttResidual1024 [1] [] [1]) ≤ fipsL2Bound1024 := by
  rw [liftNttResidual1024_witness]
  native_decide


def fipsIsShort512 (s1 s2 : List Int) : Bool :=
  decide (sqNorm s1 + sqNorm s2 ≤ fipsL2Bound512)

def fipsAccepted512 (pk msg s1 : List Int) : Prop :=
  pk.length ≤ 512 ∧ s1.length ≤ 512 ∧
  sqNorm s1 + sqNorm (liftNttResidual512 pk msg s1) ≤ fipsL2Bound512

instance (pk msg s1 : List Int) : Decidable (fipsAccepted512 pk msg s1) := by
  unfold fipsAccepted512
  infer_instance

def fipsVerify512 (pk msg : List Int) (bytes : List Nat) : Bool :=
  match decodeSignedList bytes with
  | none => false
  | some s1 => decide (fipsAccepted512 pk msg s1)

theorem fipsVerify512_sound {pk msg : List Int} {bytes : List Nat}
    (h : fipsVerify512 pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      fipsAccepted512 pk msg s1 := by
  unfold fipsVerify512 at h
  cases hd : decodeSignedList bytes with
  | none => simp [hd] at h
  | some s1 =>
      simp only [hd] at h
      exact ⟨s1, rfl, decide_eq_true_eq.mp h⟩

theorem fipsAccepted512_witness : fipsAccepted512 [1] [] [1] := by
  refine ⟨by decide, by decide, ?_⟩
  exact sqNorm_witness_bound512

theorem fipsVerify512_complete_encoded {pk msg s1 : List Int}
    (h : fipsAccepted512 pk msg s1) :
    fipsVerify512 pk msg (encodeSignedList s1) = true := by
  unfold fipsVerify512
  rw [decodeSignedList_encode]
  dsimp
  exact decide_eq_true_eq.mpr h

theorem fipsVerify512_accepts_witness :
    fipsVerify512 [1] [] (encodeSignedList [1]) = true := by
  apply fipsVerify512_complete_encoded
  exact fipsAccepted512_witness

structure FIPSVerifierModel where
  verify : List Int → List Int → List Nat → Bool
  accepted : List Int → List Int → List Int → Prop
  verify_sound : ∀ pk msg bytes, verify pk msg bytes = true →
    ∃ s1, decodeSignedList bytes = some s1 ∧ accepted pk msg s1
  verify_complete : ∀ pk msg s1, accepted pk msg s1 →
    verify pk msg (encodeSignedList s1) = true
  verify_accepts_witness : verify [1] [] (encodeSignedList [1]) = true

def concreteFIPSVerifierModel : FIPSVerifierModel :=
  { verify := fipsVerify512,
    accepted := fipsAccepted512,
    verify_sound := by
      intro pk msg bytes h
      exact fipsVerify512_sound h,
    verify_complete := by
      intro pk msg s1 h
      exact fipsVerify512_complete_encoded h,
    verify_accepts_witness := fipsVerify512_accepts_witness }

structure WeightedFIPSPipelineModel where
  table : List (RejectionCandidate × Nat)
  reject : RejectionCandidate → Bool
  accepted_weight_pos : 0 < acceptedWeight reject table
  candidate_bounds : ∀ entry ∈ table, candidateBoundsProp entry.1
  verifier : FIPSVerifierModel
  publicKey : List Int
  message : List Int
  payload : List Int
  accepted_payload : verifier.accepted publicKey message payload

theorem weightedFIPSPipeline_endToEnd (M : WeightedFIPSPipelineModel) :
    ∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
      Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
      (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
        runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
      (M.reject (weightedSampleAt M.table j) = false) ∧
      (∀ i : Nat, i < j → M.reject (weightedSampleAt M.table i) = true) ∧
      (-(2 ^ 23 : Int) - 18 ≤
          samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0 (weightedSampleAt M.table j).b ∧
        samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0
            (weightedSampleAt M.table j).b ≤ (2 ^ 23 : Int) + 19) ∧
      (M.verifier.verify M.publicKey M.message
        (encodeSignedList M.payload) = true) ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList M.payload) = some s1 ∧
        M.verifier.accepted M.publicKey M.message s1) := by
  rcases weightedTable_findAccepted M.table M.reject M.accepted_weight_pos with
    ⟨j, hjlt, hfind, hjacc, hjprior⟩
  have hbounds := weightedSampleAt_bounds M.table M.candidate_bounds
  have hR := fuelRejectionLoop_sound (fuel := M.table.length)
    (sampleAt := weightedSampleAt M.table) (reject := M.reject)
    (k := j) hfind hbounds
  rcases hR with ⟨R, _, _, _, hRout⟩
  have hout := R.output_bound
  rw [hRout] at hout
  have hchain := avx2Safe5NTRU_endToEnd_512_candidate
  rcases hchain with ⟨h1, h2, h3, _⟩
  have hverify := M.verifier.verify_complete M.publicKey M.message M.payload
    M.accepted_payload
  have hvsound := M.verifier.verify_sound M.publicKey M.message
    (encodeSignedList M.payload) hverify
  exact ⟨j, hjlt, hfind, h1, h2, h3, hjacc, hjprior, hout, hverify, hvsound⟩

def concreteWeightedFIPSPipeline : WeightedFIPSPipelineModel :=
  { table := concreteWeightedTable,
    reject := concreteFuelReject,
    accepted_weight_pos := concreteWeightedTable_accepted_weight_pos,
    candidate_bounds := concreteWeightedTable_candidate_bounds,
    verifier := concreteFIPSVerifierModel,
    publicKey := [1],
    message := [],
    payload := [1],
    accepted_payload := fipsAccepted512_witness }

theorem concreteWeightedFIPSPipeline_endToEnd :
    fipsVerify512 [1] [] (encodeSignedList [1]) = true ∧
    findAccepted concreteWeightedTable.length
      (weightedSampleAt concreteWeightedTable) concreteFuelReject = some 1 := by
  have h := weightedFIPSPipeline_endToEnd concreteWeightedFIPSPipeline
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hverify, _⟩
  have hverify' : fipsVerify512 [1] [] (encodeSignedList [1]) = true := by
    simpa [concreteWeightedFIPSPipeline, concreteFIPSVerifierModel] using hverify
  exact ⟨hverify', concreteWeightedTable_findAccepted⟩




theorem weightedFIPSPipeline_withMaskKey
    (seed : Nat) (M : WeightedFIPSPipelineModel) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    (∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      M.verifier.verify M.publicKey M.message
        (encodeSignedList M.payload) = true ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList M.payload) = some s1 ∧
        M.verifier.accepted M.publicKey M.message s1)) := by
  have he := maskSeedKey_512_exec seed
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have hw := weightedFIPSPipeline_endToEnd M
  dsimp only at he hk hw ⊢
  rcases hk with ⟨_, _, _, hrec, _⟩
  rcases hw with ⟨j, hjlt, hfind, _, _, _, _, _, _, hverify, hsound⟩
  exact ⟨he, hrec, j, hjlt, hfind, hverify, hsound⟩


def fipsAccepted1024 (pk msg s1 : List Int) : Prop :=
  pk.length ≤ 1024 ∧ s1.length ≤ 1024 ∧
  sqNorm s1 + sqNorm (liftNttResidual1024 pk msg s1) ≤ fipsL2Bound1024

instance (pk msg s1 : List Int) : Decidable (fipsAccepted1024 pk msg s1) := by
  unfold fipsAccepted1024
  infer_instance

def fipsVerify1024 (pk msg : List Int) (bytes : List Nat) : Bool :=
  match decodeSignedList bytes with
  | none => false
  | some s1 => decide (fipsAccepted1024 pk msg s1)

theorem fipsVerify1024_sound {pk msg : List Int} {bytes : List Nat}
    (h : fipsVerify1024 pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      fipsAccepted1024 pk msg s1 := by
  unfold fipsVerify1024 at h
  cases hd : decodeSignedList bytes with
  | none => simp [hd] at h
  | some s1 =>
      simp only [hd] at h
      exact ⟨s1, rfl, decide_eq_true_eq.mp h⟩

theorem fipsAccepted1024_witness : fipsAccepted1024 [1] [] [1] := by
  refine ⟨by decide, by decide, ?_⟩
  exact sqNorm_witness_bound1024

theorem fipsVerify1024_complete_encoded {pk msg s1 : List Int}
    (h : fipsAccepted1024 pk msg s1) :
    fipsVerify1024 pk msg (encodeSignedList s1) = true := by
  unfold fipsVerify1024
  rw [decodeSignedList_encode]
  dsimp
  exact decide_eq_true_eq.mpr h

theorem fipsVerify1024_accepts_witness :
    fipsVerify1024 [1] [] (encodeSignedList [1]) = true := by
  apply fipsVerify1024_complete_encoded
  exact fipsAccepted1024_witness

def concreteFIPSVerifierModel1024 : FIPSVerifierModel :=
  { verify := fipsVerify1024,
    accepted := fipsAccepted1024,
    verify_sound := by
      intro pk msg bytes h
      exact fipsVerify1024_sound h,
    verify_complete := by
      intro pk msg s1 h
      exact fipsVerify1024_complete_encoded h,
    verify_accepts_witness := fipsVerify1024_accepts_witness }

def concreteWeightedFIPSPipeline1024 : WeightedFIPSPipelineModel :=
  { table := concreteWeightedTable,
    reject := concreteFuelReject,
    accepted_weight_pos := concreteWeightedTable_accepted_weight_pos,
    candidate_bounds := concreteWeightedTable_candidate_bounds,
    verifier := concreteFIPSVerifierModel1024,
    publicKey := [1],
    message := [],
    payload := [1],
    accepted_payload := fipsAccepted1024_witness }

theorem concreteWeightedFIPSPipeline1024_endToEnd :
    fipsVerify1024 [1] [] (encodeSignedList [1]) = true ∧
    findAccepted concreteWeightedTable.length
      (weightedSampleAt concreteWeightedTable) concreteFuelReject = some 1 := by
  have h := weightedFIPSPipeline_endToEnd concreteWeightedFIPSPipeline1024
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hverify, _⟩
  have hverify' : fipsVerify1024 [1] [] (encodeSignedList [1]) = true := by
    simpa [concreteWeightedFIPSPipeline1024, concreteFIPSVerifierModel1024] using hverify
  exact ⟨hverify', concreteWeightedTable_findAccepted⟩


theorem fullWeightedFIPSPipeline_maskSeedKey_endToEnd
    (seed : Nat) (M : WeightedFIPSPipelineModel) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∃ j : Nat,
      j < M.table.length ∧
      findAccepted M.table.length (weightedSampleAt M.table) M.reject = some j ∧
      M.reject (weightedSampleAt M.table j) = false ∧
      (∀ i : Nat, i < j → M.reject (weightedSampleAt M.table i) = true) ∧
      (-(2 ^ 23 : Int) - 18 ≤
          samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0 (weightedSampleAt M.table j).b ∧
        samplerzIntegerOut (weightedSampleAt M.table j).centre
            (weightedSampleAt M.table j).z0
            (weightedSampleAt M.table j).b ≤ (2 ^ 23 : Int) + 19) ∧
      M.verifier.verify M.publicKey M.message
        (encodeSignedList M.payload) = true ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList M.payload) = some s1 ∧
        M.verifier.accepted M.publicKey M.message s1)) ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have he := maskSeedKey_512_exec seed
  have hk := avx2Safe5NTRU_endToEnd_512_seedMaskKey seed
  have hw := weightedFIPSPipeline_endToEnd M
  dsimp only at he hk hw ⊢
  rcases hk with ⟨h1, h2, h3, h4, h5⟩
  rcases hw with ⟨j, hjlt, hfind, _, _, _, hr0, hrp, hbound, hver, hsound⟩
  exact ⟨he, h4, h1, h2, h3,
    ⟨j, hjlt, hfind, hr0, hrp, hbound, hver, hsound⟩, h5⟩


theorem concreteWeightedFIPSPipeline1024_withMaskKey (seed : Nat) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) ∧
    (∃ j : Nat,
      j < concreteWeightedTable.length ∧
      findAccepted concreteWeightedTable.length
        (weightedSampleAt concreteWeightedTable) concreteFuelReject = some j ∧
      fipsVerify1024 [1] [] (encodeSignedList [1]) = true ∧
      (∃ s1 : List Int,
        decodeSignedList (encodeSignedList [1]) = some s1 ∧
        fipsAccepted1024 [1] [] s1)) := by
  have h := weightedFIPSPipeline_withMaskKey seed concreteWeightedFIPSPipeline1024
  dsimp only at h ⊢
  rcases h with ⟨he, hrec, j, hjlt, hfind, hverify, hsound⟩
  have hverify' : fipsVerify1024 [1] [] (encodeSignedList [1]) = true := by
    simpa [concreteWeightedFIPSPipeline1024, concreteFIPSVerifierModel1024] using hverify
  rcases hsound with ⟨s1, hdec, hacc⟩
  have hacc' : fipsAccepted1024 [1] [] s1 := by
    simpa [concreteWeightedFIPSPipeline1024, concreteFIPSVerifierModel1024] using hacc
  exact ⟨he, hrec, j, hjlt, hfind, hverify', s1, hdec, hacc'⟩


theorem sqNorm_cons (x : Int) (xs : List Int) :
    sqNorm (x :: xs) = x.natAbs * x.natAbs + sqNorm xs := by
  unfold sqNorm
  have hfold : ∀ (l : List Int) (acc : Nat),
      l.foldl (fun acc y => acc + y.natAbs * y.natAbs) acc =
        acc + l.foldl (fun acc y => acc + y.natAbs * y.natAbs) 0 := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons y ys ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih (acc + y.natAbs * y.natAbs), ih (0 + y.natAbs * y.natAbs)]
        omega
  have h := hfold xs (0 + x.natAbs * x.natAbs)
  simpa [List.foldl_cons] using h

theorem sqNorm_le_of_getD_natAbs_le {a b : List Int}
    (hlen : a.length = b.length)
    (h : ∀ i, i < a.length → (b.getD i 0).natAbs ≤ (a.getD i 0).natAbs) :
    sqNorm b ≤ sqNorm a := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp [sqNorm]
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hhead : y.natAbs ≤ x.natAbs := by
            have := h 0 (by simp)
            simpa [List.getD] using this
          have htail : ∀ i, i < xs.length →
              (ys.getD i 0).natAbs ≤ (xs.getD i 0).natAbs := by
            intro i hi
            have := h (i + 1) (by simp [hi])
            simpa [List.getD] using this
          have ih' := ih hlen' htail
          rw [sqNorm_cons, sqNorm_cons]
          have hmul : y.natAbs * y.natAbs ≤ x.natAbs * x.natAbs :=
            Nat.mul_le_mul hhead hhead
          omega

theorem sqNorm_eq_zero_of_getD_zero {l : List Int}
    (h : ∀ i, i < l.length → l.getD i 0 = 0) : sqNorm l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : x = 0 := by
        have := h 0 (by simp)
        simpa [List.getD] using this
      have htail : ∀ i, i < xs.length → xs.getD i 0 = 0 := by
        intro i hi
        have := h (i + 1) (by simp [hi])
        simpa [List.getD] using this
      rw [sqNorm_cons, hx, ih htail]
      rfl

def fipsAccepted512Coeff (pk msg s1 : List Int) : Prop :=
  pk.length ≤ 512 ∧ s1.length ≤ 512 ∧
  sqNorm s1 + sqNorm (hashNtruS2 pk msg s1) ≤ fipsL2Bound512

def fipsAccepted1024Coeff (pk msg s1 : List Int) : Prop :=
  pk.length ≤ 1024 ∧ s1.length ≤ 1024 ∧
  sqNorm s1 + sqNorm (hashNtruS2N 1024 pk msg s1) ≤ fipsL2Bound1024

theorem liftNttResidual512_sqNorm_le_coeff (pk msg s1 : List Int)
    (hpk : pk.length ≤ 512) (hs1 : s1.length ≤ 512) :
    sqNorm (liftNttResidual512 pk msg s1) ≤ sqNorm (hashNtruS2 pk msg s1) := by
  apply sqNorm_le_of_getD_natAbs_le
  · unfold hashNtruS2
    rw [liftNttResidual512_length, FipsQ.foldMod_length]
  · intro i hi
    have hlen := liftNttResidual512_length pk msg s1
    have hhashlen : (hashNtruS2 pk msg s1).length = 512 := by
      unfold hashNtruS2
      exact FipsQ.foldMod_length 512 _
    have hi512 : i < 512 := by omega
    have hlift : (liftNttResidual512 pk msg s1).getD i 0 =
        zpLift ((nttResidual512Z pk msg s1).getD i zzero) := by
      unfold liftNttResidual512
      exact map_zpLift_getD (by rw [nttResidual512Z_length]; exact hi512)
    have hcong := nttResidual512Z_getD pk msg s1 hpk hs1 i hi512
    rw [hlift, hcong]
    exact zpLift_zpOfInt_natAbs_le ((hashNtruS2 pk msg s1).getD i 0)

theorem liftNttResidual1024_sqNorm_le_coeff (pk msg s1 : List Int)
    (hpk : pk.length ≤ 1024) (hs1 : s1.length ≤ 1024) :
    sqNorm (liftNttResidual1024 pk msg s1) ≤ sqNorm (hashNtruS2N 1024 pk msg s1) := by
  apply sqNorm_le_of_getD_natAbs_le
  · unfold hashNtruS2N
    rw [liftNttResidual1024_length, FipsQ.foldMod_length]
  · intro i hi
    have hlen := liftNttResidual1024_length pk msg s1
    have hhashlen : (hashNtruS2N 1024 pk msg s1).length = 1024 := by
      unfold hashNtruS2N
      exact FipsQ.foldMod_length 1024 _
    have hi1024 : i < 1024 := by omega
    have hlift : (liftNttResidual1024 pk msg s1).getD i 0 =
        zpLift ((nttResidual1024Z pk msg s1).getD i zzero) := by
      unfold liftNttResidual1024
      exact map_zpLift_getD (by rw [nttResidual1024Z_length]; exact hi1024)
    have hcong := nttResidual1024Z_getD pk msg s1 hpk hs1 i hi1024
    rw [hlift, hcong]
    exact zpLift_zpOfInt_natAbs_le ((hashNtruS2N 1024 pk msg s1).getD i 0)

theorem fipsAccepted512Coeff_imp_ntt {pk msg s1 : List Int}
    (h : fipsAccepted512Coeff pk msg s1) : fipsAccepted512 pk msg s1 := by
  rcases h with ⟨hpk, hs1, hnorm⟩
  refine ⟨hpk, hs1, ?_⟩
  have hle := liftNttResidual512_sqNorm_le_coeff pk msg s1 hpk hs1
  omega

theorem fipsAccepted1024Coeff_imp_ntt {pk msg s1 : List Int}
    (h : fipsAccepted1024Coeff pk msg s1) : fipsAccepted1024 pk msg s1 := by
  rcases h with ⟨hpk, hs1, hnorm⟩
  refine ⟨hpk, hs1, ?_⟩
  have hle := liftNttResidual1024_sqNorm_le_coeff pk msg s1 hpk hs1
  omega

theorem fipsAccepted512_iff_coeff_of_centered (pk msg s1 : List Int)
    (hpk : pk.length ≤ 512) (hs1 : s1.length ≤ 512)
    (hcent : listAbsLe 6144 (hashNtruS2 pk msg s1)) :
    fipsAccepted512 pk msg s1 ↔ fipsAccepted512Coeff pk msg s1 := by
  constructor
  · intro h
    rcases h with ⟨hpk', hs1', hnorm⟩
    refine ⟨hpk', hs1', ?_⟩
    have heq := liftNttResidual512_eq_hash_of_centered pk msg s1 hpk hs1 hcent
    rw [← heq]
    exact hnorm
  · exact fipsAccepted512Coeff_imp_ntt

theorem fipsAccepted1024_iff_coeff_of_centered (pk msg s1 : List Int)
    (hpk : pk.length ≤ 1024) (hs1 : s1.length ≤ 1024)
    (hcent : listAbsLe 6144 (hashNtruS2N 1024 pk msg s1)) :
    fipsAccepted1024 pk msg s1 ↔ fipsAccepted1024Coeff pk msg s1 := by
  constructor
  · intro h
    rcases h with ⟨hpk', hs1', hnorm⟩
    refine ⟨hpk', hs1', ?_⟩
    have heq := liftNttResidual1024_eq_hash_of_centered pk msg s1 hpk hs1 hcent
    rw [← heq]
    exact hnorm
  · exact fipsAccepted1024Coeff_imp_ntt

theorem hashNtruS2_12289_eq :
    hashNtruS2 [12289] [] [1] =
      (-12289) :: List.replicate 511 (0 : Int) := by
  unfold hashNtruS2
  native_decide

theorem sqNorm_hashNtruS2_12289 :
    sqNorm (hashNtruS2 [12289] [] [1]) = 12289 * 12289 := by
  rw [hashNtruS2_12289_eq, sqNorm_cons]
  native_decide

theorem liftNttResidual512_12289_getD_zero (i : Nat)
    (hi : i < (liftNttResidual512 [12289] [] [1]).length) :
    (liftNttResidual512 [12289] [] [1]).getD i 0 = 0 := by
  have hi512 : i < 512 := by rwa [liftNttResidual512_length] at hi
  have hlift : (liftNttResidual512 [12289] [] [1]).getD i 0 =
      zpLift ((nttResidual512Z [12289] [] [1]).getD i zzero) := by
    unfold liftNttResidual512
    exact map_zpLift_getD (by rw [nttResidual512Z_length]; exact hi512)
  have hcong := nttResidual512Z_getD [12289] [] [1] (by decide) (by decide) i hi512
  have hget : (hashNtruS2 [12289] [] [1]).getD i 0 =
      ((-12289) :: List.replicate 511 (0 : Int)).getD i 0 := by
    rw [hashNtruS2_12289_eq]
  have hzp0 : zpOfInt ((hashNtruS2 [12289] [] [1]).getD i 0) = zzero := by
    rw [hget]
    cases i with
    | zero =>
        change zpOfInt (-12289) = zzero
        have hneg : (-12289 : Int) = -(FP : Int) := rfl
        rw [hneg, zpOfInt_neg, zpOfInt_fp]
        decide
    | succ i =>
        change zpOfInt ((List.replicate 511 (0 : Int)).getD i 0) = zzero
        rw [getD_replicate_zero, zpOfInt_zero]
  rw [hlift]
  rw [hcong]
  rw [hzp0]
  unfold zpLift
  rfl

theorem sqNorm_liftNttResidual512_12289 :
    sqNorm (liftNttResidual512 [12289] [] [1]) = 0 := by
  apply sqNorm_eq_zero_of_getD_zero
  exact liftNttResidual512_12289_getD_zero

theorem fipsAccepted512_ntt_not_coeff_witness :
    fipsAccepted512 [12289] [] [1] ∧
    ¬ fipsAccepted512Coeff [12289] [] [1] := by
  constructor
  · refine ⟨by decide, by decide, ?_⟩
    rw [sqNorm_liftNttResidual512_12289]
    decide
  · intro h
    rcases h with ⟨_, _, hnorm⟩
    rw [sqNorm_hashNtruS2_12289] at hnorm
    have hs1norm : sqNorm [1] = 1 := by decide
    rw [hs1norm] at hnorm
    have hbig : 34034726 < 1 + 12289 * 12289 := by decide
    have hbound : fipsL2Bound512 = 34034726 := rfl
    rw [hbound] at hnorm
    omega


theorem hashNtruS2N_1024_12289_eq :
    hashNtruS2N 1024 [12289] [] [1] =
      (-12289) :: List.replicate 1023 (0 : Int) := by
  unfold hashNtruS2N
  native_decide

theorem sqNorm_hashNtruS2N_1024_12289 :
    sqNorm (hashNtruS2N 1024 [12289] [] [1]) = 12289 * 12289 := by
  rw [hashNtruS2N_1024_12289_eq, sqNorm_cons]
  native_decide

theorem liftNttResidual1024_12289_getD_zero (i : Nat)
    (hi : i < (liftNttResidual1024 [12289] [] [1]).length) :
    (liftNttResidual1024 [12289] [] [1]).getD i 0 = 0 := by
  have hi1024 : i < 1024 := by
    have hlen := liftNttResidual1024_length [12289] [] [1]
    omega
  have hlift : (liftNttResidual1024 [12289] [] [1]).getD i 0 =
      zpLift ((nttResidual1024Z [12289] [] [1]).getD i zzero) := by
    unfold liftNttResidual1024
    exact map_zpLift_getD (by rw [nttResidual1024Z_length]; exact hi1024)
  have hcong := nttResidual1024Z_getD [12289] [] [1] (by decide) (by decide) i hi1024
  have hget : (hashNtruS2N 1024 [12289] [] [1]).getD i 0 =
      ((-12289) :: List.replicate 1023 (0 : Int)).getD i 0 := by
    rw [hashNtruS2N_1024_12289_eq]
  have hzp0 : zpOfInt ((hashNtruS2N 1024 [12289] [] [1]).getD i 0) = zzero := by
    rw [hget]
    cases i with
    | zero =>
        change zpOfInt (-12289) = zzero
        have hneg : (-12289 : Int) = -(FP : Int) := rfl
        rw [hneg, zpOfInt_neg, zpOfInt_fp]
        decide
    | succ i =>
        change zpOfInt ((List.replicate 1023 (0 : Int)).getD i 0) = zzero
        rw [getD_replicate_zero, zpOfInt_zero]
  rw [hlift, hcong, hzp0]
  unfold zpLift
  rfl

theorem sqNorm_liftNttResidual1024_12289 :
    sqNorm (liftNttResidual1024 [12289] [] [1]) = 0 := by
  apply sqNorm_eq_zero_of_getD_zero
  exact liftNttResidual1024_12289_getD_zero

theorem fipsAccepted1024_ntt_not_coeff_witness :
    fipsAccepted1024 [12289] [] [1] ∧
    ¬ fipsAccepted1024Coeff [12289] [] [1] := by
  constructor
  · refine ⟨by decide, by decide, ?_⟩
    rw [sqNorm_liftNttResidual1024_12289]
    decide
  · intro h
    rcases h with ⟨_, _, hnorm⟩
    rw [sqNorm_hashNtruS2N_1024_12289] at hnorm
    have hs1norm : sqNorm [1] = 1 := by decide
    rw [hs1norm] at hnorm
    have hbig : 70265242 < 1 + 12289 * 12289 := by decide
    have hbound : fipsL2Bound1024 = 70265242 := rfl
    rw [hbound] at hnorm
    omega

end FixedPoint
