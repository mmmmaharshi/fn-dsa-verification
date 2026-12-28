import FixedPoint.SigningVerifierModel
open FixedPoint

namespace FixedPoint
open FipsQ

def messageHashPolyFull (n : Nat) (msg : List Int) : List Int :=
  match n with
  | 0 => []
  | n + 1 =>
      (messageHashCoeff msg : Int) ::
        (List.range n).map (fun (j : Nat) => (messageHashCoeff (msg ++ [(j + 1 : Int)]) : Int))

theorem messageHashPolyFull_length (n : Nat) (msg : List Int) :
    (messageHashPolyFull n msg).length = n := by
  cases n with
  | zero => rfl
  | succ n => simp [messageHashPolyFull, List.length_map, List.length_range]

theorem messageHashPolyFull_bound (n : Nat) (msg : List Int) :
    listAbsLe 12289 (messageHashPolyFull n msg) := by
  intro x hx
  cases n with
  | zero => simp [messageHashPolyFull] at hx
  | succ n =>
      simp [messageHashPolyFull] at hx
      rcases hx with rfl | hx
      · have hlt : messageHashCoeff msg < 12289 := messageHashCoeff_lt msg
        have hnonneg : 0 ≤ (messageHashCoeff msg : Int) := Int.natCast_nonneg _
        have hle : (messageHashCoeff msg : Int) ≤ 12289 := by omega
        rw [Int.natAbs_natCast]
        omega
      · rcases hx with ⟨j, _, rfl⟩
        have hlt : messageHashCoeff (msg ++ [(j + 1 : Int)]) < 12289 :=
          messageHashCoeff_lt (msg ++ [(j + 1 : Int)])
        have hnonneg : 0 ≤ (messageHashCoeff (msg ++ [(j + 1 : Int)]) : Int) := Int.natCast_nonneg _
        have hle : (messageHashCoeff (msg ++ [(j + 1 : Int)]) : Int) ≤ 12289 := by omega
        rw [Int.natAbs_natCast]
        omega

theorem messageHashPolyFull_one (msg : List Int) :
    messageHashPolyFull 1 msg = messageHashPoly msg := by
  rfl

def hashNtruS2Full (n : Nat) (pk msg s1 : List Int) : List Int :=
  foldMod n (polySub (messageHashPolyFull n msg) (polyMul pk s1))

theorem hashNtruS2Full_length (n : Nat) (pk msg s1 : List Int) :
    (hashNtruS2Full n pk msg s1).length = n := by
  unfold hashNtruS2Full
  exact FipsQ.foldMod_length n _

def nttResidual512ZFull (pk msg s1 : List Int) : List ZP :=
  (List.range 512).map (fun i =>
    zadd (zpOfInt ((messageHashPolyFull 512 msg).getD i 0))
      (zneg ((nttMul512 pk s1).getD i zzero)))

def liftNttResidual512Full (pk msg s1 : List Int) : List Int :=
  (nttResidual512ZFull pk msg s1).map zpLift

theorem nttResidual512ZFull_getD (pk msg s1 : List Int)
    (hpk : pk.length ≤ 512) (hs1 : s1.length ≤ 512)
    (i : Nat) (hi : i < 512) :
    (nttResidual512ZFull pk msg s1).getD i zzero =
      zpOfInt ((hashNtruS2Full 512 pk msg s1).getD i 0) := by
  unfold nttResidual512ZFull
  rw [FipsQ.getD_range_map _ hi]
  unfold hashNtruS2Full
  rw [foldMod_polySub_getD]
  rw [zpOfInt_sub]
  rw [FipsQ.nttMul512_getD pk s1 hpk hs1 i hi]
  have hlen : (messageHashPolyFull 512 msg).length ≤ 512 := by
    rw [messageHashPolyFull_length]; omega
  rw [foldMod_getD_of_length_le hlen hi]

def fipsAccepted512Full (pk msg s1 : List Int) : Prop :=
  pk.length ≤ 512 ∧ s1.length ≤ 512 ∧
  sqNorm s1 + sqNorm (liftNttResidual512Full pk msg s1) ≤ fipsL2Bound512

instance (pk msg s1 : List Int) : Decidable (fipsAccepted512Full pk msg s1) := by
  unfold fipsAccepted512Full
  infer_instance

def fipsVerify512Full (pk msg : List Int) (bytes : List Nat) : Bool :=
  match decodeSignedList bytes with
  | none => false
  | some s1 => decide (fipsAccepted512Full pk msg s1)

theorem fipsVerify512Full_sound {pk msg : List Int} {bytes : List Nat}
    (h : fipsVerify512Full pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      fipsAccepted512Full pk msg s1 := by
  unfold fipsVerify512Full at h
  cases hd : decodeSignedList bytes with
  | none => simp [hd] at h
  | some s1 =>
      simp only [hd] at h
      exact ⟨s1, rfl, decide_eq_true_eq.mp h⟩

theorem fipsVerify512Full_complete_encoded {pk msg s1 : List Int}
    (h : fipsAccepted512Full pk msg s1) :
    fipsVerify512Full pk msg (encodeSignedList s1) = true := by
  unfold fipsVerify512Full
  rw [decodeSignedList_encode]
  dsimp
  exact decide_eq_true_eq.mpr h

def nttResidual1024ZFull (pk msg s1 : List Int) : List ZP :=
  (List.range 1024).map (fun i =>
    zadd (zpOfInt ((messageHashPolyFull 1024 msg).getD i 0))
      (zneg ((nttMul1024 pk s1).getD i zzero)))

def liftNttResidual1024Full (pk msg s1 : List Int) : List Int :=
  (nttResidual1024ZFull pk msg s1).map zpLift

theorem nttResidual1024ZFull_getD (pk msg s1 : List Int)
    (hpk : pk.length ≤ 1024) (hs1 : s1.length ≤ 1024)
    (i : Nat) (hi : i < 1024) :
    (nttResidual1024ZFull pk msg s1).getD i zzero =
      zpOfInt ((hashNtruS2Full 1024 pk msg s1).getD i 0) := by
  unfold nttResidual1024ZFull
  rw [FipsQ.getD_range_map _ hi]
  unfold hashNtruS2Full
  rw [foldMod_polySub_getD]
  rw [zpOfInt_sub]
  rw [FipsQ.nttMul1024_getD pk s1 hpk hs1 i hi]
  have hlen : (messageHashPolyFull 1024 msg).length ≤ 1024 := by
    rw [messageHashPolyFull_length]; omega
  rw [foldMod_getD_of_length_le hlen hi]

def fipsAccepted1024Full (pk msg s1 : List Int) : Prop :=
  pk.length ≤ 1024 ∧ s1.length ≤ 1024 ∧
  sqNorm s1 + sqNorm (liftNttResidual1024Full pk msg s1) ≤ fipsL2Bound1024

instance (pk msg s1 : List Int) : Decidable (fipsAccepted1024Full pk msg s1) := by
  unfold fipsAccepted1024Full
  infer_instance

def fipsVerify1024Full (pk msg : List Int) (bytes : List Nat) : Bool :=
  match decodeSignedList bytes with
  | none => false
  | some s1 => decide (fipsAccepted1024Full pk msg s1)

theorem fipsVerify1024Full_sound {pk msg : List Int} {bytes : List Nat}
    (h : fipsVerify1024Full pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      fipsAccepted1024Full pk msg s1 := by
  unfold fipsVerify1024Full at h
  cases hd : decodeSignedList bytes with
  | none => simp [hd] at h
  | some s1 =>
      simp only [hd] at h
      exact ⟨s1, rfl, decide_eq_true_eq.mp h⟩

theorem fipsVerify1024Full_complete_encoded {pk msg s1 : List Int}
    (h : fipsAccepted1024Full pk msg s1) :
    fipsVerify1024Full pk msg (encodeSignedList s1) = true := by
  unfold fipsVerify1024Full
  rw [decodeSignedList_encode]
  dsimp
  exact decide_eq_true_eq.mpr h



theorem hashNtruS2Full_ne_hashNtruS2_witness :
    ∃ (pk msg s1 : List Int),
      (hashNtruS2Full 512 pk msg s1).getD 1 0 ≠ (hashNtruS2 pk msg s1).getD 1 0 :=
  ⟨[], [], [], by native_decide⟩



def fipsVerify512Canonical (pk msg : List Int) (bytes : List Nat) : Bool :=
  fipsVerify512Full pk msg bytes

def fipsVerify1024Canonical (pk msg : List Int) (bytes : List Nat) : Bool :=
  fipsVerify1024Full pk msg bytes

theorem fipsVerify512Canonical_sound {pk msg : List Int} {bytes : List Nat}
    (h : fipsVerify512Canonical pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      fipsAccepted512Full pk msg s1 :=
  fipsVerify512Full_sound h

theorem fipsVerify1024Canonical_sound {pk msg : List Int} {bytes : List Nat}
    (h : fipsVerify1024Canonical pk msg bytes = true) :
    ∃ s1 : List Int,
      decodeSignedList bytes = some s1 ∧
      fipsAccepted1024Full pk msg s1 :=
  fipsVerify1024Full_sound h

theorem fipsVerify512Canonical_complete_encoded {pk msg s1 : List Int}
    (h : fipsAccepted512Full pk msg s1) :
    fipsVerify512Canonical pk msg (encodeSignedList s1) = true :=
  fipsVerify512Full_complete_encoded h

theorem fipsVerify1024Canonical_complete_encoded {pk msg s1 : List Int}
    (h : fipsAccepted1024Full pk msg s1) :
    fipsVerify1024Canonical pk msg (encodeSignedList s1) = true :=
  fipsVerify1024Full_complete_encoded h




theorem fipsVerify512Canonical_eq_true_iff {pk msg : List Int} {bytes : List Nat} :
    fipsVerify512Canonical pk msg bytes = true ↔
      ∃ s1 : List Int, decodeSignedList bytes = some s1 ∧
        fipsAccepted512Full pk msg s1 := by
  unfold fipsVerify512Canonical fipsVerify512Full
  cases hd : decodeSignedList bytes with
  | none => simp [hd]
  | some s1 => simp [hd]
theorem fipsVerify1024Canonical_eq_true_iff {pk msg : List Int} {bytes : List Nat} :
    fipsVerify1024Canonical pk msg bytes = true ↔
      ∃ s1 : List Int, decodeSignedList bytes = some s1 ∧
        fipsAccepted1024Full pk msg s1 := by
  unfold fipsVerify1024Canonical fipsVerify1024Full
  cases hd : decodeSignedList bytes with
  | none => simp [hd]
  | some s1 => simp [hd]



end FixedPoint
