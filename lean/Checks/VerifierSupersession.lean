import FixedPoint.FipsHashToPoint
namespace FixedPoint
open FipsQ

theorem messageHashPolyFull_nil_getD : ∀ (n : Nat), n ≤ 12289 → ∀ i : Nat, i < n →
    (messageHashPolyFull n []).getD i 0 = (i : Int) := by
  intro n
  induction n with
  | zero => intro hn i hi; simp at hi
  | succ n ih =>
      intro hn i hi
      cases i with
      | zero =>
          simp [messageHashPolyFull, messageHashCoeff]
      | succ j =>
          have hj : j < n := by omega
          -- Show getD j+1 of succ n equals getD j of the mapped tail
          have hstep : (messageHashPolyFull (n+1) []).getD (j+1) 0 =
              ((List.range n).map (fun j : Nat => (messageHashCoeff ([] ++ [(j + 1 : Int)]) : Int))).getD j 0 := by
            simp [messageHashPolyFull]
          rw [hstep]
          have hin : j < (List.range n).length := by simp [hj]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
          simp only [List.getElem_map, List.getElem_range]
          have hcoeff : messageHashCoeff ([] ++ [(j + 1 : Int)]) = j + 1 := by
            rw [List.nil_append, messageHashCoeff_single]
            rw [show (j : Int) + 1 = ((j + 1 : Nat) : Int) by omega, Int.natAbs_natCast]
            have : j + 1 < 12289 := by omega
            exact Nat.mod_eq_of_lt this
          rw [hcoeff]
          simp
  where
    messageHashCoeff_single (x : Int) : messageHashCoeff [x] = x.natAbs % 12289 := by
      unfold messageHashCoeff; simp

theorem nttMul512_nil_getD (i : Nat) (hi : i < 512) :
    (nttMul512 [] []).getD i zzero = zzero := by
  have hl : ([] : List Int).length ≤ 512 := by simp
  have h := nttMul512_getD [] [] hl hl i hi
  rw [h]
  have hpoly : polyMul ([] : List Int) [] = [] := rfl
  rw [hpoly]
  have hfold : (foldMod 512 ([] : List Int)).getD i 0 = 0 := by
    rw [foldMod_getD_of_length_le (by simp) hi]
    simp
  rw [hfold]
  rfl

theorem liftNttResidual512Full_nil_getD (i : Nat) (hi : i < 512) :
    (liftNttResidual512Full [] [] []).getD i 0 = (i : Int) := by
  unfold liftNttResidual512Full
  have hlen : (nttResidual512ZFull [] [] []).length = 512 := by
    simp [nttResidual512ZFull]
  have hi_len : i < (nttResidual512ZFull [] [] []).length := by rw [hlen]; exact hi
  have hmap : (List.map zpLift (nttResidual512ZFull [] [] [])).getD i 0 =
      zpLift ((nttResidual512ZFull [] [] []).getD i zzero) := by
    exact map_zpLift_getD hi_len -- theorem maybe namespace FipsQ opened? try
  rw [hmap]
  -- evaluate residual getD
  have hres : (nttResidual512ZFull [] [] []).getD i zzero = zpOfInt (i : Int) := by
    unfold nttResidual512ZFull
    rw [FipsQ.getD_range_map _ hi]
    have hm := messageHashPolyFull_nil_getD 512 (by omega) i hi
    rw [hm]
    have hnt := nttMul512_nil_getD i hi
    rw [hnt]
    -- zadd (zpOfInt i) (zneg zzero) = zpOfInt i
    have hnegz : zneg zzero = zzero := by
      apply Fin.ext
      simp [zneg, zzero, FP]
    rw [hnegz, zadd_zero]
  rw [hres]
  have hbounds : -(6144 : Int) ≤ (i : Int) ∧ (i : Int) ≤ 6144 := by omega
  exact zpLift_zpOfInt_of_bounds hbounds.1 hbounds.2


theorem hashNtruS2_nil_getD (i : Nat) (hi : i < 512) :
    (hashNtruS2 [] [] []).getD i 0 = 0 := by
  unfold hashNtruS2
  have hsub : polySub (messageHashPoly []) (polyMul ([] : List Int) []) = [0] := by
    unfold messageHashPoly messageHashCoeff polyMul polySub polyAdd polyNeg
    rfl
  rw [hsub]
  have hlen : ([0] : List Int).length ≤ 512 := by simp
  rw [foldMod_getD_of_length_le hlen hi]
  cases i with
  | zero => rfl
  | succ j => rfl

theorem liftNttResidual512_nil_zero_getD (i : Nat) (hi : i < 512) :
    (liftNttResidual512 [] [] []).getD i 0 = 0 := by
  have hlen : (nttResidual512Z [] [] []).length = 512 := by simp [nttResidual512Z]
  unfold liftNttResidual512
  have hmap := map_zpLift_getD (l := nttResidual512Z [] [] []) (i := i) (by rw [hlen]; exact hi)
  rw [hmap]
  have hres := nttResidual512Z_getD [] [] [] (by simp) (by simp) i hi
  rw [hres, hashNtruS2_nil_getD i hi]
  rfl


theorem sqNorm_range512 :
    sqNorm ((List.range 512).map (fun i : Nat => (i : Int))) = 44608256 := by
  native_decide

theorem liftFull512_nil_sqNorm_ge :
    34034727 ≤ sqNorm (liftNttResidual512Full [] [] []) := by
  have hlen1 : (liftNttResidual512Full [] [] []).length = 512 := by
    simp [liftNttResidual512Full, nttResidual512ZFull]
  have hlen2 : ((List.range 512).map (fun i : Nat => (i : Int))).length = 512 := by
    rw [List.length_map, List.length_range]
  have hlen : (liftNttResidual512Full [] [] []).length =
      ((List.range 512).map (fun i : Nat => (i : Int))).length := by rw [hlen1, hlen2]
  have hle : sqNorm ((List.range 512).map (fun i : Nat => (i : Int))) ≤
      sqNorm (liftNttResidual512Full [] [] []) := by
    apply sqNorm_le_of_getD_natAbs_le hlen
    intro i hi
    have hi512 : i < 512 := by
      have htmp := hi
      rw [hlen1] at htmp
      exact htmp
    have hiLen : i < ((List.range 512).map (fun j : Nat => (j : Int))).length := by
      rw [List.length_map, List.length_range]; exact hi512
    have hL : ((List.range 512).map (fun j : Nat => (j : Int))).getD i 0 = (i : Int) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLen]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hR : (liftNttResidual512Full [] [] []).getD i 0 = (i : Int) :=
      liftNttResidual512Full_nil_getD i hi512
    rw [hL, hR]
    exact Nat.le_refl _
  rw [sqNorm_range512] at hle
  omega

theorem not_fipsAccepted512Full_nil :
    ¬ fipsAccepted512Full [] [] [] := by
  intro h
  rcases h with ⟨_, _, hnorm⟩
  have hge := liftFull512_nil_sqNorm_ge
  have hzero : sqNorm ([] : List Int) = 0 := rfl
  rw [hzero] at hnorm
  have hbound : fipsL2Bound512 = 34034726 := rfl
  rw [hbound] at hnorm
  omega

theorem sqNorm_liftNttResidual512_nil :
    sqNorm (liftNttResidual512 [] [] []) = 0 := by
  apply sqNorm_eq_zero_of_getD_zero
  intro i hi
  have hlen : (liftNttResidual512 [] [] []).length = 512 := by
    simp [liftNttResidual512, nttResidual512Z]
  have hi512 : i < 512 := by rw [← hlen]; exact hi
  exact liftNttResidual512_nil_zero_getD i hi512

theorem fipsVerify512Canonical_ne_legacy_witness :
    fipsVerify512 [] [] (encodeSignedList []) = true ∧
      fipsVerify512Canonical [] [] (encodeSignedList []) = false := by
  constructor
  · apply fipsVerify512_complete_encoded
    refine ⟨by simp, by simp, ?_⟩
    rw [sqNorm_liftNttResidual512_nil]
    have hzero : sqNorm ([] : List Int) = 0 := rfl
    rw [hzero]
    decide
  · unfold fipsVerify512Canonical fipsVerify512Full
    rw [decodeSignedList_encode]
    simp [not_fipsAccepted512Full_nil]

theorem nttMul1024_nil_getD (i : Nat) (hi : i < 1024) :
    (nttMul1024 [] []).getD i zzero = zzero := by
  have hl : ([] : List Int).length ≤ 1024 := by simp
  have h := nttMul1024_getD [] [] hl hl i hi
  rw [h]
  have hpoly : polyMul ([] : List Int) [] = [] := rfl
  rw [hpoly]
  have hfold : (foldMod 1024 ([] : List Int)).getD i 0 = 0 := by
    rw [foldMod_getD_of_length_le (by simp) hi]; simp
  rw [hfold]; rfl

theorem liftNttResidual1024Full_nil_getD (i : Nat) (hi : i < 1024) :
    (liftNttResidual1024Full [] [] []).getD i 0 = (i : Int) := by
  unfold liftNttResidual1024Full
  have hlen : (nttResidual1024ZFull [] [] []).length = 1024 := by
    simp [nttResidual1024ZFull]
  have hi_len : i < (nttResidual1024ZFull [] [] []).length := by rw [hlen]; exact hi
  have hmap := map_zpLift_getD (l := nttResidual1024ZFull [] [] []) (i := i) hi_len
  rw [show (List.map zpLift (nttResidual1024ZFull [] [] [])).getD i 0 = zpLift ((nttResidual1024ZFull [] [] []).getD i zzero) from hmap]
  have hres : (nttResidual1024ZFull [] [] []).getD i zzero = zpOfInt (i : Int) := by
    unfold nttResidual1024ZFull
    rw [FipsQ.getD_range_map _ hi]
    have hm := messageHashPolyFull_nil_getD 1024 (by omega) i hi
    rw [hm]
    have hnt := nttMul1024_nil_getD i hi
    rw [hnt]
    have hnegz : zneg zzero = zzero := by
      apply Fin.ext
      simp [zneg, zzero, FP]
    rw [hnegz, zadd_zero]
  rw [hres]
  have hbounds : -(6144 : Int) ≤ (i : Int) ∧ (i : Int) ≤ 6144 := by omega
  exact zpLift_zpOfInt_of_bounds hbounds.1 hbounds.2

theorem hashNtruS2N_nil_getD (i : Nat) (hi : i < 1024) :
    (hashNtruS2N 1024 [] [] []).getD i 0 = 0 := by
  unfold hashNtruS2N
  have hsub : polySub (messageHashPoly []) (polyMul ([] : List Int) []) = [0] := by
    unfold messageHashPoly messageHashCoeff polyMul polySub polyAdd polyNeg
    rfl
  rw [hsub]
  have hlen : ([0] : List Int).length ≤ 1024 := by simp
  rw [foldMod_getD_of_length_le hlen hi]
  cases i with
  | zero => rfl
  | succ j => rfl

theorem liftNttResidual1024_nil_zero_getD (i : Nat) (hi : i < 1024) :
    (liftNttResidual1024 [] [] []).getD i 0 = 0 := by
  have hlenZ : (nttResidual1024Z [] [] []).length = 1024 := by simp [nttResidual1024Z]
  unfold liftNttResidual1024
  have hmap := map_zpLift_getD (l := nttResidual1024Z [] [] []) (i := i) (by rw [hlenZ]; exact hi)
  have hmap' : (List.map zpLift (nttResidual1024Z [] [] [])).getD i 0 =
      zpLift ((nttResidual1024Z [] [] []).getD i zzero) := hmap
  rw [hmap']
  have hres := nttResidual1024Z_getD [] [] [] (by simp) (by simp) i hi
  rw [hres, hashNtruS2N_nil_getD i hi]
  rfl

theorem sqNorm_range1024 :
    sqNorm ((List.range 1024).map (fun i : Nat => (i : Int))) = 357389824 := by
  native_decide

theorem liftFull1024_nil_sqNorm_ge :
    70265243 ≤ sqNorm (liftNttResidual1024Full [] [] []) := by
  have hlen1 : (liftNttResidual1024Full [] [] []).length = 1024 := by
    simp [liftNttResidual1024Full, nttResidual1024ZFull]
  have hlen2 : ((List.range 1024).map (fun i : Nat => (i : Int))).length = 1024 := by
    rw [List.length_map, List.length_range]
  have hlen : (liftNttResidual1024Full [] [] []).length =
      ((List.range 1024).map (fun i : Nat => (i : Int))).length := by rw [hlen1, hlen2]
  have hle : sqNorm ((List.range 1024).map (fun i : Nat => (i : Int))) ≤
      sqNorm (liftNttResidual1024Full [] [] []) := by
    apply sqNorm_le_of_getD_natAbs_le hlen
    intro i hi
    have hi1024 : i < 1024 := by
      have htmp := hi; rw [hlen1] at htmp; exact htmp
    have hiLen : i < ((List.range 1024).map (fun j : Nat => (j : Int))).length := by
      rw [List.length_map, List.length_range]; exact hi1024
    have hL : ((List.range 1024).map (fun j : Nat => (j : Int))).getD i 0 = (i : Int) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLen]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hR : (liftNttResidual1024Full [] [] []).getD i 0 = (i : Int) :=
      liftNttResidual1024Full_nil_getD i hi1024
    rw [hL, hR]
    exact Nat.le_refl _
  rw [sqNorm_range1024] at hle
  omega

theorem not_fipsAccepted1024Full_nil :
    ¬ fipsAccepted1024Full [] [] [] := by
  intro h
  rcases h with ⟨_, _, hnorm⟩
  have hge := liftFull1024_nil_sqNorm_ge
  have hzero : sqNorm ([] : List Int) = 0 := rfl
  rw [hzero] at hnorm
  have hbound : fipsL2Bound1024 = 70265242 := rfl
  rw [hbound] at hnorm
  omega

theorem sqNorm_liftNttResidual1024_nil :
    sqNorm (liftNttResidual1024 [] [] []) = 0 := by
  apply sqNorm_eq_zero_of_getD_zero
  intro i hi
  have hlen : (liftNttResidual1024 [] [] []).length = 1024 := by
    simp [liftNttResidual1024, nttResidual1024Z]
  have hi1024 : i < 1024 := by rw [← hlen]; exact hi
  exact liftNttResidual1024_nil_zero_getD i hi1024

theorem fipsVerify1024Canonical_ne_legacy_witness :
    fipsVerify1024 [] [] (encodeSignedList []) = true ∧
      fipsVerify1024Canonical [] [] (encodeSignedList []) = false := by
  constructor
  · apply fipsVerify1024_complete_encoded
    refine ⟨by simp, by simp, ?_⟩
    rw [sqNorm_liftNttResidual1024_nil]
    have hzero : sqNorm ([] : List Int) = 0 := rfl
    rw [hzero]
    decide
  · unfold fipsVerify1024Canonical fipsVerify1024Full
    rw [decodeSignedList_encode]
    simp [not_fipsAccepted1024Full_nil]

end FixedPoint
