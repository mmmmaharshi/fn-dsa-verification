/-
  FixedPoint/FipsRejectionWeights.lean

  Concrete FIPS 206 Table 5 base-sampler weights extracted from the
  79-bit cumulative thresholds used by `fndsa_gaussian0_helper` in
  `sign_sampler.c`.  The table has 19 outcomes z0 = 0..18; each weight
  is a difference of consecutive cumulative thresholds and the total
  weight is 2^79.  We instantiate the proved almost-sure termination
  theorem for a concrete tail-rejection predicate on this distribution.
-/

import FixedPoint.RejectionDistribution

namespace FixedPoint

/-- Rows of Table 5 (Distribution for BaseSampler), high/mid/low
    31/24/24-bit chunks from `sign_sampler.c`. -/
def fipsGauss0Rows : List (Nat × Nat × Nat) :=
  [ (1375468055, 6936092, 9176346),
    (711562636, 1023934, 15582455),
    (289335016, 4826132, 14746371),
    (90749601, 12313548, 10843417),
    (21676598, 5732767, 9419414),
    (3908963, 11171514, 6206010),
    (529006, 11146683, 11891888),
    (53503, 15610582, 11661180),
    (4032, 7095613, 11671091),
    (225, 16701698, 407118),
    (9, 6787688, 1638204),
    (0, 4870085, 8687822),
    (0, 111406, 13946073),
    (0, 1887, 12017202),
    (0, 23, 11452285),
    (0, 0, 3689579),
    (0, 0, 25354),
    (0, 0, 129) ]

def fipsGauss0Threshold (row : Nat × Nat × Nat) : Nat :=
  row.1 * 2 ^ 48 + row.2.1 * 2 ^ 24 + row.2.2

def fipsTable5Thresholds : List Nat :=
  fipsGauss0Rows.map fipsGauss0Threshold

def fipsTable5WeightsFromThresholdsAux : Nat → List Nat → List Nat
  | _, [] => []
  | prev, t :: ts => (prev - t) :: fipsTable5WeightsFromThresholdsAux t ts

def fipsTable5Weights : List Nat :=
  fipsTable5WeightsFromThresholdsAux (2 ^ 79) (fipsTable5Thresholds ++ [0])

theorem fipsTable5Weights_explicit :
    fipsTable5Weights =
      [ 217303070943569958402790,
        186872762450292858830883,
        118846509442305415234036,
        55896824936582965071338,
        19442322021167257729667,
        5001144556581406443612,
        951373318274608086410,
        133842120959049565492,
        13924991430326999369,
        1071414072985772005,
        60964924455466770,
        2565446823079534,
        79837380199413,
        1837425847975,
        31273295541,
        393638674,
        3664225,
        25225,
        129 ] := by
  native_decide

theorem fipsTable5Weights_sum :
    fipsTable5Weights.sum = 2 ^ 79 := by
  rw [fipsTable5Weights_explicit]
  native_decide

def fipsTable5Candidate (z0 : Int) : RejectionCandidate :=
  { z0 := z0, b := false, centre := 0 }

def fipsTable5Table : List (RejectionCandidate × Nat) :=
  (List.range 19).map (fun (k : Nat) =>
    (fipsTable5Candidate (k : Int), fipsTable5Weights.getD k 0))

/-- Concrete tail rejection on Table 5 outcomes: reject `z0 ≥ 16`. -/
def fipsTable5TailReject (c : RejectionCandidate) : Bool :=
  decide (16 ≤ c.z0 ∧ c.z0 ≤ 18)

theorem fipsTable5Table_weights :
    totalWeight fipsTable5Table = 2 ^ 79 ∧
    acceptedWeight fipsTable5TailReject fipsTable5Table =
      604462909807314583663509 ∧
    rejectedWeight fipsTable5TailReject fipsTable5Table = 3689579 := by
  native_decide

theorem fipsTable5Table_accepted_weight_pos :
    0 < acceptedWeight fipsTable5TailReject fipsTable5Table := by
  rw [fipsTable5Table_weights.2.1]
  decide

theorem fipsTable5Table_almostSureTermination_of_accepted_pos
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject fipsTable5Table) :
    AlmostSureTermination reject fipsTable5Table :=
  rejection_almost_sure_termination fipsTable5Table reject hpos

theorem fipsTable5Table_almostSureTermination :
    AlmostSureTermination fipsTable5TailReject fipsTable5Table :=
  rejection_almost_sure_termination fipsTable5Table fipsTable5TailReject
    fipsTable5Table_accepted_weight_pos

theorem fipsTable5Table_tail_tends_to_zero :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability fipsTable5TailReject fipsTable5Table n <
        (1 : Rat) / (k : Rat) :=
  rejectionTail_tends_to_zero fipsTable5Table fipsTable5TailReject
    fipsTable5Table_accepted_weight_pos


theorem fipsTable5Table_tail_tends_to_zero_of_accepted_pos
    (reject : RejectionCandidate → Bool)
    (hpos : 0 < acceptedWeight reject fipsTable5Table) :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability reject fipsTable5Table n <
        (1 : Rat) / (k : Rat) :=
  rejectionTail_tends_to_zero fipsTable5Table reject hpos


def samplerZAccept (c : RejectionCandidate) : Bool :=
  decide (0 ≤ c.expNegX ∧ 0 ≤ c.ccs ∧ c.u ≤ c.ccs * c.expNegX)

def fipsSignatureReject (c : RejectionCandidate) : Bool :=
  !(samplerZAccept c)

def samplerZCandidateFor (z0 : Int) : RejectionCandidate :=
  { z0 := z0, b := false, centre := 0,
    invSigma2 := 0, invSigma0Sq := 0, ccs := (1 : Rat), u := (0 : Rat), expNegX := (1 : Rat) }

def samplerZTable : List (RejectionCandidate × Nat) :=
  (List.range 19).map (fun (k : Nat) =>
    (samplerZCandidateFor (Int.ofNat k), fipsTable5Weights.getD k 0))

theorem samplerZTable_weights :
    totalWeight samplerZTable = 2^79 ∧
    acceptedWeight fipsSignatureReject samplerZTable = 2^79 ∧
    rejectedWeight fipsSignatureReject samplerZTable = 0 := by
  native_decide

theorem samplerZTable_accepted_pos :
    0 < acceptedWeight fipsSignatureReject samplerZTable := by
  rw [samplerZTable_weights.2.1]; decide

theorem samplerZTable_almostSureTermination :
    AlmostSureTermination fipsSignatureReject samplerZTable :=
  rejection_almost_sure_termination samplerZTable fipsSignatureReject samplerZTable_accepted_pos

theorem samplerZTable_tail_tends_to_zero :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability fipsSignatureReject samplerZTable n < (1 : Rat) / (k : Rat) :=
  rejectionTail_tends_to_zero samplerZTable fipsSignatureReject samplerZTable_accepted_pos



theorem fipsSignatureReject_accepted_pos :
    0 < acceptedWeight fipsSignatureReject fipsTable5Table := by
  rw [show acceptedWeight fipsSignatureReject fipsTable5Table = 2^79 by native_decide]
  decide

theorem fipsSignatureRejectTable_almostSureTermination :
    AlmostSureTermination fipsSignatureReject fipsTable5Table :=
  fipsTable5Table_almostSureTermination_of_accepted_pos fipsSignatureReject
    fipsSignatureReject_accepted_pos

theorem fipsSignatureRejectTable_tail_tends_to_zero :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability fipsSignatureReject fipsTable5Table n <
        (1 : Rat) / (k : Rat) :=
  fipsTable5Table_tail_tends_to_zero_of_accepted_pos fipsSignatureReject
    fipsSignatureReject_accepted_pos

structure FipsSamplerZOracle where
  reject : RejectionCandidate → Bool
  accepted_pos : 0 < acceptedWeight reject fipsTable5Table

theorem FipsSamplerZOracle_almostSureTermination (O : FipsSamplerZOracle) :
    AlmostSureTermination O.reject fipsTable5Table :=
  fipsTable5Table_almostSureTermination_of_accepted_pos O.reject O.accepted_pos

theorem FipsSamplerZOracle_tail_tends_to_zero (O : FipsSamplerZOracle) :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability O.reject fipsTable5Table n <
        (1 : Rat) / (k : Rat) :=
  fipsTable5Table_tail_tends_to_zero_of_accepted_pos O.reject O.accepted_pos


def fipsBerExpAccept (c : RejectionCandidate) : Bool :=
  decide (c.berWord < c.berThreshold)

def fipsBerExpReject (c : RejectionCandidate) : Bool :=
  !(fipsBerExpAccept c)

def fipsBerExpCandidateFor (z0 : Int) : RejectionCandidate :=
  { z0 := z0, b := false, centre := 0,
    berThreshold := 1, berWord := 0 }

def fipsBerExpTable : List (RejectionCandidate × Nat) :=
  (List.range 19).map (fun (k : Nat) =>
    (fipsBerExpCandidateFor (Int.ofNat k), fipsTable5Weights.getD k 0))

theorem fipsBerExpTable_weights :
    totalWeight fipsBerExpTable = 2^79 ∧
    acceptedWeight fipsBerExpReject fipsBerExpTable = 2^79 ∧
    rejectedWeight fipsBerExpReject fipsBerExpTable = 0 := by
  native_decide

theorem fipsBerExpTable_accepted_pos :
    0 < acceptedWeight fipsBerExpReject fipsBerExpTable := by
  rw [fipsBerExpTable_weights.2.1]; decide

theorem fipsBerExpTable_almostSureTermination :
    AlmostSureTermination fipsBerExpReject fipsBerExpTable :=
  rejection_almost_sure_termination fipsBerExpTable fipsBerExpReject fipsBerExpTable_accepted_pos

theorem fipsBerExpTable_tail_tends_to_zero :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability fipsBerExpReject fipsBerExpTable n < (1 : Rat) / (k : Rat) :=
  rejectionTail_tends_to_zero fipsBerExpTable fipsBerExpReject fipsBerExpTable_accepted_pos


def fipsExpmCoeffs : List Nat :=
  [ 0x00000004741183A3,
    0x00000036548CFC06,
    0x0000024FDCBF140A,
    0x0000171D939DE045,
    0x0000D00CF58F6F84,
    0x000680681CF796E3,
    0x002D82D8305B0FEA,
    0x011111110E066FD0,
    0x0555555555070F00,
    0x155555555581FF00,
    0x400000000002B400,
    0x7FFFFFFFFFFF4800,
    0x8000000000000000 ]

def hiMul64 (a b : Nat) : Nat := (a * b) / 2^64

def approxExpP63 (x ccs : Nat) : Nat :=
  match fipsExpmCoeffs with
  | [] => 0
  | c0 :: rest =>
      hiMul64 (rest.foldl (fun y c => c - hiMul64 y x) c0) ccs

theorem fipsExpmCoeffs_length : fipsExpmCoeffs.length = 13 := by native_decide

theorem approxExpP63_zero_example :
    approxExpP63 0 (2^63) = 2^62 := by native_decide


def berByteShifts : List Nat := [56, 48, 40, 32, 24, 16, 8, 0]

def berByteCompareAux (z : Nat) : List Nat → List Nat → Bool
  | [], _ => false
  | _, [] => false
  | sh :: shs, w :: ws =>
      let bz := (z / 2^sh) % 256
      if w = bz then berByteCompareAux z shs ws else decide (w < bz)

def berByteCompare (z : Nat) (bytes : List Nat) : Bool :=
  berByteCompareAux z berByteShifts bytes

theorem berByteCompare_witness_lt :
    berByteCompare 100 [0, 0, 0, 0, 0, 0, 0, 99] = true := by native_decide

theorem berByteCompare_equal_false :
    berByteCompare 100 [0, 0, 0, 0, 0, 0, 0, 100] = false := by native_decide

theorem berByteCompare_exhausted_false :
    berByteCompare 100 [0, 0, 0, 0, 0, 0, 0, 100, 5] = false := by native_decide


def fipsRxLog2Limbs : Nat × Nat × Nat := (3520035244, 2977044471, 0)
def fipsRxInvLog2Limbs : Nat × Nat × Nat := (3090145655, 1901360722, 1)

def limbsValue (p : Nat × Nat × Nat) : Nat :=
  p.1 + p.2.1 * 2^32 + p.2.2 * 2^64

theorem fipsRxLog2_value :
    limbsValue fipsRxLog2Limbs = 12786308645202655660 := by native_decide

theorem fipsRxInvLog2_value :
    limbsValue fipsRxInvLog2Limbs = 26613026195688644983 := by native_decide

def berExpThreshold (x ccs s : Nat) : Nat :=
  (((approxExpP63 x ccs) * 2) - 1) / 2^s

theorem berExpThreshold_zero:
    ∀ x ccs : Nat, berExpThreshold x ccs 0 = ((approxExpP63 x ccs) * 2) - 1 := by
  intro x ccs; unfold berExpThreshold; simp


def fipsLog2Q64 : Int := 12786308645202655660
def fipsInvLog2Q64 : Int := 26613026195688644983

def berLog2Step (x : Int) : Int × Int :=
  let t := Int.fdiv (x * fipsInvLog2Q64) (2^64)
  let s := Int.fdiv t (2^64)
  let r := x - s * fipsLog2Q64
  (s, r)

theorem berLog2Step_zero : berLog2Step 0 = (0, 0) := by native_decide

theorem berLog2Step_two_log2 :
    berLog2Step (2 * fipsLog2Q64) = (1, fipsLog2Q64) := by native_decide


theorem berByteCompareAux_nil (z : Nat) (shifts : List Nat) :
    berByteCompareAux z shifts [] = false := by
  cases shifts <;> rfl

theorem berByteCompareAux_no_shifts (z : Nat) (ws : List Nat) :
    berByteCompareAux z [] ws = false := by
  cases ws <;> rfl

theorem berByteCompareAux_cons_diff (z sh : Nat) (shs ws : List Nat) (w : Nat)
    (h : w ≠ (z / 2^sh) % 256) :
    berByteCompareAux z (sh :: shs) (w :: ws) = decide (w < (z / 2^sh) % 256) := by
  simp [berByteCompareAux, h]

theorem berByteCompareAux_cons_eq (z sh : Nat) (shs ws : List Nat) (w : Nat)
    (h : w = (z / 2^sh) % 256) :
    berByteCompareAux z (sh :: shs) (w :: ws) = berByteCompareAux z shs ws := by
  simp [berByteCompareAux, h]

theorem berByteCompare_nil (z : Nat) : berByteCompare z [] = false := rfl


theorem berByteCompareAux_take (z : Nat) (shifts : List Nat) (bytes : List Nat) :
    berByteCompareAux z shifts bytes =
      berByteCompareAux z shifts (bytes.take shifts.length) := by
  induction shifts generalizing bytes with
  | nil => simp [berByteCompareAux]
  | cons sh shs ih =>
      cases bytes with
      | nil => rfl
      | cons w ws =>
          simp only [List.length_cons, List.take_succ_cons]
          -- both unfold berByteCompareAux; need decide if w=bz then use ih
          by_cases h : w = (z / 2^sh) % 256
          · simp [berByteCompareAux, h, ih ws]
          · simp [berByteCompareAux, h]

theorem berByteCompare_length_eq (z : Nat) (bytes : List Nat) :
    berByteCompare z bytes = berByteCompare z (bytes.take 8) := by
  unfold berByteCompare
  exact berByteCompareAux_take z berByteShifts bytes


def bytesWord8 (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b) 0

theorem berByteCompare_word_sample_lt :
    berByteCompare 0x0102030405060708 [1, 2, 3, 4, 5, 6, 7, 7] =
      decide (bytesWord8 [1, 2, 3, 4, 5, 6, 7, 7] < 0x0102030405060708) := by
  native_decide

theorem berByteCompare_word_sample_eq :
    berByteCompare 0x0102030405060708 [1, 2, 3, 4, 5, 6, 7, 8] =
      decide (bytesWord8 [1, 2, 3, 4, 5, 6, 7, 8] < 0x0102030405060708) := by
  native_decide

theorem berByteCompare_word_sample_extra :
    berByteCompare 0x0102030405060708 [1, 2, 3, 4, 5, 6, 7, 8, 99] =
      decide (bytesWord8 ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat) < 0x0102030405060708) := by
  native_decide


def byteAt (z k : Nat) : Nat := (z / 2^(8*k)) % 256

theorem byteAt_zero (z : Nat) : byteAt z 0 = z % 256 := by
  simp [byteAt]

theorem byteAt_seven {z : Nat} (hz : z < 2^64) : byteAt z 7 = z / 2^56 := by
  unfold byteAt
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^56)]
  have : 256 * 2^56 = 2^64 := by native_decide
  rw [this]
  exact hz


def berShifts : Nat → List Nat
  | 0 => []
  | n + 1 => (8 * n) :: berShifts n

def byteWord : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, w :: ws => w * 2^(8*n) + byteWord n ws

theorem berShifts_eight : berShifts 8 = berByteShifts := by native_decide

theorem compareAux_base (z w : Nat) (ws : List Nat) (hz : z < 2^8) :
    berByteCompareAux z (berShifts 1) (w :: ws) = decide (byteWord 1 (w :: ws) < z) := by
  simp [berByteCompareAux, berShifts, byteWord, Nat.mod_eq_of_lt hz]
  by_cases h : w = z
  · subst w; simp
  · simp [h]

theorem byteWord_eight (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    byteWord 8 [b0,b1,b2,b3,b4,b5,b6,b7] =
      bytesWord8 [b0,b1,b2,b3,b4,b5,b6,b7] := by
  simp [byteWord, bytesWord8]; omega

theorem approxExpP63_zero (ccs : Nat) :
    approxExpP63 0 ccs = (2^63 * ccs) / 2^64 := by
  simp [approxExpP63, fipsExpmCoeffs, hiMul64]

theorem approxExpP63_zero_lt (ccs : Nat) (h : ccs < 2^64) :
    approxExpP63 0 ccs < 2^63 := by
  rw [approxExpP63_zero]
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)]
  have hm : 2^63 * ccs < 2^63 * 2^64 := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2^63)
  have he : 2^63 * 2^64 = 2^63 * 2^64 := rfl
  exact hm

theorem byteAt_mod_pow (z n k : Nat) (hk : k < n) :
    byteAt (z % 2^(8*n)) k = byteAt z k := by
  unfold byteAt
  let C : Nat := 2^(8*k)
  let B : Nat := 2^(8*n)
  have hCpos : 0 < C := by dsimp [C]; exact Nat.pow_pos (by decide : 0 < 2)
  have hz := Nat.div_add_mod z B
  -- z = B * (z/B) + z%B
  have hCdividesB : B = C * 2^(8*(n-k)) := by
    dsimp [B, C]
    -- n = k + (n-k)
    have hn : 8*n = 8*k + 8*(n-k) := by omega
    rw [hn, Nat.pow_add]
  have hD : B * (z/B) = C * (2^(8*(n-k)) * (z/B)) := by
    rw [hCdividesB]; ac_rfl
  have hz2 : z = z % B + B * (z/B) :=
    hz.symm.trans (Nat.add_comm (B * (z/B)) (z % B))
  have hdiv : z / C = (z % B) / C + 2^(8*(n-k)) * (z/B) := by
    have h1 := congrArg (fun t : Nat => t / C) hz2
    rw [hD, Nat.add_mul_div_left _ _ hCpos] at h1
    exact h1
  -- show exponent ≥8 so factor divisible by256
  have hnk : 1 ≤ n - k := by omega
  let D := 2^(8*(n-k)-8) * (z/B)
  have hpow : 2^(8*(n-k)) = 256 * 2^(8*(n-k)-8) := by
    have h1 : 2^(8*(n-k)) = 2^((8*(n-k)-8) + 8) :=
      congrArg (fun e : Nat => 2^e) (by omega)
    have h256 : (2 : Nat)^8 = 256 := by native_decide
    calc
      2^(8*(n-k)) = 2^((8*(n-k)-8) + 8) := h1
      _ = 2^(8*(n-k)-8) * 2^8 := Nat.pow_add _ _ _
      _ = 2^(8*(n-k)-8) * 256 := by rw [h256]
      _ = 256 * 2^(8*(n-k)-8) := Nat.mul_comm _ _
  have hmod : (z % B / C + 2^(8*(n-k)) * (z/B)) % 256 =
      (z % B / C) % 256 := by
    rw [hpow]
    rw [show (z % B / C + 256 * 2^(8*(n-k)-8) * (z/B)) =
      (z % B / C + 256 * (2^(8*(n-k)-8) * (z/B))) by ac_rfl]
    exact Nat.add_mul_mod_self_left (z % B / C) 256 (2^(8*(n-k)-8) * (z/B))
  have hright : (z / C) % 256 = (z % B / C) % 256 := by
    rw [hdiv]
    -- need rewrite sum order matching hmod; hdiv has (z%B)/C + D
    have hD' : 2^(8*(n-k)) * (z/B) =
        256 * (2^(8*(n-k)-8) * (z/B)) := by
      rw [hpow]; ac_rfl
    rw [hD']
    exact Nat.add_mul_mod_self_left (z % B / C) 256 (2^(8*(n-k)-8) * (z/B))
  dsimp [B, C] at hright
  exact hright.symm


theorem byteWord_lt (n : Nat) (ws : List Nat)
    (hw : ∀ w ∈ ws, w < 256) :
    byteWord n ws < 2^(8*n) := by
  induction n generalizing ws with
  | zero =>
      cases ws <;> simp [byteWord]
  | succ n ih =>
      cases ws with
      | nil => exact Nat.pow_pos (by decide : 0 < 2)
      | cons w ws =>
          have hw' : w < 256 := hw w (by simp)
          have hrest : ∀ x ∈ ws, x < 256 := by
            intro x hx; exact hw x (by simp [hx])
          have hih := ih ws hrest
          have hpow : (2:Nat)^(8*(n+1)) = 256 * 2^(8*n) := by
            have h : 8*(n+1) = 8 + 8*n := by omega
            rw [h, Nat.pow_add]
          rw [byteWord, hpow]
          have hwle : w * 2^(8*n) ≤ 255 * 2^(8*n) :=
            Nat.mul_le_mul_right _ (by omega)
          have h255 : (255:Nat) * 2^(8*n) + (2^(8*n)) = 256 * 2^(8*n) := by omega
          omega

theorem berByteCompareAux_congr (n : Nat) (z z' : Nat) (bytes : List Nat)
    (h : ∀ k : Nat, k < n → byteAt z k = byteAt z' k) :
    berByteCompareAux z (berShifts n) bytes =
      berByteCompareAux z' (berShifts n) bytes := by
  induction n generalizing z z' bytes with
  | zero => simp [berShifts, berByteCompareAux]
  | succ n ih =>
      cases bytes with
      | nil => rfl
      | cons w ws =>
          have hn : berShifts (n+1) = (8*n) :: berShifts n := rfl
          rw [hn]
          have hbyte : ((z / 2^(8*n)) % 256) = ((z' / 2^(8*n)) % 256) := by
            have hh := h n (by omega)
            unfold byteAt at hh
            exact hh
          have hrest : ∀ k : Nat, k < n → byteAt z k = byteAt z' k :=
            fun k hk => h k (by omega)
          by_cases hw : w = ((z / 2^(8*n)) % 256)
          · have hw' : w = ((z' / 2^(8*n)) % 256) := by rw [← hbyte]; exact hw
            unfold berByteCompareAux
            dsimp only
            rw [if_pos hw, if_pos hw']
            exact ih z z' ws hrest
          · have hw' : w ≠ ((z' / 2^(8*n)) % 256) := by
              intro hh; apply hw; rw [hbyte]; exact hh
            unfold berByteCompareAux
            dsimp only
            rw [if_neg hw, if_neg hw', hbyte]


theorem compareAux_word (n : Nat) :
    ∀ (z : Nat) (ws : List Nat),
      z < 2^(8*(n+1)) →
      (∀ w ∈ ws, w < 256) →
      ws.length ≥ n+1 →
      berByteCompareAux z (berShifts (n+1)) ws =
        decide (byteWord (n+1) ws < z) := by
  induction n with
  | zero =>
      intro z ws hz hb hlen
      cases ws with
      | nil => simp at hlen
      | cons w rest => exact compareAux_base z w rest hz
  | succ n ih =>
      intro z ws hz hb hlen
      cases ws with
      | nil => simp at hlen
      | cons w rest =>
          let K := 2^(8*(n+1))
          let lo := z % K
          let hi := z / K
          have hKpos : 0 < K := by dsimp [K]; exact Nat.pow_pos (by decide : 0 < 2)
          have hKval : K = 2^(8*(n+1)) := rfl
          have hzpow : z < 256 * K := by
            have h : 8*(n+2) = 8 + 8*(n+1) := by omega
            have e : (2:Nat)^(8*(n+2)) = 256 * K := by
              dsimp [K]
              rw [h, Nat.pow_add]
            rw [← e]; exact hz
          have hhilt : hi < 256 := by
            dsimp [hi]
            rw [Nat.div_lt_iff_lt_mul hKpos]
            simpa [Nat.mul_comm] using hzpow
          have hlolt : lo < K := by dsimp [lo]; exact Nat.mod_lt _ hKpos
          have hbw : w < 256 := hb w (by simp)
          have hbrest : ∀ x ∈ rest, x < 256 := by
            intro x hx; exact hb x (by simp [hx])
          have hrestlen : rest.length ≥ n+1 := by
            simp at hlen; omega
          have hwlt : byteWord (n+1) rest < K := by
            dsimp [K]; exact byteWord_lt (n+1) rest hbrest
          have hsh : berShifts (n+2) = (8*(n+1)) :: berShifts (n+1) := rfl
          have hmod : (z / 2^(8*(n+1))) % 256 = hi := by
            dsimp [hi]
            exact Nat.mod_eq_of_lt hhilt
          have hdecword : byteWord (n+2) (w::rest) = w*K + byteWord (n+1) rest := by
            dsimp [K]; rfl
          rw [hdecword]
          have hcomp : berByteCompareAux z (berShifts (n+2)) (w::rest)
              = decide (w*K + byteWord (n+1) rest < z) := by
            rw [hsh]
            unfold berByteCompareAux
            dsimp only
            by_cases hweq : w = hi
            · have hmodw : w = (z / 2^(8*(n+1))) % 256 := by rw [hmod, hweq]
              rw [if_pos hmodw]
              -- congruence to lo
              have hcongr : ∀ k : Nat, k < n+1 → byteAt z k = byteAt lo k := by
                intro k hk
                dsimp [lo, K]
                exact (byteAt_mod_pow z (n+1) k hk).symm
              have hc := berByteCompareAux_congr (n+1) z lo rest hcongr
              rw [hc]
              have hih := ih lo rest (by dsimp [lo]; exact hlolt) hbrest hrestlen
              rw [hih]
              -- relate decide conditions
              have hz' : z = w*K + lo := by
                have hdm := Nat.div_add_mod z K
                dsimp [lo, hi] at *
                -- hdm: K * (z / K) + z % K = z
                rw [← hweq] at hdm
                rw [Nat.mul_comm K w] at hdm
                exact hdm.symm
              rw [hz']
              by_cases hlt : byteWord (n+1) rest < lo
              · have hlt2 : w*K + byteWord (n+1) rest < w*K + lo := by omega
                rw [decide_eq_true hlt, decide_eq_true hlt2]
              · have hlt2 : ¬ (w*K + byteWord (n+1) rest < w*K + lo) := by omega
                rw [decide_eq_false hlt, decide_eq_false hlt2]
            · have hmodw : w ≠ (z / 2^(8*(n+1))) % 256 := by
                intro hh; apply hweq; rw [← hmod]; exact hh
              rw [if_neg hmodw]
              rw [hmod]
              -- need decide(w < hi) equals decide word < z
              have hz' : z = hi*K + lo := by
                have hdm := Nat.div_add_mod z K
                dsimp [lo, hi] at *
                rw [Nat.mul_comm K (z / K)] at hdm
                exact hdm.symm
              rw [hz']
              have hd : decide (w < hi) = decide (w*K + byteWord (n+1) rest < hi*K + lo) := by
                by_cases hlt : w < hi
                · have hlt2 : w*K + byteWord (n+1) rest < hi*K + lo := by
                    have hw1 : w + 1 ≤ hi := by omega
                    have hm := Nat.mul_le_mul_right K hw1
                    have hstep : w*K + K = (w+1)*K := by rw [Nat.add_mul, Nat.one_mul]
                    have hwK : w*K + byteWord (n+1) rest < w*K + K := by omega
                    omega
                  rw [decide_eq_true hlt, decide_eq_true hlt2]
                · have hge : hi < w := by omega
                  have hw1 : hi + 1 ≤ w := by omega
                  have hm := Nat.mul_le_mul_right K hw1
                  have hstep : hi*K + K = (hi+1)*K := by rw [Nat.add_mul, Nat.one_mul]
                  have hzlt : hi*K + lo < hi*K + K := by omega
                  have hlt2 : ¬ (w*K + byteWord (n+1) rest < hi*K + lo) := by omega
                  rw [decide_eq_false hlt, decide_eq_false hlt2]
              exact hd
          exact hcomp


theorem byteWord_eight_list (bs : List Nat) (h : bs.length = 8) :
    byteWord 8 bs = bytesWord8 bs := by
  cases bs with
  | nil => simp at h
  | cons b0 bs =>
  cases bs with
  | nil => simp at h
  | cons b1 bs =>
  cases bs with
  | nil => simp at h
  | cons b2 bs =>
  cases bs with
  | nil => simp at h
  | cons b3 bs =>
  cases bs with
  | nil => simp at h
  | cons b4 bs =>
  cases bs with
  | nil => simp at h
  | cons b5 bs =>
  cases bs with
  | nil => simp at h
  | cons b6 bs =>
  cases bs with
  | nil => simp at h
  | cons b7 bs =>
      simp at h
      subst bs
      simp [byteWord, bytesWord8]
      omega

theorem berByteCompare_eq_whole_word (z : Nat) (bs : List Nat)
    (hz : z < 2^64) (hb : ∀ w ∈ bs, w < 256) (hlen : bs.length ≥ 8) :
    berByteCompare z bs =
      decide (bytesWord8 (bs.take 8) < z) := by
  rw [berByteCompare_length_eq z bs]
  have htlen : (bs.take 8).length = 8 := by
    rw [List.length_take]; omega
  have htb : ∀ w ∈ bs.take 8, w < 256 := by
    intro w hw
    exact hb w (List.mem_of_mem_take hw)
  have h := compareAux_word 7 z (bs.take 8) (by simpa using hz) htb (by omega)
  unfold berByteCompare
  rw [← berShifts_eight]
  rw [h]
  rw [byteWord_eight_list (bs.take 8) htlen]


theorem fold_step_le (l : List Nat) (x y0 : Nat)
    (hy0 : y0 ≤ 2^63)
    (hc : ∀ c ∈ l, c ≤ 2^63) :
    l.foldl (fun y c => c - hiMul64 y x) y0 ≤ 2^63 := by
  induction l generalizing y0 with
  | nil => simpa using hy0
  | cons c rest ih =>
      have hc0 : c ≤ 2^63 := hc c (by simp)
      have hcrest : ∀ d ∈ rest, d ≤ 2^63 := by
        intro d hd; exact hc d (by simp [hd])
      have hstep : c - hiMul64 y0 x ≤ 2^63 :=
        Nat.le_trans (Nat.sub_le c (hiMul64 y0 x)) hc0
      have h := ih (c - hiMul64 y0 x) hstep hcrest
      simpa [List.foldl] using h

theorem fipsExpmCoeffs_le :
    ∀ c ∈ fipsExpmCoeffs, c ≤ 2^63 := by
  native_decide

theorem approxExpP63_lt (x ccs : Nat) (hx : x < 2^64) (hc : ccs < 2^64) :
    approxExpP63 x ccs < 2^63 := by
  unfold approxExpP63
  -- match list
  have hco : fipsExpmCoeffs = (0x00000004741183A3) :: fipsExpmCoeffs.tail := by
    native_decide
  rw [hco]
  have htail : ∀ c ∈ fipsExpmCoeffs.tail, c ≤ 2^63 := by
    intro c hc'
    apply fipsExpmCoeffs_le c
    have : c ∈ fipsExpmCoeffs := by
      rw [hco]
      exact List.mem_cons_of_mem _ hc'
    exact this
  have hfold := fold_step_le fipsExpmCoeffs.tail x 0x00000004741183A3 (by native_decide) htail
  -- hfold: tail.foldl ... ≤2^63
  have hy : fipsExpmCoeffs.tail.foldl (fun y c => c - hiMul64 y x) 0x00000004741183A3 ≤ 2^63 := hfold
  dsimp only [hiMul64]
  -- goal (y * ccs)/2^64 <2^63
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)]
  have hmul : fipsExpmCoeffs.tail.foldl (fun y c => c - hiMul64 y x) 0x00000004741183A3 * ccs
      ≤ 2^63 * ccs := Nat.mul_le_mul_right ccs hy
  have hccs : 2^63 * ccs < 2^63 * 2^64 :=
    Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 2^63)
  exact Nat.lt_of_le_of_lt hmul hccs


def fipsBerExpFullReject (c : RejectionCandidate) : Bool :=
  !(berByteCompare (berExpThreshold c.berX c.berCcs c.berS) c.berBytes)

def fipsBerExpFullCandidateFor (z0 : Int) : RejectionCandidate :=
  { z0 := z0, b := false, centre := 0,
    berBytes := [0,0,0,0,0,0,0,0], berX := 0, berCcs := 2^63, berS := 0 }

def fipsBerExpFullTable : List (RejectionCandidate × Nat) :=
  (List.range 19).map (fun (k : Nat) =>
    (fipsBerExpFullCandidateFor (Int.ofNat k), fipsTable5Weights.getD k 0))

theorem fipsBerExpFullTable_weights :
    totalWeight fipsBerExpFullTable = 2^79 ∧
    acceptedWeight fipsBerExpFullReject fipsBerExpFullTable = 2^79 ∧
    rejectedWeight fipsBerExpFullReject fipsBerExpFullTable = 0 := by
  native_decide

theorem fipsBerExpFullTable_accepted_pos :
    0 < acceptedWeight fipsBerExpFullReject fipsBerExpFullTable := by
  rw [fipsBerExpFullTable_weights.2.1]; decide

theorem fipsBerExpFullTable_almostSureTermination :
    AlmostSureTermination fipsBerExpFullReject fipsBerExpFullTable :=
  rejection_almost_sure_termination fipsBerExpFullTable fipsBerExpFullReject fipsBerExpFullTable_accepted_pos

theorem fipsBerExpFullTable_tail_tends_to_zero :
    ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      rejectionTailProbability fipsBerExpFullReject fipsBerExpFullTable n < (1 : Rat) / (k : Rat) :=
  rejectionTail_tends_to_zero fipsBerExpFullTable fipsBerExpFullReject fipsBerExpFullTable_accepted_pos


theorem berExpThreshold_lt (x ccs s : Nat) (hx : x < 2^64) (hc : ccs < 2^64) :
    berExpThreshold x ccs s < 2^64 := by
  unfold berExpThreshold
  have h := approxExpP63_lt x ccs hx hc
  have h2 : approxExpP63 x ccs * 2 - 1 < 2^64 := by omega
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h2


theorem approxExpP63_le_ccs (x c1 c2 : Nat) (h : c1 ≤ c2) :
    approxExpP63 x c1 ≤ approxExpP63 x c2 := by
  unfold approxExpP63 hiMul64
  have hred : fipsExpmCoeffs = (0x00000004741183A3) :: fipsExpmCoeffs.tail := by native_decide
  rw [hred]
  simp only
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)


theorem approxExpP63_quarter_sample :
    approxExpP63 (2^62) (2^63) = 3591584682430697744 := by native_decide


end FixedPoint
