/-
  FixedPoint/FinFieldRoot.lean

  Concrete FIPS-degree exact root-of-unity model: the prime field F_18433
  (18433 = 9*2048 + 1).  The element z = 17660 has order 2048, so
  z^1024 = -1 and w = z^2 = 7673 satisfies w^512 = -1.
-/

import FixedPoint.NTRUFFTRing

namespace FixedPoint

abbrev FP : Nat := 18433

abbrev ZP := Fin FP

theorem nat_add_assoc_mod (a b c : Nat) (ha : a < FP) (hc : c < FP) :
    ((a + b) % FP + c) % FP = (a + (b + c) % FP) % FP := by
  have hc' : c % FP = c := Nat.mod_eq_of_lt hc
  have ha' : a % FP = a := Nat.mod_eq_of_lt ha
  have hL : ((a + b) % FP + c) % FP = ((a + b) % FP + c % FP) % FP := by
    rw [hc']
  rw [hL, ← Nat.add_mod (a + b) c FP, Nat.add_assoc]
  rw [Nat.add_mod a (b + c) FP, ha']

theorem nat_mul_assoc_mod (a b c : Nat) (hc : c < FP) :
    ((a * b) % FP * c) % FP = (a * (b * c % FP)) % FP := by
  have hc' : c % FP = c := Nat.mod_eq_of_lt hc
  have hL : ((a * b) % FP * c) % FP =
      ((a * b) % FP * (c % FP)) % FP := by rw [hc']
  rw [hL, ← Nat.mul_mod (a * b) c FP, Nat.mul_assoc]
  rw [Nat.mul_mod_mod a (b * c) FP]

theorem nat_mul_add_mod (a b c : Nat) :
    (a * ((b + c) % FP)) % FP =
      ((a * b) % FP + (a * c) % FP) % FP := by
  rw [Nat.mul_mod_mod a (b + c) FP, Nat.mul_add a b c, Nat.add_mod]

def zadd (a b : ZP) : ZP :=
  ⟨(a.val + b.val) % FP, Nat.mod_lt _ (by decide)⟩

def zmul (a b : ZP) : ZP :=
  ⟨(a.val * b.val) % FP, Nat.mod_lt _ (by decide)⟩

def zneg (a : ZP) : ZP :=
  ⟨(FP - a.val) % FP, Nat.mod_lt _ (by decide)⟩

def zzero : ZP := ⟨0, by decide⟩
def zone : ZP := ⟨1, by decide⟩

theorem zadd_comm (x y : ZP) : zadd x y = zadd y x := by
  apply Fin.ext
  simp [zadd, Nat.add_comm]

theorem zadd_assoc (x y z : ZP) :
    zadd (zadd x y) z = zadd x (zadd y z) := by
  apply Fin.ext
  simp only [zadd]
  exact nat_add_assoc_mod x.val y.val z.val x.isLt z.isLt

theorem zadd_zero (x : ZP) : zadd x zzero = x := by
  apply Fin.ext
  simp [zadd, zzero, Nat.mod_eq_of_lt x.isLt]

theorem zadd_zero_left (x : ZP) : zadd zzero x = x := by
  rw [zadd_comm, zadd_zero]

theorem zadd_neg (x : ZP) : zadd x (zneg x) = zzero := by
  apply Fin.ext
  simp only [zadd, zneg, zzero]
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · simp [h0]
  · have hpos : 0 < x.val := by omega
    have hsub_lt : FP - x.val < FP := by omega
    have hsum : x.val + (FP - x.val) = FP := by omega
    rw [Nat.mod_eq_of_lt hsub_lt, hsum]
    simp

theorem zadd_swap (a b c : ZP) :
    zadd (zadd a b) c = zadd (zadd a c) b := by
  rw [zadd_assoc, zadd_assoc, zadd_comm b c]

theorem zneg_unique {x y : ZP} (h : zadd x y = zzero) : y = zneg x := by
  calc
    y = zadd zzero y := (zadd_zero_left y).symm
    _ = zadd (zadd x (zneg x)) y := by rw [zadd_neg]
    _ = zadd (zneg x) (zadd x y) := by
      rw [zadd_assoc, zadd_comm (zneg x) y, ← zadd_assoc,
        zadd_comm (zadd x y) (zneg x)]
    _ = zneg x := by rw [h, zadd_zero]

theorem zadd_add_add (a b c d : ZP) :
    zadd (zadd a b) (zadd c d) = zadd (zadd a c) (zadd b d) := by
  calc
    zadd (zadd a b) (zadd c d)
        = zadd a (zadd b (zadd c d)) := zadd_assoc a b (zadd c d)
    _ = zadd a (zadd (zadd b c) d) := by rw [← zadd_assoc b c d]
    _ = zadd a (zadd (zadd c b) d) := by rw [zadd_comm b c]
    _ = zadd a (zadd c (zadd b d)) := by rw [zadd_assoc c b d]
    _ = zadd (zadd a c) (zadd b d) := (zadd_assoc a c (zadd b d)).symm

theorem zneg_add (x y : ZP) :
    zneg (zadd x y) = zadd (zneg x) (zneg y) := by
  symm
  apply zneg_unique
  rw [zadd_add_add, zadd_neg, zadd_neg, zadd_zero]

theorem zmul_comm (x y : ZP) : zmul x y = zmul y x := by
  apply Fin.ext
  simp [zmul, Nat.mul_comm]

theorem zmul_assoc (x y z : ZP) :
    zmul (zmul x y) z = zmul x (zmul y z) := by
  apply Fin.ext
  simp only [zmul]
  exact nat_mul_assoc_mod x.val y.val z.val z.isLt

theorem zmul_one (x : ZP) : zmul x zone = x := by
  apply Fin.ext
  simp [zmul, zone, Nat.mod_eq_of_lt x.isLt]

theorem zmul_one_left (x : ZP) : zmul zone x = x := by
  rw [zmul_comm, zmul_one]

theorem zmul_zero (x : ZP) : zmul x zzero = zzero := by
  apply Fin.ext
  simp [zmul, zzero]

theorem zmul_zero_left (x : ZP) : zmul zzero x = zzero := by
  rw [zmul_comm, zmul_zero]

theorem zmul_add (x y z : ZP) :
    zmul x (zadd y z) = zadd (zmul x y) (zmul x z) := by
  apply Fin.ext
  simp only [zmul, zadd]
  exact nat_mul_add_mod x.val y.val z.val

theorem zadd_mul (x y z : ZP) :
    zmul (zadd x y) z = zadd (zmul x z) (zmul y z) := by
  rw [zmul_comm, zmul_add, zmul_comm z x, zmul_comm z y]

theorem zneg_mul (x y : ZP) :
    zmul x (zneg y) = zneg (zmul x y) := by
  apply zneg_unique
  rw [← zmul_add, zadd_neg, zmul_zero]

end FixedPoint

namespace FixedPoint

def natSmul : Nat → ZP
  | 0 => zzero
  | n + 1 => zadd (natSmul n) zone

theorem natSmul_one : natSmul 1 = zone := by
  simp [natSmul, zadd_zero_left]

theorem natSmul_add (a b : Nat) :
    natSmul (a + b) = zadd (natSmul a) (natSmul b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (zadd_zero_left (natSmul b)).symm
  | succ a ih =>
      rw [Nat.succ_add]
      change zadd (natSmul (a + b)) zone =
        zadd (zadd (natSmul a) zone) (natSmul b)
      rw [ih]
      exact zadd_swap (natSmul a) (natSmul b) zone

theorem natSmul_mul (a b : Nat) :
    natSmul (a * b) = zmul (natSmul a) (natSmul b) := by
  induction a with
  | zero => simp [natSmul, zmul_zero_left]
  | succ a ih =>
      rw [Nat.succ_mul, natSmul_add, ih]
      change zadd (zmul (natSmul a) (natSmul b)) (natSmul b) =
        zmul (zadd (natSmul a) zone) (natSmul b)
      rw [zadd_mul, zmul_one_left]

def zpOfInt (a : Int) : ZP :=
  match a with
  | Int.ofNat n => natSmul n
  | Int.negSucc n => zneg (natSmul (n + 1))

theorem zpOfInt_zero : zpOfInt 0 = zzero := rfl

theorem zpOfInt_one : zpOfInt 1 = zone := natSmul_one

end FixedPoint

namespace FixedPoint

theorem zneg_zneg (x : ZP) : zneg (zneg x) = x := by
  symm
  apply zneg_unique
  rw [zadd_comm, zadd_neg]

theorem zpOfInt_add (a b : Int) :
    zpOfInt (a + b) = zadd (zpOfInt a) (zpOfInt b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          simp only [Int.ofNat_eq_natCast]
          rw [Int.ofNat_add_ofNat]
          simp [zpOfInt, natSmul_add]
      | negSucc n =>
          simp only [Int.ofNat_eq_natCast]
          rw [Int.ofNat_add_negSucc]
          by_cases h : n + 1 ≤ m
          · rw [Int.subNatNat_of_le h]
            let K := m - (n + 1)
            have hK : natSmul m = zadd (natSmul K) (natSmul (n + 1)) := by
              calc
                natSmul m = natSmul (K + (n + 1)) := congrArg natSmul (by omega)
                _ = zadd (natSmul K) (natSmul (n + 1)) := natSmul_add _ _
            change zpOfInt (Int.ofNat K) =
              zadd (zpOfInt (Int.ofNat m)) (zpOfInt (Int.negSucc n))
            simp only [zpOfInt]
            rw [hK, zadd_assoc, zadd_neg, zadd_zero]
          · have hlt : m < n + 1 := by omega
            rw [Int.subNatNat_of_lt hlt]
            have hpred : (n + 1 - m).pred = n - m := by
              rw [Nat.pred_eq_sub_one]; omega
            rw [hpred]
            let K := n - m + 1
            have hK : natSmul (n + 1) = zadd (natSmul m) (natSmul K) := by
              calc
                natSmul (n + 1) = natSmul (m + K) := congrArg natSmul (by omega)
                _ = zadd (natSmul m) (natSmul K) := natSmul_add _ _
            change zpOfInt (Int.negSucc (n - m)) =
              zadd (zpOfInt (Int.ofNat m)) (zpOfInt (Int.negSucc n))
            simp only [zpOfInt]
            rw [hK, zneg_add, ← zadd_assoc, zadd_neg, zadd_zero_left]
  | negSucc m =>
      cases b with
      | ofNat n =>
          simp only [Int.ofNat_eq_natCast]
          rw [Int.negSucc_add_ofNat]
          by_cases h : m + 1 ≤ n
          · rw [Int.subNatNat_of_le h]
            let K := n - (m + 1)
            have hK : natSmul n = zadd (natSmul K) (natSmul (m + 1)) := by
              calc
                natSmul n = natSmul (K + (m + 1)) := congrArg natSmul (by omega)
                _ = zadd (natSmul K) (natSmul (m + 1)) := natSmul_add _ _
            change zpOfInt (Int.ofNat K) =
              zadd (zpOfInt (Int.negSucc m)) (zpOfInt (Int.ofNat n))
            simp only [zpOfInt]
            rw [hK, zadd_comm (natSmul K) (natSmul (m + 1)),
              ← zadd_assoc, zadd_comm (zneg (natSmul (m + 1))) (natSmul (m + 1)),
              zadd_neg, zadd_zero_left]
          · have hlt : n < m + 1 := by omega
            rw [Int.subNatNat_of_lt hlt]
            have hpred : (m + 1 - n).pred = m - n := by
              rw [Nat.pred_eq_sub_one]; omega
            rw [hpred]
            let K := m - n + 1
            have hK : natSmul (m + 1) = zadd (natSmul n) (natSmul K) := by
              calc
                natSmul (m + 1) = natSmul (n + K) := congrArg natSmul (by omega)
                _ = zadd (natSmul n) (natSmul K) := natSmul_add _ _
            change zpOfInt (Int.negSucc (m - n)) =
              zadd (zpOfInt (Int.negSucc m)) (zpOfInt (Int.ofNat n))
            simp only [zpOfInt]
            rw [hK, zneg_add]
            rw [zadd_comm (zadd (zneg (natSmul n)) (zneg (natSmul K))) (natSmul n)]
            rw [← zadd_assoc, zadd_neg, zadd_zero_left]
      | negSucc n =>
          rw [Int.negSucc_add_negSucc]
          have h2 : (m + n).succ + 1 = (m + 1) + (n + 1) := by omega
          have h1 : natSmul ((m + 1) + (n + 1)) =
              zadd (natSmul (m + 1)) (natSmul (n + 1)) := natSmul_add _ _
          simp only [zpOfInt]
          rw [h2, h1, zneg_add]

theorem zpOfInt_neg (a : Int) :
    zpOfInt (-a) = zneg (zpOfInt a) := by
  apply zneg_unique
  rw [← zpOfInt_add, Int.add_right_neg, zpOfInt_zero]

theorem zpOfInt_mul (a b : Int) :
    zpOfInt (a * b) = zmul (zpOfInt a) (zpOfInt b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          simp only [Int.ofNat_eq_natCast]
          rw [Int.ofNat_mul_ofNat]
          simp [zpOfInt, natSmul_mul]
      | negSucc n =>
          simp only [Int.ofNat_eq_natCast]
          rw [Int.ofNat_mul_negSucc]
          change zpOfInt (-((m * (n + 1) : Nat) : Int)) =
            zmul (natSmul m) (zneg (natSmul (n + 1)))
          rw [zpOfInt_neg]
          change zneg (natSmul (m * (n + 1))) =
            zmul (natSmul m) (zneg (natSmul (n + 1)))
          have h1 : natSmul (m * (n + 1)) =
              zmul (natSmul m) (natSmul (n + 1)) := natSmul_mul _ _
          rw [h1, zneg_mul]
  | negSucc m =>
      cases b with
      | ofNat n =>
          simp only [Int.ofNat_eq_natCast]
          rw [Int.negSucc_mul_ofNat]
          change zpOfInt (-(((m + 1) * n : Nat) : Int)) =
            zmul (zneg (natSmul (m + 1))) (natSmul n)
          rw [zpOfInt_neg]
          change zneg (natSmul ((m + 1) * n)) =
            zmul (zneg (natSmul (m + 1))) (natSmul n)
          have h1 : natSmul ((m + 1) * n) =
              zmul (natSmul (m + 1)) (natSmul n) := natSmul_mul _ _
          rw [h1, zmul_comm (zneg (natSmul (m + 1))) (natSmul n),
            zneg_mul, zmul_comm (natSmul n) (natSmul (m + 1))]
      | negSucc n =>
          rw [Int.negSucc_mul_negSucc]
          have hprod : (m.succ : Int) * (n.succ : Int) =
              ((m + 1) * (n + 1) : Nat) := by
            rw [Int.ofNat_mul_ofNat]
          rw [hprod]
          change natSmul ((m + 1) * (n + 1)) =
            zmul (zneg (natSmul (m + 1))) (zneg (natSmul (n + 1)))
          have h1 : natSmul ((m + 1) * (n + 1)) =
              zmul (natSmul (m + 1)) (natSmul (n + 1)) := natSmul_mul _ _
          rw [h1]
          have h2 : zmul (zneg (natSmul (m + 1))) (zneg (natSmul (n + 1))) =
              zmul (natSmul (m + 1)) (natSmul (n + 1)) := by
            rw [zneg_mul (zneg (natSmul (m + 1))) (natSmul (n + 1)),
              zmul_comm (zneg (natSmul (m + 1))) (natSmul (n + 1)),
              zneg_mul (natSmul (n + 1)) (natSmul (m + 1)),
              zmul_comm (natSmul (n + 1)) (natSmul (m + 1)), zneg_zneg]
          exact h2.symm

end FixedPoint

namespace FixedPoint

def zpow (a : ZP) : Nat → ZP
  | 0 => zone
  | n + 1 => zmul a (zpow a n)

def zpCRing : CRing where
  R := ZP
  zero := zzero
  one := zone
  add := zadd
  neg := zneg
  mul := zmul
  ofInt := zpOfInt
  add_assoc := zadd_assoc
  add_comm := zadd_comm
  add_zero := zadd_zero
  add_neg := zadd_neg
  neg_add := zneg_add
  neg_mul := zneg_mul
  mul_assoc := zmul_assoc
  mul_comm := zmul_comm
  mul_one := zmul_one
  mul_zero := zmul_zero
  mul_add := zmul_add
  ofInt_zero := zpOfInt_zero
  ofInt_one := zpOfInt_one
  ofInt_add := zpOfInt_add
  ofInt_neg := zpOfInt_neg
  ofInt_mul := zpOfInt_mul

theorem ringPow_zpCRing (z : ZP) (n : Nat) :
    ringPow zpCRing z n = zpow z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change zmul z (ringPow zpCRing z n) = zmul z (zpow z n)
      rw [ih]

def zpRoot1024 : ZP := ⟨17660, by decide⟩
def zpRoot512 : ZP := ⟨7673, by decide⟩

theorem zpow_two (a : ZP) : zpow a 2 = zmul a a := by
  change zmul a (zmul a zone) = zmul a a
  rw [zmul_one]

theorem zpow_add (a : ZP) (m n : Nat) :
    zpow a (m + n) = zmul (zpow a m) (zpow a n) := by
  induction m with
  | zero =>
      rw [Nat.zero_add]
      change zpow a n = zmul zone (zpow a n)
      rw [zmul_one_left]
  | succ m ih =>
      rw [Nat.succ_add]
      change zmul a (zpow a (m + n)) =
        zmul (zmul a (zpow a m)) (zpow a n)
      rw [ih, zmul_assoc]

theorem zpRoot1024_pow : zpow zpRoot1024 1024 = zneg zone := by
  have h2 : zpow zpRoot1024 2 = (7673 : ZP) := by
    rw [zpow_two]; decide
  have h4 : zpow zpRoot1024 4 = (18360 : ZP) := by
    rw [show (4 : Nat) = 2 + 2 by decide, zpow_add, h2]; decide
  have h8 : zpow zpRoot1024 8 = (5329 : ZP) := by
    rw [show (8 : Nat) = 4 + 4 by decide, zpow_add, h4]; decide
  have h16 : zpow zpRoot1024 16 = (11421 : ZP) := by
    rw [show (16 : Nat) = 8 + 8 by decide, zpow_add, h8]; decide
  have h32 : zpow zpRoot1024 32 = (7333 : ZP) := by
    rw [show (32 : Nat) = 16 + 16 by decide, zpow_add, h16]; decide
  have h64 : zpow zpRoot1024 64 = (3828 : ZP) := by
    rw [show (64 : Nat) = 32 + 32 by decide, zpow_add, h32]; decide
  have h128 : zpow zpRoot1024 128 = (17782 : ZP) := by
    rw [show (128 : Nat) = 64 + 64 by decide, zpow_add, h64]; decide
  have h256 : zpow zpRoot1024 256 = (18275 : ZP) := by
    rw [show (256 : Nat) = 128 + 128 by decide, zpow_add, h128]; decide
  have h512 : zpow zpRoot1024 512 = (6531 : ZP) := by
    rw [show (512 : Nat) = 256 + 256 by decide, zpow_add, h256]; decide
  rw [show (1024 : Nat) = 512 + 512 by decide, zpow_add, h512]
  decide

theorem zpRoot512_pow : zpow zpRoot512 512 = zneg zone := by
  have h2 : zpow zpRoot512 2 = (18360 : ZP) := by
    rw [zpow_two]; decide
  have h4 : zpow zpRoot512 4 = (5329 : ZP) := by
    rw [show (4 : Nat) = 2 + 2 by decide, zpow_add, h2]; decide
  have h8 : zpow zpRoot512 8 = (11421 : ZP) := by
    rw [show (8 : Nat) = 4 + 4 by decide, zpow_add, h4]; decide
  have h16 : zpow zpRoot512 16 = (7333 : ZP) := by
    rw [show (16 : Nat) = 8 + 8 by decide, zpow_add, h8]; decide
  have h32 : zpow zpRoot512 32 = (3828 : ZP) := by
    rw [show (32 : Nat) = 16 + 16 by decide, zpow_add, h16]; decide
  have h64 : zpow zpRoot512 64 = (17782 : ZP) := by
    rw [show (64 : Nat) = 32 + 32 by decide, zpow_add, h32]; decide
  have h128 : zpow zpRoot512 128 = (18275 : ZP) := by
    rw [show (128 : Nat) = 64 + 64 by decide, zpow_add, h64]; decide
  have h256 : zpow zpRoot512 256 = (6531 : ZP) := by
    rw [show (256 : Nat) = 128 + 128 by decide, zpow_add, h128]; decide
  rw [show (512 : Nat) = 256 + 256 by decide, zpow_add, h256]
  decide

theorem ntru_eval_eq_fp1024
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial 1024 1)) h)) :
    zadd (zmul (ringEval zpCRing zpRoot1024 f) (ringEval zpCRing zpRoot1024 G))
         (zneg (zmul (ringEval zpCRing zpRoot1024 g) (ringEval zpCRing zpRoot1024 F))) =
      zpOfInt 12289 := by
  have hz : ringPow zpCRing zpRoot1024 1024 = zpCRing.neg zpCRing.one := by
    rw [ringPow_zpCRing]
    exact zpRoot1024_pow
  have h := ring_ntru_eval_eq (r := zpCRing) (z := zpRoot1024) hz hntru
  dsimp [zpCRing] at h
  exact h

theorem ntru_eval_eq_fp512
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial 512 1)) h)) :
    zadd (zmul (ringEval zpCRing zpRoot512 f) (ringEval zpCRing zpRoot512 G))
         (zneg (zmul (ringEval zpCRing zpRoot512 g) (ringEval zpCRing zpRoot512 F))) =
      zpOfInt 12289 := by
  have hz : ringPow zpCRing zpRoot512 512 = zpCRing.neg zpCRing.one := by
    rw [ringPow_zpCRing]
    exact zpRoot512_pow
  have h := ring_ntru_eval_eq (r := zpCRing) (z := zpRoot512) hz hntru
  dsimp [zpCRing] at h
  exact h

end FixedPoint
