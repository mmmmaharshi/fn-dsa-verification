/-
  FixedPoint/CyclotomicParseval.lean

  Exact Parseval sum for the concrete cyclotomic root tower.  For a
  RootedConj b with n = 2^l and any integer polynomial f of degree < n,
    sum_{k=0}^{n-1} f(zeta_k) * conj(f(zeta_k)) =
      n * sum_i f_i^2,
  where zeta_k = root^(2k+1) are all roots of x^n + 1.  No real/complex
  library is used; the identity is proved algebraically in the tower ring.
-/

import FixedPoint.CyclotomicConj

namespace FixedPoint

def sumTo (r : CRing) (F : Nat → r.R) : Nat → r.R
  | 0 => r.zero
  | n + 1 => r.add (sumTo r F n) (F n)

theorem sumTo_zero (r : CRing) (F : Nat → r.R) : sumTo r F 0 = r.zero := rfl

theorem sumTo_succ (r : CRing) (F : Nat → r.R) (n : Nat) :
    sumTo r F (n + 1) = r.add (sumTo r F n) (F n) := rfl

theorem sumTo_congr (r : CRing) {F G : Nat → r.R} {n : Nat}
    (h : ∀ k, k < n → F k = G k) : sumTo r F n = sumTo r G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumTo_succ, sumTo_succ]
      have h1 := ih (fun k hk => h k (by omega))
      have h2 := h n (by omega)
      rw [h1, h2]

theorem sumTo_add (r : CRing) (F G : Nat → r.R) (n : Nat) :
    sumTo r (fun k => r.add (F k) (G k)) n =
      r.add (sumTo r F n) (sumTo r G n) := by
  induction n with
  | zero =>
      rw [sumTo_zero, sumTo_zero, sumTo_zero]
      exact (r.add_zero r.zero).symm
  | succ n ih =>
      rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]
      grind [r.add_assoc, r.add_comm, CRing.add_left_comm r]

def nsmul (r : CRing) : Nat → r.R → r.R
  | 0, _ => r.zero
  | n + 1, x => r.add (nsmul r n x) x

theorem sumTo_const (r : CRing) (x : r.R) :
    ∀ n : Nat, sumTo r (fun _ => x) n = nsmul r n x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih]; rfl

theorem nsmul_eq_mul_ofInt (r : CRing) (x : r.R) :
    ∀ n : Nat, nsmul r n x = r.mul (r.ofInt (n : Int)) x := by
  intro n
  induction n with
  | zero =>
      change r.zero = r.mul (r.ofInt (0 : Int)) x
      rw [r.ofInt_zero, CRing.zero_mul r]
  | succ n ih =>
      change r.add (nsmul r n x) x =
        r.mul (r.ofInt ((n + 1 : Nat) : Int)) x
      rw [ih]
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, r.ofInt_add, r.ofInt_one]
      rw [r.mul_comm (r.add (r.ofInt (n : Int)) r.one) x]
      rw [r.mul_add]
      rw [r.mul_comm x (r.ofInt (n : Int))]
      rw [r.mul_one]

theorem sumTo_neg (r : CRing) (F : Nat → r.R) (n : Nat) :
    sumTo r (fun k => r.neg (F k)) n = r.neg (sumTo r F n) := by
  induction n with
  | zero =>
      rw [sumTo_zero, sumTo_zero]
      exact (CRing.neg_zero r).symm
  | succ n ih =>
      rw [sumTo_succ, sumTo_succ, ih, r.neg_add]


theorem ringPow_mul_exp (r : CRing) (z : r.R) (a b : Nat) :
    ringPow r z (a * b) = ringPow r (ringPow r z a) b := by
  induction b with
  | zero =>
      change r.one = r.one
      rfl
  | succ b ih =>
      rw [Nat.mul_succ, ringPow_mul_same, ih]
      change r.mul (ringPow r (ringPow r z a) b) (ringPow r z a) =
        r.mul (ringPow r z a) (ringPow r (ringPow r z a) b)
      rw [r.mul_comm]

theorem ringPow_neg_one_even (r : CRing) (q : Nat) :
    ringPow r (r.neg r.one) (2 * q) = r.one := by
  rw [ringPow_mul_exp r (r.neg r.one) 2 q]
  have hsq : r.mul (r.neg r.one) (r.neg r.one) = r.one := by
    rw [CRing.neg_mul r (r.neg r.one) r.one, r.mul_one]
    exact cring_neg_neg r r.one
  have hpow2 : ringPow r (r.neg r.one) 2 =
      r.mul (r.neg r.one) (r.neg r.one) := by
    change r.mul (r.neg r.one) (r.mul (r.neg r.one) r.one) = _
    rw [r.mul_one]
  rw [hpow2, hsq]
  exact ringPow_one_base r q

theorem ringPow_neg_one_odd (r : CRing) (q : Nat) :
    ringPow r (r.neg r.one) (2 * q + 1) = r.neg r.one := by
  rw [ringPow_mul_same r (r.neg r.one) (2 * q) 1, ringPow_neg_one_even]
  rw [ringPow_one_eq]
  exact CRing.one_mul r (r.neg r.one)

theorem sumTo_split (r : CRing) (F : Nat → r.R) (a b : Nat) :
    sumTo r F (a + b) =
      r.add (sumTo r F a) (sumTo r (fun j => F (a + j)) b) := by
  induction b with
  | zero =>
      rw [Nat.add_zero, sumTo_zero, r.add_zero]
  | succ b ih =>
      rw [Nat.add_succ, sumTo_succ, ih, sumTo_succ]
      rw [r.add_assoc]


theorem ringPow_two_eq (r : CRing) (z : r.R) :
    ringPow r z 2 = r.mul z z := by
  change r.mul z (r.mul z r.one) = r.mul z z
  rw [r.mul_one]

def geomSum (r : CRing) (z : r.R) (m n : Nat) : r.R :=
  sumTo r (fun k => ringPow r z (k * m)) n

theorem geomSum_zero_aux (r : CRing) :
    ∀ (z : r.R) (l m : Nat), 0 < m → m < 2 ^ (l + 1) →
      ringPow r z (2 ^ l) = r.neg r.one →
      geomSum r z m (2 ^ (l + 1)) = r.zero := by
  intro z l
  induction l generalizing z with
  | zero =>
      intro m hm0 hmlt hneg
      change m < 2 at hmlt
      have hm1 : m = 1 := by omega
      subst m
      change sumTo r (fun k => ringPow r z (k * 1)) 2 = r.zero
      change r.add (r.add r.zero (ringPow r z 0))
        (ringPow r z 1) = r.zero
      have hneg1 : ringPow r z 1 = r.neg r.one := by simpa using hneg
      rw [show r.add r.zero (ringPow r z 0) = ringPow r z 0 from
        CRing.zero_add r (ringPow r z 0), hneg1]
      change r.add r.one (r.neg r.one) = r.zero
      exact r.add_neg r.one
  | succ l ih =>
      intro m hm0 hmlt hneg
      let half := 2 ^ (l + 1)
      have hlen : 2 ^ (l + 1 + 1) = half + half := by
        dsimp [half]
        rw [Nat.pow_succ]
        omega
      have hm_half : m < half + half := by
        rw [← hlen]
        exact hmlt
      have hFsplit := sumTo_split r (fun k => ringPow r z (k * m)) half half
      have hgeom : geomSum r z m (2 ^ (l + 1 + 1)) =
          r.add (sumTo r (fun k => ringPow r z (k * m)) half)
            (sumTo r (fun j => ringPow r z ((half + j) * m)) half) := by
        dsimp [geomSum]
        rw [hlen]
        exact hFsplit
      rw [hgeom]
      let S := sumTo r (fun k => ringPow r z (k * m)) half
      by_cases heven : m % 2 = 0
      · let m' := m / 2
        have hm_eq : m = 2 * m' := by
          have hdm := Nat.div_add_mod m 2
          dsimp [m']
          omega
        have hm'0 : 0 < m' := by omega
        have hm'lt : m' < half := by
          dsimp [half]
          rw [Nat.pow_succ] at hmlt
          omega
        let z2 := r.mul z z
        have hz2 : ringPow r z2 half = r.one := by
          dsimp [z2]
          have hdist := ringPow_mul_dist r z z half
          rw [hneg] at hdist
          have hnegmul : r.mul (r.neg r.one) (r.neg r.one) = r.one := by
            rw [CRing.neg_mul r (r.neg r.one) r.one, r.mul_one]
            exact cring_neg_neg r r.one
          rw [hdist, hnegmul]
        have hneg_ih : ringPow r z2 (2 ^ l) = r.neg r.one := by
          dsimp [z2]
          have hmul := ringPow_mul_dist r z z (2 ^ l)
          rw [hmul, ← ringPow_mul_same r z (2 ^ l) (2 ^ l)]
          have hsum : 2 ^ l + 2 ^ l = 2 ^ (l + 1) := by
            rw [Nat.pow_succ]
            omega
          rw [hsum]
          exact hneg
        have hF_eq : ∀ k : Nat, k < 2 ^ (l + 1 + 1) →
            ringPow r z (k * m) = ringPow r z2 (k * m') := by
          intro k hk
          dsimp [z2]
          have hexp : k * m = 2 * (k * m') := by rw [hm_eq]; ac_rfl
          rw [hexp, ringPow_mul_exp r z 2 (k * m'), ringPow_two_eq r z]
        have hS_eq : S = sumTo r (fun k => ringPow r z2 (k * m')) half := by
          dsimp [S]
          apply sumTo_congr
          intro k hk
          exact hF_eq k (by
            dsimp [half] at hk
            have hpowle : 2 ^ (l + 1) ≤ 2 ^ (l + 2) := by
              rw [show l + 2 = l + 1 + 1 by omega, Nat.pow_succ]
              have hp : 0 < 2 ^ (l + 1) := Nat.pow_pos (by decide)
              omega
            omega)
        have hF_period : ∀ j : Nat, j < half →
            ringPow r z2 ((half + j) * m') = ringPow r z2 (j * m') := by
          intro j hj
          have hexp : (half + j) * m' = half * m' + j * m' := by
            rw [Nat.add_mul]
          rw [hexp, ringPow_mul_same]
          have hhalfmul : ringPow r z2 (half * m') = r.one := by
            rw [ringPow_mul_exp r z2 half m', hz2]
            exact ringPow_one_base r m'
          rw [hhalfmul, CRing.one_mul r]
        have hS2 : sumTo r (fun j => ringPow r z ((half + j) * m)) half =
            sumTo r (fun k => ringPow r z2 (k * m')) half := by
          apply sumTo_congr
          intro j hj
          rw [hF_eq (half + j)]
          · exact hF_period j hj
          · have hp : 0 < half := Nat.pow_pos (by decide : 0 < 2)
            have h2 : 2 ^ (l + 1 + 1) = half + half := hlen
            omega
        change r.add S (sumTo r (fun j => ringPow r z ((half + j) * m)) half) =
          r.zero
        rw [hS_eq, hS2]
        have hIH := ih z2 m' hm'0 hm'lt hneg_ih
        dsimp [geomSum, half] at hIH
        rw [hIH, r.add_zero]
      · have hodd : m % 2 = 1 := by
          have hlt := Nat.mod_lt m (by decide : 0 < 2)
          omega
        let q := m / 2
        have hm_eq : m = 2 * q + 1 := by
          have hdm := Nat.div_add_mod m 2
          dsimp [q]
          omega
        have hhalf_neg : ringPow r z (half * m) = r.neg r.one := by
          rw [ringPow_mul_exp r z half m]
          change ringPow r (ringPow r z half) m = r.neg r.one
          rw [hneg, hm_eq]
          exact ringPow_neg_one_odd r q
        have hterm : ∀ j : Nat, j < half →
            ringPow r z ((half + j) * m) =
              r.neg (ringPow r z (j * m)) := by
          intro j hj
          have hexp : (half + j) * m = half * m + j * m := Nat.add_mul half j m
          rw [hexp, ringPow_mul_same, hhalf_neg, cring_mul_neg_left]
          rw [CRing.one_mul r]
        have hS2 : sumTo r (fun j => ringPow r z ((half + j) * m)) half =
            r.neg S := by
          have hcongr : sumTo r (fun j => ringPow r z ((half + j) * m)) half =
              sumTo r (fun j => r.neg (ringPow r z (j * m))) half :=
            sumTo_congr r hterm
          rw [hcongr]
          dsimp [S]
          exact sumTo_neg r (fun k => ringPow r z (k * m)) half
        rw [show sumTo r (fun k => ringPow r z (k * m)) half = S from rfl, hS2]
        exact r.add_neg S


def iterateExtConj : Nat → RootedConj → RootedConj
  | 0, x => x
  | n + 1, x => iterateExtConj n (extendRootedConj x)

def rooted512Conj : RootedConj := iterateExtConj 8 rootedBaseConj
def rooted1024Conj : RootedConj := iterateExtConj 9 rootedBaseConj

theorem rooted512Conj_n : rooted512Conj.rc.n = 512 := by rfl
theorem rooted1024Conj_n : rooted1024Conj.rc.n = 1024 := by rfl
theorem rooted512Conj_hroot :
    ringPow rooted512Conj.rc.ring rooted512Conj.rc.root 512 =
      rooted512Conj.rc.ring.neg rooted512Conj.rc.ring.one := by
  rw [← rooted512Conj_n]
  exact rooted512Conj.rc.hroot
theorem rooted1024Conj_hroot :
    ringPow rooted1024Conj.rc.ring rooted1024Conj.rc.root 1024 =
      rooted1024Conj.rc.ring.neg rooted1024Conj.rc.ring.one := by
  rw [← rooted1024Conj_n]
  exact rooted1024Conj.rc.hroot

theorem sumTo_zero_fun (r : CRing) : ∀ n : Nat,
    sumTo r (fun _ => r.zero) n = r.zero := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih, r.add_zero]

theorem sumTo_mul_const (r : CRing) (c : r.R) (F : Nat → r.R) :
    ∀ n : Nat, sumTo r (fun k => r.mul c (F k)) n =
      r.mul c (sumTo r F n) := by
  intro n
  induction n with
  | zero =>
      rw [sumTo_zero, sumTo_zero, r.mul_zero]
  | succ n ih =>
      rw [sumTo_succ, sumTo_succ, ih, r.mul_add]

theorem sumTo_conj (b : RootedConj) (F : Nat → b.rc.ring.R) :
    ∀ n : Nat, sumTo b.rc.ring (fun k => b.conj (F k)) n =
      b.conj (sumTo b.rc.ring F n) := by
  intro n
  induction n with
  | zero =>
      rw [sumTo_zero, sumTo_zero]
      exact b.isConj.conj_zero.symm
  | succ n ih =>
      rw [sumTo_succ, sumTo_succ, ih, b.isConj.conj_add]

theorem ringEval_conj (b : RootedConj) (z : b.rc.ring.R) (f : List Int) :
    b.conj (ringEval b.rc.ring z f) =
      ringEval b.rc.ring (b.conj z) f := by
  induction f with
  | nil =>
      change b.conj b.rc.ring.zero = b.rc.ring.zero
      exact b.isConj.conj_zero
  | cons a as ih =>
      change b.conj (b.rc.ring.add (b.rc.ring.ofInt a)
        (b.rc.ring.mul z (ringEval b.rc.ring z as))) =
        b.rc.ring.add (b.rc.ring.ofInt a)
          (b.rc.ring.mul (b.conj z)
            (ringEval b.rc.ring (b.conj z) as))
      rw [b.isConj.conj_add, b.isConj.conj_mul, b.isConj.conj_ofInt, ih]

def rootAt (b : RootedConj) (k : Nat) : b.rc.ring.R :=
  ringPow b.rc.ring b.rc.root (2 * k + 1)

def evalAt (b : RootedConj) (k : Nat) (f : List Int) : b.rc.ring.R :=
  ringEval b.rc.ring (rootAt b k) f

theorem rootAt_pow_eq (b : RootedConj) (k d : Nat) :
    ringPow b.rc.ring (rootAt b k) d =
      ringPow b.rc.ring b.rc.root ((2 * k + 1) * d) := by
  dsimp [rootAt]
  exact (ringPow_mul_exp b.rc.ring b.rc.root (2 * k + 1) d).symm

theorem rootAt_pow_n (b : RootedConj) (k : Nat) :
    ringPow b.rc.ring (rootAt b k) b.rc.n =
      b.rc.ring.neg b.rc.ring.one := by
  rw [rootAt_pow_eq b k b.rc.n]
  rw [Nat.mul_comm (2 * k + 1) b.rc.n]
  rw [ringPow_mul_exp b.rc.ring b.rc.root b.rc.n (2 * k + 1), b.rc.hroot]
  have hk : 2 * k + 1 = 2 * k + 1 := rfl
  exact ringPow_neg_one_odd b.rc.ring k

theorem rootAt_mul_conj (b : RootedConj) (k : Nat) :
    b.rc.ring.mul (rootAt b k) (b.conj (rootAt b k)) = b.rc.ring.one := by
  have hconj : b.conj (ringPow b.rc.ring b.rc.root (2 * k + 1)) =
      ringPow b.rc.ring b.rc.root
        ((2 * b.rc.n - 1) * (2 * k + 1)) := by
    rw [conj_ringPow_root b (2 * k + 1), b.hconj_root]
    exact (ringPow_mul_exp b.rc.ring b.rc.root
      (2 * b.rc.n - 1) (2 * k + 1)).symm
  dsimp [rootAt]
  rw [hconj]
  rw [← ringPow_mul_same b.rc.ring b.rc.root (2 * k + 1)
    ((2 * b.rc.n - 1) * (2 * k + 1))]
  have hbn := b.hn
  have h1 : (2 * k + 1) + (2 * b.rc.n - 1) * (2 * k + 1) =
      (1 + (2 * b.rc.n - 1)) * (2 * k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : 1 + (2 * b.rc.n - 1) = 2 * b.rc.n := by omega
  rw [h1, h2]
  rw [ringPow_mul_exp b.rc.ring b.rc.root (2 * b.rc.n) (2 * k + 1),
    ringPow_two_mul_root b.rc]
  exact ringPow_one_base b.rc.ring (2 * k + 1)


theorem root_sum_pow_zero (b : RootedConj) (l d : Nat)
    (hn : b.rc.n = 2 ^ l) (hl : 1 ≤ l)
    (hd0 : 0 < d) (hdlt : d < b.rc.n) :
    sumTo b.rc.ring (fun k => ringPow b.rc.ring (rootAt b k) d) b.rc.n =
      b.rc.ring.zero := by
  let r := b.rc.ring
  let z := b.rc.root
  let eta := ringPow r z 2
  have hterm : ∀ k : Nat, ringPow r (rootAt b k) d =
      r.mul (ringPow r z d) (ringPow r eta (k * d)) := by
    intro k
    rw [rootAt_pow_eq b k d]
    dsimp [eta, r, z]
    rw [← ringPow_mul_exp b.rc.ring b.rc.root 2 (k * d)]
    rw [← ringPow_mul_same b.rc.ring b.rc.root d (2 * (k * d))]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    rw [show (2 * k) * d = 2 * (k * d) by rw [Nat.mul_assoc]]
    rw [Nat.add_comm]
  rw [show b.rc.n = 2 ^ l from hn]
  have hcongr : sumTo r (fun k => ringPow r (rootAt b k) d) (2 ^ l) =
      sumTo r (fun k => r.mul (ringPow r z d) (ringPow r eta (k * d)))
        (2 ^ l) :=
    sumTo_congr r (fun k hk => hterm k)
  rw [hcongr, sumTo_mul_const]
  have hneg : ringPow r eta (2 ^ (l - 1)) = r.neg r.one := by
    dsimp [eta]
    rw [← ringPow_mul_exp r z 2 (2 ^ (l - 1))]
    have hpow : 2 * 2 ^ (l - 1) = 2 ^ l := by
      calc
        2 * 2 ^ (l - 1) = 2 ^ (l - 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ ((l - 1) + 1) := (Nat.pow_succ 2 (l - 1)).symm
        _ = 2 ^ l := by rw [show l - 1 + 1 = l by omega]
    rw [hpow, ← hn]
    exact b.rc.hroot
  have hgeom := geomSum_zero_aux r eta (l - 1) d hd0
    (by rw [show l - 1 + 1 = l by omega, ← hn]; exact hdlt) hneg
  dsimp [geomSum] at hgeom
  have hlen : 2 ^ (l - 1 + 1) = 2 ^ l := by
    rw [show l - 1 + 1 = l by omega]
  have hsum0 : sumTo r (fun k => ringPow r eta (k * d)) (2 ^ l) = r.zero := by
    rw [← hlen]
    exact hgeom
  dsimp [eta] at hsum0
  change r.mul (ringPow r z d)
    (sumTo r (fun k => ringPow r (ringPow r z 2) (k * d)) (2 ^ l)) = r.zero
  rw [hsum0, r.mul_zero]

theorem sumTo_mul_left_const (r : CRing) (c : r.R) (F : Nat → r.R)
    (n : Nat) :
    sumTo r (fun k => r.mul (F k) c) n =
      r.mul (sumTo r F n) c := by
  induction n with
  | zero => rw [sumTo_zero, sumTo_zero, CRing.zero_mul r]
  | succ n ih =>
      rw [sumTo_succ, sumTo_succ, ih]
      rw [r.mul_comm (r.add (sumTo r F n) (F n)) c]
      rw [r.mul_add, r.mul_comm c (sumTo r F n), r.mul_comm c (F n)]



theorem root_eval_cross_zero (b : RootedConj) (l d : Nat)
    (hn : b.rc.n = 2 ^ l) (hl : 1 ≤ l) (hd0 : 0 < d) :
    ∀ f : List Int, f.length + d ≤ b.rc.n →
      sumTo b.rc.ring
        (fun k => b.rc.ring.mul (ringPow b.rc.ring (rootAt b k) d)
          (evalAt b k f)) b.rc.n = b.rc.ring.zero := by
  intro f
  induction f with
  | nil =>
      intro hlen
      have hcongr : sumTo b.rc.ring
          (fun k => b.rc.ring.mul (ringPow b.rc.ring (rootAt b k) d)
            (evalAt b k [])) b.rc.n =
          sumTo b.rc.ring (fun _ => b.rc.ring.zero) b.rc.n := by
        apply sumTo_congr
        intro k hk
        change b.rc.ring.mul _ b.rc.ring.zero = b.rc.ring.zero
        rw [b.rc.ring.mul_zero]
      rw [hcongr]
      exact sumTo_zero_fun b.rc.ring b.rc.n
  | cons a as ih =>
      intro hlen
      simp only [List.length_cons] at hlen
      have hdlt : d < b.rc.n := by omega
      have hsum_d := root_sum_pow_zero b l d hn hl hd0 hdlt
      have hsum_as := ih (by omega)
      have hsum_d1 :
          sumTo b.rc.ring
            (fun k => b.rc.ring.mul
              (ringPow b.rc.ring (rootAt b k) (d + 1))
              (evalAt b k as)) b.rc.n = b.rc.ring.zero :=
        root_eval_cross_zero b l (d + 1) hn hl (by omega) as (by omega)
      let r := b.rc.ring
      have hterm : ∀ k : Nat,
          r.mul (ringPow r (rootAt b k) d) (evalAt b k (a :: as)) =
          r.add (r.mul (r.ofInt a) (ringPow r (rootAt b k) d))
            (r.mul (ringPow r (rootAt b k) (d + 1)) (evalAt b k as)) := by
        intro k
        change r.mul (ringPow r (rootAt b k) d)
          (r.add (r.ofInt a)
            (r.mul (rootAt b k) (evalAt b k as))) = _
        rw [r.mul_comm (ringPow r (rootAt b k) d)]
        rw [cring_add_mul r]
        have hsec : r.mul (r.mul (rootAt b k) (evalAt b k as))
            (ringPow r (rootAt b k) d) =
            r.mul (ringPow r (rootAt b k) (d + 1)) (evalAt b k as) := by
          change r.mul (r.mul (rootAt b k) (evalAt b k as))
            (ringPow r (rootAt b k) d) =
            r.mul (r.mul (rootAt b k) (ringPow r (rootAt b k) d))
              (evalAt b k as)
          grind [r.mul_assoc, r.mul_comm]
        rw [hsec]
      have hcongr : sumTo r
          (fun k => r.mul (ringPow r (rootAt b k) d) (evalAt b k (a :: as)))
          b.rc.n =
          sumTo r (fun k => r.add
            (r.mul (r.ofInt a) (ringPow r (rootAt b k) d))
            (r.mul (ringPow r (rootAt b k) (d + 1)) (evalAt b k as)))
            b.rc.n :=
        sumTo_congr r (fun k hk => hterm k)
      dsimp [r] at hcongr
      rw [hcongr, sumTo_add]
      have h1 : sumTo b.rc.ring
          (fun k => b.rc.ring.mul (b.rc.ring.ofInt a)
            (ringPow b.rc.ring (rootAt b k) d)) b.rc.n = b.rc.ring.zero := by
        rw [sumTo_mul_const, hsum_d, b.rc.ring.mul_zero]
      rw [h1, CRing.zero_add b.rc.ring, hsum_d1]


def sqSum : List Int → Int
  | [] => 0
  | a :: as => a * a + sqSum as

def normTerm (b : RootedConj) (k : Nat) (f : List Int) : b.rc.ring.R :=
  b.rc.ring.mul (evalAt b k f) (b.conj (evalAt b k f))

theorem ring_norm_expand (r : CRing) (A z E c d : r.R)
    (hunit : r.mul z c = r.one) :
    r.mul (r.add A (r.mul z E)) (r.add A (r.mul c d)) =
      r.add (r.mul A A)
        (r.add (r.mul A (r.mul z E))
          (r.add (r.mul A (r.mul c d)) (r.mul E d))) := by
  rw [r.mul_add]
  rw [cring_add_mul r A (r.mul z E) A]
  rw [cring_add_mul r A (r.mul z E) (r.mul c d)]
  have hlast : r.mul (r.mul z E) (r.mul c d) = r.mul E d := by
    rw [show r.mul (r.mul z E) (r.mul c d) =
        r.mul (r.mul z c) (r.mul E d) by grind [r.mul_assoc, r.mul_comm]]
    rw [hunit, CRing.one_mul r]
  rw [hlast]
  grind [r.mul_assoc, r.mul_comm, r.add_assoc, r.add_comm]

theorem parseval_eval_aux (b : RootedConj) (l : Nat)
    (hn : b.rc.n = 2 ^ l) (hl : 1 ≤ l) :
    ∀ f : List Int, f.length ≤ b.rc.n →
      sumTo b.rc.ring (fun k => normTerm b k f) b.rc.n =
        b.rc.ring.mul (b.rc.ring.ofInt (b.rc.n : Int))
          (b.rc.ring.ofInt (sqSum f)) := by
  intro f
  induction f with
  | nil =>
      intro hlen
      change sumTo b.rc.ring
          (fun k => b.rc.ring.mul (evalAt b k []) (b.conj (evalAt b k [])))
          b.rc.n = _
      have hcongr : sumTo b.rc.ring
          (fun k => b.rc.ring.mul (evalAt b k []) (b.conj (evalAt b k [])))
          b.rc.n = sumTo b.rc.ring (fun _ => b.rc.ring.zero) b.rc.n := by
        apply sumTo_congr
        intro k hk
        change b.rc.ring.mul b.rc.ring.zero
          (b.conj b.rc.ring.zero) = b.rc.ring.zero
        rw [CRing.zero_mul b.rc.ring]
      rw [hcongr, sumTo_zero_fun]
      change b.rc.ring.zero = b.rc.ring.mul
        (b.rc.ring.ofInt (b.rc.n : Int)) (b.rc.ring.ofInt 0)
      rw [b.rc.ring.ofInt_zero, b.rc.ring.mul_zero]
  | cons a as ih =>
      intro hlen
      simp only [List.length_cons] at hlen
      let r := b.rc.ring
      let A := r.ofInt a
      have hIHas := ih (by omega)
      have hcross1_zero : sumTo r
          (fun k => r.mul (rootAt b k) (evalAt b k as)) b.rc.n = r.zero := by
        have hcmp := root_eval_cross_zero b l 1 hn hl (by decide)
          as (by omega)
        dsimp [r] at hcmp ⊢
        have hsame : sumTo b.rc.ring
            (fun k => b.rc.ring.mul (rootAt b k) (evalAt b k as)) b.rc.n =
            sumTo b.rc.ring
              (fun k => b.rc.ring.mul (ringPow b.rc.ring (rootAt b k) 1)
                (evalAt b k as)) b.rc.n := by
          apply sumTo_congr
          intro k hk
          rw [ringPow_one_eq]
        rw [hsame]
        exact hcmp
      have hterm : ∀ k : Nat, normTerm b k (a :: as) =
          r.add (r.mul A A)
            (r.add (r.mul A (r.mul (rootAt b k) (evalAt b k as)))
              (r.add (r.mul A (b.conj (r.mul (rootAt b k) (evalAt b k as))))
                (normTerm b k as))) := by
        intro k
        let z := rootAt b k
        let E := evalAt b k as
        change r.mul (r.add A (r.mul z E))
          (b.conj (r.add A (r.mul z E))) = _
        rw [b.isConj.conj_add, b.isConj.conj_mul, b.isConj.conj_ofInt]
        have hunit : r.mul z (b.conj z) = r.one := rootAt_mul_conj b k
        have hexp := ring_norm_expand r A z E (b.conj z) (b.conj E) hunit
        have hrhs : normTerm b k as = r.mul E (b.conj E) := by
          dsimp [normTerm, E, evalAt]
        rw [hexp, hrhs]
      let n := b.rc.n
      have hsplit : sumTo r (fun k => normTerm b k (a :: as)) n =
          r.add (sumTo r (fun _ => r.mul A A) n)
            (r.add
              (sumTo r (fun k => r.mul A
                (r.mul (rootAt b k) (evalAt b k as))) n)
              (r.add
                (sumTo r (fun k => r.mul A
                  (b.conj (r.mul (rootAt b k) (evalAt b k as)))) n)
                (sumTo r (fun k => normTerm b k as) n))) := by
        have hcongr := sumTo_congr r (n := n) (F := fun k => normTerm b k (a :: as))
          (G := fun k => r.add (r.mul A A)
            (r.add (r.mul A (r.mul (rootAt b k) (evalAt b k as)))
              (r.add (r.mul A (b.conj (r.mul (rootAt b k) (evalAt b k as))))
                (normTerm b k as)))) (fun k hk => hterm k)
        rw [hcongr]
        rw [sumTo_add]
        congr 1
        rw [sumTo_add]
        congr 1
        rw [sumTo_add]
      have hsumA : sumTo r (fun _ => r.mul A A) n =
          r.mul (r.ofInt (n : Int)) (r.mul A A) := by
        rw [sumTo_const, nsmul_eq_mul_ofInt]
      have hsumC1 : sumTo r
          (fun k => r.mul A (r.mul (rootAt b k) (evalAt b k as))) n = r.zero := by
        rw [sumTo_mul_const]
        have hz : sumTo r (fun k => r.mul (rootAt b k) (evalAt b k as)) n = r.zero := by
          dsimp [n, r]
          exact hcross1_zero
        rw [hz, r.mul_zero]
      have hsumC2 : sumTo r
          (fun k => r.mul A (b.conj (r.mul (rootAt b k) (evalAt b k as)))) n =
          r.zero := by
        rw [sumTo_mul_const]
        have hconjsum : sumTo r
            (fun k => b.conj (r.mul (rootAt b k) (evalAt b k as))) n = r.zero := by
          dsimp [r] at hcross1_zero ⊢
          rw [sumTo_conj]
          rw [show sumTo b.rc.ring
              (fun k => b.rc.ring.mul (rootAt b k) (evalAt b k as)) n =
              sumTo b.rc.ring
              (fun k => b.rc.ring.mul (rootAt b k) (evalAt b k as)) b.rc.n from rfl]
          rw [hcross1_zero, b.isConj.conj_zero]
        rw [hconjsum, r.mul_zero]
      have hsumAs : sumTo r (fun k => normTerm b k as) n =
          r.mul (r.ofInt (n : Int)) (r.ofInt (sqSum as)) := by
        dsimp [n, r]
        exact hIHas
      rw [hsplit, hsumA, hsumC1, hsumC2, hsumAs]
      have hzero2 : r.add r.zero
          (r.add r.zero (r.mul (r.ofInt (n : Int)) (r.ofInt (sqSum as)))) =
          r.mul (r.ofInt (n : Int)) (r.ofInt (sqSum as)) := by
        rw [CRing.zero_add r, CRing.zero_add r]
      rw [hzero2]
      dsimp [n, A, r]
      rw [show sqSum (a :: as) = a * a + sqSum as from rfl]
      rw [b.rc.ring.ofInt_add, b.rc.ring.mul_add,
        ← b.rc.ring.ofInt_mul a a]



theorem parseval_complex512 (f : List Int) (hlen : f.length ≤ 512) :
    sumTo rooted512Conj.rc.ring
        (fun k => normTerm rooted512Conj k f) 512 =
      rooted512Conj.rc.ring.mul
        (rooted512Conj.rc.ring.ofInt 512)
        (rooted512Conj.rc.ring.ofInt (sqSum f)) := by
  have hn : rooted512Conj.rc.n = 2 ^ 9 := by
    rw [rooted512Conj_n]
  have h := parseval_eval_aux rooted512Conj 9 hn (by decide) f (by simpa [rooted512Conj_n] using hlen)
  simpa [rooted512Conj_n] using h

theorem parseval_complex1024 (f : List Int) (hlen : f.length ≤ 1024) :
    sumTo rooted1024Conj.rc.ring
        (fun k => normTerm rooted1024Conj k f) 1024 =
      rooted1024Conj.rc.ring.mul
        (rooted1024Conj.rc.ring.ofInt 1024)
        (rooted1024Conj.rc.ring.ofInt (sqSum f)) := by
  have hn : rooted1024Conj.rc.n = 2 ^ 10 := by
    rw [rooted1024Conj_n]
  have h := parseval_eval_aux rooted1024Conj 10 hn (by decide) f (by simpa [rooted1024Conj_n] using hlen)
  simpa [rooted1024Conj_n] using h

def pairNormTerm (b : RootedConj) (k : Nat) (f g : List Int) : b.rc.ring.R :=
  b.rc.ring.add (normTerm b k f) (normTerm b k g)

theorem parseval_pair_general (b : RootedConj) (l : Nat)
    (hn : b.rc.n = 2 ^ l) (hl : 1 ≤ l)
    (f g : List Int) (hf : f.length ≤ b.rc.n) (hg : g.length ≤ b.rc.n) :
    sumTo b.rc.ring (fun k => pairNormTerm b k f g) b.rc.n =
      b.rc.ring.mul (b.rc.ring.ofInt (b.rc.n : Int))
        (b.rc.ring.ofInt (sqSum f + sqSum g)) := by
  let r := b.rc.ring
  have hf' := parseval_eval_aux b l hn hl f hf
  have hg' := parseval_eval_aux b l hn hl g hg
  have hsplit : sumTo r (fun k => pairNormTerm b k f g) b.rc.n =
      r.add (sumTo r (fun k => normTerm b k f) b.rc.n)
        (sumTo r (fun k => normTerm b k g) b.rc.n) := by
    change sumTo r (fun k => r.add (normTerm b k f) (normTerm b k g)) b.rc.n = _
    rw [sumTo_add]
  dsimp [r] at hsplit
  rw [hsplit, hf', hg']
  rw [r.ofInt_add, r.mul_add]

theorem parseval_pair512 (f g : List Int)
    (hf : f.length ≤ 512) (hg : g.length ≤ 512) :
    sumTo rooted512Conj.rc.ring
        (fun k => pairNormTerm rooted512Conj k f g) 512 =
      rooted512Conj.rc.ring.mul
        (rooted512Conj.rc.ring.ofInt 512)
        (rooted512Conj.rc.ring.ofInt (sqSum f + sqSum g)) := by
  have hn : rooted512Conj.rc.n = 2 ^ 9 := by
    rw [rooted512Conj_n]
  have h := parseval_pair_general rooted512Conj 9 hn (by decide) f g
    (by simpa [rooted512Conj_n] using hf)
    (by simpa [rooted512Conj_n] using hg)
  simpa [rooted512Conj_n] using h

theorem parseval_pair1024 (f g : List Int)
    (hf : f.length ≤ 1024) (hg : g.length ≤ 1024) :
    sumTo rooted1024Conj.rc.ring
        (fun k => pairNormTerm rooted1024Conj k f g) 1024 =
      rooted1024Conj.rc.ring.mul
        (rooted1024Conj.rc.ring.ofInt 1024)
        (rooted1024Conj.rc.ring.ofInt (sqSum f + sqSum g)) := by
  have hn : rooted1024Conj.rc.n = 2 ^ 10 := by
    rw [rooted1024Conj_n]
  have h := parseval_pair_general rooted1024Conj 10 hn (by decide) f g
    (by simpa [rooted1024Conj_n] using hf)
    (by simpa [rooted1024Conj_n] using hg)
  simpa [rooted1024Conj_n] using h


end FixedPoint
