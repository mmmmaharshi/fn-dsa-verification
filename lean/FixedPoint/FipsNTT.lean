/-
  FixedPoint/FipsNTT.lean

  Forward and inverse negacyclic NTT definitions over the concrete
  FIPS-modulus field F_12289.  The forward transform evaluates the
  coefficient function at the odd powers of the transform root, and the
  inverse transform uses the inverse root and n^{-1}.  This module
  provides the concrete transform definitions and linearity lemmas; the
  root-orthogonality and convolution theorems remain the next obligation.
-/

import FixedPoint.FipsFieldRoot
import FixedPoint.CyclotomicParseval

namespace FixedPoint
namespace FipsQ

def zsum (f : Nat → ZP) : Nat → ZP
  | 0 => zzero
  | n + 1 => zadd (zsum f n) (f n)

theorem zsum_zero (f : Nat → ZP) : zsum f 0 = zzero := rfl

theorem zsum_succ (f : Nat → ZP) (n : Nat) :
    zsum f (n + 1) = zadd (zsum f n) (f n) := rfl

theorem zsum_congr {f g : Nat → ZP} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : zsum f n = zsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [zsum_succ, zsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem zsum_add (f g : Nat → ZP) (n : Nat) :
    zsum (fun k => zadd (f k) (g k)) n =
      zadd (zsum f n) (zsum g n) := by
  induction n with
  | zero =>
      rw [zsum_zero, zsum_zero, zsum_zero]
      exact (zadd_zero zzero).symm
  | succ n ih =>
      rw [zsum_succ, zsum_succ, zsum_succ, ih]
      grind [zadd_assoc, zadd_comm, zadd_swap]

theorem zsum_scale (c : ZP) (f : Nat → ZP) (n : Nat) :
    zsum (fun k => zmul c (f k)) n = zmul c (zsum f n) := by
  induction n with
  | zero =>
      rw [zsum_zero, zsum_zero, zmul_zero]
  | succ n ih =>
      rw [zsum_succ, zsum_succ, ih, zmul_add]

-- Negacyclic forward transform: A[k] = sum_i a[i] * root^((2k+1)i).
def nttForward (n : Nat) (root : ZP) (a : Nat → ZP) (k : Nat) : ZP :=
  zsum (fun i => zmul (a i) (zpow root ((2 * k + 1) * i))) n

-- Inverse transform with inverse root and n^{-1}.
def nttInverse (n : Nat) (rootInv invN : ZP) (A : Nat → ZP) (i : Nat) : ZP :=
  zmul invN
    (zsum (fun k => zmul (A k) (zpow rootInv ((2 * k + 1) * i))) n)

def inv512 : ZP := ⟨12265, by decide⟩
def inv1024 : ZP := ⟨12277, by decide⟩

def rootInv512 : ZP := zpow zpRoot512 1023
def rootInv1024 : ZP := zpow zpRoot1024 2047

def nttForward512 (a : Nat → ZP) (k : Nat) : ZP :=
  nttForward 512 zpRoot512 a k

def nttForward1024 (a : Nat → ZP) (k : Nat) : ZP :=
  nttForward 1024 zpRoot1024 a k

def nttInverse512 (A : Nat → ZP) (i : Nat) : ZP :=
  nttInverse 512 rootInv512 inv512 A i

def nttInverse1024 (A : Nat → ZP) (i : Nat) : ZP :=
  nttInverse 1024 rootInv1024 inv1024 A i

theorem nttForward_add (n : Nat) (root : ZP) (a b : Nat → ZP) (k : Nat) :
    nttForward n root (fun i => zadd (a i) (b i)) k =
      zadd (nttForward n root a k) (nttForward n root b k) := by
  unfold nttForward
  have h : (fun i => zmul (zadd (a i) (b i))
      (zpow root ((2 * k + 1) * i))) =
      (fun i => zadd (zmul (a i) (zpow root ((2 * k + 1) * i)))
        (zmul (b i) (zpow root ((2 * k + 1) * i)))) := by
    funext i
    exact zadd_mul (a i) (b i) _
  rw [h, zsum_add]

theorem nttForward_scale (n : Nat) (root : ZP) (c : ZP) (a : Nat → ZP) (k : Nat) :
    nttForward n root (fun i => zmul c (a i)) k =
      zmul c (nttForward n root a k) := by
  unfold nttForward
  have hfun : (fun i => zmul (zmul c (a i)) (zpow root ((2 * k + 1) * i))) =
      (fun i => zmul c (zmul (a i) (zpow root ((2 * k + 1) * i)))) := by
    funext i
    exact zmul_assoc c (a i) _
  rw [hfun, zsum_scale]



theorem zsum_zpow_eq_geom (z : ZP) (d : Nat) (N : Nat) :
    zsum (fun k => zpow z (k * d)) N =
      (sumTo zpCRing (fun k => ringPow zpCRing z (k * d)) N : ZP) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [zsum_succ, ih, sumTo_succ]
      change zadd (sumTo zpCRing (fun k => ringPow zpCRing z (k * d)) N : ZP)
        (zpow z (N * d)) =
        zadd (sumTo zpCRing (fun k => ringPow zpCRing z (k * d)) N : ZP)
          (ringPow zpCRing z (N * d) : ZP)
      rw [ringPow_zpCRing]

theorem zsum_split (f : Nat → ZP) (a b : Nat) :
    zsum f (a + b) = zadd (zsum f a) (zsum (fun j => f (a + j)) b) := by
  induction b with
  | zero => rw [Nat.add_zero, zsum_zero, zadd_zero]
  | succ b ih =>
      rw [Nat.add_succ, zsum_succ, ih, zsum_succ]
      change zadd (zadd (zsum f a) (zsum (fun j => f (a + j)) b)) (f (a + b)) =
        zadd (zsum f a) (zadd (zsum (fun j => f (a + j)) b) (f (a + b)))
      rw [zadd_assoc]

theorem geomSum_zero_zp (l d : Nat) (z : ZP)
    (hd0 : 0 < d) (hdlt : d < 2 ^ (l + 1))
    (hneg : zpow z (2 ^ l) = zneg zone) :
    zsum (fun k => zpow z (k * d)) (2 ^ (l + 1)) = zzero := by
  have hnegCR : ringPow zpCRing z (2 ^ l) = zpCRing.neg zpCRing.one := by
    rw [ringPow_zpCRing]; exact hneg
  have h := geomSum_zero_aux zpCRing z l d hd0 hdlt hnegCR
  have htmp : sumTo zpCRing (fun k => ringPow zpCRing z (k * d))
      (2 ^ (l + 1)) = zpCRing.zero := by
    simpa [geomSum] using h
  rw [zsum_zpow_eq_geom]
  rw [htmp]
  rfl

theorem zsum_even_odd (f : Nat → ZP) (N : Nat) :
    zsum f (2 * N) =
      zadd (zsum (fun r => f (2 * r)) N)
        (zsum (fun r => f (2 * r + 1)) N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [h2, zsum_succ, zsum_succ, ih]
      change zadd (zadd (zadd (zsum (fun r => f (2 * r)) N)
          (zsum (fun r => f (2 * r + 1)) N)) (f (2 * N)))
          (f (2 * N + 1)) =
        zadd (zadd (zsum (fun r => f (2 * r)) N) (f (2 * N)))
          (zadd (zsum (fun r => f (2 * r + 1)) N) (f (2 * N + 1)))
      grind [zadd_assoc, zadd_comm, zadd_swap]

theorem zsum_two_mul_eq_zero (x : ZP) (h : zadd x x = zzero) : x = zzero := by
  apply Fin.ext
  have hval : (x.val + x.val) % FP = 0 := by
    have := congrArg Fin.val h
    simpa [zadd, zzero] using this
  have hx : x.val < FP := x.isLt
  have hdvd : FP ∣ x.val + x.val := Nat.dvd_iff_mod_eq_zero.mpr hval
  rcases hdvd with ⟨c, hc⟩
  have hzero : zzero.val = 0 := rfl
  rw [hzero]
  have hx' : x.val < 12289 := hx
  have hc' : x.val + x.val = 12289 * c := hc
  omega

theorem zpow_zero (a : ZP) : zpow a 0 = zone := rfl

theorem zpow_one (a : ZP) : zpow a 1 = a := by
  change zmul a zone = a
  exact zmul_one a

theorem zpow_mul_base (a : ZP) (m n : Nat) :
    zpow a (m * n) = zpow (zpow a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.mul_succ, zpow_add, ih, zpow_add, zpow_one]

theorem zpow_zone (n : Nat) : zpow zone n = zone := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change zmul zone (zpow zone n) = zone
      rw [ih]
      exact zmul_one zone

theorem zpow_neg_one_two_mul (d : Nat) :
    zpow (zneg zone) (2 * d) = zone := by
  rw [zpow_mul_base]
  have h2 : zpow (zneg zone) 2 = zone := by decide
  rw [h2, zpow_zone]

theorem zsum_orthogonality (l d : Nat) (z : ZP)
    (hd0 : 0 < d) (hdlt : d < 2 ^ l)
    (hneg : zpow z (2 ^ l) = zneg zone) :
    zsum (fun k => zpow z ((2 * k + 1) * d)) (2 ^ l) = zzero := by
  let N := 2 ^ l
  have hN2 : 2 ^ (l + 1) = 2 * N := by
    dsimp [N]
    rw [Nat.pow_succ]
    omega
  have hdlt2 : d < 2 ^ (l + 1) := by
    rw [hN2]; omega
  have hd2lt : 2 * d < 2 ^ (l + 1) := by
    rw [hN2]; omega
  have hd20 : 0 < 2 * d := by omega
  -- total sum T = 0
  have hT : zsum (fun k => zpow z (k * d)) (2 * N) = zzero := by
    rw [← hN2]
    exact geomSum_zero_zp l d z hd0 hdlt2 hneg
  -- total double-step sum T2 = 0
  have hT2 : zsum (fun k => zpow z (k * (2 * d))) (2 * N) = zzero := by
    rw [← hN2]
    exact geomSum_zero_zp l (2 * d) z hd20 hd2lt hneg
  -- split T into even E and odd S
  have hTsplit : zsum (fun k => zpow z (k * d)) (2 * N) =
      zadd (zsum (fun r => zpow z ((2 * r) * d)) N)
        (zsum (fun r => zpow z ((2 * r + 1) * d)) N) :=
    zsum_even_odd (fun k => zpow z (k * d)) N
  -- even part equals E
  have hEven : zsum (fun r => zpow z ((2 * r) * d)) N =
      zsum (fun r => zpow z (r * (2 * d))) N := by
    apply zsum_congr
    intro r hr
    congr 1
    ac_rfl
  -- split T2 into two copies of E
  have hT2split : zsum (fun k => zpow z (k * (2 * d))) (2 * N) =
      zadd (zsum (fun r => zpow z (r * (2 * d))) N)
        (zsum (fun r => zpow z (r * (2 * d))) N) := by
    rw [show 2 * N = N + N by omega, zsum_split]
    congr 1
    apply zsum_congr
    intro r hr
    have hper : zpow z (N * (2 * d)) = zone := by
      rw [zpow_mul_base, hneg, zpow_neg_one_two_mul]
    have hexp : (N + r) * (2 * d) = N * (2 * d) + r * (2 * d) :=
      Nat.add_mul N r (2 * d)
    rw [hexp, zpow_add, hper, zmul_one_left]
  have hE0 : zsum (fun r => zpow z (r * (2 * d))) N = zzero := by
    apply zsum_two_mul_eq_zero
    rw [← hT2split, hT2]
  have hS0 : zsum (fun r => zpow z ((2 * r + 1) * d)) N = zzero := by
    have hEq := hT
    rw [hTsplit, hEven, hE0] at hEq
    -- hEq : zadd zzero S = zzero
    simpa [zadd_zero_left] using hEq
  simpa [N] using hS0

theorem orthogonality512 (d : Nat) (hd0 : 0 < d) (hdlt : d < 512) :
    zsum (fun k => zpow zpRoot512 ((2 * k + 1) * d)) 512 = zzero := by
  have h := zsum_orthogonality 9 d zpRoot512 hd0 (by simpa using hdlt) zpRoot512_pow
  simpa using h

theorem orthogonality1024 (d : Nat) (hd0 : 0 < d) (hdlt : d < 1024) :
    zsum (fun k => zpow zpRoot1024 ((2 * k + 1) * d)) 1024 = zzero := by
  have h := zsum_orthogonality 10 d zpRoot1024 hd0 (by simpa using hdlt) zpRoot1024_pow
  simpa using h



theorem zsum_zero_fun (n : Nat) :
    zsum (fun _ : Nat => zzero) n = zzero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [zsum_succ, ih, zadd_zero]

theorem zsum_mul_right (f : Nat → ZP) (c : ZP) (n : Nat) :
    zmul (zsum f n) c = zsum (fun k => zmul (f k) c) n := by
  induction n with
  | zero =>
      change zmul zzero c = zzero
      exact zmul_zero_left c
  | succ n ih =>
      rw [zsum_succ, zadd_mul, ih, zsum_succ]

theorem zsum_comm (f : Nat → Nat → ZP) (n m : Nat) :
    zsum (fun k => zsum (fun j => f k j) m) n =
      zsum (fun j => zsum (fun k => f k j) n) m := by
  induction n with
  | zero =>
      rw [zsum_zero]
      have h0 : (fun j => zsum (fun k => f k j) 0) = (fun _ : Nat => zzero) := by
        funext j; rw [zsum_zero]
      rw [h0, zsum_zero_fun]
  | succ n ih =>
      rw [zsum_succ, ih]
      -- need show zsum_j (zsum_k f + f n j) = zsum_k f n j + zsum_j? actually
      have hpt : (fun j => zsum (fun k => f k j) (n + 1)) =
          (fun j => zadd (zsum (fun k => f k j) n) (f n j)) := by
        funext j; rw [zsum_succ]
      rw [hpt, zsum_add]


theorem zsum_isolate (f : Nat → ZP) {n i : Nat} (hi : i < n)
    (hbefore : ∀ j, j < i → f j = zzero)
    (hafter : ∀ j, i < j → j < n → f j = zzero) :
    zsum f n = f i := by
  have hsplit := zsum_split f i (n - i)
  have hn : i + (n - i) = n := by omega
  rw [hn] at hsplit
  rw [hsplit]
  have hpre : zsum f i = zzero := by
    have : zsum f i = zsum (fun _ : Nat => zzero) i := by
      apply zsum_congr
      intro j hj
      exact hbefore j hj
    rw [this, zsum_zero_fun]
  rw [hpre, zadd_zero_left]
  have htail : zsum (fun r => f (i + (1 + r))) (n - i - 1) = zzero := by
    have : zsum (fun r => f (i + (1 + r))) (n - i - 1) =
        zsum (fun _ : Nat => zzero) (n - i - 1) := by
      apply zsum_congr
      intro r hr
      apply hafter
      · omega
      · omega
    rw [this, zsum_zero_fun]
  rw [show n - i = 1 + (n - i - 1) by omega, zsum_split]
  have hfirst : zsum (fun r => f (i + r)) 1 = f i := by
    change zadd zzero (f (i + 0)) = f i
    rw [zadd_zero_left]
    congr 1
  rw [hfirst, htail, zadd_zero]

theorem zpow_mul_inv (r ri : ZP) (h : zmul r ri = zone) (n : Nat) :
    zmul (zpow r n) (zpow ri n) = zone := by
  induction n with
  | zero => exact zmul_one zone
  | succ n ih =>
      change zmul (zmul r (zpow r n)) (zmul ri (zpow ri n)) = zone
      calc
        zmul (zmul r (zpow r n)) (zmul ri (zpow ri n))
            = zmul (zmul r ri) (zmul (zpow r n) (zpow ri n)) := by
              grind [zmul_assoc, zmul_comm]
        _ = zone := by rw [h, ih, zmul_one]

theorem zpow_mul_inv_right (r ri : ZP) (h : zmul r ri = zone)
    {a b : Nat} (hb : b ≤ a) :
    zmul (zpow r a) (zpow ri b) = zpow r (a - b) := by
  have ha : a = (a - b) + b := by omega
  have hra : zpow r a = zmul (zpow r (a - b)) (zpow r b) := by
    have hab : (a - b) + b = a := by omega
    have h' := zpow_add r (a - b) b
    simpa [hab] using h'
  rw [hra, zmul_assoc, zpow_mul_inv r ri h b, zmul_one]

theorem zpow_mul_inv_left (r ri : ZP) (h : zmul r ri = zone)
    {a b : Nat} (hb : b ≤ a) :
    zmul (zpow r b) (zpow ri a) = zpow ri (a - b) := by
  have ha : a = (a - b) + b := by omega
  have hria : zpow ri a = zmul (zpow ri (a - b)) (zpow ri b) := by
    have hab : (a - b) + b = a := by omega
    have h' := zpow_add ri (a - b) b
    simpa [hab] using h'
  rw [hria]
  calc
    zmul (zpow r b) (zmul (zpow ri (a - b)) (zpow ri b))
        = zmul (zpow ri (a - b)) (zmul (zpow r b) (zpow ri b)) := by
          grind [zmul_assoc, zmul_comm]
    _ = zmul (zpow ri (a - b)) zone := by rw [zpow_mul_inv r ri h b]
    _ = zpow ri (a - b) := zmul_one _

theorem nttInverse_forward_general (n : Nat) (root rootInv invN : ZP)
    (hrootinv : zmul root rootInv = zone)
    (horth : ∀ d : Nat, 0 < d → d < n →
      zsum (fun k => zpow root ((2 * k + 1) * d)) n = zzero)
    (horthInv : ∀ d : Nat, 0 < d → d < n →
      zsum (fun k => zpow rootInv ((2 * k + 1) * d)) n = zzero)
    (hdiag : zmul invN (zsum (fun _ : Nat => zone) n) = zone)
    (a : Nat → ZP) (i : Nat) (hi : i < n) :
    nttInverse n rootInv invN (nttForward n root a) i = a i := by
  unfold nttInverse nttForward
  -- pull right factor into sum over k
  have hinner : (fun k => zmul
      (zsum (fun j => zmul (a j) (zpow root ((2 * k + 1) * j))) n)
      (zpow rootInv ((2 * k + 1) * i))) =
      (fun k => zsum (fun j => zmul
        (zmul (a j) (zpow root ((2 * k + 1) * j)))
        (zpow rootInv ((2 * k + 1) * i))) n) := by
    funext k
    exact zsum_mul_right _ _ _
  rw [hinner]
  rw [zsum_comm (fun k j => zmul (zmul (a j) (zpow root ((2 * k + 1) * j)))
      (zpow rootInv ((2 * k + 1) * i))) n n]
  -- now sum over j of inner sum over k
  have hterm : ∀ j : Nat, j < n →
      zsum (fun k => zmul (zmul (a j) (zpow root ((2 * k + 1) * j)))
        (zpow rootInv ((2 * k + 1) * i))) n =
      zmul (a j) (zsum (fun k => zmul
        (zpow root ((2 * k + 1) * j))
        (zpow rootInv ((2 * k + 1) * i))) n) := by
    intro j hj
    rw [show (fun k => zmul (zmul (a j) (zpow root ((2 * k + 1) * j)))
        (zpow rootInv ((2 * k + 1) * i))) =
        (fun k => zmul (a j) (zmul (zpow root ((2 * k + 1) * j))
          (zpow rootInv ((2 * k + 1) * i)))) from by
      funext k; grind [zmul_assoc]]
    exact zsum_scale (a j) _ n
  rw [zsum_congr hterm]
  have hcollapse : ∀ j, j < n →
      zmul (a j) (zsum (fun k => zmul
        (zpow root ((2 * k + 1) * j))
        (zpow rootInv ((2 * k + 1) * i))) n) =
      (if j = i then zmul (a i) (zsum (fun _ : Nat => zone) n)
        else zzero) := by
    intro j hjn
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl]
      congr 1
      apply zsum_congr
      intro k hk
      exact zpow_mul_inv root rootInv hrootinv ((2 * k + 1) * i)
    · rw [ite_eq_right hji]
      have hz : zsum (fun k => zmul
          (zpow root ((2 * k + 1) * j))
          (zpow rootInv ((2 * k + 1) * i))) n = zzero := by
        by_cases hlt : j < i
        · have hfun : (fun k => zmul
              (zpow root ((2 * k + 1) * j))
              (zpow rootInv ((2 * k + 1) * i))) =
              (fun k => zpow rootInv ((2 * k + 1) * (i - j))) := by
            funext k
            have hab : (2 * k + 1) * j ≤ (2 * k + 1) * i :=
              Nat.mul_le_mul_left _ (by omega)
            have h := zpow_mul_inv_left root rootInv hrootinv
              (a := (2 * k + 1) * i) (b := (2 * k + 1) * j) hab
            have hsub : (2 * k + 1) * i - (2 * k + 1) * j =
                (2 * k + 1) * (i - j) := by
              rw [← Nat.mul_sub_left_distrib]
            rw [h, hsub]
          rw [hfun]
          have hpos : 0 < i - j := by omega
          have hltn : i - j < n := by omega
          rw [horthInv (i - j) hpos hltn]
        · have hgt : i < j := by omega
          have hfun : (fun k => zmul
              (zpow root ((2 * k + 1) * j))
              (zpow rootInv ((2 * k + 1) * i))) =
              (fun k => zpow root ((2 * k + 1) * (j - i))) := by
            funext k
            have hab : (2 * k + 1) * i ≤ (2 * k + 1) * j :=
              Nat.mul_le_mul_left _ (by omega)
            have h := zpow_mul_inv_right root rootInv hrootinv
              (a := (2 * k + 1) * j) (b := (2 * k + 1) * i) hab
            have hsub : (2 * k + 1) * j - (2 * k + 1) * i =
                (2 * k + 1) * (j - i) := by
              rw [← Nat.mul_sub_left_distrib]
            rw [h, hsub]
          rw [hfun]
          have hpos : 0 < j - i := by omega
          have hltn : j - i < n := by omega
          rw [horth (j - i) hpos hltn]
      rw [hz, zmul_zero]
  rw [show zsum (fun j => zmul (a j) (zsum (fun k => zmul
      (zpow root ((2 * k + 1) * j))
      (zpow rootInv ((2 * k + 1) * i))) n)) n =
      zsum (fun j => if j = i then zmul (a i) (zsum (fun _ : Nat => zone) n)
        else zzero) n from zsum_congr hcollapse]
  have hiso : zsum (fun j => if j = i then zmul (a i) (zsum (fun _ : Nat => zone) n)
      else zzero) n = zmul (a i) (zsum (fun _ : Nat => zone) n) := by
    have hbefore : ∀ j, j < i →
        (if j = i then zmul (a i) (zsum (fun _ : Nat => zone) n) else zzero) = zzero := by
      intro j hj
      have hne : j ≠ i := by omega
      simp [hne]
    have hafter : ∀ j, i < j → j < n →
        (if j = i then zmul (a i) (zsum (fun _ : Nat => zone) n) else zzero) = zzero := by
      intro j hji hjn
      have hne : j ≠ i := by omega
      simp [hne]
    have h := zsum_isolate (fun j => if j = i then zmul (a i) (zsum (fun _ : Nat => zone) n)
        else zzero) hi hbefore hafter
    simpa using h
  rw [hiso]
  rw [zmul_comm invN (zmul (a i) (zsum (fun _ : Nat => zone) n))]
  rw [zmul_assoc]
  rw [zmul_comm (zsum (fun _ : Nat => zone) n) invN]
  rw [hdiag, zmul_one]

theorem rootInv512_neg : zpow rootInv512 512 = zneg zone := by native_decide
theorem rootInv1024_neg : zpow rootInv1024 1024 = zneg zone := by native_decide
theorem root512_inv_mul : zmul zpRoot512 rootInv512 = zone := by native_decide
theorem root1024_inv_mul : zmul zpRoot1024 rootInv1024 = zone := by native_decide
theorem diag512 : zmul inv512 (zsum (fun _ : Nat => zone) 512) = zone := by native_decide
theorem diag1024 : zmul inv1024 (zsum (fun _ : Nat => zone) 1024) = zone := by native_decide

theorem nttInverse_nttForward512 (a : Nat → ZP) (i : Nat) (hi : i < 512) :
    nttInverse512 (nttForward512 a) i = a i := by
  unfold nttInverse512 nttForward512
  exact nttInverse_forward_general 512 zpRoot512 rootInv512 inv512
    root512_inv_mul
    (by intro d hd0 hdlt; exact orthogonality512 d hd0 hdlt)
    (by
      intro d hd0 hdlt
      have h := zsum_orthogonality 9 d rootInv512 hd0 (by simpa using hdlt)
        rootInv512_neg
      simpa using h)
    diag512 a i hi

theorem nttInverse_nttForward1024 (a : Nat → ZP) (i : Nat) (hi : i < 1024) :
    nttInverse1024 (nttForward1024 a) i = a i := by
  unfold nttInverse1024 nttForward1024
  exact nttInverse_forward_general 1024 zpRoot1024 rootInv1024 inv1024
    root1024_inv_mul
    (by intro d hd0 hdlt; exact orthogonality1024 d hd0 hdlt)
    (by
      intro d hd0 hdlt
      have h := zsum_orthogonality 10 d rootInv1024 hd0 (by simpa using hdlt)
        rootInv1024_neg
      simpa using h)
    diag1024 a i hi


theorem nttForward512_injective {a b : Nat → ZP}
    (h : ∀ k, k < 512 → nttForward512 a k = nttForward512 b k) :
    ∀ i, i < 512 → a i = b i := by
  intro i hi
  rw [← nttInverse_nttForward512 a i hi,
    ← nttInverse_nttForward512 b i hi]
  unfold nttInverse512 nttInverse
  apply congrArg (fun x => zmul inv512 x)
  apply zsum_congr
  intro k hk
  rw [h k hk]

theorem nttForward1024_injective {a b : Nat → ZP}
    (h : ∀ k, k < 1024 → nttForward1024 a k = nttForward1024 b k) :
    ∀ i, i < 1024 → a i = b i := by
  intro i hi
  rw [← nttInverse_nttForward1024 a i hi,
    ← nttInverse_nttForward1024 b i hi]
  unfold nttInverse1024 nttInverse
  apply congrArg (fun x => zmul inv1024 x)
  apply zsum_congr
  intro k hk
  rw [h k hk]

end FipsQ
end FixedPoint
