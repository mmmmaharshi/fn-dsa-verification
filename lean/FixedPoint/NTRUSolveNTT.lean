/-
  FixedPoint/NTRUSolveNTT.lean

  Frequency-domain model of the compiled depth-0 NTT numerator and
  denominator used by the Babai quotient:
    num = F*adj(f) + G*adj(g),
    den = f*adj(f) + g*adj(g),
  where adj(x) at a root z is x(z^-1).  For z^n = -1 and z^-1 = z^(2n-1),
  the NTRU equation f(z)G(z) - g(z)F(z) = q implies the exact cross-multiplied
  quotient identity
    f(z) * num = F(z) * den + q * adj(g).
-/

import FixedPoint.CyclotomicParseval

namespace FixedPoint

theorem ringPow_root_inv_mul (rc : RootedRing) (hn : 1 ≤ rc.n) :
    rc.ring.mul rc.root (ringPow rc.ring rc.root (2 * rc.n - 1)) = rc.ring.one := by
  have hsum : 2 * rc.n = 1 + (2 * rc.n - 1) := by omega
  have h := ringPow_mul_same rc.ring rc.root 1 (2 * rc.n - 1)
  rw [← hsum, ringPow_two_mul_root rc] at h
  rw [ringPow_one_eq] at h
  exact h.symm

def adjEval (r : CRing) (zInv : r.R) (f : List Int) : r.R :=
  ringEval r zInv f

def nttNumHat (r : CRing) (z zInv : r.R) (f g F G : List Int) : r.R :=
  r.add (r.mul (ringEval r z F) (adjEval r zInv f))
    (r.mul (ringEval r z G) (adjEval r zInv g))

def nttDenHat (r : CRing) (z zInv : r.R) (f g : List Int) : r.R :=
  r.add (r.mul (ringEval r z f) (adjEval r zInv f))
    (r.mul (ringEval r z g) (adjEval r zInv g))

theorem ntt_num_den_identity (r : CRing) (z zInv : r.R) (q : Int)
    (f g F G : List Int)
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    r.mul (ringEval r z f) (nttNumHat r z zInv f g F G) =
      r.add (r.mul (ringEval r z F) (nttDenHat r z zInv f g))
        (r.mul (r.ofInt q) (adjEval r zInv g)) := by
  dsimp [nttNumHat, nttDenHat, adjEval]
  -- expand; hntru says f*G - g*F = q
  have hq : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q := hntru
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.mul_assoc, r.mul_comm, CRing.mul_left_comm r, r.mul_add,
    r.neg_add, CRing.neg_mul r, r.add_neg, r.add_zero]

theorem ntt_num_den_identity_rooted512
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial 512 1)) h)) :
    let r := rooted512Conj.rc.ring
    let z := rooted512Conj.rc.root
    let zInv := ringPow r z (2 * rooted512Conj.rc.n - 1)
    r.mul (ringEval r z f) (nttNumHat r z zInv f g F G) =
      r.add (r.mul (ringEval r z F) (nttDenHat r z zInv f g))
        (r.mul (r.ofInt 12289) (adjEval r zInv g)) := by
  intro r z zInv
  have heval := ring_ntru_eval_eq (r := r) (z := z)
    (n := 512) rooted512Conj_hroot hntru
  exact ntt_num_den_identity r z zInv 12289 f g F G heval

theorem ntt_num_den_identity_rooted1024
    {f g F G h : List Int}
    (hntru : polySub (polyMul f G) (polyMul g F) =
      polyAdd [12289] (polyMul (polyAdd [1] (monomial 1024 1)) h)) :
    let r := rooted1024Conj.rc.ring
    let z := rooted1024Conj.rc.root
    let zInv := ringPow r z (2 * rooted1024Conj.rc.n - 1)
    r.mul (ringEval r z f) (nttNumHat r z zInv f g F G) =
      r.add (r.mul (ringEval r z F) (nttDenHat r z zInv f g))
        (r.mul (r.ofInt 12289) (adjEval r zInv g)) := by
  intro r z zInv
  have heval := ring_ntru_eval_eq (r := r) (z := z)
    (n := 1024) rooted1024Conj_hroot hntru
  exact ntt_num_den_identity r z zInv 12289 f g F G heval

end FixedPoint
