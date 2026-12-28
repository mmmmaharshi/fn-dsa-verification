/-
  Checks/KernelApproxExpCheck.lean

  Kernel-checked integer certificate for the 14 interval bounds on the
  reference approximate-exponential polynomial.  The rational coefficients
  of qList48 are rounded to 64 fractional bits and scaled by 2^64; every
  midpoint shift and absolute bound is then pure integer arithmetic.
  This file is not imported by the default library; run it with
  `make test-kernel-approx-exp` (about 20 s of kernel reduction).
-/
import FixedPoint.ApproxExpError
namespace FixedPoint

def QInt64 : List Int := [0, 94208, 354304, -5854037, -10259627, 102056578, 95448953, -753819065, -377567994, 2685332740, 630213100, -4563687479, -256471222, 2962370717, -211597908, 14106527, -881658, 51862, -2881, 152, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def DInt64 : Nat := 18446744073709551616

def addIntLists : List Int → List Int → List Int
  | [], l => l
  | l, [] => l
  | a :: as, b :: bs => (a + b) :: addIntLists as bs

def mulLinearInt (R : List Int) (p : Int) : List Int :=
  addIntLists ((R.map (fun a => p * a)) ++ [0]) (0 :: R.map (fun a => 40 * a))

def addToHeadInt (d : Int) : List Int → List Int
  | [] => [d]
  | a :: as => (a + d) :: as

def shiftScaleGo (p : Int) : List Int → List Int → Int → List Int
  | [], acc, _ => acc
  | c :: cs, acc, pw =>
      let pw' := pw * 40
      let acc' := mulLinearInt acc p
      let acc'' := addToHeadInt (c * pw') acc'
      shiftScaleGo p cs acc'' pw'

def shiftScaleInt (Q : List Int) (p : Int) : List Int :=
  match Q.reverse with
  | [] => []
  | a :: rest => shiftScaleGo p rest [a] 1

def absBoundInt (S : List Int) : Nat :=
  S.foldl (fun acc a => acc * 40 + a.natAbs) 0

def intervalCheckInt (i : Nat) : Bool :=
  let p : Int := (2 * i + 1 : Nat)
  let S := shiftScaleInt QInt64 p
  decide (absBoundInt S * 2^48 ≤ DInt64 * 40^(2*48))

def checkAllInt : Bool :=
  (List.range 14).all intervalCheckInt

set_option maxRecDepth 100000 in
example : checkAllInt = true := by decide
end FixedPoint


#eval FixedPoint.checkAllInt
