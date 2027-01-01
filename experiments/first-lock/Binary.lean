import Lean

/- Bit-level representation of the binary64 quantities used by motion.
   Use integer units of 2^-1074. Round after *each* arithmetic operation,
   including the two separate divisions used for elapsed frames. No real
   arithmetic or decimal approximation is substituted for those operations.
   The motion kernel consumes finite inputs. Overflow in positive drop
   distance is indistinguishable from an arbitrarily deep fall. -/
namespace FirstLock

abbrev Word := Fin (2^64)
structure Scalar where
  bits : Word
  deriving DecidableEq, Repr

namespace Scalar
def scale : Nat := 2^1074
def hidden : Nat := 2^52
def sign : Nat := 2^63

def units (x : Scalar) : Int :=
  let b := x.bits.val
  let e := b % sign / hidden
  let f := b % hidden
  let mag := if e == 0 then f else (hidden + f) <<< (e-1)
  if b < sign then Int.ofNat mag else -(Int.ofNat mag)

-- Binary search keeps reduction of the scaled integers shallow enough
-- to check concrete snapshots with kernel evaluation. Compiled code
-- uses Nat.log2 via the equality below.
private def exponent (x : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | k+1, lo =>
    let mid := lo + 2^k
    exponent x k (if 2^mid ≤ x then mid else lo)

private theorem exponent_eq (x : Nat) (hx : x ≠ 0) (k lo : Nat)
    (a : lo ≤ x.log2) (b : x.log2 < lo + 2^k) : exponent x k lo = x.log2 := by
  induction k generalizing lo with
  | zero => rw [exponent]; simp only [Nat.pow_zero] at b; omega
  | succ k ih =>
    simp only [exponent, ← Nat.le_log2 hx]
    rw [Nat.pow_succ] at b
    split <;> apply ih <;> omega

def floorLog (n : Nat) :=
  if n = 0 then 0 else if n < 2^4096 then exponent n 12 0 else n.log2

@[csimp] theorem floorLog_eq : floorLog = Nat.log2 := by
  funext n
  unfold floorLog
  split
  · next h => subst n; decide
  · next h =>
    split
    · next he => exact exponent_eq n h 12 0 (Nat.zero_le _) ((Nat.log2_lt h).mpr he)
    · rfl

-- Round n/d in units of the smallest subnormal, ties to even. If the
-- significand carries, adding it directly to the exponent advances the binade.
def round (n : Int) (d : Nat) : Scalar :=
  let m := n.natAbs
  let shift := floorLog (m / d) - 52
  let den := d <<< shift
  let q := m / den
  let twice := 2 * (m % den)
  let up := twice > den || (twice == den && q % 2 == 1)
  let magnitude := min (2047 * hidden) (shift * hidden + q + if up then 1 else 0)
  ⟨Fin.ofNat' (magnitude + if n < 0 && magnitude != 0 then sign else 0) (by decide)⟩

def int (n : Int) := round (n * scale) 1

def frac (n d : Nat) := round (Int.ofNat (n * scale)) d

instance : OfNat Scalar n := ⟨int n⟩
instance : Add Scalar := ⟨fun x y => round (units x + units y) 1⟩
instance : Sub Scalar := ⟨fun x y => round (units x - units y) 1⟩
instance : Mul Scalar := ⟨fun x y => round (units x * units y) scale⟩
instance : Div Scalar := ⟨fun x y => round (units x * scale) (units y).natAbs⟩
instance : LT Scalar := ⟨fun x y => units x < units y⟩
instance : LE Scalar := ⟨fun x y => units x ≤ units y⟩
instance (x y : Scalar) : Decidable (x < y) := inferInstanceAs (Decidable (units x < units y))
instance (x y : Scalar) : Decidable (x ≤ y) := inferInstanceAs (Decidable (units x ≤ units y))

def floor (x : Scalar) : Int := units x / Int.ofNat scale

def ceil (x : Scalar) : Int := -((-units x) / Int.ofNat scale)

def isInt (x : Scalar) : Bool := units x % Int.ofNat scale == 0

def advanceY (y distance : Scalar) : Scalar :=
  let scaled := (y + distance) * 1000000 + frac 1 2
  let next := int scaled.floor / 1000000
  if next.isInt then next + frac 1 1000000 else next

def increment : Scalar := frac 35 10000 / 60

end Scalar
end FirstLock
