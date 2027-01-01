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
private def scale : Nat := 2^1074
private def hidden : Nat := 2^52
private def sign : Nat := 2^63

def units (x : Scalar) : Int :=
  let b := x.bits.val
  let e := b % sign / hidden
  let f := b % hidden
  let mag := if e == 0 then f else (hidden + f) <<< (e-1)
  if b < sign then Int.ofNat mag else -(Int.ofNat mag)

-- Round n/d in units of the smallest subnormal, ties to even. If the
-- significand carries, adding it directly to the exponent advances the binade.
private def round (n : Int) (d : Nat) : Scalar :=
  let m := n.natAbs
  let shift := (m / d).log2 - 52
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
