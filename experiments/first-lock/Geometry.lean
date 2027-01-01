import Space

namespace FirstLock

inductive Kind where
  | i | o | t | l | j | s | z
  deriving DecidableEq, Repr

inductive Spin where
  | plain | mini | full
  deriving DecidableEq, Repr

abbrev Cell := Int × Int
abbrev Rotation := Fin 4
abbrev Coord := Fin 256

def coord (i : Int) : Coord := Fin.ofNat ((i + 128) % 256).toNat

def signed (x : Coord) : Int := Int.ofNat x.val - 128

structure Pose where
  piece : Kind
  x : Coord
  y : Coord
  rot : Rotation
  deriving DecidableEq, Repr

def Pose.make (kind : Kind) (x y : Int) (r : Rotation := 0) : Pose :=
  ⟨kind, coord x, coord y, r⟩

def Pose.move (p : Pose) (dx dy : Int) :=
  Pose.make p.piece (signed p.x + dx) (signed p.y + dy) p.rot

def Kind.birth (k : Kind) : Pose := Pose.make k 3 (if k == .i then 19 else 20)

def Kind.origin (k : Kind) : Int := if k == .i then 37 else 38

def Kind.shape : Kind → List Cell
  | .i => [(0,2),(1,2),(2,2),(3,2)]
  | .o => [(1,1),(2,1),(1,2),(2,2)]
  | .t => [(0,1),(1,1),(2,1),(1,2)]
  | .l => [(0,1),(1,1),(2,1),(2,2)]
  | .j => [(0,2),(0,1),(1,1),(2,1)]
  | .s => [(1,2),(2,2),(0,1),(1,1)]
  | .z => [(0,2),(1,2),(1,1),(2,1)]

def orient (k : Kind) (r : Rotation) (x y : Int) : Cell :=
  let n : Int := if k == .i then 3 else 2
  if k == .o then (x,y) else match r.val with
    | 0 => (x,y)
    | 1 => (y,n-x)
    | 2 => (n-x,n-y)
    | _ => (n-y,x)

def Pose.cells (p : Pose) : List Cell :=
  p.piece.shape.map fun (x,y) =>
    let (u,v) := orient p.piece p.rot x y
    (signed p.x + u, signed p.y + v)

-- The board is fixed throughout a first-lock search. Unresolved garbage
-- rows are OR'ed into each column before entering the model.
abbrev Board := List Nat

def occupied (b : Board) (x y : Int) : Bool :=
  x < 0 || x ≥ 10 || y < 0 || (y < 40 && (b.getD x.toNat 0).testBit y.toNat)

def blocked (b : Board) (p : Pose) : Bool :=
  p.cells.any fun (x,y) => y ≥ 39 || occupied b x y

def grounded (b : Board) (p : Pose) := blocked b (p.move 0 (-1))

def spawn (b : Board) (k : Kind) (clutch : Bool) : Option Pose :=
  ((List.range (if clutch then 19 else 1)).map (fun n => k.birth.move 0 (Int.ofNat n))).find?
    (fun p => !blocked b p)

-- Offsets below are in the board's y-up coordinates, in test order.
def kicks (k : Kind) (fromRot toRot : Rotation) : List Cell :=
  if k == .o then [] else if k == .i then
    match fromRot.val, toRot.val with
    | 0,1 => [(1,0),(-2,0),(-2,-1),(1,2)]
    | 0,2 => [(0,1)]
    | 0,3 => [(-1,0),(2,0),(2,-1),(-1,2)]
    | 1,0 => [(-1,0),(2,0),(-1,-2),(2,1)]
    | 1,2 => [(-1,0),(2,0),(-1,2),(2,-1)]
    | 1,3 => [(1,0)]
    | 2,0 => [(0,-1)]
    | 2,1 => [(-2,0),(1,0),(-2,1),(1,-2)]
    | 2,3 => [(2,0),(-1,0),(2,1),(-1,-2)]
    | 3,0 => [(1,0),(-2,0),(1,-2),(-2,1)]
    | 3,1 => [(-1,0)]
    | 3,2 => [(1,0),(-2,0),(1,2),(-2,-1)]
    | _,_ => []
  else match fromRot.val, toRot.val with
    | 0,2 => [(0,1),(1,1),(-1,1),(1,0),(-1,0)]
    | 1,3 => [(1,0),(1,2),(1,1),(0,2),(0,1)]
    | 2,0 => [(0,-1),(-1,-1),(1,-1),(-1,0),(1,0)]
    | 3,1 => [(-1,0),(-1,2),(-1,1),(0,2),(0,1)]
    | 1,_ => [(1,0),(1,-1),(0,2),(1,2)]
    | 3,_ => [(-1,0),(-1,-1),(0,2),(-1,2)]
    | _,1 => [(-1,0),(-1,1),(0,-2),(-1,-2)]
    | _,_ => [(1,0),(1,1),(0,-2),(1,-2)]

def verdict (b : Board) (p : Pose) (test : Nat) : Spin :=
  let x := signed p.x
  let y := signed p.y
  let nw := occupied b x (y+2)
  let ne := occupied b (x+2) (y+2)
  let se := occupied b (x+2) y
  let sw := occupied b x y
  let facing := match p.rot.val with
    | 0 => nw && ne
    | 1 => ne && se
    | 2 => se && sw
    | _ => sw && nw
  if !grounded b p then .plain
  else if p.piece == .t && ([nw,ne,se,sw].filter id).length ≥ 3 then
    if facing || test == 5 then .full else .mini
  else if blocked b (p.move (-1) 0) && blocked b (p.move 1 0) && blocked b (p.move 0 1)
    then .mini else .plain

def turn (b : Board) (p : Pose) (byRot : Rotation) (lower : Bool := false) : Option (Pose × Nat) :=
  let rot := p.rot + byRot
  let offsets := kicks p.piece p.rot rot
  let steps := if lower then offsets.map (fun (x,y) => (x,y-1)) else offsets
  let candidates := ((0,0) :: steps).enum.map fun (i,(x,y)) =>
    ({ p.move x y with rot }, i + 1)
  candidates.find? fun (q,_) => !blocked b q

def kindSpace : Space Kind :=
  ⟨7, ⟨[.i,.o,.t,.l,.j,.s,.z], by decide, by intro k; cases k <;> decide⟩⟩

def spinSpace : Space Spin :=
  ⟨3, ⟨[.plain,.mini,.full], by decide, by intro s; cases s <;> decide⟩⟩

infixr:38 " ×ₛ " => Space.prod

def poseSpace : Space Pose :=
  (kindSpace ×ₛ Space.fin 256 ×ₛ Space.fin 256 ×ₛ Space.fin 4).image
    (fun (k,x,y,r) => ⟨k,x,y,r⟩) (by rintro ⟨k,x,y,r⟩; exact ⟨(k,x,y,r),rfl⟩)

end FirstLock
