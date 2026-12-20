import MachineTime

open Gamma.Reduction.Machine

private def checkRun (label : String) (p : Code) (x y : Tree) : IO Unit := do
  let t := wireCost p x
  let s := WireState.read p x.wire []
  unless t ≤ 10000000 do throw (IO.userError s!"{label} exceeds test budget")
  let before := wireRun (t-1) s
  match before with
  | .write [] bits =>
    unless bits == y.wire do throw (IO.userError s!"{label} incorrect bits")
  | _ => throw (IO.userError s!"{label} incorrect first halt")
  match wireStep before with
  | .done bits =>
    unless bits == y.wire do throw (IO.userError s!"{label} incorrect output")
  | _ => throw (IO.userError s!"{label} did not halt")
  IO.println s!"{label} passed at {t} transitions"

private def nodes : Code → Nat
  | .id | .nil | .left | .right => 1
  | .comp p q | .pair p q | .fold p q => 1 + nodes p + nodes q
  | .branch p q r => 1 + nodes p + nodes q + nodes r
  | .iter p => 1 + nodes p

#eval show IO Unit from do
  IO.println s!"Closed reduction program has {nodes program} syntax nodes"
  match wireStep (.read program [true] []) with
  | .invalid => pure ()
  | _ => throw (IO.userError "Accepted constructor without operands")
  let packet := input 1 0 #[false]
  match wireRun (packet.length + 1) (start packet) with
  | .compute (.call _ x []) =>
    unless x.wire == packet do throw (IO.userError "Bad input parse")
  | _ => throw (IO.userError "Program did not start")
  checkRun "Carry" inc (enc (255 : Nat)) (enc (256 : Nat))
  checkRun "Borrow" dec (enc (256 : Nat)) (enc (255 : Nat))
  checkRun "Upper triangle" Program.edges.code
    (enc ((2,1,[true,true,false,true]) : Model.Input)) (enc ([(0,1)] : List (Nat × Nat)))
  checkRun "Subdivision" Program.prepare.code
    (enc ((2,1,[false,true,false,false]) : Model.Input))
    (enc ((15,13,[(0,6),(1,12),(6,12)]) : Program.Env))
  -- A site large enough for the truncated reserve to be positive.
  unless Gamma.Reduction.Small.reserve 20000 [⟨8193,1,1⟩,⟨8209,1,1⟩,⟨8218,1,1⟩] == 403931136 do
    throw (IO.userError "Site reserve mismatch")
  -- Source, sink, middle. The three arcs are 0→1, 0→2 and 2→1.
  let f := [[false,true,true],[false,false,false],[false,true,false]]
  let r := [[false,false,false],[true,false,true],[true,false,false]]
  checkRun "Both schedules" Program.emit.code
    (enc ((1,[(1,1,1)],7) : Model.Compressed))
    (enc ((3,f,r,[1,5,3],7,25) : Model.Output))
