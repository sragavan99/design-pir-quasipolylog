import DesignPIR

/-!
# Audit of labels and axioms

Run as `lake env lean scripts/Audit.lean`; `scripts/audit.py` reads the output. For every label
(a `def L : Prop` in `DesignPIR.Statements`) it prints one line

    LABEL <L> <status> axioms=<a,b,…> uses=<L',…>

* `status` is `proved` (only standard axioms), `open` (depends on `sorryAx`), `missing` (no
  `DesignPIR.L`), `mismatch` (`DesignPIR.L` is not a theorem of type exactly `DesignPIR.Statements.L`), or
  `bad` (depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`).
* `uses` lists the other labels whose proofs `DesignPIR.L` refers to, directly or through helper
  lemmas of the project, private ones included.

A constant is the project's when it is declared in a module `DesignPIR.*`, whatever its name. The
audit also prints `CONST <name> <problem>` for every other constant of the project that declares an
axiom, depends on a non-standard axiom (constants that are not private or compiler-generated), or
contains `sorry` itself. `sorry` is allowed only in the modules `DesignPIR.Proofs.*`, and there only
in the proof of an open label and in the named gap lemmas that such a proof uses; an admitted
helper that no open label uses is reported. `END` ends the output.
-/

open Lean Meta Elab Command

namespace DesignPIRAudit

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `n` is declared in one of the project's modules `DesignPIR.*`, whatever its name
(private and compiler-generated names included). -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`DesignPIR).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

def labelOf? (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str (.str (.str .anonymous "DesignPIR") "Statements") s =>
    match env.find? n with
    | some (.defnInfo d) => if d.type == .sort .zero then some (.str .anonymous s) else none
    | _ => none
  | _ => none

/-- The constants of the project reachable from `n` (including `n`). -/
partial def reach (env : Environment) (n : Name) (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | none => return seen
  | some ci =>
    for m in ci.getUsedConstantsAsSet do
      if isOurs env m then
        seen := reach env m seen
    return seen

def directSorry (ci : ConstantInfo) : Bool :=
  ci.getUsedConstantsAsSet.contains ``sorryAx

/-- Whether `n` is declared in a module `DesignPIR.Proofs.*`. Named gap lemmas of an unfinished proof
live there, above the label's theorem, and may contain `sorry`; the label is then `open`. -/
def inProofsModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`DesignPIR.Proofs).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

def showNames (ns : List Name) : String :=
  ",".intercalate (ns.map toString)

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut labels : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some l := labelOf? env n then labels := labels.push l
  labels := labels.qsort (·.toString < ·.toString)
  let proofOf (l : Name) : Name := `DesignPIR ++ l
  -- constants that the proof of some open label uses: only these may contain `sorry`
  let mut openReach : NameSet := {}
  for l in labels do
    let p := proofOf l
    match env.find? p with
    | none => logInfo m!"LABEL {l} missing axioms= uses="
    | some ci =>
      let okType := ci.type == mkConst (`DesignPIR.Statements ++ l)
      let isThm := ci matches .thmInfo _
      let axs ← liftCoreM <| collectAxioms p
      let axs := axs.toList
      let used := (reach env p).toList.filterMap fun m =>
        if m != p && labels.any (proofOf · == m) then some (m.replacePrefix `DesignPIR .anonymous)
        else none
      let status :=
        if !(okType && isThm) then "mismatch"
        else if axs.any (fun a => !(standard.contains a) && a != ``sorryAx) then "bad"
        else if axs.contains ``sorryAx then "open"
        else "proved"
      if status == "open" then openReach := reach env p openReach
      logInfo m!"LABEL {l} {status} axioms={showNames axs} uses={showNames used}"
  -- every other constant of the project
  for (n, ci) in env.constants.toList do
    if !isOurs env n then continue
    if labels.any (proofOf · == n) then continue
    if ci matches .axiomInfo _ then
      logInfo m!"CONST {n} declares-axiom"
      continue
    if directSorry ci && !(inProofsModule env n && openReach.contains n) then
      logInfo m!"CONST {n} contains-sorry"
    if n.isInternalDetail && !isPrivateName n then continue
    let axs ← liftCoreM <| collectAxioms n
    let bad := axs.toList.filter fun a => !(standard.contains a) && a != ``sorryAx
    if !bad.isEmpty then
      logInfo m!"CONST {n} bad-axioms={showNames bad}"
  logInfo "END"

end DesignPIRAudit
