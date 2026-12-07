import PEqualNP.Outside.L_clb_395
import Lean.Util.FoldConsts
import Lean.DeclarationRange
open Lean Elab Command
private def inScope (s : String) : Bool :=
  ["OAI.", "Cslib.", "Complexity.", "CircuitLowerBound", "CircuitAdapter", "WeisPort", "PEqualNP.Outside.L_clb_395"].any (fun p => s.startsWith p)
private partial def walkUsed (env : Environment) (n : Name) (stash : IO.Ref NameSet) (lines : IO.FS.Handle) : CommandElabM Unit := do
  if (← stash.get).contains n then return
  let some idx := env.getModuleIdxFor? n | return
  let m := env.header.moduleNames[idx.toNat]!
  unless inScope m.toString do return
  stash.modify (·.insert n)
  let some c := env.find? n | return
  let pos ← findDeclarationRanges? n
  let line := (pos.map fun x => s!"{x.range.pos.line}:{x.range.pos.column}-{x.range.endPos.line}:{x.range.endPos.column}").getD "-"
  lines.putStrLn s!"{m}\t{n}\t{line}"
  for dep in c.getUsedConstantsAsSet.toArray do walkUsed env dep stash lines

run_cmd do
  let dir ← IO.getEnv "CLB395_DIAGNOSTIC_DIR"
  let env ← getEnv
  for (tag,n) in [("full",`PEqualNP.Outside.L_clb_395),("bridge",`CircuitLowerBound.realizes_of_circuit),
      ("layout",`CircuitLowerBound.layout),("hard",`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList)] do
    let h ← IO.FS.Handle.mk (System.FilePath.mk (dir.getD ".") / (tag ++ ".tsv")) .write
    let stash ← IO.mkRef ({} : NameSet)
    walkUsed env n stash h
    h.flush
    logInfo m!"{tag} {(← stash.get).size}"
