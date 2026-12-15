import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Std
import Lean.Replay
import Lean.Util.CollectAxioms

/-! Start with just the external libraries. Load the compiled declarations
as data, and replay them into the kernel module by module. The Gerzon
modules are deliberately absent from the imports of this file. -/
open Lean in
run_cmd do
  let mods : Array Name := #[`Geometry, `Residual, `Rank, `Basis, `Lines, `Flat, `PairRank, `Rayleigh, `PairSmall, `PairSplit, `Pairing, `Threshold, `Critical, `TensorModel, `Refinement, `Polar, `Frames, `Full, `Bounds, `Coordinates, `Projective, `TwoDistance, `UniqueTheorem, `Overlap, `HoleScalar, `FurtherBounds, `CongruencesReal, `CongruenceNorm, `Congruences, `RankOneError, `CongruenceSubset, `CoveringWindow, `Characters, `Maximal, `DenseProjection, `DenseScalar, `Packet, `SpanEstimates, `SpanCost, `SpanTests, `SpanFinal, `PacketTrace, `PacketLocal, `PacketScores, `SpanRigid, `Plateau, `DenseBound, `Neumann, `GapEquivalence, `TightDesign, `Applications, `EvenMoment, `EvenDual, `EvenDet, `LatticeDet, `ParityBasis, `DenseInterval, `NumericTables, `Density, `Nine, `Citations, `CompletionCorollaries, `CoveringForms, `CoveringLattice, `Elimination, `CoveringTheorem, `CongruenceConsequences]
  let mut env ← getEnv
  let mut count := 0
  let mut skipped := 0
  let mut proofs := #[]
  for modName in mods do
    let (md, _) ← readModuleData (← findOLean modName)
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throwError "Unsupported theorem {ci.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then throwError "New axiom {ci.name}"
      if let some old := env.find? ci.name then
        unless old.isTheorem && ci.isTheorem && old.type == ci.type do
          throwError "Conflicting declaration {ci.name}"
      else
        cs := cs.insert ci.name ci
        if ci.isTheorem then proofs := proofs.push ci.name
    env ← Environment.replay cs env
    count := count + cs.size
    IO.println s!"PASS {modName} ({cs.size} declarations)"
  let (_, state) := ((proofs.forM Lean.CollectAxioms.collect).run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected dependency {n}"
  IO.println s!"PASS kernel replay of {mods.size} modules, {count} declarations, {proofs.size} theorem declarations"
  IO.println s!"Excluded {skipped} unsafe/partial non-theorem entries per Lean.Environment.replay"
  IO.println s!"Dependencies {state.axioms}"
