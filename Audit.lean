import Gerzon
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let roots := env.constants.fold (init := #[]) fun ns n ci =>
    if (`Gerzon).isPrefixOf n && ci.isTheorem then ns.push n else ns
  if roots.isEmpty then throwError "No project theorems found"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for n in roots do IO.println s!"checked {n}"
  IO.println s!"Count {roots.size}, dependencies {state.axioms}"
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Dependency outside allowed list {n}"

#print axioms Gerzon.Geometry.firstCompletion
#print axioms Gerzon.Geometry.terminalDeficiency
#print axioms Gerzon.Geometry.smallUnique
#print axioms Gerzon.Geometry.completion
#print axioms Gerzon.Geometry.refinedCompletion
#print axioms Gerzon.Geometry.completionResidual
#print axioms Gerzon.Hole.ambient_one
#print axioms Gerzon.Congruences.RealFrame.rank_one_error
#print axioms Gerzon.OddAngle.oddReciprocal
#print axioms Gerzon.SpanBounds.Frame.rigid
#print axioms Gerzon.Congruences.Covering.covering_quotient
#print axioms Gerzon.Maximal.spanDimension
#print axioms Gerzon.Maximal.ambient_large
#print axioms Gerzon.Maximal.designOfSystem
#print axioms Gerzon.Maximal.angleRigid
#print axioms Gerzon.Maximal.globalAlternative
#print axioms Gerzon.Maximal.criticalDimension
#print axioms Gerzon.Maximal.otherDimension
#print axioms Gerzon.Maximal.intervalStrong
#print axioms Gerzon.Maximal.intervalOne
#print axioms Gerzon.Even.positiveDensity
#print axioms Gerzon.Gap.windowExplicit
#print axioms Gerzon.Even.endpoint9
#print axioms Gerzon.Even.endpoint21
#print axioms Gerzon.Citations.bothTables
#print axioms Gerzon.Congruences.RealFrame.rank_one_matrix
