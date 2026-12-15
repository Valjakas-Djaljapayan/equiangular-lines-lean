import Gerzon

/-! Principal statements in paper order. Look at the full types for the
hypotheses being checked. Xu is a cited proposition, and strictGap is an
equivalence, not a proof of the open conjecture. -/
open Gerzon
#print Bounds.d
#print Bounds.D
#print Bounds.R
#print Bounds.L
#print Geometry.System
#print Geometry.Lines
#print Geometry.Completes
#print Maximal.attainable
#print Maximal.N
-- 1.1 through 1.4
#check Geometry.completion
#check Maximal.unitCompletion
#check Maximal.globalAlternative
#check Maximal.criticalDimension
#check Maximal.otherDimension
#check Hole.ambient_one
#check Maximal.ambient_large
#check Maximal.intervalOne
#check Maximal.intervalStrong
-- 2.1 through 2.3, with the equality examples
#check Flat.pairingRank
#check Flat.flatRank
#check Flat.extraction
#check Flat.Sharpness.sharp
#check Flat.Sharpness.multiples
-- 3.1 through 3.3
#check Geometry.Critical.exists_residual
#check Geometry.Residual.tensor
#check Geometry.Residual.flat
#check Geometry.Residual.squares
#check Geometry.Residual.traces
#check Geometry.Residual.obstruction
#check Geometry.terminalDeficiency
#check Geometry.smallUnique
-- 4.1 and 4.2
#check Geometry.refinedCompletion
#check Flat.chain
-- 5.1 through 5.3
#check Uniqueness.uniqueness
#check Uniqueness.overlap
#check Geometry.largeUnique
#check Uniqueness.design
#check Projective.wholeChart
#check Projective.finiteReduced
#check Projective.pointReal
#check Projective.criticalVeronese
#check Projective.projectiveCompletion
-- 6.1 through 6.3. Section 7 proves 1.3(i).
#check Geometry.System.absolute
#check Maximal.relativeMaximum
#check OddAngle.oddReciprocal
#check Dense.bound
#check Maximal.angleRigid
#check Geometry.Two.twoDistance
-- 8.1 and 8.2
#print Maximal.margin
#check Maximal.spanDimension
#check Maximal.angleLarge
#check Maximal.angleSmall
-- 9.1 and 9.2, including both tables and the auxiliary arithmetic
#print Maximal.SphereFive
#print Maximal.TightDesign
#check Maximal.designOfSystem
#print Citations.Xu
#check Citations.branch1
#check Citations.branch2
#check Bounds.xu_table_conditions
#check Bounds.critical_table
#check Bounds.interval_table
#check Even.endpoint9
#check Even.endpoint21
#check Citations.bothTables
#check Citations.concrete33
#print Maximal.intervalOK
#check Even.positiveDensity
-- 10.1 through 10.5
#check Congruences.RealFrame.scalar_congruence_gap
#check Congruences.RealFrame.zero_congruence_gap
#check Congruences.RealFrame.rank_one_matrix
#check Congruences.RealFrame.integral_rank_eventually
#check Congruences.RealFrame.subset_eventually
#check Congruences.RealFrame.tight_dual_partition
#check Congruences.Covering.covering_quotient
-- Consequences and the two equivalences of section 11
#check Gap.strictGap
#check Gap.windowExplicit
#check Gap.spanConsequences
#check Gap.limsupUpper
#check Gap.limsupDeCaen
#check Gap.limsupTight
#check Congruences.RealFrame.delete_one
#check Congruences.RealFrame.zero_coefficient_eventually
