import Sixteenth.Main
import Sixteenth.Final

/-! Prints the statements behind the theorems, and their axioms. -/

open UnionClosedSixteenth in
#check @theorem1
open UnionClosedSixteenth in
#check @corollary2
open UnionClosedSixteenth in
#check @corollary3
#print UnionClosedSixteenth.Theorem1
#print UnionClosedSixteenth.Corollary2
#print UnionClosedSixteenth.Corollary3
#print UnionClosedSixteenth.UnionClosed
#print UnionClosedSixteenth.containing
#print UnionClosedSixteenth.AtMostHalf
#print UnionClosedSixteenth.distinctPoints
#print UnionClosedSixteenth.IsBlocks
#print UnionClosedSixteenth.unionsOf
#print axioms UnionClosedSixteenth.theorem1
#print axioms UnionClosedSixteenth.corollary2
#print axioms UnionClosedSixteenth.corollary3
#print axioms Sixteenth.transfer
#print axioms Sixteenth.redistribution
#print axioms Sixteenth.layer_estimates
