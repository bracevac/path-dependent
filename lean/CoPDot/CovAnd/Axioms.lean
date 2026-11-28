import CovAnd.Instances

/-!
# Axiom reports (GDOT-70)

Generated.  Every `theorem`, `def`, `abbrev`, `structure` and `inductive` line of the five
scaffold modules of this project: 30 theorems and 64 definitions.  The contract types of
`CovAnd/Contracts.lean` are among them as definitions: a report on a contract type is a report
on its statement, not on a proof of it.  The copied modules are reported by the copied
`Bench/Axioms.lean`, `CovProof/Axioms.lean`, `Coverage/Axioms.lean` and `CallLookup/Axioms.lean`,
which are part of the default build through `Bench`.
-/

-- CovAnd/Marked.lean: 0 theorems, 11 definitions
#print axioms CovAnd.OPa
#print axioms CovAnd.OSa
#print axioms CovAnd.OSpa
#print axioms CovAnd.F1a
#print axioms CovAnd.Memsa
#print axioms CovAnd.F1atop
#print axioms CovAnd.OPa.forget
#print axioms CovAnd.OSa.forget
#print axioms CovAnd.OSpa.forget
#print axioms CovAnd.F1a.forget
#print axioms CovAnd.Memsa.forget

-- CovAnd/Image.lean: 0 theorems, 7 definitions
#print axioms CovAnd.Memsa.decs
#print axioms CovAnd.Memsa.prec
#print axioms CovAnd.F1a.img
#print axioms CovAnd.Memsa.defs
#print axioms CovAnd.Memsa.lit
#print axioms CovAnd.Memsa.tree
#print axioms CovAnd.Memsa.itree

-- CovAnd/Include.lean: 12 theorems, 5 definitions
#print axioms CovAnd.incF1_img
#print axioms CovAnd.incMems_img
#print axioms CovAnd.incMems_decs
#print axioms CovAnd.incMems_defs
#print axioms CovAnd.incMems_prec
#print axioms CovAnd.incMems_lit
#print axioms CovAnd.incMems_tree
#print axioms CovAnd.incOP_forget
#print axioms CovAnd.incOS_forget
#print axioms CovAnd.incOSp_forget
#print axioms CovAnd.incF1_forget
#print axioms CovAnd.incMems_forget
#print axioms CovAnd.incOP
#print axioms CovAnd.incOS
#print axioms CovAnd.incOSp
#print axioms CovAnd.incF1
#print axioms CovAnd.incMems

-- CovAnd/Contracts.lean: 4 theorems, 22 definitions
#print axioms CovAnd.progE_not_plain
#print axioms CovAnd.listTr
#print axioms CovAnd.listBack
#print axioms CovAnd.listSafe
#print axioms CovAnd.Inclusion
#print axioms CovAnd.SourceFidelity
#print axioms CovAnd.C1a
#print axioms CovAnd.C1ga
#print axioms CovAnd.C1gOPa
#print axioms CovAnd.C1gOSa
#print axioms CovAnd.C1gNPa
#print axioms CovAnd.C1gNSa
#print axioms CovAnd.C1gJa
#print axioms CovAnd.C2a
#print axioms CovAnd.C2Ra
#print axioms CovAnd.R1a
#print axioms CovAnd.R2a
#print axioms CovAnd.R2₀a
#print axioms CovAnd.C3a
#print axioms CovAnd.ListWitness
#print axioms CovAnd.ListTyped
#print axioms CovAnd.ListTr
#print axioms CovAnd.ListBack
#print axioms CovAnd.ListSafe
#print axioms CovAnd.listTyped
#print axioms CovAnd.CallerBoundary

-- CovAnd/Instances.lean: 14 theorems, 19 definitions
#print axioms CovAnd.r1a
#print axioms CovAnd.r2a
#print axioms CovAnd.r2₀a
#print axioms CovAnd.D_cyc_a_img
#print axioms CovAnd.D_ret_a_img
#print axioms CovAnd.D_cyc_a_forget
#print axioms CovAnd.D_ret_a_forget
#print axioms CovAnd.cycSafe
#print axioms CovAnd.retSafe
#print axioms CovAnd.cycTr
#print axioms CovAnd.retTr
#print axioms CovAnd.cycRecovered
#print axioms CovAnd.retRecovered
#print axioms CovAnd.D_list_a_img
#print axioms CovAnd.inclusion
#print axioms CovAnd.sourceFidelity
#print axioms CovAnd.c1gNPa
#print axioms CovAnd.c1gNSa
#print axioms CovAnd.c1gJa
#print axioms CovAnd.D_cyc_a
#print axioms CovAnd.D_ret_a
#print axioms CovAnd.cycTyped
#print axioms CovAnd.retTyped
#print axioms CovAnd.consBodyA
#print axioms CovAnd.modMemsA
#print axioms CovAnd.d4A
#print axioms CovAnd.d3A
#print axioms CovAnd.d2A
#print axioms CovAnd.d1A
#print axioms CovAnd.d0A
#print axioms CovAnd.D_list_a
#print axioms CovAnd.listWitness
#print axioms CovAnd.D_list_a_forget
