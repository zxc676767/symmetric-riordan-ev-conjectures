module

public import SymmetricRiordanEv.GeneratingFunctions

/-!
# Axiom Audit for `SymmetricRiordanEv`

Verifies via `#guard_msgs in #print axioms` that every main theorem in the repository depends only
on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero custom
axioms, zero `sorryAx`, and zero unproved hypotheses.
-/

namespace SymmetricRiordanEv

/--
info: 'SymmetricRiordanEv.amdeberhanRHS_eq_symplectic_ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amdeberhanRHS_eq_symplectic_ct

/--
info: 'SymmetricRiordanEv.amdeberhanLHS_eq_orthogonal_ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amdeberhanLHS_eq_orthogonal_ct

/--
info: 'SymmetricRiordanEv.conjecture_2_3_all_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_2_3_all_partitions

/--
info: 'SymmetricRiordanEv.conjecture_2_3_two_row_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_2_3_two_row_form

/--
info: 'SymmetricRiordanEv.conjecture_2_3_closed_ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_2_3_closed_ct

/--
info: 'SymmetricRiordanEv.conjecture_2_3_scale_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_2_3_scale_invariance

/--
info: 'SymmetricRiordanEv.question_2_2_N2_all_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms question_2_2_N2_all_partitions

/--
info: 'SymmetricRiordanEv.question_2_1_N2_all_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms question_2_1_N2_all_n

/--
info: 'SymmetricRiordanEv.amdeberhan_eq_below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amdeberhan_eq_below_threshold

/--
info: 'SymmetricRiordanEv.signedEvSum_prependTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms signedEvSum_prependTop

/--
info: 'SymmetricRiordanEv.counterexample_N_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms counterexample_N_ge_3

/--
info: 'SymmetricRiordanEv.universal_partition_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms universal_partition_dichotomy

/--
info: 'SymmetricRiordanEv.conjecture_6_1_powerSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_1_powerSeries

/--
info: 'SymmetricRiordanEv.conjecture_6_1_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_1_closed_form

/--
info: 'SymmetricRiordanEv.conjecture_6_1_rhs_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_1_rhs_closed_form

/--
info: 'SymmetricRiordanEv.question_2_1_N2_molien_weyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms question_2_1_N2_molien_weyl

/--
info: 'SymmetricRiordanEv.question_2_1_N2_rational_gf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms question_2_1_N2_rational_gf

/--
info: 'SymmetricRiordanEv.question_2_1_N2_odd_phase_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms question_2_1_N2_odd_phase_transition

/--
info: 'SymmetricRiordanEv.conjecture_6_2_N1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_2_N1

/--
info: 'SymmetricRiordanEv.conjecture_6_2_N2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_2_N2

/--
info: 'SymmetricRiordanEv.conjecture_6_2_below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_2_below_threshold

end SymmetricRiordanEv
