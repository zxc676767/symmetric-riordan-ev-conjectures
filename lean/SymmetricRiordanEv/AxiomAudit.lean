module

public import SymmetricRiordanEv.GeneratingFunctions

/-!
# Axiom Audit for `SymmetricRiordanEv`

Verifies via `#guard_msgs in #print axioms` that all 40 main theorems, numbered propositions/lemmas,
and foundational character-equivalence theorems in the repository depend only on Lean's standard
foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero custom axioms, zero
`sorryAx`, and zero unproved hypotheses.
-/

namespace SymmetricRiordanEv

/-! ## 1. Foundational Character Specification & Murnaghan–Nakayama / Conjugate Duality -/

/--
info: 'SymmetricRiordanEv.chi_eq_frobeniusEval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chi_eq_frobeniusEval

/--
info: 'SymmetricRiordanEv.conj_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conj_conj

/--
info: 'SymmetricRiordanEv.mem_Rc_set_iff_paired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mem_Rc_set_iff_paired

/--
info: 'SymmetricRiordanEv.charList_cons_eq_sum_maya' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms charList_cons_eq_sum_maya

/--
info: 'SymmetricRiordanEv.chi_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chi_conj

/-! ## 2. Symmetric-Function Factorizations, Bialternants & Orthogonal–Symplectic Weyl Duality -/

/--
info: 'SymmetricRiordanEv.sum_Ev_signed_pSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_Ev_signed_pSum

/--
info: 'SymmetricRiordanEv.sum_Ev_unsigned_pSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_Ev_unsigned_pSum

/--
info: 'SymmetricRiordanEv.sum_Ev_signed_chi_eq_zero_of_head_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_Ev_signed_chi_eq_zero_of_head_gt

/--
info: 'SymmetricRiordanEv.vdmPoly_mul_symm_eq_sum_alternant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vdmPoly_mul_symm_eq_sum_alternant

/--
info: 'SymmetricRiordanEv.ct_sympEval_alternant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ct_sympEval_alternant

/--
info: 'SymmetricRiordanEv.two_pow_orthEval_alternant_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_pow_orthEval_alternant_sum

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

/-! ## 3. Rank `N = 1`, Rank `N = 2`, Top-Row Reduction, Sharp Threshold & All-Rank Classification -/

/--
info: 'SymmetricRiordanEv.ct_mapLattice_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ct_mapLattice_of_injective

/--
info: 'SymmetricRiordanEv.Rc_set_two_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rc_set_two_eq_singleton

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
info: 'SymmetricRiordanEv.amdeberhan_sub_eq_boundary_signedEvSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amdeberhan_sub_eq_boundary_signedEvSum

/--
info: 'SymmetricRiordanEv.signedEvSum_prependTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms signedEvSum_prependTop

/--
info: 'SymmetricRiordanEv.amdeberhan_eq_below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amdeberhan_eq_below_threshold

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

/-! ## 4. Cycle-Index Recurrence, Conjecture 6.1, Gorenstein `H_2(t)` & Conjecture 6.2 `q`-Products -/

/--
info: 'SymmetricRiordanEv.cycleIndexSum_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cycleIndexSum_recurrence

/--
info: 'SymmetricRiordanEv.cycleIndexSum_eq_coeff_molienProductSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cycleIndexSum_eq_coeff_molienProductSeries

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
info: 'SymmetricRiordanEv.coeff_adjointQProductTrunc_stabilize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coeff_adjointQProductTrunc_stabilize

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

/--
info: 'SymmetricRiordanEv.conjecture_6_2_orthogonal_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_2_orthogonal_product

/--
info: 'SymmetricRiordanEv.conjecture_6_2_symplectic_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjecture_6_2_symplectic_product

end SymmetricRiordanEv
