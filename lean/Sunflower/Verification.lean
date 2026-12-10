import Sunflower

/-!
# Axiom Verification for All Core Theorems

Runs `#print axioms` on every target theorem and proposition to confirm that
only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
-/

#print axioms Sunflower.polyEvalSpace_isMDS
#print axioms Sunflower.proposition7_three_petal_counterexample
#print axioms Sunflower.proposition20_gf4_example
#print axioms Sunflower.lemma2_dual_mds
#print axioms Sunflower.lemma2_exact_support
#print axioms Sunflower.lemma3_distinct_grid
#print axioms Sunflower.theorem4_exists_iff
#print axioms Sunflower.theorem4_fixed_anchor_dim
#print axioms Sunflower.theorem4_full_dim
#print axioms Sunflower.theorem4_minimal_unique_and_nonzero
#print axioms Sunflower.theorem6_exists_iff
#print axioms Sunflower.theorem6_sum_ge
#print axioms Sunflower.theorem6_equality_rigidity
#print axioms Sunflower.theorem6_four_petal_corollary
#print axioms Sunflower.sanity_gf4_minimal
#print axioms Sunflower.sanity_gf4_two_two
#print axioms Sunflower.sanity_zmod5_one_two_three
#print axioms Sunflower.sanity_zmod5_two_two_three
#print axioms Sunflower.sanity_zmod5_two_three_three
#print axioms Sunflower.sanity_rat_d6_two_three_four
#print axioms Sunflower.sanity_rat_d4_four_petal_obstruction
