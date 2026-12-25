import GW.LEANFULL_AUDIT.Final
import GW.LEANEXIST.Existence

/-! Axiom audit. Importing `GW.LEANFULL_AUDIT.Final` checks the stated types; the
commands below print the axioms. Expected output for each declaration:
`[propext, Classical.choice, Quot.sound]`. -/
-- Theorem 1, and existence of a measurable maximizing selection
#print axioms GW.LEANWHIT.compact_design_limit
#print axioms GW.LEANEXIST.compact_design_limit_exists
-- Theorems 2 to 6 and Proposition 7
#print axioms GW.LEANFULLA.mixed_inspection_limit
#print axioms GW.LEANFULLB.fixed_truth_iff
#print axioms GW.LEANFULLA.joint_chernoff_limit
#print axioms GW.LEANFULLB.supnorm
#print axioms GW.LEANFULLA.mixed_profile_limit
#print axioms GW.LEANFULLB.stripes
-- Theorems 8 and 9
#print axioms GW.LEANFULLC.comb_threshold
#print axioms GW.LEANFULLC.rough_visits
