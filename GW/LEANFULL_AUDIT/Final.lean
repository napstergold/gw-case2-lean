import GW.LEANWHIT.Main
import GW.LEANFULLA.MixedLimit
import GW.LEANFULLA.JointLimit
import GW.LEANFULLA.ProfileSlopeIdentity
import GW.LEANFULLB.SupnormTheorem
import GW.LEANFULLB.FixedTruthTheorem
import GW.LEANFULLB.StripeTheorem
import GW.LEANFULLC.CombThreshold
import GW.LEANFULLD.UniformTheorems
/-! Final audit: every numbered theorem and proposition of the main text. -/
example : GW.LEANFULLA.MixedInspectionLimit := GW.LEANFULLA.mixed_inspection_limit
example : GW.LEANFULLB.fixedTruthIffStatement := GW.LEANFULLB.fixed_truth_iff
example : GW.LEANFULLA.JointChernoffLimit := GW.LEANFULLA.joint_chernoff_limit
example : GW.LEANFULLB.supnormStatement := GW.LEANFULLB.supnorm
example : GW.LEANFULLA.MixedProfileLimit := GW.LEANFULLA.mixed_profile_limit
example : GW.LEANFULLB.stripesStatement := GW.LEANFULLB.stripes
example : GW.LEANFULLC.CombThresholdStatement := GW.LEANFULLC.comb_threshold
example : GW.LEANFULLC.RoughVisitsStatement := GW.LEANFULLC.rough_visits
#print axioms GW.LEANWHIT.compact_design_limit
#print axioms GW.LEANFULLA.mixed_inspection_limit
#print axioms GW.LEANFULLB.fixed_truth_iff
#print axioms GW.LEANFULLA.joint_chernoff_limit
#print axioms GW.LEANFULLB.supnorm
#print axioms GW.LEANFULLA.mixed_profile_limit
#print axioms GW.LEANFULLB.stripes
#print axioms GW.LEANFULLC.comb_threshold
#print axioms GW.LEANFULLC.rough_visits
#print axioms GW.LEANFULLC.comb_threshold_with_allowed_design
#print axioms GW.LEANFULLD.comb_allowed_threshold_zero
#print axioms GW.LEANFULLD.comb_allowed_threshold_infinity
#print axioms GW.LEANFULLD.uniform_theorem9
