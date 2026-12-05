import GW.LEANH3.HalfLine
import GW.LEANG5.Window

/-! The constructed model instantiates the existing LEANG5 Chernoff API. -/

open MeasureTheory
open scoped NNReal

namespace GW.LEANH3

open GW.LEANG5

theorem dyadic_chernoff_noAtoms :
    NoAtoms ((dyadicNoiseMeasure.prod dyadicNoiseMeasure).map
      (GW.LEANBM.chernoff (GW.LEANBM.twoSided continuousDyadic))) :=
  chernoff_noAtoms measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
    (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic

theorem dyadic_oracle_whole_law {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ) :
    (dyadicNoiseMeasure.prod dyadicNoiseMeasure).map
      (fun ω => GW.LEANINT.wholeMin (oracleScore (B := continuousDyadic) σ z ω)) =
      ((dyadicNoiseMeasure.prod dyadicNoiseMeasure).map
        (GW.LEANBM.chernoff (GW.LEANBM.twoSided continuousDyadic))).map
        (fun x => z - (2 / σ) ^ (2 / 3 : ℝ) * x) :=
  oracle_whole_law measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
    (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hJ hσ hvar z

#print axioms dyadic_chernoff_noAtoms
#print axioms dyadic_oracle_whole_law

end GW.LEANH3
