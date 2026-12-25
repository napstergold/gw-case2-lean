import GW.LEANFULLD.Sufficiency
import GW.LEANFULLD.Escape

/-! The final consequences of the one-sided comparison, in Track C's
form of Theorem 8. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLD

open LEANFULLC

/-- Once (S10.3) is available, the design properties, the checked
sufficiency and the two consequences of the envelope bound give the
exact target statement. -/
theorem comb_threshold_of_one_sided
    (hside : ∀ (D : CombDesign), D.allowed →
      ∀ t ∈ Ioo (325/1000 : ℝ) (375/1000), ∀ (ν : Measure ℝ)
        [IsProbabilityMeasure ν], ν = volume.restrict (Icc 0 1) → CombOneSided D t ν) :
    CombThresholdTarget := by
  intro D hD
  obtain ⟨hstrip,hbound,hfloor,hprob,hprops⟩ := comb_design_properties hD
  letI := hprob
  refine ⟨hstrip,hbound,hfloor,hprob,fun t ht => ?_⟩
  obtain ⟨hκ,hdiag,hmarg⟩ := hprops t ht
  refine ⟨hκ,hdiag,hmarg,fun ν inst hν => ?_⟩
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hshift := hside D hD t ht ν hν
  refine ⟨fun chooseFit hvalue hfit => ⟨?_,?_⟩,?_⟩
  · exact comb_necessity_of_one_sided hD htI ν hshift chooseFit hvalue hfit
  · exact fun hthreshold => comb_sufficiency hD ht ν hν hthreshold chooseFit hvalue hfit
  · exact comb_escape_of_one_sided hD htI ν hν hshift

#print axioms comb_threshold_of_one_sided

end GW.LEANFULLD
