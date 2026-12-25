import GW.LEANFULLB.ScoreCentering
import GW.LEANFULLA.AnchorRows
import GW.LEANFULLA.AnchorEnergy
import GW.LEANANN2.Population
import GW.LEANANCH.Cutoff

/-! The population partner integral is controlled by the weighted fitting
error. The window provides one factor of its width. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANFBALL (weightedError)
open LEANQR (symmetricRow)
open LEANFULLA (tailDensity mixedVisitWeight mixed_visit_density mixedVisitWeight_properties
  anchor_energy_of_visit_density mixed_anchor_row_weights)
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering
open private symmetricRow_comm from GW.LEANFULLA.AnchorGeometry
open private orderedPair_mem from GW.LEANFULLA.VisitDensity

/-- The population integral of the absolute error at the partner is
bounded uniformly over window centers. The multiplier may restrict
attention to either orientation or to distant partners. -/
theorem mixed_partner_population_bound {μ : LEANMIX.Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ C > 0, ∀ {a h : ℝ}, 0 < h → 0 ≤ a-2*h → a+2*h ≤ 1 →
      ∀ {F : ℝ → ℝ}, IsCDF F → ∀ q : ℝ × ℝ → ℝ, (∀ p, |q p| ≤ 1) →
      |(∫ p, symmetricRow J p.1 p.2 * |F p.2-p.2| * q p
        ∂((volume.restrict (Ioc (a-2*h) (a+2*h))).prod LEANANC.rowMeasure))| ≤
        C*h*weightedError μ F := by
  obtain ⟨_, hc₀, hc₁, hn₀, hn₁, hcJ, hnJ, hfirst, hlast, hpair, _⟩ := hμ
  obtain ⟨_, _, hrow⟩ := mixed_visit_density μ hfirst hlast hpair
    hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn hn₀ hn₁ hnJ
  obtain ⟨hc, M, _, hM⟩ := mixedVisitWeight_properties
    hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn hn₀ hn₁ hnJ
  obtain ⟨K, hK, _, _, hcap, hkernel⟩ := mixed_anchor_row_weights hcJ hn₀ hn₁ hnJ
  let D := Real.sqrt (4*K)
  have hD : 0 < D := Real.sqrt_pos_of_pos (by positivity)
  refine ⟨6*D, by positivity, ?_⟩
  intro a h hh hlo hhi F hF q hq
  let W := Ioc (a-2*h) (a+2*h)
  let A := (volume : Measure ℝ).restrict W
  let V := LEANANC.rowMeasure
  let m := mixedVisitWeight s₀ s₁ J
  have hW : A.real univ ≤ 6*h := by
    rw [show A.real univ = (volume : Measure ℝ).real W from measureReal_restrict_apply_univ W,
      measureReal_def, show (volume : Measure ℝ) W = ENNReal.ofReal (4*h) by
        rw [Real.volume_Ioc]; congr 1; ring, ENNReal.toReal_ofReal (by positivity)]
    linarith
  have hSub : W ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨hlo.trans ht.1.le, ht.2.trans hhi⟩
  letI : IsProbabilityMeasure V := LEANANCH.unit_row_probability
  have hsupport : ∀ᵐ p ∂A.prod V, p ∈ W ×ˢ Icc (0 : ℝ) 1 := by
    rw [show A.prod V = volume.restrict (W ×ˢ Icc (0 : ℝ) 1) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)
  have hWeighted := anchor_energy_of_visit_density μ hrow hc hM (validCDF_of_isCDF hF)
  have hLp : MemLp (fun v => |F v-v| * Real.sqrt (m v)) 2 V := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hWeighted.1.norm
  have hL2 : Real.sqrt (∫ v, (|F v-v| * Real.sqrt (m v))^2 ∂V) ≤ weightedError μ F := by
    rw [hWeighted.2.2]
    simp only [mul_pow, sq_abs]
    exact le_rfl
  have hEstimate := LEANANN2.far_middle_from_visit_energy A V
    (J := fun p => symmetricRow J p.1 p.2) (q := q) (e := fun _ => 0) (f := fun v => |F v-v|)
    (m := m) (Δ := 0) (E := weightedError μ F) (B := 1) (C := K) (K := D)
    hh hW le_rfl (Real.sqrt_nonneg _) zero_le_one hK.le hD.le hLp hL2 (by
      filter_upwards [hsupport] with p hp
      have ht := hSub hp.1
      refine ⟨hq p, by simp, hcap _ (orderedPair_mem ht hp.2), ?_⟩
      rw [symmetricRow_comm]
      exact (hkernel p.2 hp.2 p.1 ht).1)
  simp only [zero_sub, mul_neg, neg_mul, integral_neg, neg_div, abs_neg, mul_zero, zero_add, one_mul,
    abs_div, abs_of_pos hh] at hEstimate
  exact ((div_le_iff₀ hh).mp hEstimate).trans_eq (by ring)

#print axioms mixed_partner_population_bound

end GW.LEANFULLB
