import GW.LEANFULLB.FixedTruthReflection
import GW.LEANFULLB.MixedClock

/-! Transfer the occupied-grid rate to every maximizing CDF at the fixed truth. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Design visitMeasure)
open LEANFULLA (legalCells)
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre
open private fixed_truth_comparison_units from GW.LEANFULLB.FixedTruthFittedScales

/-- The fixed-truth pointwise bound holds at zero diagonal for all CDF
maximizers, including when the evaluation point falls between visits. -/
theorem eventual_fixed_truth_quantile_point_rate {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ maximizingCDFs row, |F y-y| ≤ B*slowerRate n) := by
  obtain ⟨B,hB,hgrid⟩ := eventual_fixed_truth_grid_absolute_error hμ hvisit hy hzero htail
  obtain ⟨right,r,hr,c,hc,_,_,hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  refine ⟨B+1,by positivity,?_⟩
  intro ε hε
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hρlim := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/5 by norm_num)).comp hN
  filter_upwards [hgrid ε hε,hcounts,hN.eventually_ge_atTop 2,hρlim.eventually_le_const hr,
    eventual_fixed_truth_half_block_mesh zero_lt_one zero_lt_one,
    eventual_fixed_truth_remote_cut_widths 1 1 0] with n hgrid hcounts hn hρr hmesh hwidth
  change (2 : ℝ) ≤ n at hn
  let h := slowerRate n
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  obtain ⟨hh,_,_⟩ := fixed_truth_comparison_units hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn]
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  have hρr : ρ ≤ r := hρr
  have hsmall : h ≤ ρ := by
    have h := hwidth.1
    simp only [one_mul] at h
    linarith only [h,hρ]
  have hmesh : Real.log n^2 ≤ (n : ℝ)*(h/2) := by simpa only [one_mul] using hmesh
  have hlegal : ∀ᵐ row ∂mixedSamples μ n, ∀ i, row i ∈ legalCells := by
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    intro i
    have hi := hrow i
    generalize row i = cell at hi ⊢
    rcases cell with t | p | u <;> exact hi
  have hae : LEANG3.Except (mixedSamples μ n) 0 (fun row => ∀ i, row i ∈ legalCells) :=
    LEANG3.Except.of_outer (ae_iff.mp hlegal).le
  refine (hgrid.union hae).mono (by rw [add_zero]) ?_
  rintro row ⟨⟨hrect,hgrid⟩,hrow⟩ F hF
  have hlocal : y ∈ Icc (y-r) (y+r) := ⟨by linarith only [hr],by linarith only [hr]⟩
  have hlo : y-h/2 ∈ Icc (y-r) (y+r) :=
    ⟨by linarith only [hsmall,hρr,hρ],by linarith only [hh,hr]⟩
  have hhi : y+h/2 ∈ Icc (y-r) (y+r) :=
    ⟨by linarith only [hh,hr],by linarith only [hsmall,hρr,hρ]⟩
  have hml : y-(y-h/2) = h/2 := by ring
  have hmr : (y+h/2)-y = h/2 := by ring
  have hL := (hcounts row hrow hrect (y-h/2) y hlo hlocal (by linarith only [hh])
    (by rwa [hml])).1
  have hR := (hcounts row hrow hrect y (y+h/2) hlocal hhi (by linarith only [hh])
    (by rwa [hmr])).1
  rw [hml] at hL
  rw [hmr] at hR
  have hpositive : 0 < c*((n : ℝ)*(h/2)) := by positivity
  obtain ⟨l,hl,hl'⟩ := fixed_truth_grid_hit_of_tail_count (hpositive.trans_le hL)
  obtain ⟨u,hu,hu'⟩ := fixed_truth_grid_hit_of_tail_count (hpositive.trans_le hR)
  have hly : |l-y| ≤ ρ/2 :=
    abs_le.mpr ⟨by linarith only [hl'.1,hsmall],by linarith only [hl'.2,hρ]⟩
  have huy : |u-y| ≤ ρ/2 :=
    abs_le.mpr ⟨by linarith only [hu'.1,hρ],by linarith only [hu'.2,hsmall]⟩
  have hlerr := (abs_le.mp (hgrid F hF l hl hly)).1
  have huerr := (abs_le.mp (hgrid F hF u hu huy)).2
  obtain ⟨ν,_,rfl⟩ := hF.1
  change |cdf ν y-y| ≤ (B+1)*h
  exact abs_le.mpr ⟨by linarith only [hlerr,hl'.1,monotone_cdf ν hl'.2,hh],
    by linarith only [huerr,hu'.2,monotone_cdf ν hu'.1.le,hh]⟩

/-- Carry the pointwise bound to the original time coordinate, without a
change in the rate constant or a choice of interpolation. -/
theorem eventual_fixed_truth_original_point_rate {a b t : ℝ} (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (ht : t ∈ Ioo a b)
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ))
    (hzero : J (cdf (ν : Measure ℝ) t,cdf (ν : Measure ℝ) t) = 0)
    (htail : 0 < s₀ (cdf (ν : Measure ℝ) t)+s₁ (cdf (ν : Measure ℝ) t)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ mixedOriginalMaximizers a b ν row,
          |F t-cdf (ν : Measure ℝ) t| ≤ B*slowerRate n) := by
  obtain ⟨e,he,ha,hb⟩ := eventDensity_orderIso (ht.1.trans ht.2) ν hf
  have ht' := he (Ioo_subset_Icc_self ht)
  have hy : cdf (ν : Measure ℝ) t ∈ Ioo 0 1 := by
    rw [← ht']
    exact ⟨ha ▸ e.strictMono ht.1,hb ▸ e.strictMono ht.2⟩
  obtain ⟨B,hB,hrate⟩ := eventual_fixed_truth_quantile_point_rate hμ hvisit hy hzero htail
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [hrate ε hε] with n hrate
  have hclock := mixed_ae_maximizers_transport ν e he ha hb μ n hμ.1
  have hae := LEANG3.Except.of_outer (ae_iff.mp hclock).le
  refine (hrate.union (hae : LEANG3.Except _ 0 _)).mono (by rw [add_zero]) ?_
  rintro row ⟨hquant,hfibre⟩ F hF
  have h := hquant (F ∘ e.symm) ((hfibre F).mp hF)
  rw [← ht',Function.comp_apply,e.symm_apply_apply] at h
  simpa only [ht'] using h

#print axioms eventual_fixed_truth_quantile_point_rate
#print axioms eventual_fixed_truth_original_point_rate

end GW.LEANFULLB
