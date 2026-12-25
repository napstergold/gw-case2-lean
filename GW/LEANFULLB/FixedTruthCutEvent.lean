import GW.LEANFULLB.FixedTruthCounts
import GW.LEANFULLB.FixedTruthCoarse

/-! Apply the deterministic penalized comparison on the common sample event. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Design Cell cellMass visitMeasure)
open LEANFULLA (RectangleCounts legalCells)
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre

private theorem fixed_truth_cut_scales {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, let ρ := (n : ℝ) ^ (-(1/5) : ℝ)
      let E := C * (n : ℝ) ^ (-(2/9) : ℝ) * Real.log n ^ (1/9 : ℝ)
      0 < (n : ℝ) ∧ 0 < ρ ∧ ρ ≤ r ∧ Real.log n ^ 2 ≤ (n : ℝ)*(ρ/8) ∧ 4*E/ρ < 1 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hρ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/5 by norm_num)).comp hN
  have hmeshO := isLittleO_log_rpow_rpow_atTop (s := (4/5 : ℝ)) 2 (by positivity)
  have hmesh := hmeshO.tendsto_div_nhds_zero.comp hN
  have hEO := isLittleO_log_rpow_rpow_atTop (s := (1/45 : ℝ)) (1/9) (by positivity)
  have hE := hEO.tendsto_div_nhds_zero.comp hN
  have hE' := hE.const_mul (4*C)
  simp only [Function.comp_apply, mul_zero] at hρ hmesh hE'
  filter_upwards [hN.eventually_gt_atTop 1, hρ.eventually_le_const hr,
    hmesh.eventually_le_const (show (0 : ℝ) < 1/8 by norm_num),
    hE'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn hrn hm he
  change (1 : ℝ) < n at hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans hn
  dsimp only
  have hp : 0 < (n : ℝ) ^ (-(1/5) : ℝ) := Real.rpow_pos_of_pos hnp _
  have hm' := (div_le_iff₀ (Real.rpow_pos_of_pos hnp (4/5 : ℝ))).mp hm
  have hden : (n : ℝ) ^ (4/5 : ℝ) = (n : ℝ)*(n : ℝ) ^ (-(1/5) : ℝ) := calc
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1/5) : ℝ) := by
      rw [← Real.rpow_add hnp]
      norm_num
    _ = _ := by rw [Real.rpow_one]
  refine ⟨hnp, hp, hrn, ?_, ?_⟩
  · rw [hden] at hm'
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2]
    convert hm' using 1
    ring
  · convert he using 1
    rw [show 4*(C*(n : ℝ) ^ (-(2/9) : ℝ)*Real.log n ^ (1/9 : ℝ)) /
        (n : ℝ) ^ (-(1/5) : ℝ) =
        (4*C) * (((n : ℝ) ^ (-(2/9) : ℝ) / (n : ℝ) ^ (-(1/5) : ℝ)) *
          Real.log n ^ (1/9 : ℝ)) by ring]
    rw [← Real.rpow_sub hnp, show (-(2/9) : ℝ) - -(1/5) = -(1/45) by norm_num,
      Real.rpow_neg hnp.le]
    ring

/-- On the common event, a large positive grid error gives a penalized
cut with nonnegative score and the claimed local error comparisons. -/
theorem eventual_fixed_truth_local_cut_score {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) (hvisit : VisitsBoundedBelow (visitMeasure μ))
    {y B : ℝ} (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y + s₁ y)
    (hB : 0 < B) :
    ∀ ε > (0 : ℝ), ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      let ρ := (n : ℝ) ^ (-(1/5) : ℝ)
      let E := C * (n : ℝ) ^ (-(2/9) : ℝ) * Real.log n ^ (1/9 : ℝ)
      let δ := B*slowerRate n
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧
        (∀ i : Fin n, row i ∉ fixedTruthShortCells y ρ (4*δ)) ∧
        ∀ F ∈ maximizingCDFs row,
          (∀ t ∈ Icc (0 : ℝ) 1, |F t-t| ≤ E) ∧
          (∫ x in Icc (0 : ℝ) 1, |F x-x|) ≤ C*cubeRate n*Real.log n ^ (1/6 : ℝ) ∧
          (∀ ℓ : ℝ, (∃ x ∈ fixedTruthGrid row, |x-y| ≤ ρ/2 ∧ δ < F x-x) →
            ∃ a ∈ fixedTruthGrid row, |a-y| < 3*ρ/4 ∧ δ < F a-a ∧
              (0 ≤ ∑ i, blockRowScore (Ico a (a+ℓ)) F (row i)) ∧
              (∀ x ∈ Ico a (a+ℓ), F a-a-ℓ ≤ F x-x) ∧
              (∀ v ∈ fixedTruthGrid row, |v-y| ≤ ρ →
                F v-v ≤ F a-a+(4*E/ρ)*|v-a|))) := by
  obtain ⟨right,r,hr,c,hc,_,_,hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  intro ε hε
  obtain ⟨C,hC,hevent⟩ := eventual_fixed_truth_coarse_and_short_gap
    hμ hvisit (Ioo_subset_Icc_self hy) hzero hB.le ε hε
  refine ⟨C,hC,?_⟩
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hevent, hcounts, fixed_truth_cut_scales hr C, hN.eventually_gt_atTop 1]
    with n hevent hcounts hscale hn
  change (1 : ℝ) < n at hn
  dsimp only at hscale ⊢
  obtain ⟨hnpos,hρ,hρr,hmesh,hsmall⟩ := hscale
  let ρ := (n : ℝ) ^ (-(1/5) : ℝ)
  let E := C * (n : ℝ) ^ (-(2/9) : ℝ) * Real.log n ^ (1/9 : ℝ)
  let δ := B*slowerRate n
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hnpos.le _))
      (Real.rpow_nonneg (Real.log_nonneg hn.le) _)
  have hδ : 0 < δ := by
    dsimp only [δ, slowerRate, cubeRate]
    exact mul_pos hB (mul_pos (Real.rpow_pos_of_pos hnpos _) (Real.rpow_pos_of_pos (Real.log_pos hn) _))
  have hvalid : ∀ᵐ row ∂mixedSamples μ n, ∀ i, row i ∈ legalCells := by
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    intro i
    have hi := hrow i
    generalize row i = d at hi ⊢
    rcases d with t | p | t <;> exact hi
  have hae : LEANG3.Except (mixedSamples μ n) 0
      (fun row => (∀ i, row i ∈ legalCells) ∧
        (∀ F ∈ maximizingCDFs row, ∀ i, 0 < cellMass F (row i))) :=
    LEANG3.Except.of_outer (ae_iff.mp (hvalid.and (mixed_ae_maximizers_positive μ n hμ.1))).le
  refine (hevent.union hae).mono (by rw [add_zero]) ?_
  rintro row ⟨⟨hrect,hshort,hfit⟩,hrow,hpos⟩
  refine ⟨hrect, by simpa only [δ, mul_assoc] using hshort, ?_⟩
  intro F hF
  obtain ⟨hfit,hint⟩ := hfit F hF
  refine ⟨hfit,hint,?_⟩
  intro ℓ hbad
  have hg := fixed_truth_grid_subset_unit hrow
  have hleft := fixed_truth_local_grid_predecessor hnpos hρ hc hmesh (row := row) (right := right)
    (fun a b ha hb hab hlen => (hcounts row hrow hrect a b
      ⟨(sub_le_sub_left hρr y).trans ha.1, ha.2.trans (add_le_add_left hρr y)⟩
      ⟨(sub_le_sub_left hρr y).trans hb.1, hb.2.trans (add_le_add_left hρr y)⟩ hab hlen).1)
  exact fixed_truth_local_cut_score hF (hpos F hF) (fixedTruthGrid row) hg
    (fixed_truth_endpoints_subset_grid row) hρ hE hδ hsmall
    (fun t ht => hfit t (Ioo_subset_Icc_self (hg ht))) hleft hbad

#print axioms eventual_fixed_truth_local_cut_score

end GW.LEANFULLB
