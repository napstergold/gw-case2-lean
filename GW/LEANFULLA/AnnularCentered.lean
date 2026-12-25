import GW.LEANFULLA.AnnularParentMass
import GW.LEANFULLA.AnnularPartition
import GW.LEANFULLA.WeakScore

/-! Use the common rectangle event under the mixed occupied-cell law. -/

open Filter MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B LEANANN2
open LEANG1 (orderedTriangle originalDesign)
open private law_le_cellBase from GW.LEANFULLA.Rectangles

/-- The parent variation estimates from the compact geometry apply to the
mixed score on the same fitted coordinate boxes. This bound retains the
logarithmic gain needed in Appendix A.4. -/
theorem mixed_centered_score_of_stationary_parents {n : ℕ} (row : CellSample n)
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {C : ℝ} (hC : 0 ≤ C) (h₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ C) (h₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ C)
    (hJ : Measurable J) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D L Δ K V : ℝ} {k m : ℕ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hk : b ≤ (8*s)*2^k) (hm : D ≤ b*2^m) (hdepth : (k : ℝ)+m ≤ L)
    (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L) (hscale : Δ*L^6 ≤ s)
    (heff : 1 ≤ (n : ℝ)*Δ^3) (hV : 0 ≤ V) (hlog : 20*Real.log ((n : ℝ)+1) ≤ 40*L)
    {F : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hF : IsCDF F) (hlegal : ∀ j, row j ∈ legalCells)
    (hstationary : ∑ i, weakScore S F (row i) = 0)
    (hS : Measurable (fun p : ℝ × ℝ => S p.1 p.2)) (hK : ∀ u v, |S u v| ≤ K)
    (hl : ∀ t ∉ Icc (y-3*s) (y+3*s), S 0 (F t) = 0)
    (hr : ∀ t ∉ Icc (y-3*s) (y+3*s), S (F t) 1 = 0)
    (hmid : ∀ t v, t ∉ Icc (y-3*s) (y+3*s) → v ∉ Icc (y-3*s) (y+3*s) → S (F t) (F v) = 0)
    (A : ∀ i : ParentIndex k m, LEANANN.FittedParent (annularParent w hsb hbD i)
      F F (V / parentRadius s b i))
    (hA : ∀ i x v, (A i).weight x v = parentWeight S (annularParent w hsb hbD i).tag x v)
    (hcount : RectangleCounts μ row) :
    |(∫ c, weakScore S F c ∂cellLaw μ) / s| ≤
      (200*V*(Real.sqrt (4096*C)+1))*(7*(Δ/(L*Real.sqrt L))+6*(Δ/L^11)) := by
  classical
  let P := annularParent (k := k) (m := m) w hsb hbD
  let ν := (cellLaw μ).map taggedCell
  let z (j : Fin n) := taggedCell (row j)
  let d := parentRadius (k := k) (m := m) s b
  let W (i : ParentIndex k m) (p : Fin 3 × ℝ × ℝ) := (A i).weight (F p.2.1) (F p.2.2)
  let obs (i : ParentIndex k m) := ∑ j, (P i).event.indicator (W i) (z j)
  let pop (i : ParentIndex k m) := ∫ p in (P i).event, W i p ∂ν
  let Lcount := 20*Real.log ((n : ℝ)+1)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map measurable_taggedCell.aemeasurable
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hLc : 0 ≤ Lcount := by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hs₁ : s ≤ 1 := by linarith [w.left_nonneg,w.right_le_one,w.near_le_outer]
  have hmono := hF.1
  have hd (i : ParentIndex k m) : 0 < d i := parentRadius_pos w.scale_pos hsb i
  obtain ⟨hcard, hinv⟩ := concrete_parent_budgets w.scale_pos hs₁ hsb hL hdepth
  have hx := hmono.measurable.comp (measurable_fst.comp measurable_snd :
    Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.1))
  have hv := hmono.measurable.comp (measurable_snd.comp measurable_snd :
    Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.2))
  have hmark (i : Fin 3) : Integrable (fun p : Fin 3 × ℝ × ℝ =>
      parentWeight S i (F p.2.1) (F p.2.2)) ν := by
    fin_cases i
    · exact (integrable_const K).mono' (hS.comp (measurable_const.prodMk hx)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa only [parentWeight, Real.norm_eq_abs] using hK 0 (F p.2.1))
    · exact (integrable_const K).mono' (hS.comp (hx.prodMk hv)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa only [parentWeight, Real.norm_eq_abs] using hK (F p.2.1) (F p.2.2))
    · exact (integrable_const K).mono' (hS.comp (hv.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa only [parentWeight, Real.norm_eq_abs] using hK (F p.2.2) 1)
  have hInt (i : ParentIndex k m) : Integrable ((P i).event.indicator (W i)) ν := by
    apply (integrable_indicator_iff ((measurableSet_singleton _).prod (P i).measurable_region)).2
    simpa only [W, hA] using (hmark (P i).tag).integrableOn
  have hparts (c : Cell) (hc : c ∈ legalCells) :
      weakScore S F c = ∑ i, (P i).event.indicator (W i) (taggedCell c) := by
    rw [mixed_annular_parent_decomposition w hsb hbD hk hm hl hr hmid hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : taggedCell c ∈ (P i).event
    · rw [indicator_of_mem hi, indicator_of_mem hi]
      change parentWeight S _ _ _ = (A i).weight _ _
      rw [hA]
      exact congrArg (fun mark => parentWeight S mark _ _) hi.1
    · rw [indicator_of_not_mem hi, indicator_of_not_mem hi]
  have hzero : ∑ i, obs i = 0 := by
    have h := hstationary
    simp_rw [fun j => hparts (row j) (hlegal j)] at h
    rw [Finset.sum_comm] at h
    exact h
  have hweighted (i : ParentIndex k m) :
      |obs i-n*pop i| ≤ (200*(V/d i))*(Real.sqrt (n*ν.real (P i).event*L)+L) := by
    have hc := LEANANN.localized_parent_count z ν (P i) hmono hmono hLc (A i) hcount
    have hmass : 0 ≤ (n : ℝ)*ν.real (P i).event := by positivity
    have harg := mul_nonneg hmass (zero_le_one.trans hL)
    have hr₄₀ : Real.sqrt (n*ν.real (P i).event*Lcount) ≤
        40*Real.sqrt (n*ν.real (P i).event*L) := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt harg]
      nlinarith only [mul_le_mul_of_nonneg_left (show Lcount ≤ 40*L from hlog) hmass, harg]
    have hfactor : 2*Real.sqrt (n*ν.real (P i).event*Lcount)+5*Lcount ≤
        200*(Real.sqrt (n*ν.real (P i).event*L)+L) := by
      linarith only [hr₄₀, (show Lcount ≤ 40*L from hlog), Real.sqrt_nonneg (n*ν.real (P i).event*L)]
    exact hc.trans ((mul_le_mul_of_nonneg_right hfactor (div_nonneg hV (hd i).le)).trans_eq (by ring))
  have hbound := LEANL6.annular_centred_cost (ι := ParentIndex k m) Finset.univ hn' hΔ hL hscale heff
    (show 0 ≤ 4096*C by positivity) hV (by norm_num : (0:ℝ) ≤ 200)
    (by norm_num : (0:ℝ) ≤ 7) (by norm_num : (0:ℝ) ≤ 6) (by simpa using hcard) hinv
    (fun i _ => hd i) (fun i _ => mixed_annular_parent_mass μ hbase hC h₀ h₁ hJ hcap w hsb hbD i)
    (fun i _ => hweighted i)
  have hdivide : (∑ i, (obs i-n*pop i)/(n*s)) = -(∑ i, pop i)/s := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, zero_sub]
    have hs := w.scale_pos
    field_simp
    ring
  have hsum : (∫ c, weakScore S F c ∂cellLaw μ) = ∑ i, pop i := by
    have ht := measurable_taggedCell.aemeasurable (μ := cellLaw μ)
    have hlegalAE : ∀ᵐ c ∂cellLaw μ, c ∈ legalCells :=
      (ae_legalCells μ).filter_mono (ae_mono (law_le_cellBase μ))
    calc
      _ = ∫ c, ∑ i, (((P i).event.indicator (W i)) ∘ taggedCell) c ∂cellLaw μ :=
        integral_congr_ae (hlegalAE.mono fun c hc => hparts c hc)
      _ = _ := by
        rw [integral_finset_sum Finset.univ (fun i _ => (hInt i).comp_aemeasurable ht)]
        exact Finset.sum_congr rfl fun i _ =>
          (integral_map ht (hInt i).aestronglyMeasurable).symm.trans
            (integral_indicator ((measurableSet_singleton _).prod (P i).measurable_region))
  rw [hdivide, neg_div, abs_neg] at hbound
  rw [hsum]
  exact hbound

theorem mixed_centered_score_of_parents {n : ℕ} (row : CellSample n)
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {C : ℝ} (hC : 0 ≤ C) (h₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ C) (h₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ C)
    (hJ : Measurable J) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D L Δ K V : ℝ} {k m : ℕ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hk : b ≤ (8*s)*2^k) (hm : D ≤ b*2^m) (hdepth : (k : ℝ)+m ≤ L)
    (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L) (hscale : Δ*L^6 ≤ s)
    (heff : 1 ≤ (n : ℝ)*Δ^3) (hV : 0 ≤ V) (hlog : 20*Real.log ((n : ℝ)+1) ≤ 40*L)
    {F φ : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hF : F ∈ maximizingFits reducedLikelihood row) (hlegal : ∀ j, row j ∈ legalCells)
    (hφ : Continuous φ) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u)*S u v)
    (hS : Measurable (fun p : ℝ × ℝ => S p.1 p.2)) (hK : ∀ u v, |S u v| ≤ K)
    (hl : ∀ t ∉ Icc (y-3*s) (y+3*s), S 0 (F t) = 0)
    (hr : ∀ t ∉ Icc (y-3*s) (y+3*s), S (F t) 1 = 0)
    (hmid : ∀ t v, t ∉ Icc (y-3*s) (y+3*s) → v ∉ Icc (y-3*s) (y+3*s) → S (F t) (F v) = 0)
    (A : ∀ i : ParentIndex k m, LEANANN.FittedParent (annularParent w hsb hbD i)
      F F (V / parentRadius s b i))
    (hA : ∀ i x v, (A i).weight x v = parentWeight S (annularParent w hsb hbD i).tag x v)
    (hcount : RectangleCounts μ row) :
    |(∫ c, weakScore S F c ∂cellLaw μ) / s| ≤
      (200*V*(Real.sqrt (4096*C)+1))*(7*(Δ/(L*Real.sqrt L))+6*(Δ/L^11)) := by
  exact mixed_centered_score_of_stationary_parents row μ hbase hC h₀ h₁ hJ hcap
    w hsb hbD hk hm hdepth hn hΔ hL hscale heff hV hlog hF.1 hlegal
    (mixed_sample_weak_score_zero hF hlegal hφ hφ₀ hφ₁ hsec (fun u _ v _ => hK u v))
    hS hK hl hr hmid A hA hcount

#print axioms mixed_centered_score_of_stationary_parents
#print axioms mixed_centered_score_of_parents

end GW.LEANFULLA
