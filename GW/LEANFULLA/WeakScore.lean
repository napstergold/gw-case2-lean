import GW.LEANFULLA.Coarse
import GW.LEANFULLA.EndpointEnergy

/-! The exact empirical and population score identities for mixed schedules. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology Classical

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B

private theorem perturb_cell {F φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hF : ValidCDF F) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u) * D u v)
    (t : ℝ) (c : Cell) (hc : c ∈ legalCells) :
    cellMass (fun x => F x + t * φ (F x)) c =
      cellMass F c * (1 + t * weakScore D F c) := by
  rcases c with x | (⟨x,y⟩ | x)
  · have hx : x ∈ Ioo (0 : ℝ) 1 := hc
    simp only [cellMass, weakScore]
    linear_combination t * hsec 0 (left_mem_Icc.mpr zero_le_one) (F x) (hF.2 x hx) + t * h₀
  · have hxy : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hc
    simp only [cellMass, weakScore]
    linear_combination t * hsec (F x) (hF.2 x hxy.1) (F y) (hF.2 y hxy.2.1)
  · have hx : x ∈ Ioo (0 : ℝ) 1 := hc
    simp only [cellMass, weakScore]
    linear_combination t * hsec (F x) (hF.2 x hx) 1 (right_mem_Icc.mpr zero_le_one) - t * h₁

/-- Differentiate the product after dividing by the positive fitted
likelihood. Every occupied cell uses the same scalar perturbation. -/
theorem mixed_sample_weak_score_zero {n : ℕ} {row : CellSample n} {F φ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} {K : ℝ} (hF : F ∈ maximizingFits reducedLikelihood row)
    (hl : ∀ i, row i ∈ legalCells) (hφ : Continuous φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u) * D u v)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    ∑ i, weakScore D F (row i) = 0 := by
  let G (t x : ℝ) := F x + t * φ (F x)
  have hg (t : ℝ) (ht : |t| * K < 1) : IsCDF (G t) := by
    have hr (x : ℝ) : F x ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_tendsto hF.1.2.2.1 ((eventually_le_atBot x).mono fun _ hy => hF.1.1 hy),
        ge_of_tendsto hF.1.2.2.2 ((eventually_ge_atTop x).mono fun _ hy => hF.1.1 hy)⟩
    let q (u : ℝ) := u + t * φ u
    have hq : Continuous q := continuous_id.add (continuous_const.mul hφ)
    refine ⟨?_, fun x => hq.continuousAt.comp_continuousWithinAt (hF.1.2.1 x), ?_, ?_⟩
    · intro x y hxy
      have hpos : 0 ≤ 1 + t * D (F x) (F y) := by
        have hlow := neg_abs_le (t * D (F x) (F y))
        rw [abs_mul] at hlow
        linarith [mul_le_mul_of_nonneg_left (hbound (F x) (hr x) (F y) (hr y)) (abs_nonneg t)]
      have he : G t y - G t x = (F y - F x) * (1 + t * D (F x) (F y)) := by
        dsimp [G]
        linear_combination t * hsec (F x) (hr x) (F y) (hr y)
      exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr (hF.1.1 hxy)) hpos)
    · simpa only [q, h₀, mul_zero, add_zero] using hq.continuousAt.tendsto.comp hF.1.2.2.1
    · simpa only [q, h₁, mul_zero, add_zero] using hq.continuousAt.tendsto.comp hF.1.2.2.2
  let q₀ (x : ℝ) := max 0 (min 1 x)
  have hq₀ : IsCDF q₀ := by
    refine ⟨fun _ _ h => max_le_max_left _ (min_le_min_left _ h),
      fun _ => (continuous_const.max (continuous_const.min continuous_id)).continuousAt.continuousWithinAt,
      ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx => ?_)
      simp [q₀, min_eq_right (hx.trans zero_le_one), max_eq_left hx]
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
      simp [q₀, min_eq_left hx]
  have htruth (i : Fin n) : cellMass q₀ (row i) = density id (row i) := by
    rw [density, piecewise_eq_of_mem _ _ _ (hl i)]
    have hq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : q₀ x = x := by
      simp [q₀, min_eq_right hx.2.le, max_eq_right hx.1.le]
    have hi := hl i
    generalize row i = c at hi ⊢
    rcases c with x | (⟨x,y⟩ | x)
    · exact hq x hi
    · have hxy : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hi
      simp only [cellMass, id_eq, hq x hxy.1, hq y hxy.2.1]
    · simp only [cellMass, id_eq, hq x hi]
  have hL : 0 < reducedLikelihood row F := by
    apply lt_of_lt_of_le _ (hF.2 q₀ hq₀)
    exact Finset.prod_pos (fun i _ => (htruth i).symm ▸ density_id_pos (row i))
  let A (i : Fin n) := weakScore D F (row i)
  let p (t : ℝ) := ∏ i, (1 + t * A i)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1 :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp : |(0 : ℝ)| * K < 1))
  have hp : IsLocalMax p 0 := by
    filter_upwards [hn] with t ht
    have hlike := hF.2 (G t) (hg t ht)
    change (∏ i, cellMass (G t) (row i)) ≤ reducedLikelihood row F at hlike
    have he (i : Fin n) : cellMass (G t) (row i) =
        cellMass F (row i) * (1 + t * weakScore D F (row i)) :=
      perturb_cell (isCDF_valid hF.1) h₀ h₁ hsec t _ (hl i)
    simp_rw [he, Finset.prod_mul_distrib] at hlike
    change reducedLikelihood row F * p t ≤ reducedLikelihood row F at hlike
    change p t ≤ p 0
    have hpt : p t ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using hlike) hL
    simpa [p] using hpt
  have hd : HasDerivAt p (∑ i, A i) 0 := by
    have hf (i : Fin n) : HasDerivAt (fun t : ℝ => 1 + t * A i) (A i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i)).const_add 1
    simpa [p] using (HasDerivAt.finset_prod (u := Finset.univ) fun i _ => hf i)
  exact hp.hasDerivAt_eq_zero hd

/-- The fitted population score is centered on each schedule, including
schedules with zero fitted cell masses. -/
theorem schedule_weak_score_zero {m : ℕ} (s : Schedule m) {F φ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} (hF : ValidCDF F) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u) * D u v) :
    ∑ i, cellMass F (occupied s i) * weakScore D F (occupied s i) = 0 := by
  have h := sum_cellMass (fun x => F x + 1 * φ (F x)) s
  have he (i : Fin (m+2)) := perturb_cell hF h₀ h₁ hsec 1 _ (occupied_legal s i)
  simp_rw [he, one_mul, mul_add, mul_one, Finset.sum_add_distrib, sum_cellMass] at h
  linarith

private theorem measurable_weakScore {F : ℝ → ℝ} {D : ℝ → ℝ → ℝ} (hF : Measurable F)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2)) : Measurable (weakScore D F) :=
  (hD.comp (measurable_const.prodMk hF)).sumElim
    ((hD.comp ((hF.comp measurable_fst).prodMk (hF.comp measurable_snd))).sumElim
      (hD.comp (hF.prodMk measurable_const)))

private theorem integrable_density_score (μ : Design) [IsFiniteMeasure (cellBase μ)]
    {F G : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {K : ℝ} (hF : ValidCDF F) (hG : ValidCDF G)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    Integrable (fun c => density G c * weakScore D F c) (cellBase μ) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans
    (hbound 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one))
  refine (integrable_const K).mono' ((measurable_density hG.1.measurable).mul
    (measurable_weakScore hF.1.measurable hD)).aestronglyMeasurable ?_
  filter_upwards [ae_legalCells μ] with c hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_unit hG c).1]
  refine (mul_le_mul_of_nonneg_left ?_ (density_unit hG c).1).trans
    (mul_le_of_le_one_left hK (density_unit hG c).2)
  rcases c with x | (⟨x,y⟩ | x)
  · exact hbound 0 (left_mem_Icc.mpr zero_le_one) (F x) (hF.2 x hc)
  · have hxy : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hc
    exact hbound (F x) (hF.2 x hxy.1) (F y) (hF.2 y hxy.2.1)
  · exact hbound (F x) (hF.2 x hc) 1 (right_mem_Icc.mpr zero_le_one)

/-- The fitted density integrates its score to zero. Computing this by
normalizing a scalar perturbation avoids a second telescoping calculation. -/
theorem mixed_population_weak_score_zero (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)] {F φ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} {K : ℝ} (hF : ValidCDF F) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u) * D u v)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    ∫ c, density F c * weakScore D F c ∂cellBase μ = 0 := by
  let t := (K+1)⁻¹
  have hK : 0 ≤ K := (abs_nonneg _).trans
    (hbound 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one))
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have hsmall : t * K < 1 := by
    dsimp [t]
    rw [inv_mul_eq_div]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  let q (u : ℝ) := u + t * φ u
  have hq : MonotoneOn q (Icc 0 1) := by
    intro u hu v hv huv
    have hpos : 0 ≤ 1 + t * D u v := by
      have hlow := neg_abs_le (t * D u v)
      rw [abs_mul, abs_of_pos ht] at hlow
      linarith [mul_le_mul_of_nonneg_left (hbound u hu v hv) ht.le]
    have he : q v - q u = (v-u) * (1 + t * D u v) := by
      dsimp [q]
      linear_combination t * hsec u hu v hv
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr huv) hpos)
  let f (x : ℝ) := max 0 (min 1 (F x))
  let G := q ∘ f
  have hf (x : ℝ) : f x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hf_eq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : f x = F x := by
    simp [f, min_eq_right (hF.2 x hx).2, max_eq_right (hF.2 x hx).1]
  have hG : ValidCDF G :=
    ⟨fun x y hxy => hq (hf x) (hf y) (max_le_max_left _ (min_le_min_left _ (hF.1 hxy))),
      fun x _ => ⟨by simpa [G,q,h₀] using hq (left_mem_Icc.mpr zero_le_one) (hf x) (hf x).1,
        by simpa [G,q,h₁] using hq (hf x) (right_mem_Icc.mpr zero_le_one) (hf x).2⟩⟩
  have heq : density G =ᵐ[cellBase μ] (fun c => density F c + t * (density F c * weakScore D F c)) := by
    filter_upwards [ae_legalCells μ] with c hc
    simp only [density, piecewise_eq_of_mem _ _ _ hc]
    have he : cellMass G c = cellMass (fun x => F x + t * φ (F x)) c := by
      rcases c with x | (⟨x,y⟩ | x)
      · simp only [cellMass, G, q, comp_apply, hf_eq x hc]
      · have hxy : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hc
        simp only [cellMass, G, q, comp_apply, hf_eq x hxy.1, hf_eq y hxy.2.1]
      · simp only [cellMass, G, q, comp_apply, hf_eq x hc]
    rw [he, perturb_cell hF h₀ h₁ hsec t c hc]
    ring
  have hd : Integrable (density F) (cellBase μ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_density hF.1.measurable).aestronglyMeasurable
      (ae_of_all _ fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (density_unit hF c).1]
        exact (density_unit hF c).2)
  have hs := integrable_density_score μ hF hF hD hbound
  have h := integral_congr_ae heq
  rw [integral_density μ hG, integral_add hd (hs.const_mul t),
    integral_density μ hF, integral_const_mul] at h
  exact (mul_eq_zero.mp (by linarith only [h])).resolve_left ht.ne'

theorem mixed_population_score_identity (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)] {F φ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} {K : ℝ} (hF : ValidCDF F) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u) * D u v)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    -(∫ c, weakScore D F c ∂cellLaw μ) =
      ∫ c, (density F c - density id c) * weakScore D F c ∂cellBase μ := by
  have hi (G : ℝ → ℝ) (hG : ValidCDF G) := integrable_density_score μ hF hG hD hbound
  rw [cellLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_density measurable_id).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hw (c : Cell) : (ENNReal.ofReal (density id c)).toReal = density id c :=
    ENNReal.toReal_ofReal (density_id_pos c).le
  simp_rw [smul_eq_mul, hw, sub_mul]
  rw [integral_sub (hi F hF) (hi id validCDF_id),
    mixed_population_weak_score_zero μ hF h₀ h₁ hsec hD hbound, zero_sub]

/-- Once the centered empirical score is bounded, replacing the fitted
arguments by their true values costs only squared endpoint error. -/
theorem mixed_weak_score_of_stationary_discrepancy (μ : Design)
    [IsFiniteMeasure (cellBase μ)] [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {row : CellSample n} {F φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {K M B : ℝ}
    (hF : IsCDF F) (hzero : ∑ i, weakScore D F (row i) = 0) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      φ v - φ u = (v-u) * D u v)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K)
    (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      |D u v - D u' v'| ≤ M * (|u-u'| + |v-v'|))
    (hB : |(∑ i, weakScore D F (row i)) / n - ∫ c, weakScore D F c ∂cellLaw μ| ≤ B) :
    |∫ c, (density F c - density id c) * weakScore D id c ∂cellBase μ| ≤
      B + 2 * M * (LEANFBALL.weightedErrorSq μ F).toReal := by
  let b (G : ℝ → ℝ) (c : Cell) := (density F c - density id c) * weakScore D G c
  have hv := isCDF_valid hF
  have hi (G : ℝ → ℝ) (hg : ValidCDF G) : Integrable (b G) (cellBase μ) := by
    simpa only [b, sub_mul] using (integrable_density_score μ hg hv hD hbound).sub
      (integrable_density_score μ hg validCDF_id hD hbound)
  have hscore : |∫ c, b F c ∂cellBase μ| ≤ B := by
    rw [hzero, zero_div, zero_sub,
      mixed_population_score_identity μ hv h₀ h₁ hsec hD hbound] at hB
    exact hB
  have hrem : |∫ c, (density F c - density id c) *
      (weakScore D F c - weakScore D id c) ∂cellBase μ| ≤
      2 * M * (LEANFBALL.weightedErrorSq μ F).toReal := by
    rw [← integral_endpointEnergy μ hv, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((endpointEnergy_integrable μ hv).const_mul (2 * M))
    filter_upwards [ae_legalCells μ] with c hc
    rw [Real.norm_eq_abs]
    exact cell_weak_score_remainder hv hM hLip hc
  simp_rw [mul_sub] at hrem
  change |∫ c, b F c - b id c ∂cellBase μ| ≤ _ at hrem
  rw [integral_sub (hi F hv) (hi id validCDF_id)] at hrem
  let a := ∫ c, b F c ∂cellBase μ
  let z := ∫ c, b id c ∂cellBase μ
  change |z| ≤ _
  have htri := abs_add_le a (z - a)
  rw [show a + (z - a) = z by ring, abs_sub_comm z a] at htri
  exact htri.trans (add_le_add hscore hrem)

theorem mixed_weak_score_of_centered_discrepancy (μ : Design)
    [IsFiniteMeasure (cellBase μ)] [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {row : CellSample n} {F φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {K M B : ℝ}
    (hF : F ∈ maximizingFits reducedLikelihood row) (hl : ∀ i, row i ∈ legalCells)
    (hφ : Continuous φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      φ v - φ u = (v-u) * D u v)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K)
    (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      |D u v - D u' v'| ≤ M * (|u-u'| + |v-v'|))
    (hB : |(∑ i, weakScore D F (row i)) / n - ∫ c, weakScore D F c ∂cellLaw μ| ≤ B) :
    |∫ c, (density F c - density id c) * weakScore D id c ∂cellBase μ| ≤
      B + 2 * M * (LEANFBALL.weightedErrorSq μ F).toReal := by
  exact mixed_weak_score_of_stationary_discrepancy μ hF.1
    (mixed_sample_weak_score_zero hF hl hφ h₀ h₁ hsec hbound)
    h₀ h₁ hsec hD hbound hM hLip hB

#print axioms mixed_sample_weak_score_zero
#print axioms schedule_weak_score_zero
#print axioms mixed_population_weak_score_zero
#print axioms mixed_population_score_identity
#print axioms mixed_weak_score_of_stationary_discrepancy
#print axioms mixed_weak_score_of_centered_discrepancy

end GW.LEANFULLA
