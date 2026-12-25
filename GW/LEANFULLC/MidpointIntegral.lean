import GW.LEANFULLC.MidpointEnergy
import GW.LEANJ4A.Coarse

/-! The middle mark controls the energy of error differences in ESM (R8). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANH1 LEANJ4A LEANMIX

noncomputable def middleEnergy (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := (F p.2 - p.2) - (F p.1 - p.1)
  w ^ 2 / (|p.2 - p.1| + |w|)

private theorem measurable_middleEnergy {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (middleEnergy F) := by
  unfold middleEnergy
  fun_prop

private theorem middleEnergy_swap (F : ℝ → ℝ) (p : ℝ × ℝ) :
    middleEnergy F p.swap = middleEnergy F p := by
  simp only [middleEnergy, Prod.fst_swap, Prod.snd_swap]
  rw [abs_sub_comm p.1 p.2, abs_sub_comm (F p.1 - p.1) (F p.2 - p.2)]
  congr 1
  ring

/-- The ordered inspection law uses the coefficient 16 from the middle mark. -/
theorem midpoint_middle_energy_pair_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    (∫⁻ v, ENNReal.ofReal (middleEnergy F (visitPair v)) ∂μ) ≤
      16 * ENNReal.ofReal (midpointDistance μ F ^ 2) := by
  let H (o : Observation) := (Real.sqrt ((density F o + density id o) / 2) -
    Real.sqrt (density id o)) ^ 2
  have hm {G : ℝ → ℝ} (hG : ValidCDF G) : Measurable (density G) :=
    (measurable_cellMass hG.1.measurable).comp measurable_reduce
  have hH : Measurable H :=
    ((((hm hF).add (hm validCDF_id)).div_const 2).sqrt.sub (hm validCDF_id).sqrt).pow_const 2
  have hpoint (v : Schedule 1) : middleEnergy F (visitPair v) ≤ 16 * H (v, 1) := by
    let d := v.val 1 - v.val 0
    let w := (F (v.val 1) - v.val 1) - (F (v.val 0) - v.val 0)
    have hv : v.val 0 < v.val 1 := v.property.1 (by decide)
    have hd : 0 ≤ d := sub_nonneg.mpr hv.le
    have hp : 0 ≤ d + w / 2 := by
      dsimp [d, w]
      linarith [hF.1 hv.le, hd]
    have hmid (G : ℝ → ℝ) : density G (v, 1) = G (v.val 1) - G (v.val 0) := by
      rw [density, reduce, show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1))
        from occupied_middle v 0]
      rfl
    change w ^ 2 / (|d| + |w|) ≤ 16 * H (v, 1)
    rw [abs_of_nonneg hd]
    have hhalf : (density F (v, 1) + density id (v, 1)) / 2 = d + w / 2 := by
      rw [hmid, hmid]
      simp only [id_eq, d, w]
      ring
    have htrue : density id (v, 1) = d := hmid id
    dsimp only [H]
    rw [hhalf, htrue]
    exact midpoint_middle_energy_le hd hp
  have hmark (i : Fin 3) : Measurable (fun v : Schedule 1 => (v, i)) :=
    measurable_id.prodMk measurable_const
  have hmiddle : (∫⁻ v, ENNReal.ofReal (H (v, 1)) ∂μ) ≤
      ∫⁻ o, ENNReal.ofReal (H o) ∂observationBase μ := by
    rw [← lintegral_map hH.ennreal_ofReal (hmark 1), observationBase, lintegral_finset_sum_measure]
    exact Finset.single_le_sum
      (f := fun i => ∫⁻ o, ENNReal.ofReal (H o) ∂μ.map (fun v => (v, i)))
      (fun _ _ => zero_le _) (Finset.mem_univ (1 : Fin 3))
  have hexact : (∫⁻ o, ENNReal.ofReal (H o) ∂observationBase μ) =
      ENNReal.ofReal (midpointDistance μ F ^ 2) := by
    let design := twoVisitDesign μ
    letI : IsProbabilityMeasure (design 1) := by simpa [design] using ‹IsProbabilityMeasure μ›
    have htwo : ∀ n ≠ 1, design n = 0 := fun _ hn => twoVisitDesign_at_other μ hn
    simpa only [H, design, twoVisitDesign_at_one] using
      (midpoint_hellinger_eq_reduced design htwo hF).trans (midpoint_distance_sq htwo hF)
  calc
    _ ≤ ∫⁻ v, 16 * ENNReal.ofReal (H (v, 1)) ∂μ := by
      apply lintegral_mono
      intro v
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat]
        using ENNReal.ofReal_le_ofReal (hpoint v)
    _ ≤ 16 * ∫⁻ o, ENNReal.ofReal (H o) ∂observationBase μ := by
      have hm₁ : Measurable (fun v : Schedule 1 => ENNReal.ofReal (H (v, 1))) :=
        hH.ennreal_ofReal.comp (hmark 1)
      rw [lintegral_const_mul _ hm₁]
      exact mul_le_mul_left' hmiddle _
    _ = _ := by rw [hexact]

private theorem square_lintegral_of_swap {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hsym : ∀ p, g p.swap = g p) (hdiag : ∀ x, g (x,x) = 0) :
    (∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p) =
      2 * ∫⁻ p in orderedTriangle 0 1, g p := by
  let T := orderedTriangle 0 1
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hI : Ioo (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Icc 0 1 := Ioo_ae_eq_Icc
  have hsets : U =ᵐ[(volume : Measure (ℝ × ℝ))] Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq hI hI
  have split (p : ℝ × ℝ) : U.indicator g p = T.indicator g p + T.indicator g p.swap := by
    rcases p with ⟨x, y⟩
    by_cases hxy : (x,y) ∈ U
    · rcases lt_trichotomy x y with h | rfl | h
      · have h₁ : (x,y) ∈ T := ⟨hxy.1, hxy.2, h⟩
        have h₂ : (y,x) ∉ T := fun ht => (lt_irrefl x) (h.trans ht.2.2)
        simp [hxy, h₁, h₂]
      · have hd : (x,x) ∉ T := fun ht => (lt_irrefl x) ht.2.2
        simp [hxy, hd, hdiag]
      · have h₁ : (x,y) ∉ T := fun ht => (lt_irrefl y) (h.trans ht.2.2)
        have h₂ : (y,x) ∈ T := ⟨hxy.2, hxy.1, h⟩
        simpa [hxy, h₁, h₂] using (hsym (x,y)).symm
    · have h₁ : (x,y) ∉ T := fun ht => hxy ⟨ht.1, ht.2.1⟩
      have h₂ : (y,x) ∉ T := fun ht => hxy ⟨ht.2.1, ht.1⟩
      simp [hxy, h₁, h₂]
  have hswap : (∫⁻ p : ℝ × ℝ, T.indicator g p.swap) = ∫⁻ p : ℝ × ℝ, T.indicator g p := by
    simpa only [Measure.volume_eq_prod] using
      (lintegral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) (T.indicator g))
  rw [← setLIntegral_congr (f := g) hsets, ← lintegral_indicator hU]
  simp_rw [split]
  rw [lintegral_add_left (hg.indicator hT), hswap, lintegral_indicator hT, two_mul]

/-- ESM (R8) on the quantile square for a symmetric visit density. -/
theorem midpoint_middle_energy_square_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x u, J (x,u) = J (u,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J) {F : ℝ → ℝ} (hF : ValidCDF F) :
    (∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ENNReal.ofReal (J p) * ENNReal.ofReal (middleEnergy F p)) ≤
      32 * ENNReal.ofReal (midpointDistance μ F ^ 2) := by
  have hg := (measurable_middleEnergy hF.1.measurable).ennreal_ofReal
  have htri : (∫⁻ p in orderedTriangle 0 1,
      ENNReal.ofReal (J p) * ENNReal.ofReal (middleEnergy F p)) =
      ∫⁻ v, ENNReal.ofReal (middleEnergy F (visitPair v)) ∂μ := by
    rw [← lintegral_map hg visitPair_embedding.measurable, hμ, originalDesign]
    exact (lintegral_withDensity_eq_lintegral_mul _ hJ.ennreal_ofReal hg).symm
  rw [square_lintegral_of_swap (hJ.ennreal_ofReal.mul hg) ?_ ?_, htri]
  · simpa only [← mul_assoc, show (2 : ℝ≥0∞) * 16 = 32 by norm_num] using
      mul_le_mul_left' (midpoint_middle_energy_pair_le μ hF) (2 : ℝ≥0∞)
  · rintro ⟨x,u⟩
    rw [middleEnergy_swap]
    simp only [Prod.swap_prod_mk, hsym u x]
  · intro x
    simp [middleEnergy]

/-- The real integral in (R8) is finite and satisfies the same bound. -/
theorem midpoint_middle_energy_integral_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x u, J (x,u) = J (u,x))
    (hnonneg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {F : ℝ → ℝ} (hF : ValidCDF F) :
    let square := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    IntegrableOn (fun p => J p * middleEnergy F p) square ∧
      (∫ p in square, J p * middleEnergy F p) ≤ 32 * midpointDistance μ F ^ 2 := by
  intro square
  let μs := (volume : Measure (ℝ × ℝ)).restrict square
  let g (p : ℝ × ℝ) := J p * middleEnergy F p
  have hg : Measurable g := hJ.mul (measurable_middleEnergy hF.1.measurable)
  have hm : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have hnn : 0 ≤ᵐ[μs] g := (ae_restrict_mem hm).mono fun p hp =>
    mul_nonneg (hnonneg p hp) (by unfold middleEnergy; positivity)
  have hL : (∫⁻ p, ENNReal.ofReal (g p) ∂μs) ≤ ENNReal.ofReal (32 * midpointDistance μ F ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32), ENNReal.ofReal_ofNat]
    refine le_trans (le_of_eq ?_) (midpoint_middle_energy_square_le μ hJ hsym hμ hF)
    apply lintegral_congr_ae
    exact (ae_restrict_mem hm).mono fun p hp => ENNReal.ofReal_mul (hnonneg p hp)
  have hfin : Integrable g μs := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfin, ?_⟩
  change (∫ p, g p ∂μs) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hg.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal (by positivity))

#print axioms midpoint_middle_energy_pair_le
#print axioms midpoint_middle_energy_square_le
#print axioms midpoint_middle_energy_integral_le

end GW.LEANFULLC
