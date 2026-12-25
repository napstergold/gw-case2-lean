import GW.LEANFULLC.DistantRows

/-! The distant score bound on the actual unit-interval fitting law. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL

private abbrev I := Icc (0 : ℝ) 1
private noncomputable abbrev V := (volume : Measure ℝ).restrict I

/-- A bounded score multiplier on a local window can include the
indicator of the distant-partner band and the orientation sign. The
weighted fitting bound supplies all the partner-error control. -/
theorem far_middle_of_weighted_ball
    (μ : Measure (Schedule 1)) {J q : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hq : Measurable q) (hsym : ∀ x u, J (x,u) = J (u,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K C B Δ E s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    {W : Set ℝ} (hWm : MeasurableSet W) (hWI : W ⊆ I)
    (hs : 0 < s) (hW : volume.real W ≤ 6 * s)
    (hR2 : ∀ᵐ x ∂V, x ∈ W → RowIntegralBound J x C)
    {F : ℝ → ℝ} (hF : ValidCDF F)
    (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hlocal : ∀ x ∈ W, |F x - x| ≤ Δ)
    (hscore : ∀ p ∈ W ×ˢ I, |q p| ≤ B) :
    let P := (volume.restrict W).prod V
    let e : ℝ → ℝ := fun x => F x - x
    |(∫ p, J p * (e p.1 - e p.2) * q p ∂P) / s| ≤
      6 * B * (K * Δ + Real.sqrt C * (Real.sqrt 2 * E)) := by
  intro P e
  let M := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure M := (isFiniteMeasure_restrict).2
    ((measure_mono hWI : volume W ≤ volume I).trans_lt measure_Icc_lt_top).ne
  letI : IsProbabilityMeasure V := ⟨by
    simp [V, I, Real.volume_Icc]⟩
  have hM : M.real univ ≤ 6 * s := by
    simpa only [M, measureReal_def, Measure.restrict_apply_univ] using hW
  have hmem : ∀ᵐ p ∂P, p ∈ W ×ˢ I := by
    dsimp [P, V]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hWm.prod measurableSet_Icc)
  have hpoint : ∀ᵐ p ∂P, |q p| ≤ B ∧ |e p.1| ≤ Δ ∧ J p ∈ Icc 0 K :=
    hmem.mono fun _ hp => ⟨hscore _ hp, hlocal _ hp.1, hcap _ ⟨hWI hp.1, hp.2⟩⟩
  have hv : V = (volume : Measure ℝ).restrict (Ioo 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hright : ∀ᵐ p ∂P, |e p.2| ≤ 1 := by
    change ∀ᵐ p ∂(volume.restrict W).prod V, |e p.2| ≤ 1
    rw [hv, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hWm.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))]
      with p hp
    obtain ⟨h₀, h₁⟩ := hF.2 p.2 hp.2
    exact abs_le.2 ⟨by dsimp [e]; linarith [hp.2.2], by dsimp [e]; linarith [hp.2.1]⟩
  have he : Measurable e := hF.1.measurable.sub measurable_id
  have hg : Measurable (fun p => J p * (e p.1 - e p.2) * q p) :=
    (hJ.mul ((he.comp measurable_fst).sub (he.comp measurable_snd))).mul hq
  have hi : Integrable (fun p => J p * (e p.1 - e p.2) * q p) P := by
    refine (integrable_const (μ := M.prod V) (K * (Δ + 1) * B)).mono'
      hg.aestronglyMeasurable ?_
    filter_upwards [hpoint, hright] with p hp hpr
    obtain ⟨hb, hd, hJp⟩ := hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hJp.1]
    have hdiff := (abs_sub (e p.1) (e p.2)).trans (add_le_add hd hpr)
    exact mul_le_mul (mul_le_mul hJp.2 hdiff (abs_nonneg _) hK)
      hb (abs_nonneg _) (by positivity)
  have hrows := distant_rows_of_weighted_ball μ hJ hsym hμ hK hcap hR2 hF hE
  have hrowsW : ∀ᵐ x ∂M, Integrable (fun u => J (x,u) * |e u|) V ∧
      (∫ u, J (x,u) * |e u| ∂V) ≤ Real.sqrt C * (Real.sqrt 2 * E) := by
    filter_upwards [hrows.filter_mono (ae_mono (Measure.restrict_mono hWI le_rfl)),
      ae_restrict_mem hWm] with x hx hxW
    exact hx hxW
  have hE₀ := (Real.sqrt_nonneg _).trans hE
  exact far_middle_of_integrated_rows M V (R := Real.sqrt C * (Real.sqrt 2 * E))
    hs hM hΔ hB hK (by positivity) hi hpoint hrowsW

#print axioms far_middle_of_weighted_ball

end GW.LEANFULLC
