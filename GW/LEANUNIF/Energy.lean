import GW.LEANFBALL.FittingBalls
import GW.LEANPEEL2.Remote

/-! The actual visit energy supplies the remote prefix bound. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANPEEL2

noncomputable section

private abbrev unitVolume := (volume : Measure ℝ).restrict (Ioo 0 1)

private def ordered (p : ℝ × ℝ) : ℝ × ℝ := (min p.1 p.2, max p.1 p.2)

private theorem measurable_ordered : Measurable ordered :=
  (measurable_fst.min measurable_snd).prodMk (measurable_fst.max measurable_snd)

private def rowKernel (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := max 0 (J (ordered p))

private theorem measurable_rowKernel {J : ℝ × ℝ → ℝ} (hJ : Measurable J) :
    Measurable (rowKernel J) := measurable_const.max (hJ.comp measurable_ordered)

/-- Sum of the two visit densities on the quantile scale. The diagonal
has zero slice measure, so its assigned value is immaterial to the weight. -/
def visitWeight (J : ℝ × ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, rowKernel J (v,t)

private theorem measurable_visitWeight {J : ℝ × ℝ → ℝ} (hJ : Measurable J) :
    Measurable (visitWeight J) :=
  ((measurable_rowKernel hJ).stronglyMeasurable.integral_prod_right' (ν := unitVolume)).measurable

/-- The closure used for the density's uniform Lipschitz condition. -/
def closedTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 ≤ p.2}

private theorem ordered_mem {v t : ℝ} (hv : v ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    ordered (v,t) ∈ closedTriangle := by
  exact ⟨⟨le_min hv.1 ht.1, (min_le_left v t).trans hv.2⟩,
    ⟨hv.1.trans (le_max_left v t), max_le hv.2 ht.2⟩, (min_le_left v t).trans (le_max_left v t)⟩

private theorem kernel_bound {J : ℝ × ℝ → ℝ} {K v t : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K) (hv : v ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    0 ≤ rowKernel J (v,t) ∧ rowKernel J (v,t) ≤ K :=
  ⟨le_max_left _ _, max_le hK (hcap _ (ordered_mem hv ht))⟩

private theorem kernel_integrable {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K v : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hv : v ∈ Icc 0 1) :
    Integrable (fun t => rowKernel J (v,t)) unitVolume := by
  apply (integrable_const (μ := unitVolume) K).mono'
    ((measurable_rowKernel hJ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with t ht
  obtain ⟨hn, hb⟩ := kernel_bound hK hcap hv (Ioo_subset_Icc_self ht)
  change ‖rowKernel J (v,t)‖ ≤ K
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

private theorem kernel_lintegral {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K v : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hv : v ∈ Icc 0 1) :
    ENNReal.ofReal (visitWeight J v) = ∫⁻ t, ENNReal.ofReal (rowKernel J (v,t)) ∂unitVolume := by
  have hi := kernel_integrable hJ hK hcap hv
  rw [visitWeight, ofReal_integral_eq_lintegral_ofReal hi]
  exact ae_of_all _ fun t => le_max_left _ _

private theorem weight_bounds {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K v : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hv : v ∈ Icc 0 1) :
    0 ≤ visitWeight J v ∧ visitWeight J v ≤ K := by
  refine ⟨integral_nonneg (fun _ => le_max_left _ _), ?_⟩
  calc
    visitWeight J v ≤ ∫ _, K ∂unitVolume := by
      apply integral_mono_ae (kernel_integrable hJ hK hcap hv) (integrable_const _)
      exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        (kernel_bound hK hcap hv (Ioo_subset_Icc_self ht)).2
    _ = K := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num

private theorem ordered_dist (v s t : ℝ) : dist (ordered (v,s)) (ordered (v,t)) ≤ |s-t| := by
  change max (dist (min v s) (min v t)) (dist (max v s) (max v t)) ≤ |s-t|
  simp only [max_le_iff, Real.dist_eq]
  rcases le_total v s with hs | hs <;> rcases le_total v t with ht | ht
  · simp [min_eq_left hs, min_eq_left ht, max_eq_right hs, max_eq_right ht]
  · simp only [min_eq_left hs, min_eq_right ht, max_eq_right hs, max_eq_left ht]
    rw [abs_of_nonneg (by linarith : 0 ≤ v-t), abs_of_nonneg (by linarith : 0 ≤ s-v),
      abs_of_nonneg (by linarith : 0 ≤ s-t)]
    constructor <;> linarith
  · simp only [min_eq_right hs, min_eq_left ht, max_eq_left hs, max_eq_right ht]
    rw [abs_of_nonpos (by linarith : s-v ≤ 0), abs_of_nonpos (by linarith : v-t ≤ 0),
      abs_of_nonpos (by linarith : s-t ≤ 0)]
    constructor <;> linarith
  · simp [min_eq_right hs, min_eq_right ht, max_eq_left hs, max_eq_left ht]

/-- Both oriented partner rows have the same pointwise envelope in terms
of the actual sum of visit densities. -/
theorem row_domination {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {K : ℝ} (hK : 0 < K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K * dist p q)
    (upper : Bool) {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1) :
    (Real.toNNReal (J p) : ℝ) ≤ Real.sqrt (4*K) * Real.sqrt (visitWeight J (LEANBRK.orient upper p).2) := by
  let v := (LEANBRK.orient upper p).2
  let t := (LEANBRK.orient upper p).1
  have hv : v ∈ Icc (0 : ℝ) 1 := by
    cases upper
    · exact Ioo_subset_Icc_self hp.2.1
    · exact Ioo_subset_Icc_self hp.1
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    cases upper
    · exact Ioo_subset_Icc_self hp.1
    · exact Ioo_subset_Icc_self hp.2.1
  have horder : ordered (v,t) = p := by
    cases upper <;>
      simp [v,t, LEANBRK.orient, ordered, min_eq_left hp.2.2.le, min_eq_right hp.2.2.le,
        max_eq_left hp.2.2.le, max_eq_right hp.2.2.le]
  have hrow := row_height_sq_le_mass
    ((measurable_rowKernel hJ).comp (measurable_const.prodMk measurable_id)) ht hK
    (fun s hs => (kernel_bound hK.le hcap hv hs).1)
    (fun s hs => (kernel_bound hK.le hcap hv hs).2) ?_
  · rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)] at hrow
    change (rowKernel J (v,t))^2 ≤ 4*K * visitWeight J v at hrow
    have hroot := Real.sqrt_le_sqrt hrow
    have hnonneg : 0 ≤ rowKernel J (v,t) := le_max_left _ _
    rw [Real.sqrt_sq hnonneg, Real.sqrt_mul (by positivity : 0 ≤ 4*K)] at hroot
    change (Real.toNNReal (J p) : ℝ) ≤ _ * Real.sqrt (visitWeight J v)
    rw [Real.coe_toNNReal', max_comm (J p) 0]
    simpa only [rowKernel, horder] using hroot
  · intro s hs
    have h := hLip _ (ordered_mem hv hs) _ (ordered_mem hv ht)
    have hm := ordered_dist v s t
    have hc := (LipschitzWith.max_const (f := id) LipschitzWith.id (0 : ℝ)).dist_le_mul
      (J (ordered (v,s))) (J (ordered (v,t)))
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hm hK.le))
    simpa only [rowKernel, Real.dist_eq, id_eq, NNReal.coe_one, one_mul, max_comm] using hc

#print axioms row_domination

/-- The weighted error used by the fitting balls is exactly twice the
weighted Lebesgue energy for the symmetrized visit density. -/
theorem weighted_error_lintegral
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, g v ∂rowMeasure (twoVisitDesign μ)) =
      2 * ∫⁻ v, ENNReal.ofReal (visitWeight J v) * g v ∂unitVolume := by
  rw [rowMeasure_eq, lintegral_smul_measure, smul_eq_mul, lintegral_visitMeasure _ hg]
  have hz (n : ℕ) (hn : n ≠ 1) :
      (∫⁻ v : Schedule n, ∑ i : Fin (n+1), g (v.val i) ∂twoVisitDesign μ n) = 0 := by
    rw [twoVisitDesign_at_other μ hn, lintegral_zero_measure]
  rw [tsum_eq_single 1 hz, twoVisitDesign_at_one]
  let Q := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let T := orderedTriangle 0 1
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hQT : T ⊆ Q := fun _ hp => ⟨hp.1,hp.2.1⟩
  let f₁ : ℝ × ℝ → ℝ≥0∞ := T.indicator (fun p => ENNReal.ofReal (J p) * g p.1)
  let f₂ : ℝ × ℝ → ℝ≥0∞ := T.indicator (fun p => ENNReal.ofReal (J p) * g p.2)
  have hf₁ : Measurable f₁ := (hJ.ennreal_ofReal.mul (hg.comp measurable_fst)).indicator hT
  have hf₂ : Measurable f₂ := (hJ.ennreal_ofReal.mul (hg.comp measurable_snd)).indicator hT
  have hf : Measurable (fun p : ℝ × ℝ => g p.1 + g p.2) :=
    (hg.comp measurable_fst).add (hg.comp measurable_snd)
  have hmap := lintegral_map hf visitPair_embedding.measurable (μ := μ)
  rw [hμ] at hmap
  change 2 * (∫⁻ v : Schedule 1, ∑ i : Fin 2, g (v.val i) ∂μ) = _
  simp only [Fin.sum_univ_two]
  change 2 * (∫⁻ v, g (visitPair v).1 + g (visitPair v).2 ∂μ) = _
  rw [← hmap, originalDesign]
  have hdensity : Measurable (ENNReal.ofReal ∘ J) := hJ.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hdensity hf]
  have hprod : (unitVolume.prod unitVolume).restrict T = (volume : Measure (ℝ × ℝ)).restrict T := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_restrict hT,
      inter_eq_left.mpr hQT]
  rw [← hprod]
  have hsplit : ∀ p : ℝ × ℝ,
      ((ENNReal.ofReal ∘ J) * (fun p : ℝ × ℝ => g p.1 + g p.2)) p =
        ENNReal.ofReal (J p) * g p.1 + ENNReal.ofReal (J p) * g p.2 :=
    fun p => mul_add _ _ _
  simp_rw [hsplit]
  have hf₁₀ : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (J p) * g p.1) :=
    hJ.ennreal_ofReal.mul (hg.comp measurable_fst)
  rw [lintegral_add_left hf₁₀ _,
    ← lintegral_indicator hT, ← lintegral_indicator hT]
  change 2 * ((∫⁻ p, f₁ p ∂unitVolume.prod unitVolume) +
    (∫⁻ p, f₂ p ∂unitVolume.prod unitVolume)) = _
  rw [← lintegral_prod_swap f₂, ← lintegral_add_left hf₁ _]
  change 2 * (∫⁻ p, (fun q => f₁ q + (f₂ ∘ Prod.swap) q) p ∂unitVolume.prod unitVolume) = _
  rw [lintegral_prod _ (hf₁.add (hf₂.comp measurable_swap)).aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with v hv
  have hm : Measurable (fun t => ENNReal.ofReal (rowKernel J (v,t))) :=
    ((measurable_rowKernel hJ).comp
    (measurable_const.prodMk (measurable_id : Measurable (id : ℝ → ℝ)))).ennreal_ofReal
  rw [kernel_lintegral hJ hK hcap (Ioo_subset_Icc_self hv), mul_comm, ← lintegral_const_mul _ hm]
  apply lintegral_congr_ae
  have hne : ∀ᵐ t ∂unitVolume, t ≠ v := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [ne_eq, not_not, setOf_eq_eq_singleton] using
      (measure_singleton v : (volume : Measure ℝ) {v} = 0))
  filter_upwards [hne, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t htv ht
  have hclip (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx]
    · rw [max_eq_left (le_of_not_ge hx), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx),
        ENNReal.ofReal_zero]
  rcases lt_or_gt_of_ne htv with hlt | hlt
  · have h₁ : (v,t) ∉ T := fun hp => (not_lt_of_ge hlt.le) hp.2.2
    have h₂ : (t,v) ∈ T := ⟨ht,hv,hlt⟩
    simp only [f₁,f₂,Function.comp_apply,Prod.swap_prod_mk, indicator_of_not_mem h₁, indicator_of_mem h₂, zero_add,
      rowKernel, ordered, min_eq_right hlt.le, max_eq_left hlt.le, hclip]
    exact mul_comm _ _
  · have h₁ : (v,t) ∈ T := ⟨hv,ht,hlt⟩
    have h₂ : (t,v) ∉ T := fun hp => (not_lt_of_ge hlt.le) hp.2.2
    simp only [f₁,f₂,Function.comp_apply,Prod.swap_prod_mk, indicator_of_mem h₁, indicator_of_not_mem h₂, add_zero,
      rowKernel, ordered, min_eq_left hlt.le, max_eq_right hlt.le, hclip]
    exact mul_comm _ _

/-- The predecessor's weighted fitting ball directly bounds the Lebesgue
energy needed by the remote-score theorem. -/
theorem remote_energy_of_weighted_ball
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    {F : ℝ → ℝ} (hF : ValidCDF F) {E : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    MemLp (fun v => (F v-v) * Real.sqrt (visitWeight J v)) 2 unitVolume ∧
      Real.sqrt (∫ v, ((F v-v) * Real.sqrt (visitWeight J v))^2 ∂unitVolume) ≤ E := by
  let f (v : ℝ) := (F v-v) * Real.sqrt (visitWeight J v)
  have hf : Measurable f := (hF.1.measurable.sub measurable_id).mul
    (Real.continuous_sqrt.measurable.comp (measurable_visitWeight hJ))
  have hsq (v : ℝ) (hv : v ∈ Ioo 0 1) :
      ENNReal.ofReal (f v ^ 2) = ENNReal.ofReal (visitWeight J v) * sqError F id v := by
    have hpos := (weight_bounds hJ hK hcap (Ioo_subset_Icc_self hv)).1
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt hpos, mul_comm, ENNReal.ofReal_mul hpos]
    rfl
  have hb : ∀ᵐ v ∂unitVolume, ‖f v ^ 2‖ ≤ K := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with v hv
    obtain ⟨hw₀, hw₁⟩ := weight_bounds hJ hK hcap (Ioo_subset_Icc_self hv)
    obtain ⟨hF₀, hF₁⟩ := hF.2 v hv
    have habs : |F v-v| ≤ 1 := abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, one_pow] at hpow
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt hw₀]
    exact (mul_le_mul_of_nonneg_right hpow hw₀).trans (by simpa only [one_mul] using hw₁)
  have hi : Integrable (fun v => f v ^ 2) unitVolume :=
    (integrable_const K).mono' (hf.pow_const 2).aestronglyMeasurable hb
  have hg : Measurable (sqError F id) := ((hF.1.measurable.sub measurable_id).pow_const 2).ennreal_ofReal
  have hid := weighted_error_lintegral μ hJ hμ hK hcap hg
  have heq : weightedErrorSq (twoVisitDesign μ) F =
      2 * ENNReal.ofReal (∫ v, f v ^ 2 ∂unitVolume) := by
    change weightedErrorSq (twoVisitDesign μ) F =
      2 * ENNReal.ofReal (∫ v, f v ^ 2 ∂unitVolume)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    refine hid.trans (congrArg (fun v : ℝ≥0∞ => 2*v) ?_)
    symm
    exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hsq)
  have hnonneg : 0 ≤ ∫ v, f v ^ 2 ∂unitVolume := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi, ?_⟩
  apply le_trans _ hE
  unfold weightedError
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg]
  exact Real.sqrt_le_sqrt (by simp; linarith)

#print axioms weighted_error_lintegral
#print axioms remote_energy_of_weighted_ball

end
end GW.LEANUNIF
