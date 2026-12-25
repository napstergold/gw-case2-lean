import GW.LEANFULLA.ProfileLayerCake
import GW.LEANFULLA.ProfileSlopeThresholds

/-! The spatial mass of the excess layer at a differentiability level. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

private theorem profile_layer_length_Ioc {L : ℝ → ℝ} {a b z : ℝ} (hab : a ≤ b)
    (hL : L =ᵐ[(volume : Measure ℝ)] (Ioc a b).indicator (fun _ => 2*z)) :
    Integrable L volume ∧ (∫ x, L x) = 2*z*(b-a) := by
  have hi : Integrable ((Ioc a b).indicator (fun _ : ℝ => 2*z)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hi.congr hL.symm,(integral_congr_ae hL).trans ?_⟩
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,Measure.real,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

/-- For the positive parts of the slopes, the forward layer has length
given by the distance from the free split to the right-half split. -/
theorem profile_positive_layer_section {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v : ℝ} (hv : 0 < v)
    (hdF : DifferentiableAt ℝ (profileTiltedMinimum univ f) v)
    (hdP : DifferentiableAt ℝ (profileTiltedMinimum (Ici 0) f) v) :
    let F (x : ℝ) := max (leftSlope (greatestConvexMinorant univ f) x) 0
    let G (x : ℝ) := max (clippedSlope f x) 0
    Integrable (profileSquareLayer F G v) volume ∧
      (∫ x, profileSquareLayer F G v x) = 2*v*(profileSplit (Ici 0) f v-profileSplit univ f v) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), profileSquareLayer G F v x = 0) := by
  intro F G
  let a := profileSplit univ f v
  let b := profileSplit (Ici 0) f v
  obtain ⟨hab,h⟩ := profile_positive_slope_thresholds hf hcoer hv hdF hdP
  have hF (x : ℝ) : v < F x ↔ a < x := by
    simp only [F,lt_max_iff,not_lt_of_gt hv,or_false,(h x).1,a]
  have hG (x : ℝ) : v < G x ↔ b < x := by
    simp only [G,lt_max_iff,not_lt_of_gt hv,or_false,(h x).2,b]
  have hEq (x : ℝ) : profileSquareLayer F G v x = (Ioc a b).indicator (fun _ => 2*v) x := by
    simp only [profileSquareLayer,Set.indicator,mem_Ico,mem_Ioc,← not_lt,hF,hG,and_comm]
  obtain ⟨hi,hm⟩ := profile_layer_length_Ioc hab (ae_of_all _ hEq)
  refine ⟨hi,hm,ae_of_all _ fun x => ?_⟩
  have hx : v ∉ Ico (F x) (G x) := by
    intro hx
    exact (not_lt_of_ge hx.1) ((hF x).2 (hab.trans_lt ((hG x).1 hx.2)))
  simp only [profileSquareLayer,Set.indicator,if_neg hx]

private theorem profile_ae_ne (t : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
  rw [ae_iff]
  simpa only [not_ne_iff,← mem_singleton_iff] using (measure_singleton (μ := (volume : Measure ℝ)) t)

/-- For the negative parts, reflect the level to a positive one. The
forward layer lies between the left-half and the free split. -/
theorem profile_negative_layer_section {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v : ℝ} (hv : 0 < v)
    (hdF : DifferentiableAt ℝ (profileTiltedMinimum univ f) (-v))
    (hdP : DifferentiableAt ℝ (profileTiltedMinimum (Iic 0) f) (-v)) :
    let F (x : ℝ) := max (-leftSlope (greatestConvexMinorant univ f) x) 0
    let G (x : ℝ) := max (-clippedSlope f x) 0
    Integrable (profileSquareLayer F G v) volume ∧
      (∫ x, profileSquareLayer F G v x) =
        2*v*(profileSplit univ f (-v)-profileSplit (Iic 0) f (-v)) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), profileSquareLayer G F v x = 0) := by
  intro F G
  let a := profileSplit (Iic 0) f (-v)
  let b := profileSplit univ f (-v)
  obtain ⟨hab,h⟩ := profile_negative_slope_thresholds hf hcoer (neg_lt_zero.mpr hv) hdF hdP
  have hThresh : ∀ᵐ x ∂(volume : Measure ℝ), (v < F x ↔ x < b) ∧ (v < G x ↔ x < a) := by
    filter_upwards [profile_ae_ne a,profile_ae_ne b] with x hxa hxb
    obtain ⟨hF,hG⟩ := h x hxb hxa
    have hs (s : ℝ) : v < max (-s) 0 ↔ s < -v := by
      rw [lt_max_iff,or_iff_left (not_lt_of_gt hv)]
      constructor <;> intro h <;> linarith only [h]
    exact ⟨(hs _).trans hF,(hs _).trans hG⟩
  have hEq : profileSquareLayer F G v =ᵐ[(volume : Measure ℝ)]
      (Ioc a b).indicator (fun _ => 2*v) := by
    filter_upwards [hThresh,profile_ae_ne a,profile_ae_ne b] with x hx hxa hxb
    have hioc (x : ℝ) (hxa : x ≠ a) (hxb : x ≠ b) :
        x ∈ Ico a b ↔ x ∈ Ioc a b :=
      ⟨fun h => ⟨lt_of_le_of_ne h.1 hxa.symm,h.2.le⟩,
        fun h => ⟨h.1.le,lt_of_le_of_ne h.2 hxb⟩⟩
    have hmem : v ∈ Ico (G x) (F x) ↔ x ∈ Ioc a b := by
      rw [← hioc x hxa hxb]
      simp only [mem_Ico,← not_lt,hx.1,hx.2]
    simp only [profileSquareLayer,Set.indicator,hmem]
  obtain ⟨hi,hm⟩ := profile_layer_length_Ioc hab hEq
  refine ⟨hi,hm,?_⟩
  filter_upwards [hThresh] with x hx
  have hx' : v ∉ Ico (F x) (G x) := by
    intro hh
    exact (not_lt_of_ge hh.1) (hx.1.2 ((hx.2.1 hh.2).trans_le hab))
  simp only [profileSquareLayer,Set.indicator,if_neg hx']

#print axioms profile_positive_layer_section
#print axioms profile_negative_layer_section

end GW.LEANFULLA
