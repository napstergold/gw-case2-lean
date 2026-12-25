import GW.LEANFULLA.Fitting

/-! One rectangle exception for the three occupied-cell marks. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)

/-- Put a tail time in both coordinates, so the two coordinate marginals
of each mark have the same strip control. -/
def taggedCell : Cell → Fin 3 × (ℝ × ℝ) :=
  Sum.elim (fun x => (0, (x,x))) (Sum.elim (fun p => (1,p)) (fun x => (2,(x,x))))

theorem measurable_taggedCell : Measurable taggedCell :=
  (measurable_const.prodMk (measurable_id.prodMk measurable_id)).sumElim
    ((measurable_const.prodMk measurable_id).sumElim
      (measurable_const.prodMk (measurable_id.prodMk measurable_id)))

private theorem law_le_cellBase (μ : Design) : cellLaw μ ≤ cellBase μ := by
  unfold cellLaw
  conv_rhs => rw [← withDensity_one (μ := cellBase μ)]
  exact withDensity_mono (ae_of_all _ fun c => by
    change ENNReal.ofReal (density id c) ≤ 1
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (density_unit validCDF_id c).2)

private theorem bounded_density_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S E R : Set X} (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hsub : E ∩ S ⊆ R) {j : X → ℝ} {M : ℝ} (hM : ∀ x ∈ S, j x ≤ M) :
    ((μ.restrict S).withDensity (ENNReal.ofReal ∘ j)) E ≤ ENNReal.ofReal M * μ R := by
  rw [withDensity_apply _ hE, Measure.restrict_restrict hE]
  calc
    _ ≤ ∫⁻ _ in E ∩ S, ENNReal.ofReal M ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem (hE.inter hS)).mono fun x hx =>
        ENNReal.ofReal_le_ofReal (hM x hx.2))
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul_left' (measure_mono hsub) _

/-- Each coordinate strip is controlled by the three bounded intensities.
The common constant bounds the untagged strip and hence every tagged strip. -/
theorem mixed_marked_strip (μ : Design) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (i : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    let P := (cellLaw μ).map taggedCell
    P.real ({i} ×ˢ (Icc a b ×ˢ (univ : Set ℝ))) ≤ (3*M)*(b-a) ∧
      P.real ({i} ×ˢ ((univ : Set ℝ) ×ˢ Icc a b)) ≤ (3*M)*(b-a) := by
  intro P
  have hT : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hmid : Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) :=
    measurable_inr.comp measurable_inl
  have hlast : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
    measurable_inr.comp measurable_inr
  have hbound {A R : Set (ℝ × ℝ)} (hA : MeasurableSet A)
      (hdiag : ∀ x : ℝ, (x,x) ∈ A → x ∈ Icc a b)
      (hsub : A ∩ orderedTriangle 0 1 ⊆ R) (hvol : volume R = ENNReal.ofReal (b-a)) :
      P.real ({i} ×ˢ A) ≤ (3*M)*(b-a) := by
    let E := taggedCell ⁻¹' ({i} ×ˢ A)
    have hE : MeasurableSet E := measurable_taggedCell ((measurableSet_singleton i).prod hA)
    have hr : P ({i} ×ˢ A) ≤ ENNReal.ofReal ((3*M)*(b-a)) := by
      rw [show P ({i} ×ˢ A) = cellLaw μ E from
        Measure.map_apply measurable_taggedCell ((measurableSet_singleton i).prod hA)]
      refine (law_le_cellBase μ E).trans ?_
      rw [hbase, Measure.add_apply _ _ E, Measure.add_apply _ _ E,
        Measure.map_apply measurable_inl hE, Measure.map_apply hmid hE,
        Measure.map_apply hlast hE]
      have hleft := bounded_density_apply volume measurableSet_Ioo (measurable_inl hE)
        (R := Icc a b) (fun x hx => hdiag x hx.1.2) hm₀
      have hright := bounded_density_apply volume measurableSet_Ioo
        (hlast hE)
        (R := Icc a b) (fun x hx => hdiag x hx.1.2) hm₁
      have hmiddle := bounded_density_apply volume hT (hmid hE)
        (fun p hp => hsub ⟨hp.1.2, hp.2⟩) hmJ
      rw [hvol] at hmiddle
      rw [Real.volume_Icc] at hleft hright
      refine (add_le_add (add_le_add hleft hmiddle) hright).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * M),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat, mul_assoc]
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hab)))
  constructor
  · apply hbound (measurableSet_Icc.prod MeasurableSet.univ) (fun _ hx => hx.1)
      (R := Icc a b ×ˢ Ioo (0 : ℝ) 1) (fun _ hp => ⟨hp.1.1, hp.2.2.1⟩)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
    norm_num
  · apply hbound (MeasurableSet.univ.prod measurableSet_Icc) (fun _ hx => hx.2)
      (R := Ioo (0 : ℝ) 1 ×ˢ Icc a b) (fun _ hp => ⟨hp.2.1, hp.1.2⟩)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc]
    norm_num

def RectangleCounts (μ : Design) {n : ℕ} (row : CellSample n) : Prop :=
  let P := (cellLaw μ).map taggedCell
  let u := 20 * Real.log ((n : ℝ) + 1)
  ∀ R : LEANEMP2.TaggedRectangle 3,
    |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) -
      n * P.real R.event| ≤ 2 * Real.sqrt (n * P.real R.event * u) + 5 * u

theorem mixed_rectangle_exception (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (hn : 0 < n) (hsize : 8 * (3*M) ≤ (n : ℝ)^3) :
    LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal (12 / ((n : ℝ)+1)^4))
      (RectangleCounts μ) := by
  let P := (cellLaw μ).map taggedCell
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map measurable_taggedCell.aemeasurable
  obtain ⟨hind, hlaw⟩ := cell_sample_iid μ n
  have hmap (i : Fin n) :
      (cellSampleLaw μ n).map (fun row => taggedCell (row i)) = P := by
    change (cellSampleLaw μ n).map (taggedCell ∘ fun row : CellSample n => row i) = _
    rw [← Measure.map_map measurable_taggedCell (measurable_pi_apply i), hlaw i]
  have he := LEANG3.rectangle_exception
    (fun i => measurable_taggedCell.comp (measurable_pi_apply i))
    (hind.comp (fun _ => taggedCell) (fun _ => measurable_taggedCell)) hmap
    hn (3*M) (by positivity) hsize
    (fun i _ _ hab => (mixed_marked_strip μ hbase hM hm₀ hm₁ hmJ i hab).1)
    (fun i _ _ hab => (mixed_marked_strip μ hbase hM hm₀ hm₁ hmJ i hab).2)
  norm_num only [Nat.cast_ofNat, show (4 : ℝ) * 3 = 12 by norm_num] at he
  exact he

#print axioms mixed_marked_strip
#print axioms mixed_rectangle_exception

end GW.LEANFULLA
