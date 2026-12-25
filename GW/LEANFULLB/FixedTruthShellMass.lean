import GW.LEANFULLB.FixedTruthShortGap
import GW.LEANFULLA.Rectangles

/-! The marked masses and rectangle discrepancies used on the shells in S15.3. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw measurable_taggedCell)
open LEANEMP2 (TaggedRectangle)

/-- On the middle mark the tagged population law has only the ordered-pair
density, multiplied by the true gap. -/
theorem fixed_truth_middle_tagged_mass {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ((cellLaw μ).map taggedCell) ({(1 : Fin 3)} ×ˢ S) =
      ((volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1)))) S := by
  let E := taggedCell ⁻¹' ({(1 : Fin 3)} ×ˢ S)
  have hE : MeasurableSet E := measurable_taggedCell ((measurableSet_singleton _).prod hS)
  have hleft : (Sum.inl : ℝ → Cell) ⁻¹' E = ∅ := by
    ext x
    simp [E, taggedCell]
  have hmiddle : (fun p => (Sum.inr (Sum.inl p) : Cell)) ⁻¹' E = S := by
    ext p
    simp [E, taggedCell]
  have hright : (fun x => (Sum.inr (Sum.inr x) : Cell)) ⁻¹' E = ∅ := by
    ext x
    simp [E, taggedCell]
  rw [Measure.map_apply measurable_taggedCell ((measurableSet_singleton _).prod hS)]
  rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied]
  change ((cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) E = _
  rw [mixed_marked_law hμ, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_inl hE,
    Measure.map_apply (f := fun p => Sum.inr (Sum.inl p))
      (measurable_inr.comp measurable_inl) hE,
    Measure.map_apply (f := fun x => Sum.inr (Sum.inr x))
      (measurable_inr.comp measurable_inr) hE,
    hleft, hmiddle, hright, measure_empty, measure_empty, zero_add, add_zero]

/-- A shell rectangle with anchor length at most `ℓ` and partner length
at most `D` has mass at most `3 K ℓ D² (w+3D)`. The anchor may be
either endpoint. A trimmed shell uses the same estimate. -/
theorem fixed_truth_shell_mass {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y K w ℓ D : ℝ}
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {a b c d : ℝ} (hbox : S ⊆ Icc a b ×ˢ Icc c d) (upper : Bool)
    (hsizes : if upper then b-a ≤ D ∧ d-c ≤ ℓ else b-a ≤ ℓ ∧ d-c ≤ D)
    (hanchor : ∀ p ∈ S ∩ orderedTriangle 0 1,
      |(if upper then p.2 else p.1)-y| ≤ w)
    (hgap : ∀ p ∈ S ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*D) :
    ((cellLaw μ).map taggedCell).real ({(1 : Fin 3)} ×ˢ S) ≤ 3*K*ℓ*D^2*(w+3*D) := by
  let T := orderedTriangle (0 : ℝ) 1
  let M : ℝ := K*(w+3*D)*(3*D)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hmax (p : ℝ × ℝ) (hp : p ∈ S ∩ T) : J p*(p.2-p.1) ≤ M := by
    have hc : p ∈ closedTriangle 0 1 :=
      ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2.1, hp.2.2.2.le⟩
    have hJ : J p ≤ K*(|(if upper then p.2 else p.1)-y|+(p.2-p.1)) := by
      cases upper
      · exact (hdensity p hc).1
      · exact (hdensity p hc).2
    exact mul_le_mul (hJ.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hanchor p hp) (hgap p hp)) hK)) (hgap p hp)
      (sub_nonneg.mpr hp.2.2.2.le) (by positivity)
  have hbound :
      ((volume.restrict T).withDensity (fun p => ENNReal.ofReal (J p*(p.2-p.1)))) S ≤
        ENNReal.ofReal M * volume (Icc a b ×ˢ Icc c d) := by
    rw [withDensity_apply _ hS, Measure.restrict_restrict hS]
    calc
      _ ≤ ∫⁻ _ in S ∩ T, ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (hS.inter hT)] with p hp
        exact ENNReal.ofReal_le_ofReal (hmax p hp)
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_left' (measure_mono (inter_subset_left.trans hbox)) _
  have hvol : volume (Icc a b ×ˢ Icc c d) ≤ ENNReal.ofReal (ℓ*D) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    cases upper
    · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hsizes.1)
        (ENNReal.ofReal_le_ofReal hsizes.2)).trans_eq (ENNReal.ofReal_mul hℓ).symm
    · rw [mul_comm, ENNReal.ofReal_mul hℓ]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsizes.2) (ENNReal.ofReal_le_ofReal hsizes.1)
  have hreal : 0 ≤ 3*K*ℓ*D^2*(w+3*D) := by positivity
  rw [measureReal_def, fixed_truth_middle_tagged_mass hμ hS]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hreal)
  refine hbound.trans ((mul_le_mul_left' hvol _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hM]
  congr 1
  dsimp only [M]
  ring

/-- The shell mass controls the empirical deviation uniformly for every
edge convention allowed by the rectangle event. -/
theorem fixed_truth_shell_rectangle_counts {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K w ℓ D : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (R : TaggedRectangle 3) (htag : R.tag = 1) (upper : Bool)
    (hsizes : if upper then R.b-R.a ≤ D ∧ R.d-R.c ≤ ℓ else R.b-R.a ≤ ℓ ∧ R.d-R.c ≤ D)
    (hanchor : ∀ p ∈ R.region ∩ orderedTriangle 0 1,
      |(if upper then p.2 else p.1)-y| ≤ w)
    (hgap : ∀ p ∈ R.region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*D) :
    let P := (cellLaw μ).map taggedCell
    let u := 20*Real.log ((n : ℝ)+1)
    let M := 3*K*ℓ*D^2*(w+3*D)
    |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) - n*P.real R.event| ≤
      2*Real.sqrt (n*M*u)+5*u := by
  dsimp only
  have hmass : ((cellLaw μ).map taggedCell).real R.event ≤ 3*K*ℓ*D^2*(w+3*D) := by
    change ((cellLaw μ).map taggedCell).real ({R.tag} ×ˢ R.region) ≤ _
    rw [htag]
    exact fixed_truth_shell_mass hμ hK hw hℓ hD hdensity
      R.measurable_region R.outer upper hsizes hanchor hgap
  have hu : 0 ≤ 20*Real.log ((n : ℝ)+1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact (hrect R).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)) hu)) (by norm_num)) _)

#print axioms fixed_truth_middle_tagged_mass
#print axioms fixed_truth_shell_mass
#print axioms fixed_truth_shell_rectangle_counts

end GW.LEANFULLB
