import GW.LEANFULLA.JointOracleSupport
import GW.LEANFULLA.FixedOracleCovariance

/-! The joining rectangle supplies a product of the two interval lengths. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle)
open private law_le_cellBase from GW.LEANFULLA.Rectangles
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

private theorem mixed_middle_rectangle_mass_le {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {a b l u M : ℝ} (hab : a ≤ b) (hlu : l ≤ u) (hM : 0 ≤ M)
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    (cellLaw μ).real (((Sum.inr ∘ Sum.inl) '' (Ioc a b ×ˢ Ioc l u)) : Set Cell) ≤
      M * (b - a) * (u - l) := by
  let A := Ioc a b ×ˢ Ioc l u
  let T := orderedTriangle (0 : ℝ) 1
  let tag (p : ℝ × ℝ) : Cell := .inr (.inl p)
  let S := tag '' A
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioc
  have htag : Measurable tag := measurable_inr.comp measurable_inl
  have htag' : Function.Injective tag := Sum.inr_injective.comp Sum.inl_injective
  have hS : MeasurableSet S := by
    rw [show S = (Sum.inr '' (Sum.inl '' A) : Set Cell) from (image_image _ _ _).symm]
    exact hA.inl_image.inr_image
  have h₀ : (Sum.inl : ℝ → Cell) ⁻¹' S = ∅ := by
    ext x
    constructor
    · rintro ⟨p, _, hp⟩
      cases hp
    · exact False.elim
  have h₁ : (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) ⁻¹' S = ∅ := by
    ext x
    constructor
    · rintro ⟨p, _, hp⟩
      cases hp
    · exact False.elim
  let P := (volume.restrict T).withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2 - p.1)))
  have hlast : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
    measurable_inr.comp measurable_inr
  have hmass : cellLaw μ S = P A := by
    rw [cellLaw, withDensity_eq_occupied, LEANFULLB.mixed_marked_law hμ,
      Measure.add_apply, Measure.add_apply,
      Measure.map_apply measurable_inl hS, Measure.map_apply htag hS,
      Measure.map_apply hlast hS,
      h₀, h₁, htag'.preimage_image, measure_empty, measure_empty, zero_add, add_zero]
  have hvol : (volume : Measure (ℝ × ℝ)) A = ENNReal.ofReal (b - a) * ENNReal.ofReal (u - l) := by
    dsimp only [A]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  have hP : P A ≤ ENNReal.ofReal (M * (b - a) * (u - l)) := by
    change ((volume.restrict T).withDensity _) A ≤ _
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA, ENNReal.ofReal_mul (mul_nonneg hM (sub_nonneg.mpr hab)),
      ENNReal.ofReal_mul hM, mul_assoc, ← hvol]
    calc
      _ ≤ ∫⁻ _ in A ∩ T, ENNReal.ofReal M ∂(volume : Measure (ℝ × ℝ)) := by
        apply lintegral_mono_ae
        have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
          ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
        filter_upwards [ae_restrict_mem (hA.inter hT) (μ := (volume : Measure (ℝ × ℝ)))] with p hp
        apply ENNReal.ofReal_le_ofReal
        have hgap : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2.2.le
        have hgap' : p.2 - p.1 ≤ 1 := by linarith [hp.2.1.1, hp.2.2.1.2]
        exact (mul_le_mul_of_nonneg_right (hcap p hp.2) hgap).trans
          ((mul_le_mul_of_nonneg_left hgap' hM).trans_eq (mul_one _))
      _ ≤ ENNReal.ofReal M * (volume : Measure (ℝ × ℝ)) A := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_left' (measure_mono inter_subset_left) _
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass.trans_le hP)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hM (sub_nonneg.mpr hab)) (sub_nonneg.mpr hlu))] at h

/-- The unscaled raw cross moment is bounded by a constant times the
product of the two physical window lengths. -/
theorem mixed_oracle_cross_window_moment {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {a b l u y y' B B' x x' d M : ℝ} (hab : a ≤ b) (hlu : l ≤ u) (hbl : b ≤ l)
    (hd : 0 < d) (hx : d ≤ l - x) (hx' : d ≤ x' - b)
    (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    (∫ c, |mixedMovingOracle y B (Ioc a b) (fun _ => x) c *
      mixedMovingOracle y' B' (Ioc l u) (fun _ => x') c| ∂cellLaw μ) ≤
      (1 / d)^2 * (M * (b - a) * (u - l)) := by
  let S := Ioc a b
  let T := Ioc l u
  let W := S ×ˢ T
  let A : Set Cell := (Sum.inr ∘ Sum.inl) '' W
  let K := (1 / d)^2
  let g (c : Cell) := |mixedMovingOracle y B S (fun _ => x) c *
    mixedMovingOracle y' B' T (fun _ => x') c|
  have hA : MeasurableSet A := by
    have he : (Sum.inr '' (Sum.inl '' W) : Set Cell) = A := image_image _ _ _
    rw [← he]
    exact (measurableSet_Ioc.prod measurableSet_Ioc).inl_image.inr_image
  have hg : Measurable g := ((measurable_mixedMovingOracle measurableSet_Ioc measurable_const _ _).mul
    (measurable_mixedMovingOracle measurableSet_Ioc measurable_const _ _)).abs
  have hdom : g ≤ᵐ[cellLaw μ] A.indicator (fun _ => K) := by
    filter_upwards [ae_mono (law_le_cellBase μ) (ae_legalCells μ)] with c hc
    exact abs_mixed_oracle_cross_window_le hd
      (fun _ hs _ ht => (hs.2.trans hbl).trans_lt ht.1)
      (fun _ ht => by linarith [ht.1]) (fun _ hs => by linarith [hs.2]) hc
  have hK : 0 ≤ K := sq_nonneg _
  have hbound (c : Cell) : A.indicator (fun _ => K) c ≤ K := indicator_le_self' (s := A) (fun _ _ => hK) c
  have hi : Integrable g (cellLaw μ) :=
    integrable_of_abs_le hg (hdom.mono fun c hc =>
      (abs_of_nonneg (abs_nonneg _)).trans_le (hc.trans (hbound c)))
  have hi' : Integrable (A.indicator fun _ => K) (cellLaw μ) :=
    (integrable_const K).indicator hA
  calc
    _ ≤ ∫ c, A.indicator (fun _ => K) c ∂cellLaw μ := integral_mono_ae hi hi' hdom
    _ = (cellLaw μ).real A * K := integral_indicator_const K hA
    _ ≤ _ := by
      rw [mul_comm ((cellLaw μ).real A) K]
      exact mul_le_mul_of_nonneg_left (mixed_middle_rectangle_mass_le hμ hab hlu hM hcap) hK

#print axioms mixed_oracle_cross_window_moment

end GW.LEANFULLA
