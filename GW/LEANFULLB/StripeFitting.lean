import GW.LEANFULLB.StripeBrackets
import GW.LEANFULLB.CompactReduction
import GW.LEANFULLA.Fitting

/-! Combine the two inspection components for preliminary likelihood fitting. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANCEX (explicitStripe)
open LEANCEX2 (triangle triangleMeasure mixture)
open LEANG1 (orderedTriangle originalDesign visitPair visitPair_embedding)
open LEANJ4A (twoVisitDesign)
open LEANH4 (stripeSchedule stripeSchedule_pair)
open LEANMIX (Cell Schedule ValidCDF cellBase cellBase_split)
open LEANFULLA (density density_unit tailDensity)
open private triangle_fst_map triangle_snd_map triangle_measurable from GW.LEANCEX2.Design
open private visitPair_range_triangle from GW.LEANH4.StripeSampling

private def baseSchedule : Measure (Schedule 1) := triangleMeasure.comap visitPair

private theorem baseSchedule_pair : baseSchedule.map visitPair = triangleMeasure := by
  rw [baseSchedule, visitPair_embedding.map_comap, visitPair_range_triangle, triangleMeasure,
    Measure.restrict_restrict triangle_measurable, inter_self]

private theorem baseline_cells :
    cellBase (twoVisitDesign baseSchedule) =
      (tailDensity (fun t => 1 - t)).map Sum.inl +
      (originalDesign 0 1 (fun _ => 1)).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity id).map (fun x => Sum.inr (Sum.inr x)) := by
  obtain ⟨hl, hr, hm⟩ := compact_visit_intensities baseSchedule
  have htri : triangleMeasure = originalDesign 0 1 (fun _ => 1) := by
    have he : triangle = orderedTriangle 0 1 := by
      ext p
      change (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) ↔
        ((0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) ∧ p.1 < p.2)
      constructor
      · rintro ⟨ha, hab, hb⟩
        exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩, hab⟩
      · rintro ⟨⟨ha, _⟩, ⟨_, hb⟩, hab⟩
        exact ⟨ha, hab, hb⟩
    simp [triangleMeasure, originalDesign, Measure.volume_eq_prod, he, Function.comp_def]
  rw [cellBase_split, hl, hr, hm, baseSchedule_pair, triangle_fst_map, triangle_snd_map, ← htri]
  rfl

private theorem stripe_mixture_cells :
    cellBase (twoVisitDesign stripeSchedule) =
      ENNReal.ofReal (2 / 3 : ℝ) •
        (cellBase (twoVisitDesign baseSchedule) + stripeCells) := by
  obtain ⟨hl, hr, hm⟩ := compact_visit_intensities stripeSchedule
  obtain ⟨hl', hr', hm'⟩ := compact_visit_intensities baseSchedule
  rw [cellBase_split, hl, hr, hm, stripeSchedule_pair,
    cellBase_split, hl', hr', hm', baseSchedule_pair, mixture, stripeCells]
  have hmid : Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) :=
    measurable_inr.comp measurable_inl
  have hlast : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
    measurable_inr.comp measurable_inr
  simp only [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_snd,
    Measure.map_smul, Measure.map_add _ _ measurable_inl, Measure.map_add _ _ hmid,
    Measure.map_add _ _ hlast, Measure.map_map measurable_inl measurable_fst,
    Measure.map_map hlast measurable_snd, smul_add, Function.comp_def]
  ext s hs
  simp only [Measure.add_apply, Measure.smul_apply]
  abel

private theorem stripe_cell_mass : cellBase (twoVisitDesign stripeSchedule) univ = 3 := by
  rw [← mul_one (3 : ℝ≥0∞)]
  have h := LEANMIX.lintegral_cellBase (twoVisitDesign stripeSchedule)
    (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, one_mul] at h
  rw [h, tsum_eq_single 1]
  · simp [LEANJ4A.twoVisitDesign_at_one, lintegral_const]
  · intro j hj
    simp [LEANJ4A.twoVisitDesign_at_other stripeSchedule hj]

private theorem bracket_intersection_width {l₁ l₂ u₁ u₂ : ℝ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    let l := max l₁ l₂
    let u := max l (min u₁ u₂)
    0 ≤ u - l ∧ u - l ≤ u₁ - l₁ ∧ u - l ≤ u₂ - l₂ := by
  dsimp only
  refine ⟨sub_nonneg.mpr (le_max_left _ _), ?_, ?_⟩
  · rw [← max_sub_sub_right]
    exact max_le (by linarith) (sub_le_sub (min_le_left _ _) (le_max_left _ _))
  · rw [← max_sub_sub_right]
    exact max_le (by linarith) (sub_le_sub (min_le_right _ _) (le_max_right _ _))

/-- Intersect the component brackets. A bracket chosen for both components
contains the same root everywhere, with width bounded under each component. -/
theorem stripe_mixture_root_cover :
    ∃ C A : ℝ, 0 ≤ C ∧ 12 ≤ A ∧
      ∀ t > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (C / t * Real.sqrt (Real.log (A / t))) ∧
        ∃ lo hi : Fin m → Cell → ℝ,
          (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
            (∫⁻ c, ENNReal.ofReal ((hi i c - lo i c) ^ 2) ∂cellBase (twoVisitDesign stripeSchedule)) ≤
              ENNReal.ofReal (t ^ 2 / 2)) ∧
          ∀ F : {F // ValidCDF F}, ∃ i,
            lo i ≤ (fun c => Real.sqrt ((density F.val c + density id c) / 2)) ∧
              (fun c => Real.sqrt ((density F.val c + density id c) / 2)) ≤ hi i := by
  obtain ⟨C, A, hC, hA, hbase⟩ := LEANFULLA.mixed_midpoint_root_cover _ baseline_cells
    (continuousOn_const.sub continuousOn_id) continuousOn_id continuousOn_const
    (M := 1) zero_le_one (fun _ ht => by linarith [ht.1]) (fun _ ht => ht.2.le) (fun _ _ => le_rfl)
  let B := 2 * A + 64
  refine ⟨2 * C + 5400, B, by linarith, by dsimp [B]; linarith, ?_⟩
  intro t ht
  by_cases hbig : 4 ≤ t
  · refine ⟨1, ?_, fun _ _ => 0, fun _ _ => 1, ?_, ?_⟩
    · simpa using Real.one_le_exp_iff.mpr
        (mul_nonneg (div_nonneg (by linarith : 0 ≤ 2 * C + 5400) ht.le) (Real.sqrt_nonneg _))
    · intro i
      refine ⟨measurable_const, measurable_const, fun _ => zero_le_one, ?_⟩
      simp only [sub_zero, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul]
      rw [stripe_cell_mass]
      have hsq : 16 ≤ t ^ 2 := by nlinarith
      exact (ENNReal.ofReal_ofNat (n := 3)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith : (3 : ℝ) ≤ t ^ 2 / 2))
    · intro F
      exact ⟨0, fun _ => Real.sqrt_nonneg _, fun c => Real.sqrt_le_iff.mpr
        ⟨zero_le_one, by linarith [(density_unit F.property c).2,
          (density_unit LEANMIX.validCDF_id c).2]⟩⟩
  · have ht₄ : t < 4 := lt_of_not_ge hbig
    obtain ⟨m₁, hm₁, l₁, u₁, hb₁, hc₁⟩ := hbase (t / 2) (by positivity)
    obtain ⟨m₂, hm₂, l₂, u₂, hb₂, hc₂⟩ :=
      stripe_component_root_cover (e := t / 20) (by positivity) (by linarith)
    let T := Fin m₁ × Fin m₂
    let φ : Fin (m₁ * m₂) ≃ T := (Fintype.equivFinOfCardEq (by simp [T])).symm
    let L (i : T) (c : Cell) := max (l₁ i.1 c) (l₂ i.2 c)
    let U (i : T) (c : Cell) := max (L i c) (min (u₁ i.1 c) (u₂ i.2 c))
    have hlog : Real.log (2 * A / t) ≤ Real.log (B / t) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by dsimp [B]; linarith) ht.le)
    have hlog₁ : 1 ≤ Real.log (B / t) := by
      have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      norm_num at h
      refine (show 1 ≤ Real.log 4 by linarith).trans (Real.log_le_log (by norm_num) ?_)
      apply (le_div_iff₀ ht).2
      dsimp [B]
      linarith
    have hsqrt : 1 ≤ Real.sqrt (Real.log (B / t)) :=
      (Real.le_sqrt (by norm_num) (by linarith)).2 (by simpa using hlog₁)
    have hinv : C / (t / 2) * Real.sqrt (Real.log (A / (t / 2))) ≤
        (2 * C / t) * Real.sqrt (Real.log (B / t)) := by
      rw [show A / (t / 2) = 2 * A / t by ring, show C / (t / 2) = 2 * C / t by ring]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (by positivity)
    have hcount : ((m₁ * m₂ : ℕ) : ℝ) ≤
        Real.exp ((2 * C + 5400) / t * Real.sqrt (Real.log (B / t))) := by
      push_cast
      refine (mul_le_mul hm₁ hm₂ (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show 270 / (t / 20) = 5400 / t by ring, add_div, add_mul]
      exact add_le_add hinv (le_mul_of_one_le_right (by positivity) hsqrt)
    refine ⟨m₁ * m₂, hcount, L ∘ φ, U ∘ φ, ?_, ?_⟩
    · intro i
      let j := φ i
      obtain ⟨hl₁, hu₁, hle₁, hw₁⟩ := hb₁ j.1
      obtain ⟨hl₂, hu₂, hle₂, hw₂⟩ := hb₂ j.2
      refine ⟨hl₁.max hl₂, (hl₁.max hl₂).max (hu₁.min hu₂), fun _ => le_max_left _ _, ?_⟩
      change (∫⁻ c, ENNReal.ofReal ((U j c - L j c) ^ 2)
        ∂cellBase (twoVisitDesign stripeSchedule)) ≤ _
      have hw (c : Cell) := bracket_intersection_width (hle₁ c) (hle₂ c)
      rw [stripe_mixture_cells, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul]
      calc
        _ ≤ ENNReal.ofReal (2 / 3 : ℝ) *
            (ENNReal.ofReal ((t / 2) ^ 2 / 2) + 42 * ENNReal.ofReal ((t / 20) ^ 2)) := by
          apply mul_le_mul_left'
          exact add_le_add
            ((lintegral_mono fun c => ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (hw c).1 (hw c).2.1 2)).trans hw₁)
            ((lintegral_mono fun c => ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (hw c).1 (hw c).2.2 2)).trans hw₂)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_ofNat (n := 42), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 42),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg t])
    · intro F
      obtain ⟨a, hla, hua⟩ := hc₁ F
      obtain ⟨b, hlb, hub⟩ := hc₂ F
      refine ⟨φ.symm (a, b), ?_, ?_⟩
      · intro c
        simpa only [Function.comp_apply, φ.apply_symm_apply] using (max_le (hla c) (hlb c))
      · intro c
        simpa only [Function.comp_apply, φ.apply_symm_apply] using
          ((le_min (hua c) (hub c)).trans (le_max_right (L (a,b) c) _))

/-- One measurable event controls the midpoint distance at the S9
preliminary radius for every ordinary maximizing interpolation. -/
theorem eventual_stripe_midpoint_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (LEANG1.sampleLaw stripeSchedule id n) (ENNReal.ofReal ε)
        (fun s => ∀ F ∈ LEANG1.fits s,
          LEANFULLA.midpointDistance (twoVisitDesign stripeSchedule) F ≤
            LEANJ4A.preliminaryRadius B n) := by
  let μ := twoVisitDesign stripeSchedule
  letI : IsFiniteMeasure (cellBase μ) := ⟨by rw [stripe_cell_mass]; norm_num⟩
  letI : IsProbabilityMeasure (LEANFULLA.cellLaw μ) := by
    refine ⟨?_⟩
    rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id]
    exact compact_design_mass stripeSchedule
  obtain ⟨C, A, hC, hA, hcover⟩ := stripe_mixture_root_cover
  obtain ⟨B, hB, hb⟩ := LEANFULLA.eventual_preliminary_ball μ hC hA hcover hε
  refine ⟨B, hB, hb.mono fun n hn => ?_⟩
  let reduce (s : LEANG1.Sample n) (i : Fin n) := LEANG1.reduce (s i)
  have hm : Measurable reduce :=
    measurable_pi_lambda _ (fun i => LEANG1.measurable_reduce.comp (measurable_pi_apply i))
  have hmap : (LEANG1.sampleLaw stripeSchedule id n).map reduce = LEANFULLA.cellSampleLaw μ n := by
    rw [compact_reduced_sample_law stripeSchedule n]
    simp only [mixedSamples, LEANFULLA.cellSampleLaw, LEANFULLA.cellLaw,
      LEANFULLA.withDensity_eq_occupied, μ]
  obtain ⟨bad, hbad, hgood, hmass⟩ := hn
  refine ⟨reduce ⁻¹' bad, hm hbad, ?_, ?_⟩
  · intro s hs F hF
    apply hgood (reduce s) hs F
    have hmax := (show F ∈ LEANG1.fits s from hF)
    rw [LEANG1.fits_occupied] at hmax
    refine ⟨hmax.1, ?_⟩
    have hlike := hmax.2 id LEANMIX.validCDF_id
    simpa only [LEANMIX.reducedLikelihood, Function.comp_apply, reduce, LEANG1.reduce,
      LEANFULLA.density_occupied] using hlike
  · rw [← Measure.map_apply hm hbad, hmap]
    exact hmass

#print axioms stripe_mixture_root_cover
#print axioms eventual_stripe_midpoint_ball

end GW.LEANFULLB
