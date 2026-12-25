import GW.LEANFULLA.ExteriorBandGeometry
import GW.LEANFULLB.MarkedPartner
import GW.FG_GWC4.Inner

/-! The absolute partner error has an expected bound on a fixed window. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANFULLB (TaggedVisit windowPartnerMeasure partner_integral_of_rectangle_prefixes
  empirical_window_partner_integral mixed_marked_partner_population MixedSmooth)
open LEANFBALL (weightedError)
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering
open private countingSample from GW.LEANANN.Localized

/-- The absolute fitting error in the partner coordinate is controlled by
the expected prefix discrepancy of one marked parent, uniformly over fits. -/
theorem mixed_expected_partner_discrepancy (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let anchor : ℝ × ℝ → ℝ := if upper then Prod.snd else Prod.fst
    let partner : ℝ × ℝ → ℝ := if upper then Prod.fst else Prod.snd
    let P := (cellLaw μ).map taggedCell
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s (F : ℝ → ℝ), Monotone F → MapsTo F (Ioc 0 1) (Icc 0 1) →
        |(∫ v in Ioc (0:ℝ) 1, |F v-v| ∂windowPartnerMeasure
            (countingSample (taggedCell ∘ s)) anchor partner a b) -
          ∫ v in Ioc (0:ℝ) 1, |F v-v| ∂windowPartnerMeasure
            ((n : ℝ≥0∞) • P) anchor partner a b| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 256 * Real.sqrt (n*M*(b-a)) := by
  classical
  intro anchor partner P
  let Q := cellLaw μ
  let X := exteriorLocalVisit upper
  let Y := exteriorPartnerVisit upper
  let A := exteriorMiddleRegion upper (Ioc a b) (Ioc 0 1)
  have hX : Measurable X := measurable_exteriorLocalVisit upper
  have hY : Measurable Y := measurable_exteriorPartnerVisit upper
  have hAnchor : Measurable anchor := by
    cases upper <;> first | exact measurable_fst | exact measurable_snd
  have hPartner : Measurable partner := by
    cases upper <;> first | exact measurable_fst | exact measurable_snd
  have hA : MeasurableSet A :=
    measurableSet_exteriorMiddleRegion upper measurableSet_Ioc measurableSet_Ioc
  have hmass : Q.real A ≤ M*(b-a) := by
    refine (measureReal_mono (μ := Q) (s₂ := exteriorMiddleRegion upper (Icc a b) (Icc 0 1))
      (fun _ h => ⟨⟨h.1.1, Ioc_subset_Icc_self h.1.2⟩, Ioc_subset_Icc_self h.2⟩)).trans ?_
    simpa only [mul_one, sub_zero] using
      mixed_exterior_middle_box_mass μ hJ hbase hM hcap upper hab (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (0:ℝ) ≤ 1) (fun t ht v hv =>
          abs_le.mpr ⟨by linarith [ht.2, hv.1], by linarith [ht.1, hv.2]⟩)
  obtain ⟨U, hU, hUI, hdom, hmean⟩ := mixed_interval_rectangle_expectation μ n hA hX hY
  refine ⟨fun s => 8*U s, measurable_const.mul hU, hUI.const_mul 8, ?_, ?_⟩
  · intro s F hF hFit
    letI : IsFiniteMeasure P := by dsimp [P]; infer_instance
    apply partner_integral_of_rectangle_prefixes _ P hAnchor hPartner hF hFit
    intro t ht R
    have hRm : MeasurableSet R := (measurableSet_singleton _).prod
      ((hAnchor measurableSet_Ioc).inter (hPartner measurableSet_Ioc))
    have hPull : taggedCell ⁻¹' R = A ∩ (X ⁻¹' Ioc a b ∩ Y ⁻¹' Ioc 0 t) := by
      ext c
      have hx : X c = anchor (taggedCell c).2 := by cases upper <;> rfl
      have hy : Y c = partner (taggedCell c).2 := by cases upper <;> rfl
      constructor
      · intro h
        change (taggedCell c).1 ∈ ({1} : Set (Fin 3)) ∧
          anchor (taggedCell c).2 ∈ Ioc a b ∧ partner (taggedCell c).2 ∈ Ioc 0 t at h
        rw [← hx, ← hy] at h
        exact ⟨⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.trans ht.2⟩⟩, h.2⟩
      · rintro ⟨hA', h⟩
        change (taggedCell c).1 ∈ ({1} : Set (Fin 3)) ∧
          anchor (taggedCell c).2 ∈ Ioc a b ∧ partner (taggedCell c).2 ∈ Ioc 0 t
        rw [← hx, ← hy]
        exact ⟨hA'.1.1, h⟩
    have h := hdom s (Ioc a b) (Ioc 0 t) ordConnected_Ioc ordConnected_Ioc
    change |(∑ i, R.indicator (1 : TaggedVisit → ℝ) (taggedCell (s i))) - n * P.real R| ≤ U s
    rw [show P.real R = Q.real (taggedCell ⁻¹' R) from
      map_measureReal_apply measurable_taggedCell hRm, hPull]
    have hCounts : (∑ i, R.indicator (1 : TaggedVisit → ℝ) (taggedCell (s i))) =
        ∑ i, (A ∩ (X ⁻¹' Ioc a b ∩ Y ⁻¹' Ioc 0 t)).indicator (1 : Cell → ℝ) (s i) := by
      rw [← hPull]
      rfl
    rw [hCounts]
    exact h
  · rw [integral_const_mul]
    have hScaled : (n:ℝ)*Q.real A ≤ (n:ℝ)*M*(b-a) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) n)
    calc
      _ ≤ 8 * (32 * Real.sqrt (n * Q.real A)) :=
        mul_le_mul_of_nonneg_left hmean (by norm_num)
      _ = 256 * Real.sqrt (n * Q.real A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hScaled) (by norm_num)

#print axioms mixed_expected_partner_discrepancy

set_option maxHeartbeats 800000 in
/-- The strict boundary only needs a bound on the whole remote score
correction. A uniform count estimate for the absolute fitting error and
the population partner bound give it directly. -/
theorem mixed_fixed_remote_score_expectation {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    ∃ C > 0, ∀ (n : ℕ) (upper : Bool) {a b y D : ℝ},
      0 ≤ a → a < b → b ≤ 1 → 0 < D →
      ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
        (∀ s, 0 ≤ V s) ∧
        (∀ s (S B : Set ℝ) (F w : ℝ → ℝ), LEANFULLB.IsCDF F →
          B ⊆ Ioc 0 1 → (∀ v ∈ B, if upper then v ≤ y-D else y+D ≤ v) →
          (if upper then F (y-D/2) ≤ y-D/3 else y+D/3 ≤ F (y+D/2)) →
          (∀ t ∈ Ioc a b, |w t-y| ≤ D/4) →
          |∑ j, (exteriorMiddleRegion upper (Ioc a b ∩ S) B).indicator
            (fun c => (w (exteriorLocalVisit upper c)-F (exteriorPartnerVisit upper c))⁻¹ -
              (w (exteriorLocalVisit upper c)-exteriorPartnerVisit upper c)⁻¹) (s j)| ≤
          ((D/12)^2)⁻¹ * (n*(C*((b-a)/4)*weightedError μ F)) + V s) ∧
        (∫ s, V s ∂cellSampleLaw μ n) ≤ ((D/12)^2)⁻¹ * (256 * Real.sqrt (n*M*(b-a))) := by
  classical
  obtain ⟨C, hC, hPop⟩ := mixed_marked_partner_population hμ
  refine ⟨C, hC, ?_⟩
  intro n upper a b y D ha hab hb hD
  let P := (cellLaw μ).map taggedCell
  let anchor : ℝ × ℝ → ℝ := if upper then Prod.snd else Prod.fst
  let partner : ℝ × ℝ → ℝ := if upper then Prod.fst else Prod.snd
  let Q := (n : ℝ≥0∞) • P
  let κ := ((D/12)^2)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hAnchor : Measurable anchor := by
    cases upper <;> first | exact measurable_fst | exact measurable_snd
  have hPartner : Measurable partner := by
    cases upper <;> first | exact measurable_fst | exact measurable_snd
  obtain ⟨U, hU, hUI, hdom, hMean⟩ :=
    mixed_expected_partner_discrepancy μ n hJ hbase hM hcap upper ha hab.le hb
  have hU₀ s : 0 ≤ U s :=
    (abs_nonneg _).trans (hdom s id monotone_id (fun _ ht => Ioc_subset_Icc_self ht))
  refine ⟨fun s => κ*U s, measurable_const.mul hU, hUI.const_mul κ,
    (fun s => mul_nonneg hκ (hU₀ s)), ?_, ?_⟩
  · intro s S B F w hF hB hSide hFbuf hw
    let X := exteriorLocalVisit upper
    let Y := exteriorPartnerVisit upper
    let R := exteriorMiddleRegion upper (Ioc a b ∩ S) B
    let H : Set TaggedVisit :=
      {(1 : Fin 3)} ×ˢ (anchor ⁻¹' Ioc a b ∩ partner ⁻¹' Ioc 0 1)
    let W (p : TaggedVisit) := |F (partner p.2)-partner p.2|
    let z := taggedCell ∘ s
    have hMono := (validCDF_of_isCDF hF).1
    have hFit : MapsTo F (Ioc 0 1) (Icc 0 1) := by
      obtain ⟨ν, _, rfl⟩ := hF
      exact fun v _ => ⟨cdf_nonneg ν v, cdf_le_one ν v⟩
    have hErr : Measurable (fun v => |F v-v|) := (hMono.measurable.sub measurable_id).abs
    have hMid := hPop (a := (a+b)/2) (h := (b-a)/4)
      (by linarith) (by linarith) (by linarith) n hF
    have hlo : (a+b)/2-2*((b-a)/4) = a := by ring
    have hhi : (a+b)/2+2*((b-a)/4) = b := by ring
    simp only [hlo, hhi] at hMid
    have hPop' : (∫ v in Ioc (0:ℝ) 1, |F v-v| ∂windowPartnerMeasure Q anchor partner a b) ≤
        n*(C*((b-a)/4)*weightedError μ F) := by
      cases upper
      · exact hMid.1
      · exact hMid.2
    have hEmp := sub_le_iff_le_add.mp ((le_abs_self _).trans (hdom s F hMono hFit))
    change (∫ v in Ioc (0:ℝ) 1, |F v-v| ∂windowPartnerMeasure (countingSample z) anchor partner a b) ≤
      U s + ∫ v in Ioc (0:ℝ) 1, |F v-v| ∂windowPartnerMeasure Q anchor partner a b at hEmp
    rw [empirical_window_partner_integral z hAnchor hPartner a b hErr] at hEmp
    have hTotal : (∑ j, H.indicator W (z j)) ≤ U s + n*(C*((b-a)/4)*weightedError μ F) :=
      hEmp.trans (add_le_add_left hPop' _)
    change |∑ j, R.indicator (fun c => (w (X c)-F (Y c))⁻¹ - (w (X c)-Y c)⁻¹) (s j)| ≤
      κ*(n*(C*((b-a)/4)*weightedError μ F)) + κ*U s
    rw [← mul_add, add_comm (n*(C*((b-a)/4)*weightedError μ F))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((show ∑ j, |R.indicator (fun c => (w (X c)-F (Y c))⁻¹ - (w (X c)-Y c)⁻¹) (s j)| ≤
        κ * ∑ j, H.indicator W (z j) from ?_).trans (mul_le_mul_of_nonneg_left hTotal hκ))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : s j ∈ R
    · let t := X (s j)
      let v := Y (s j)
      have ht : t ∈ Ioc a b := h.1.2.1
      have hv : v ∈ B := h.2
      have htag : (taggedCell (s j)).1 ∈ ({1} : Set (Fin 3)) := h.1.1
      have hx : anchor (z j).2 = t := by cases upper <;> rfl
      have hy : partner (z j).2 = v := by cases upper <;> rfl
      have hz : z j ∈ H := by
        change (z j).1 ∈ ({1} : Set (Fin 3)) ∧
          anchor (z j).2 ∈ Ioc a b ∧ partner (z j).2 ∈ Ioc 0 1
        rw [hx,hy]
        exact ⟨htag, ht, hB hv⟩
      have hw' := abs_le.mp (hw t ht)
      have hv' := hSide v hv
      have hGaps : D/12 ≤ |w t-v| ∧ D/12 ≤ |w t-F v| := by
        cases upper
        · change y+D ≤ v at hv'
          change y+D/3 ≤ F (y+D/2) at hFbuf
          have hb' := hMono (show y+D/2 ≤ v by linarith)
          exact ⟨(show D/12 ≤ -(w t-v) by linarith [hw'.2]).trans (neg_le_abs _),
            (show D/12 ≤ -(w t-F v) by linarith [hw'.2]).trans (neg_le_abs _)⟩
        · change v ≤ y-D at hv'
          change F (y-D/2) ≤ y-D/3 at hFbuf
          have hb' := hMono (show v ≤ y-D/2 by linarith)
          exact ⟨(show D/12 ≤ w t-v by linarith [hw'.1]).trans (le_abs_self _),
            (show D/12 ≤ w t-F v by linarith [hw'.1]).trans (le_abs_self _)⟩
      rw [indicator_of_mem h, indicator_of_mem hz]
      change |(w t-F v)⁻¹ - (w t-v)⁻¹| ≤ κ * |F (partner (z j).2)-partner (z j).2|
      rw [hy]
      simpa only [κ, div_eq_mul_inv, mul_comm] using FG_GWC4.abs_jump_le_of_gap
        (show 0 < D/12 by positivity) hGaps.1 hGaps.2 (le_refl |F v-v|)
    · rw [indicator_of_not_mem h, abs_zero]
      exact mul_nonneg hκ (indicator_nonneg (fun _ _ => abs_nonneg _) _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMean hκ

#print axioms mixed_fixed_remote_score_expectation

end GW.LEANFULLA
