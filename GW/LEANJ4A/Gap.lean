import GW.LEANH1.Sampling
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! An integrated middle-mark width bound using a single truncated gap kernel. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANJ4A

private noncomputable def gapKernel (e : ℝ) (s : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (max e r)⁻¹) s

private theorem measurable_gapKernel (e : ℝ) : Measurable (gapKernel e) :=
  ((measurable_const.max measurable_id).inv.ennreal_ofReal).indicator measurableSet_Ioc

private theorem gapKernel_total {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    (∫⁻ s, gapKernel e s) = ENNReal.ofReal (1 + Real.log (1 / e)) := by
  let f : ℝ → ℝ := fun s => (max e s)⁻¹
  have hf : Continuous f := (continuous_const.max continuous_id).inv₀
    (fun s => (he.trans_le (le_max_left e s)).ne')
  have hi := hf.intervalIntegrable (μ := volume) 0 1
  have hleft := hf.intervalIntegrable (μ := volume) 0 e
  have hright := hf.intervalIntegrable (μ := volume) e 1
  change (∫⁻ s, (Ioc (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (f r)) s) = _
  rw [lintegral_indicator measurableSet_Ioc]
  change (∫⁻ s in Ioc 0 1, ENNReal.ofReal (f s)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1
    (ae_of_all _ fun _ => inv_nonneg.mpr (he.le.trans (le_max_left _ _))),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => e⁻¹)
      (fun s hs => by rw [uIcc_of_le he.le] at hs; exact congrArg Inv.inv (max_eq_left hs.2)),
    intervalIntegral.integral_congr (a := e) (b := 1) (g := fun s => s⁻¹)
      (fun s hs => by rw [uIcc_of_le he₁] at hs; exact congrArg Inv.inv (max_eq_right hs.1)),
    integral_inv_of_pos he zero_lt_one, intervalIntegral.integral_const]
  simp [he.ne']

private theorem gapKernel_right {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (a : ℝ) :
    (∫⁻ u, gapKernel e (u - a)) = ENNReal.ofReal (1 + Real.log (1 / e)) := by
  let μ : Measure ℝ := volume
  have hm := lintegral_map (μ := μ) (measurable_gapKernel e)
    (measurable_id.add_const (-a))
  change (∫⁻ r, gapKernel e r ∂μ.map (fun u => u + -a)) =
    (∫⁻ u, gapKernel e (u + -a) ∂μ) at hm
  rw [map_add_right_eq_self] at hm
  simpa only [sub_eq_add_neg] using hm.symm.trans (gapKernel_total he he₁)

private theorem gapKernel_left {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (a : ℝ) :
    (∫⁻ t, gapKernel e (a - t)) = ENNReal.ofReal (1 + Real.log (1 / e)) := by
  let g : ℝ → ℝ≥0∞ := fun u => gapKernel e (u - -a)
  have hg : Measurable g := (measurable_gapKernel e).comp (measurable_id.sub_const (-a))
  calc
    _ = ∫⁻ t, g (-t) ∂(volume : Measure ℝ) := by simp [g, sub_neg_eq_add, sub_eq_add_neg, add_comm]
    _ = ∫⁻ t, g t ∂(volume : Measure ℝ) := by
      rw [← lintegral_map hg (measurable_neg : Measurable (fun t : ℝ => -t)),
        Measure.map_neg_eq_self (volume : Measure ℝ)]
    _ = _ := gapKernel_right he he₁ (-a)

/-- Integrate both endpoint contributions by Tonelli. The cutoff avoids
requiring a separate L¹ estimate for the envelope on small gaps. -/
theorem middle_root_gap_integral {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (w : ℝ → ℝ) (hw : Measurable w)
    (V : ℝ × ℝ → ℝ)
    (hwidth : ∀ t u : ℝ, 0 < u - t → u - t ≤ 1 →
      V (t, u) ^ 2 ≤ min (w t + w u) ((w t + w u)^2 / (u - t)))
    (hw₂ : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w t ^ 2)) ≤ ENNReal.ofReal (e ^ 2)) :
    (∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (p.2 - p.1) *
          ENNReal.ofReal (V p ^ 2) ∂(volume : Measure ℝ).prod volume) ≤
      ENNReal.ofReal (6 * e ^ 2 * (1 + Real.log (1 / e))) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let W (t : ℝ) := ENNReal.ofReal (2 * w t ^ 2 + e ^ 2)
  let K (p : ℝ × ℝ) := gapKernel e (p.2 - p.1)
  let M := ENNReal.ofReal (1 + Real.log (1 / e))
  have hW : Measurable W := by
    dsimp [W]
    fun_prop
  have hK : Measurable K := (measurable_gapKernel e).comp (measurable_snd.sub measurable_fst)
  have hWK₁ : Measurable (fun p : ℝ × ℝ => W p.1 * K p) := (hW.comp measurable_fst).mul hK
  have hWK₂ : Measurable (fun p : ℝ × ℝ => W p.2 * K p) := (hW.comp measurable_snd).mul hK
  have hfirst : (∫⁻ p, W p.1 * K p ∂ν.prod ν) ≤ (∫⁻ t, W t ∂ν) * M := by
    rw [lintegral_prod _ hWK₁.aemeasurable]
    calc
      _ ≤ ∫⁻ t, W t * M ∂ν := by
        apply lintegral_mono
        intro t
        have hm : Measurable (fun u : ℝ => gapKernel e (u - t)) :=
          (measurable_gapKernel e).comp (measurable_id.sub_const t)
        change (∫⁻ u, W t * gapKernel e (u - t) ∂ν) ≤ _
        rw [lintegral_const_mul _ hm]
        have hmono : (∫⁻ u, gapKernel e (u - t) ∂ν) ≤
            ∫⁻ u, gapKernel e (u - t) ∂(volume : Measure ℝ) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        exact mul_le_mul_left' (hmono.trans_eq (gapKernel_right he he₁ t)) _
      _ = _ := lintegral_mul_const M hW
  have hsecond : (∫⁻ p, W p.2 * K p ∂ν.prod ν) ≤ (∫⁻ t, W t ∂ν) * M := by
    rw [lintegral_prod_symm' _ hWK₂]
    calc
      _ ≤ ∫⁻ u, W u * M ∂ν := by
        apply lintegral_mono
        intro u
        have hm : Measurable (fun t : ℝ => gapKernel e (u - t)) :=
          (measurable_gapKernel e).comp (measurable_const.sub measurable_id)
        change (∫⁻ t, W u * gapKernel e (u - t) ∂ν) ≤ _
        rw [lintegral_const_mul _ hm]
        have hmono : (∫⁻ t, gapKernel e (u - t) ∂ν) ≤
            ∫⁻ t, gapKernel e (u - t) ∂(volume : Measure ℝ) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        exact mul_le_mul_left' (hmono.trans_eq (gapKernel_left he he₁ u)) _
      _ = _ := lintegral_mul_const M hW
  have hmass : ν Set.univ = 1 := by simp [ν, Real.volume_Icc]
  have hWbound : (∫⁻ t, W t ∂ν) ≤ ENNReal.ofReal (3 * e ^ 2) := by
    have hsplit (t : ℝ) : W t = ENNReal.ofReal 2 * ENNReal.ofReal (w t ^ 2) + ENNReal.ofReal (e ^ 2) := by
      dsimp [W]
      rw [ENNReal.ofReal_add (by positivity) (sq_nonneg e),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hsplit]
    have hw' : Measurable (fun t => ENNReal.ofReal (w t ^ 2)) := (hw.pow_const 2).ennreal_ofReal
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ hw', lintegral_const, hmass, mul_one]
    refine (add_le_add_right (mul_le_mul_left' hw₂ _) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg e)]
    congr 1
    ring
  rw [← Measure.prod_restrict]
  calc
    _ ≤ ∫⁻ p, W p.1 * K p + W p.2 * K p ∂ν.prod ν := by
      apply lintegral_mono
      intro p
      change (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1) *
        ENNReal.ofReal (V p ^ 2) ≤ _
      by_cases h : p.2 - p.1 ∈ Ioc (0 : ℝ) 1
      · have hb := hwidth _ _ h.1 h.2
        have hmax : 0 < max e (p.2 - p.1) := he.trans_le (le_max_left _ _)
        have hs : V p ^ 2 ≤ (2 * w p.1 ^ 2 + e ^ 2 + (2 * w p.2 ^ 2 + e ^ 2)) *
            (max e (p.2 - p.1))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hmax]
          rcases le_total (p.2 - p.1) e with hd | hd
          · rw [max_eq_left hd]
            have hn := mul_le_mul_of_nonneg_right ((le_min_iff.mp hb).1) he.le
            nlinarith [sq_nonneg (w p.1 - e), sq_nonneg (w p.2 - e)]
          · rw [max_eq_right hd]
            have hn := (le_div_iff₀ h.1).mp (le_min_iff.mp hb).2
            nlinarith [sq_nonneg (w p.1 - w p.2)]
        simp only [indicator_of_mem h, one_mul, W, K, gapKernel]
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hs
      · rw [indicator_of_not_mem h, zero_mul]
        exact zero_le _
    _ ≤ (∫⁻ t, W t ∂ν) * M + (∫⁻ t, W t ∂ν) * M := by
      rw [lintegral_add_left hWK₁]
      exact add_le_add hfirst hsecond
    _ ≤ _ := by
      have hb := mul_le_mul_right' hWbound M
      refine (add_le_add hb hb).trans_eq ?_
      dsimp [M]
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

open LEANG1 LEANMIX

private theorem compact_pair_integral_le (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, g (visitPair v) ∂μ) ≤ ENNReal.ofReal M *
      ∫⁻ p in orderedTriangle 0 1, g p := by
  let T := orderedTriangle 0 1
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  rw [← lintegral_map hg visitPair_embedding.measurable, hμ, originalDesign]
  change (∫⁻ p, g p ∂(volume.restrict T).withDensity (fun p => ENNReal.ofReal (j p))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hg, ← lintegral_const_mul _ hg]
  refine lintegral_mono_ae ((ae_restrict_mem hT).mono ?_)
  exact fun p hp => mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hM p hp)) _

/-- Specialize the gap integral to the transported compact-design density.
The pair law, rather than the mark-weighted observation law, is the base
measure for the midpoint-root brackets. -/
theorem compact_middle_root_width (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (w : ℝ → ℝ) (hw : Measurable w) (V : ℝ × ℝ → ℝ) (hV : Measurable V)
    (hwidth : ∀ t u : ℝ, 0 < u - t → u - t ≤ 1 →
      V (t, u) ^ 2 ≤ min (w t + w u) ((w t + w u) ^ 2 / (u - t)))
    (hw₂ : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w t ^ 2)) ≤ ENNReal.ofReal (e ^ 2)) :
    (∫⁻ v, ENNReal.ofReal (V (visitPair v) ^ 2) ∂μ) ≤
      ENNReal.ofReal M * ENNReal.ofReal (6 * e ^ 2 * (1 + Real.log (1 / e))) := by
  let T := orderedTriangle 0 1
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (V p ^ 2)
  have hg : Measurable g := (hV.pow_const 2).ennreal_ofReal
  refine (compact_pair_integral_le μ hj hμ hM hg).trans (mul_le_mul_left' ?_ _)
  let J := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let I : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1) * g p
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ J := fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
  calc
    _ = ∫⁻ p in T, I p := by
      apply lintegral_congr_ae
      refine (ae_restrict_mem hT).mono (fun p hp => ?_)
      have hgap : p.2 - p.1 ∈ Ioc (0 : ℝ) 1 :=
        ⟨sub_pos.mpr hp.2.2, by linarith [hp.1.1, hp.2.1.2]⟩
      simp [I, indicator_of_mem hgap]
    _ ≤ ∫⁻ p in J, I p := lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
    _ ≤ _ := by
      rw [Measure.volume_eq_prod]
      exact middle_root_gap_integral he he₁ w hw V hwidth hw₂

/-- Lift one measurable bracket for the CDF to the middle-mark midpoint root. -/
theorem middle_mark_bracket (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (l u : ℝ → ℝ) (hl : Monotone l) (hu : Measurable u) (hlu : l ≤ u)
    (hw₂ : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u t - l t) ^ 2)) ≤ ENNReal.ofReal (e ^ 2)) :
    ∃ lo hi : Schedule 1 → ℝ,
      Measurable lo ∧ Measurable hi ∧ lo ≤ hi ∧
      (∫⁻ v, ENNReal.ofReal ((hi v - lo v) ^ 2) ∂μ) ≤
        ENNReal.ofReal M * ENNReal.ofReal (6 * e ^ 2 * (1 + Real.log (1 / e))) ∧
      ∀ (F : ℝ → ℝ), Monotone F → l ≤ F → F ≤ u → ∀ v : Schedule 1,
        lo v ≤ LEANPRE.midpointRoot (F (v.val 1) - F (v.val 0)) (v.val 1 - v.val 0) ∧
        LEANPRE.midpointRoot (F (v.val 1) - F (v.val 0)) (v.val 1 - v.val 0) ≤ hi v := by
  let L (p : ℝ × ℝ) := LEANPRE.midpointRoot (max 0 (l p.2 - u p.1)) (p.2 - p.1)
  let U (p : ℝ × ℝ) := LEANPRE.midpointRoot (u p.2 - l p.1) (p.2 - p.1)
  have hL : Measurable L := by
    unfold L LEANPRE.midpointRoot
    have hm := hl.measurable
    fun_prop
  have hU : Measurable U := by
    unfold U LEANPRE.midpointRoot
    have hm := hl.measurable
    fun_prop
  have hbr (F : ℝ → ℝ) (hF : Monotone F) (hlo : l ≤ F) (hhi : F ≤ u)
      (t s : ℝ) (hd : 0 < s - t) :
      L (t, s) ≤ LEANPRE.midpointRoot (F s - F t) (s - t) ∧
      LEANPRE.midpointRoot (F s - F t) (s - t) ≤ U (t, s) ∧
      (U (t, s) - L (t, s)) ^ 2 ≤
        min ((u t - l t) + (u s - l s)) (((u t - l t) + (u s - l s)) ^ 2 / (s - t)) :=
    LEANPRE.middle_midpoint_bracket (hlo t) (hhi t) (hlo s) (hhi s) (hF (sub_pos.mp hd).le) hd
  refine ⟨L ∘ visitPair, U ∘ visitPair, hL.comp visitPair_embedding.measurable,
    hU.comp visitPair_embedding.measurable, ?_, ?_, ?_⟩
  · intro v
    have hd : 0 < v.val 1 - v.val 0 := sub_pos.mpr (v.property.1 (by decide))
    exact (hbr l hl le_rfl hlu _ _ hd).1.trans (hbr l hl le_rfl hlu _ _ hd).2.1
  · exact compact_middle_root_width μ hj hμ hM he he₁ (fun t => u t - l t)
      (hu.sub hl.measurable) (fun p => U p - L p) (hU.sub hL)
      (fun t s hd _ => (hbr l hl le_rfl hlu t s hd).2.2) hw₂
  · intro F hF hlo hhi v
    have hd : 0 < v.val 1 - v.val 0 := sub_pos.mpr (v.property.1 (by decide))
    exact ⟨(hbr F hF hlo hhi _ _ hd).1, (hbr F hF hlo hhi _ _ hd).2.1⟩

/-- Both visit marginals inherit the bound on the design density. -/
theorem compact_visit_integral_le (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (i : Fin 2) :
    (∫⁻ v, w (v.val i) ∂μ) ≤ ENNReal.ofReal M *
      ∫⁻ t in Icc (0 : ℝ) 1, w t := by
  let S := Icc (0 : ℝ) 1
  let ν := (volume : Measure ℝ).restrict S
  have hsub : orderedTriangle 0 1 ⊆ S ×ˢ S :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
  have hmass : ν univ = 1 := by simp [ν, S, Real.volume_Icc]
  have hle (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ v, g (visitPair v) ∂μ) ≤ ENNReal.ofReal M * ∫⁻ p, g p ∂ν.prod ν := by
    refine (compact_pair_integral_le μ hj hμ hM hg).trans (mul_le_mul_left' ?_ _)
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
    exact lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
  fin_cases i
  · have ha := hle (fun p => w p.1) (hw.comp measurable_fst)
    change (∫⁻ v, w (v.val 0) ∂μ) ≤ _ at ha
    have hm : Measurable (fun p : ℝ × ℝ => w p.1) := hw.comp measurable_fst
    rw [lintegral_prod _ hm.aemeasurable] at ha
    simpa only [lintegral_const, hmass, mul_one] using ha
  · have ha := hle (fun p => w p.2) (hw.comp measurable_snd)
    change (∫⁻ v, w (v.val 1) ∂μ) ≤ _ at ha
    have hm : Measurable (fun p : ℝ × ℝ => w p.2) := hw.comp measurable_snd
    rw [lintegral_prod_symm' _ hm] at ha
    simpa only [lintegral_const, hmass, mul_one] using ha

/-- Lift a bracket for the square root of a tail probability. The first
visit uses the true probability t and the last uses 1-t. -/
theorem tail_mark_bracket (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    (i : Fin 2) (l u q : ℝ → ℝ)
    (hl : Measurable l) (hu : Measurable u) (hq : Measurable q)
    (hl₀ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ l t)
    (hq₀ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ q t) (hlu : l ≤ u) :
    ∃ lo hi : Schedule 1 → ℝ,
      Measurable lo ∧ Measurable hi ∧ lo ≤ hi ∧
      (∫⁻ v, ENNReal.ofReal ((hi v - lo v) ^ 2) ∂μ) ≤
        ENNReal.ofReal M * (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u t - l t) ^ 2)) ∧
      ∀ (r : ℝ → ℝ), l ≤ r → r ≤ u → ∀ v : Schedule 1,
        let t := v.val i
        lo v ≤ LEANPRE.midpointRoot (r t ^ 2) (q t) ∧
        LEANPRE.midpointRoot (r t ^ 2) (q t) ≤ hi v := by
  let L (t : ℝ) := LEANPRE.midpointRoot (l t ^ 2) (q t)
  let U (t : ℝ) := LEANPRE.midpointRoot (u t ^ 2) (q t)
  let coord (v : Schedule 1) := v.val i
  have hm : Measurable coord := (measurable_pi_apply i).comp measurable_subtype_coe
  have hL : Measurable L := (((hl.pow_const 2).add hq).div_const 2).sqrt
  have hU : Measurable U := (((hu.pow_const 2).add hq).div_const 2).sqrt
  have hbr (v : Schedule 1) := LEANPRE.tail_midpoint_width
    (hl₀ _ (v.property.2 i)) (hlu (coord v)) (hq₀ _ (v.property.2 i))
  refine ⟨L ∘ coord, U ∘ coord, hL.comp hm, hU.comp hm, fun v => (hbr v).1, ?_, ?_⟩
  · calc
      _ ≤ ∫⁻ v, ENNReal.ofReal ((u (coord v) - l (coord v)) ^ 2) ∂μ :=
        lintegral_mono (fun v => ENNReal.ofReal_le_ofReal (hbr v).2)
      _ ≤ _ := compact_visit_integral_le μ hj hμ hM ((hu.sub hl).pow_const 2).ennreal_ofReal i
  · intro r hlow hupp v
    exact ⟨(LEANPRE.tail_midpoint_width (hl₀ _ (v.property.2 i)) (hlow _) (hq₀ _ (v.property.2 i))).1,
      (LEANPRE.tail_midpoint_width ((hl₀ _ (v.property.2 i)).trans (hlow _))
        (hupp _) (hq₀ _ (v.property.2 i))).1⟩

/-- Form a single finite observation-root cover by taking the product of
three copies of a monotone CDF cover. The right-tail bracket is reflected
in the value coordinate. -/
theorem compact_root_brackets (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    {m : ℕ} (l u : Fin m → ℝ → ℝ)
    (hbr : ∀ k, Monotone (l k) ∧ Measurable (u k) ∧ l k ≤ u k ∧
      (∀ t, 0 ≤ l k t ∧ u k t ≤ 1) ∧
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u k t - l k t) ^ 2)) ≤ ENNReal.ofReal (e ^ 2))
    (hcov : ∀ F : ℝ → ℝ, Monotone F → (∀ t, F t ∈ Icc (0 : ℝ) 1) →
      ∃ k, l k ≤ F ∧ F ≤ u k) :
    ∃ lo hi : Fin (m ^ 3) → Observation → ℝ,
      (∀ k, Measurable (lo k) ∧ Measurable (hi k) ∧ lo k ≤ hi k ∧
        (∫⁻ o, ENNReal.ofReal ((hi k o - lo k o) ^ 2) ∂observationBase μ) ≤
          ENNReal.ofReal M * ENNReal.ofReal (8 * e ^ 2 * (1 + Real.log (1 / e)))) ∧
      ∀ F : {F // ValidCDF F}, ∃ k,
        lo k ≤ (fun o => Real.sqrt ((LEANH1.density F.val o + LEANH1.density id o) / 2)) ∧
        (fun o => Real.sqrt ((LEANH1.density F.val o + LEANH1.density id o) / 2)) ≤ hi k := by
  classical
  let tailR : ℝ → ℝ := fun t => 1 - t
  choose l₀ u₀ hm₀ hn₀ hle₀ hw₀ hc₀ using fun k =>
    tail_mark_bracket μ hj hμ hM 0 (l k) (u k) id (hbr k).1.measurable
      (hbr k).2.1 measurable_id (fun t _ => (hbr k).2.2.2.1 t |>.1)
      (fun _ ht => ht.1.le) (hbr k).2.2.1
  choose l₁ u₁ hm₁ hn₁ hle₁ hw₁ hc₁ using fun k =>
    middle_mark_bracket μ hj hμ hM he he₁ (l k) (u k) (hbr k).1
      (hbr k).2.1 (hbr k).2.2.1 (hbr k).2.2.2.2
  choose l₂ u₂ hm₂ hn₂ hle₂ hw₂ hc₂ using fun k =>
    tail_mark_bracket μ hj hμ hM 1 (fun t => 1 - u k t) (fun t => 1 - l k t) tailR
      (measurable_const.sub (hbr k).2.1) (measurable_const.sub (hbr k).1.measurable)
      (measurable_const.sub measurable_id) (fun t _ => sub_nonneg.mpr ((hbr k).2.2.2.1 t).2)
      (fun _ ht => sub_nonneg.mpr ht.2.le) (fun t => sub_le_sub_left ((hbr k).2.2.1 t) 1)
  let T := Fin m × Fin m × Fin m
  have hcard : Fintype.card T = m ^ 3 := by simp [T, pow_succ, mul_assoc]
  let φ : Fin (m ^ 3) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let mark (a b c : Schedule 1 → ℝ) (o : Observation) :=
    if o.2 = 0 then a o.1 else if o.2 = 1 then b o.1 else c o.1
  have hm {a b c : Schedule 1 → ℝ} (ha : Measurable a) (hb : Measurable b)
      (hc : Measurable c) : Measurable (mark a b c) :=
    ((ha.comp measurable_fst).ite (measurable_snd (measurableSet_singleton _))
      ((hb.comp measurable_fst).ite (measurable_snd (measurableSet_singleton _))
        (hc.comp measurable_fst)))
  let L (p : T) := mark (l₀ p.1) (l₁ p.2.1) (l₂ p.2.2)
  let U (p : T) := mark (u₀ p.1) (u₁ p.2.1) (u₂ p.2.2)
  have hL (p : T) := hm (hm₀ p.1) (hm₁ p.2.1) (hm₂ p.2.2)
  have hU (p : T) := hm (hn₀ p.1) (hn₁ p.2.1) (hn₂ p.2.2)
  have hsum (p : T) :
      (∫⁻ o, ENNReal.ofReal ((U p o - L p o) ^ 2) ∂observationBase μ) =
      (∫⁻ v, ENNReal.ofReal ((u₀ p.1 v - l₀ p.1 v) ^ 2) ∂μ) +
      (∫⁻ v, ENNReal.ofReal ((u₁ p.2.1 v - l₁ p.2.1 v) ^ 2) ∂μ) +
      (∫⁻ v, ENNReal.ofReal ((u₂ p.2.2 v - l₂ p.2.2 v) ^ 2) ∂μ) := by
    let f (o : Observation) := ENNReal.ofReal ((U p o - L p o) ^ 2)
    have hf : Measurable f := (((hU p).sub (hL p)).pow_const 2).ennreal_ofReal
    change (∫⁻ o, f o ∂observationBase μ) = _
    rw [observationBase, lintegral_finset_sum_measure]
    have hmap (i : Fin 3) :
        (∫⁻ o, f o ∂μ.map (fun v => (v, i))) = ∫⁻ v, f (v, i) ∂μ :=
      lintegral_map hf (measurable_id.prodMk measurable_const)
    simp only [hmap, Fin.sum_univ_three]
    simp [f, U, L, mark, add_assoc]
  refine ⟨L ∘ φ, U ∘ φ, ?_, ?_⟩
  · intro k
    let p := φ k
    refine ⟨hL p, hU p, ?_, ?_⟩
    · rintro ⟨v, i⟩
      fin_cases i
      · simpa [L, U, mark, p] using hle₀ p.1 v
      · simpa [L, U, mark, p] using hle₁ p.2.1 v
      · simpa [L, U, mark, p] using hle₂ p.2.2 v
    · change (∫⁻ o, ENNReal.ofReal ((U p o - L p o) ^ 2) ∂observationBase μ) ≤ _
      rw [hsum]
      have ha := (hw₀ p.1).trans (mul_le_mul_left' (hbr p.1).2.2.2.2 _)
      have hd (t : ℝ) : (1 - l p.2.2 t) - (1 - u p.2.2 t) = u p.2.2 t - l p.2.2 t := by ring
      have hb := hw₂ p.2.2
      simp_rw [hd] at hb
      have hb' := hb.trans (mul_le_mul_left' (hbr p.2.2).2.2.2.2 _)
      refine (add_le_add (add_le_add ha (hw₁ p.2.1)) hb').trans ?_
      have hlog : 0 ≤ Real.log (1 / e) := Real.log_nonneg ((le_div_iff₀ he).2 (by simpa using he₁))
      rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      apply mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [mul_nonneg (sq_nonneg e) hlog]
  · intro F
    let G (t : ℝ) := min 1 (max 0 (F.val t))
    have hG : Monotone G := fun a b hab => min_le_min_left _ (max_le_max_left _ (F.property.1 hab))
    have hG₀ (t : ℝ) : G t ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hEq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : G t = F.val t := by
      simp [G, max_eq_right (F.property.2 t ht).1, min_eq_right (F.property.2 t ht).2]
    let r₀ (t : ℝ) := Real.sqrt (G t)
    let r₂ (t : ℝ) := Real.sqrt (1 - G t)
    obtain ⟨a, ha, ha'⟩ := hcov r₀ (fun _ _ h => Real.sqrt_le_sqrt (hG h)) (fun t =>
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (hG₀ t).2).trans_eq Real.sqrt_one⟩)
    obtain ⟨b, hb, hb'⟩ := hcov G hG hG₀
    obtain ⟨c, hc, hc'⟩ := hcov (fun t => 1 - r₂ t)
      (fun _ _ h => sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left (hG h) 1)) 1)
      (fun t => ⟨sub_nonneg.mpr ((Real.sqrt_le_sqrt (by linarith [(hG₀ t).1])).trans_eq
        Real.sqrt_one), sub_le_self _ (Real.sqrt_nonneg _)⟩)
    let p : T := (a, b, c)
    have hφ : φ (φ.symm p) = p := φ.apply_symm_apply p
    have hbracket (v : Schedule 1) (i : Fin 3) :
        L p (v, i) ≤ Real.sqrt ((LEANH1.density F.val (v, i) + LEANH1.density id (v, i)) / 2) ∧
        Real.sqrt ((LEANH1.density F.val (v, i) + LEANH1.density id (v, i)) / 2) ≤ U p (v, i) := by
      have hr₀ : r₀ (v.val 0) ^ 2 = F.val (v.val 0) := by
        dsimp [r₀]
        rw [Real.sq_sqrt (hG₀ _).1, hEq _ (v.property.2 _)]
      have hr₂ : r₂ (v.val 1) ^ 2 = 1 - F.val (v.val 1) := by
        dsimp [r₂]
        rw [Real.sq_sqrt (sub_nonneg.mpr (hG₀ _).2), hEq _ (v.property.2 _)]
      fin_cases i
      · simpa [L, U, p, mark, LEANH1.density, reduce, occupied, cellMass,
          LEANPRE.midpointRoot, hr₀] using hc₀ a r₀ ha ha' v
      · have ho : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
          occupied_middle v (0 : Fin 1)
        simpa [L, U, p, mark, LEANH1.density, reduce, ho, cellMass,
          LEANPRE.midpointRoot, hEq _ (v.property.2 0), hEq _ (v.property.2 1)] using hc₁ b G hG hb hb' v
      · have ho : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) := occupied_last v
        have hrlo : (fun t => 1 - u c t) ≤ r₂ := fun t => by
          have hh : 1 - r₂ t ≤ u c t := hc' t
          change 1 - u c t ≤ r₂ t
          linarith
        have hrhi : r₂ ≤ (fun t => 1 - l c t) := fun t => by
          have hh : l c t ≤ 1 - r₂ t := hc t
          change r₂ t ≤ 1 - l c t
          linarith
        simpa [L, U, p, mark, LEANH1.density, reduce, ho, cellMass, tailR,
          LEANPRE.midpointRoot, hr₂] using hc₂ c r₂ hrlo hrhi v
    refine ⟨φ.symm p, ?_, ?_⟩
    · rintro ⟨v, i⟩
      simpa only [Function.comp_apply, hφ] using (hbracket v i).1
    · rintro ⟨v, i⟩
      simpa only [Function.comp_apply, hφ] using (hbracket v i).2

#print axioms middle_root_gap_integral
#print axioms compact_middle_root_width
#print axioms middle_mark_bracket
#print axioms compact_visit_integral_le
#print axioms tail_mark_bracket
#print axioms compact_root_brackets

end GW.LEANJ4A
