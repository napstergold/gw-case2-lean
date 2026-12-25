import GW.LEANFULLA.VisitDensity
import GW.LEANFULLB.MixedBand
import GW.LEANFULLB.Supnorm
import GW.LEANFBALL2.Drift

/-! Population moments of the retained comparison score in ESM Lemma S7. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2
open LEANG1 (orderedTriangle)
open private integrable_of_abs_le measurableSet_triangle from GW.LEANFULLA.InformationPairing
open LEANFULLB (densityOn)
open private measurable_middleTag measurable_lastTag from GW.LEANFULLB.MarkedLaw
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private preliminary_geometry measurable_preliminaryPrefix measurable_comparisonLevel
  from GW.LEANFBALL2.Drift

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1
private abbrev V : Measure ℝ := volume.restrict U

/-- The oracle response depends only on the occupied cell. A tail uses
its informative visit, while a middle cell uses at most one endpoint. -/
def mixedMovingOracle (y b : ℝ) (S : Set ℝ) (w : ℝ → ℝ) : Cell → ℝ := by
  classical
  exact Sum.elim (S.indicator fun t => 1 / w t)
    (Sum.elim (fun p => movingOracle y b S w p 1)
      (S.indicator fun t => 1 / (w t - 1)))

theorem measurable_mixedMovingOracle {S : Set ℝ} (hS : MeasurableSet S)
    {w : ℝ → ℝ} (hw : Measurable w) (y b : ℝ) :
    Measurable (mixedMovingOracle y b S w) := by
  have hmid : Measurable (fun p => movingOracle y b S w p 1) := by
    classical
    simp only [movingOracle, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    exact (measurable_const.div ((hw.comp measurable_fst).sub measurable_snd)).ite
      ((measurable_fst hS).inter (measurableSet_le measurable_const measurable_snd))
      ((measurable_const.div ((hw.comp measurable_snd).sub measurable_fst)).ite
        ((measurable_snd hS).inter (measurableSet_le measurable_fst measurable_const))
        measurable_const)
  exact ((measurable_const.div hw).indicator hS).sumElim
    (hmid.sumElim ((measurable_const.div (hw.sub measurable_const)).indicator hS))

theorem abs_mixedMovingOracle_le {y b : ℝ} (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} {w : ℝ → ℝ} (hw : ∀ t ∈ S, |w t-y| ≤ b/2) (c : Cell) :
    |mixedMovingOracle y b S w c| ≤ 2/b := by
  classical
  rcases c with t | p | t
  · simpa [mixedMovingOracle, movingOracle, indicator_apply] using
      abs_movingOracle_le hb hy₀ hy₁ hw (t,t) 0
  · exact abs_movingOracle_le hb hy₀ hy₁ hw p 1
  · simpa [mixedMovingOracle, movingOracle, indicator_apply] using
      abs_movingOracle_le hb hy₀ hy₁ hw (t,t) 2

set_option maxHeartbeats 600000 in
/-- Integrate any bounded cell statistic against the three separate
marked intensities, with the true probability of each mark. -/
theorem mixed_marked_integral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {g : Cell → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ c, |g c| ≤ B) :
    (∫ c, g c ∂cellLaw μ) =
      (∫ t in U, (s₀ t*t) * g (.inl t)) +
      (∫ p in T, (J p*(p.2-p.1)) * g (.inr (.inl p))) +
      (∫ t in U, (s₁ t*(1-t)) * g (.inr (.inr t))) := by
  let P₀ := densityOn U (fun t => s₀ t*t)
  let P₁ := (volume.restrict T).withDensity (fun p => ENNReal.ofReal (J p*(p.2-p.1)))
  let P₂ := densityOn U (fun t => s₁ t*(1-t))
  let ν₀ := P₀.map (Sum.inl : ℝ → Cell)
  let ν₁ := P₁.map (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell))
  let ν₂ := P₂.map (fun t : ℝ => (Sum.inr (Sum.inr t) : Cell))
  have hP : cellLaw μ = ν₀ + ν₁ + ν₂ := by
    rw [cellLaw, withDensity_eq_occupied, LEANFULLB.mixed_marked_law hμ]
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  have hi : Integrable g (cellLaw μ) := integrable_of_abs_le hg (ae_of_all _ hB)
  have hi₀ : Integrable g ν₀ :=
    hi.mono_measure (by rw [hP]; exact Measure.le_add_right (Measure.le_add_right le_rfl))
  have hi₁ : Integrable g ν₁ :=
    hi.mono_measure (by rw [hP]; exact Measure.le_add_right (Measure.le_add_left le_rfl))
  have hi₂ : Integrable g ν₂ := hi.mono_measure (by rw [hP]; exact Measure.le_add_left le_rfl)
  obtain ⟨_, hs₀, hs₁, h₀, h₁, hJ, hJP, _, _, _, _⟩ := hμ
  have hUT : U ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
  have hTT : T ⊆ closedTriangle 0 1 := fun _ hp => ⟨hUT hp.1, hUT hp.2.1, hp.2.2.le⟩
  have hd {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
      (ρ : Measure X) {A : Set X} (hA : MeasurableSet A) {D : X → ℝ}
      (hD : ContinuousOn D A) (hpos : ∀ x ∈ A, 0 ≤ D x) (f : X → ℝ) :
      (∫ x, f x ∂(ρ.restrict A).withDensity (fun x => ENNReal.ofReal (D x))) =
        ∫ x in A, D x * f x ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hD.aemeasurable hA).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := ρ) hA] with x hx
    rw [ENNReal.toReal_ofReal (hpos x hx), smul_eq_mul]
  rw [hP, integral_add_measure (hi₀.add_measure hi₁) hi₂, integral_add_measure hi₀ hi₁]
  unfold ν₀ ν₁ ν₂
  rw [integral_map measurable_inl.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_middleTag.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_lastTag.aemeasurable hg.aestronglyMeasurable]
  have e₀ : (∫ t, g (.inl t) ∂P₀) = ∫ t in U, (s₀ t*t) * g (.inl t) := by
    exact hd (X := ℝ) (A := U) (D := fun t => s₀ t*t) volume measurableSet_Ioo
      ((hs₀.continuousOn.mono hUT).mul continuous_id.continuousOn)
      (fun t ht => mul_nonneg (h₀ t (hUT ht)) ht.1.le) _
  have e₁ : (∫ p, g (.inr (.inl p)) ∂P₁) =
      ∫ p in T, (J p*(p.2-p.1)) * g (.inr (.inl p)) := by
    exact hd (X := ℝ × ℝ) (A := T) (D := fun p => J p*(p.2-p.1)) volume measurableSet_triangle
      ((hJ.continuousOn.mono hTT).mul (continuous_snd.sub continuous_fst).continuousOn)
      (fun p hp => mul_nonneg (hJP p (hTT hp)) (sub_nonneg.mpr hp.2.2.le)) _
  have e₂ : (∫ t, g (.inr (.inr t)) ∂P₂) = ∫ t in U, (s₁ t*(1-t)) * g (.inr (.inr t)) := by
    exact hd (X := ℝ) (A := U) (D := fun t => s₁ t*(1-t)) volume measurableSet_Ioo
      ((hs₁.continuousOn.mono hUT).mul (continuous_const.sub continuous_id).continuousOn)
      (fun t ht => mul_nonneg (h₁ t (hUT ht)) (sub_nonneg.mpr ht.2.le)) _
  rw [e₀, e₁, e₂]

#print axioms measurable_mixedMovingOracle
#print axioms abs_mixedMovingOracle_le
#print axioms mixed_marked_integral

private def oracleLowerDensity (J : ℝ × ℝ → ℝ) (y b : ℝ) (w : ℝ → ℝ)
    (k : ℕ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact (T ∩ {p : ℝ × ℝ | y+b ≤ p.2}).indicator
    (fun p => J p * (p.2-p.1) * (1/(w p.1-p.2))^(k+1)) p

private def oracleUpperDensity (J : ℝ × ℝ → ℝ) (y b : ℝ) (w : ℝ → ℝ)
    (k : ℕ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact (T ∩ {p : ℝ × ℝ | p.1 ≤ y-b}).indicator
    (fun p => J p * (p.2-p.1) * (1/(w p.2-p.1))^(k+1)) p

/-- At a fixed informative visit, integrate the retained middle mark over
its distant partner and add the two actual tail contributions. -/
def mixedOracleMomentDensity (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (y b : ℝ) (w : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (s₀ t*t)*(1/w t)^(k+1) + (∫ v, oracleLowerDensity J y b w k (t,v) ∂V) +
    (∫ v, oracleUpperDensity J y b w k (v,t) ∂V) + (s₁ t*(1-t))*(1/(w t-1))^(k+1)

set_option maxHeartbeats 800000 in
/-- An exact row formula for positive integer moments of the mixed
oracle. Using the first or second moment requires the same geometry. -/
theorem mixed_retained_moment {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y b : ℝ}
    (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} (hS : MeasurableSet S) (hSU : S ⊆ U) (ht : ∀ t ∈ S, |t-y| ≤ b/2)
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ S, |w t-y| ≤ b/2)
    (k : ℕ) :
    ((∫ c, mixedMovingOracle y b S w c ^ (k+1) ∂cellLaw μ) =
      ∫ t in S, mixedOracleMomentDensity s₀ s₁ J y b w k t) ∧
      IntegrableOn (mixedOracleMomentDensity s₀ s₁ J y b w k) S := by
  classical
  let A := {p : ℝ × ℝ | p.1 ∈ S}
  let B := {p : ℝ × ℝ | p.2 ∈ S}
  let L := oracleLowerDensity J y b w k
  let R := oracleUpperDensity J y b w k
  let f₀ (t : ℝ) := (s₀ t*t)*(1/w t)^(k+1)
  let f₁ (t : ℝ) := (s₁ t*(1-t))*(1/(w t-1))^(k+1)
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hA : MeasurableSet A := measurable_fst hS
  have hB : MeasurableSet B := measurable_snd hS
  have hdata := hμ
  obtain ⟨_, hs₀, hs₁, h₀, h₁, hJ, hJP, _, _, _, _⟩ := hdata
  have hTU : T ⊆ U ×ˢ U := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hTI : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  obtain ⟨C, hC, hC₀, hC₁, hCJ⟩ := mixed_density_caps hμ
  have h₀b (t : ℝ) (ht : t ∈ U) : |s₀ t| ≤ C := by
    rw [abs_of_nonneg (h₀ t (Ioo_subset_Icc_self ht))]
    exact hC₀ t ht
  have h₁b (t : ℝ) (ht : t ∈ U) : |s₁ t| ≤ C := by
    rw [abs_of_nonneg (h₁ t (Ioo_subset_Icc_self ht))]
    exact hC₁ t ht
  have hcut : Measurable (T.indicator J) := by
    rw [← piecewise_eq_indicator]
    exact (hJ.continuousOn.mono hTI).measurable_piecewise continuousOn_const measurableSet_triangle
  have hLm : Measurable L := by
    have he : L = {p : ℝ × ℝ | y+b ≤ p.2}.indicator
        (fun p => T.indicator J p * (p.2-p.1) * (1/(w p.1-p.2))^(k+1)) := by
      funext p
      by_cases hp : p ∈ T <;> by_cases hv : y+b ≤ p.2 <;>
        simp [L, oracleLowerDensity, hp, hv]
    rw [he]
    exact ((hcut.mul (measurable_snd.sub measurable_fst)).mul
      ((measurable_const.div ((hw.comp measurable_fst).sub measurable_snd)).pow_const _)).indicator
      (measurableSet_le measurable_const measurable_snd)
  have hRm : Measurable R := by
    have he : R = {p : ℝ × ℝ | p.1 ≤ y-b}.indicator
        (fun p => T.indicator J p * (p.2-p.1) * (1/(w p.2-p.1))^(k+1)) := by
      funext p
      by_cases hp : p ∈ T <;> by_cases hv : p.1 ≤ y-b <;>
        simp [R, oracleUpperDensity, hp, hv]
    rw [he]
    exact ((hcut.mul (measurable_snd.sub measurable_fst)).mul
      ((measurable_const.div ((hw.comp measurable_snd).sub measurable_fst)).pow_const _)).indicator
      (measurableSet_le measurable_fst measurable_const)
  have hbnd (t v : ℝ) (htS : t ∈ S) (hv : b ≤ |v-y|) :
      |(1/(w t-v))^(k+1)| ≤ (2/b)^(k+1) := by
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [mul_one] using
      LEANG4.scaled_score_le (r := 1) zero_le_one hb hv (hwS t htS)
  have hJgap (p : ℝ × ℝ) (hp : p ∈ T) : |J p*(p.2-p.1)| ≤ C := by
    rw [abs_mul, abs_of_nonneg (hJP p (hTI hp)), abs_of_pos (sub_pos.mpr hp.2.2)]
    exact (mul_le_mul_of_nonneg_right (hCJ p hp) (sub_nonneg.mpr hp.2.2.le)).trans
      (mul_le_of_le_one_right hC (by linarith [hp.1.1, hp.2.1.2]))
  have hLi : Integrable (A.indicator L) (V.prod V) := by
    apply integrable_of_abs_le (hLm.indicator hA) (M := C*(2/b)^(k+1))
    exact ae_of_all _ fun p => by
      by_cases ha : p ∈ A
      · rw [indicator_of_mem ha]
        by_cases hp : p ∈ T ∩ {p : ℝ × ℝ | y+b ≤ p.2}
        · rw [show L p = _ from indicator_of_mem hp _, abs_mul]
          exact mul_le_mul (hJgap p hp.1) (hbnd _ _ ha (le_abs.mpr (Or.inl (by linarith [show y+b ≤ p.2 from hp.2]))))
            (abs_nonneg _) hC
        · simp [L, oracleLowerDensity, hp, mul_nonneg hC (by positivity : 0 ≤ (2/b)^(k+1))]
      · simp [ha, mul_nonneg hC (by positivity : 0 ≤ (2/b)^(k+1))]
  have hRi : Integrable (B.indicator R) (V.prod V) := by
    apply integrable_of_abs_le (hRm.indicator hB) (M := C*(2/b)^(k+1))
    exact ae_of_all _ fun p => by
      by_cases ha : p ∈ B
      · rw [indicator_of_mem ha]
        by_cases hp : p ∈ T ∩ {p : ℝ × ℝ | p.1 ≤ y-b}
        · rw [show R p = _ from indicator_of_mem hp _, abs_mul]
          exact mul_le_mul (hJgap p hp.1) (hbnd _ _ ha (le_abs.mpr (Or.inr (by linarith [show p.1 ≤ y-b from hp.2]))))
            (abs_nonneg _) hC
        · simp [R, oracleUpperDensity, hp, mul_nonneg hC (by positivity : 0 ≤ (2/b)^(k+1))]
      · simp [ha, mul_nonneg hC (by positivity : 0 ≤ (2/b)^(k+1))]
  have hV : V.restrict S = volume.restrict S := by
    rw [show V = volume.restrict U from rfl, Measure.restrict_restrict hS, inter_eq_left.mpr hSU]
  have hm {g : ℝ → ℝ} (hi : Integrable (S.indicator g) V) :
      IntegrableOn g S := by
    rw [integrable_indicator_iff hS] at hi
    rwa [IntegrableOn, hV] at hi
  have hFI : IntegrableOn (fun t => ∫ v, L (t,v) ∂V) S := by
    apply hm
    apply hLi.integral_prod_left.congr
    exact ae_of_all _ fun t => by
      by_cases htS : t ∈ S <;> simp [A, indicator_apply, htS]
  have hSI : IntegrableOn (fun t => ∫ v, R (v,t) ∂V) S := by
    apply hm
    apply hRi.integral_prod_right.congr
    exact ae_of_all _ fun t => by
      by_cases htS : t ∈ S <;> simp [B, indicator_apply, htS]
  have htail {s z : ℝ → ℝ} {v : ℝ} (hs : ContinuousOn s U) (hz : Continuous z)
      (hB : ∀ t ∈ U, |s t| ≤ C) (hzB : ∀ t ∈ U, |z t| ≤ 1) (hv : b ≤ |v-y|) :
      IntegrableOn (fun t => s t*z t*(1/(w t-v))^(k+1)) S := by
    letI : IsFiniteMeasure (volume.restrict S) := by
      rw [← hV]
      infer_instance
    have hh : AEMeasurable s (volume.restrict S) := (hs.mono hSU).aemeasurable hS
    apply (integrable_const (C*(2/b)^(k+1))).mono'
      ((hh.mul hz.measurable.aemeasurable).mul
        ((measurable_const.div (hw.sub measurable_const)).pow_const _).aemeasurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) hS] with t hts
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right (hB t (hSU hts)) (abs_nonneg _)).trans
      (mul_le_of_le_one_right hC (hzB t (hSU hts)))) (hbnd t v hts hv) (abs_nonneg _) hC
  have hf₀ : IntegrableOn f₀ S := by
    simpa [f₀] using htail (v := 0) (z := id) (hs₀.continuousOn.mono Ioo_subset_Icc_self)
      continuous_id h₀b
      (fun t ht => abs_le.mpr ⟨by change -1 ≤ t; linarith [ht.1], ht.2.le⟩) (le_abs.mpr (Or.inr (by linarith)))
  have hf₁ : IntegrableOn f₁ S :=
    htail (v := 1) (hs₁.continuousOn.mono Ioo_subset_Icc_self)
      (continuous_const.sub continuous_id) h₁b
      (fun t ht => abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩) (le_abs.mpr (Or.inl hy₁))
  have hProd : (V.prod V).restrict T = (volume : Measure (ℝ × ℝ)).restrict T := by
    rw [show V = volume.restrict U from rfl, Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.restrict_restrict measurableSet_triangle, inter_eq_left.mpr hTU]
  have hmiddle :
      (∫ p in T, (J p*(p.2-p.1)) * (mixedMovingOracle y b S w (.inr (.inl p)))^(k+1)) =
        (∫ t in S, ∫ v, L (t,v) ∂V) + ∫ t in S, ∫ v, R (v,t) ∂V := by
    rw [← hProd, ← integral_indicator measurableSet_triangle]
    calc
      _ = ∫ p, A.indicator L p + B.indicator R p ∂V.prod V := by
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ T
        · by_cases ha : p.1 ∈ S ∧ y+b ≤ p.2
          · have hnd : p.2 ∉ S := fun hd => by linarith [(abs_le.mp (ht _ hd)).2, ha.2]
            simp [mixedMovingOracle, movingOracle, indicator_apply, L, R, oracleLowerDensity,
              oracleUpperDensity, A, B, hp, ha, ha.1, ha.2, hnd]
          · by_cases hd : p.2 ∈ S ∧ p.1 ≤ y-b
            · have hna : p.1 ∉ S := fun hs => by linarith [(abs_le.mp (ht _ hs)).1, hd.2]
              simp [mixedMovingOracle, movingOracle, indicator_apply, L, R, oracleLowerDensity,
                oracleUpperDensity, A, B, hp, ha, hd, hd.1, hd.2, hna]
            · have hzL : A.indicator L p = 0 := by
                by_cases hs : p.1 ∈ S
                · have hn : ¬ y+b ≤ p.2 := fun h => ha ⟨hs,h⟩
                  simp [A, L, oracleLowerDensity, hs, hn]
                · simp [A, hs]
              have hzR : B.indicator R p = 0 := by
                by_cases hs : p.2 ∈ S
                · have hn : ¬ p.1 ≤ y-b := fun h => hd ⟨hs,h⟩
                  simp [B, R, oracleUpperDensity, hs, hn]
                · simp [B, hs]
              simp [mixedMovingOracle, movingOracle, hp, ha, hd, hzL, hzR]
        · simp [indicator_apply, hp, L, R, oracleLowerDensity, oracleUpperDensity]
      _ = _ := by
        rw [integral_add hLi hRi, integral_prod _ hLi, integral_prod_symm _ hRi, ← hV,
          ← integral_indicator hS, ← integral_indicator hS]
        congr 1 <;> apply integral_congr_ae <;> filter_upwards with t <;>
          by_cases hits : t ∈ S <;> simp [indicator_apply, A, B, hits]
  have hleft : (∫ t in U, (s₀ t*t) * (mixedMovingOracle y b S w (.inl t))^(k+1)) = ∫ t in S, f₀ t := by
    rw [← hV, ← integral_indicator hS]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases hh : t ∈ S <;> simp [mixedMovingOracle, f₀, hh]
  have hright : (∫ t in U, (s₁ t*(1-t)) * (mixedMovingOracle y b S w (.inr (.inr t)))^(k+1)) =
      ∫ t in S, f₁ t := by
    rw [← hV, ← integral_indicator hS]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases hh : t ∈ S <;> simp [mixedMovingOracle, f₁, hh]
  refine ⟨?_, ((hf₀.add hFI).add hSI).add hf₁⟩
  have hpow (c : Cell) : |mixedMovingOracle y b S w c ^ (k+1)| ≤ (2/b)^(k+1) := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mixedMovingOracle_le hb hy₀ hy₁ hwS c) _
  rw [mixed_marked_integral hμ ((measurable_mixedMovingOracle hS hw y b).pow_const (k+1))
    hpow, hleft, hmiddle, hright]
  change _ = ∫ t in S, f₀ t + (∫ v, L (t,v) ∂V) + (∫ v, R (v,t) ∂V) + f₁ t
  have hsum₁ := integral_add hf₀ hFI
  have hsum₂ := integral_add (hf₀.add hFI) hSI
  have hsum₃ := integral_add ((hf₀.add hFI).add hSI) hf₁
  simp only [Pi.add_apply] at hsum₂ hsum₃
  rw [hsum₃, hsum₂, hsum₁]
  ring

/-- The retained comparison has the integrated mixed first moment, with
its moving trial level and the same prefix endpoints as the finite switch. -/
theorem mixed_retained_trial_mean {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y Δ b c : ℝ}
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) :
    let S := preliminaryPrefix y Δ c
    let w := comparisonLevel y Δ
    (∫ o, mixedMovingOracle y b S w o ∂cellLaw μ) =
      ∫ t in S, mixedOracleMomentDensity s₀ s₁ J y b w 0 t := by
  have hgeom (t : ℝ) (ht : t ∈ preliminaryPrefix y Δ c) :=
    preliminary_geometry hΔ hb ht
  have hsub : preliminaryPrefix y Δ c ⊆ U := by
    intro t ht
    have h := abs_le.mp (hgeom t ht).1
    exact ⟨by linarith, by linarith⟩
  simpa only [zero_add, pow_one] using (mixed_retained_moment hμ (by linarith) hy₀ hy₁
    (measurable_preliminaryPrefix y Δ c) hsub (fun t ht => (hgeom t ht).1)
    (measurable_comparisonLevel y Δ) (fun t ht => (hgeom t ht).2.1) 0).1

#print axioms mixed_retained_moment
#print axioms mixed_retained_trial_mean

/-- Every included visit occurs once at each sign before truncation. The
cell probability cancels its reciprocal, so visit balance applies to
arbitrary bounded measurable tests, including prefix indicators. -/
theorem mixed_full_oracle_mean_zero (μ : Design) [IsFiniteMeasure (cellBase μ)]
    {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ t, |g t| ≤ K) :
    (∫ c, LEANFULLB.cellSlope g c / cellMass id c ∂cellLaw μ) = 0 := by
  classical
  let f := LEANFULLB.cellSlope g
  have hm : Measurable f :=
    hg.sumElim (((hg.comp measurable_snd).sub (hg.comp measurable_fst)).sumElim hg.neg)
  have hb (c : Cell) : |f c| ≤ 2*K := by
    have hK₀ := (abs_nonneg _).trans (hK 0)
    rcases c with t | p | t
    · exact (hK t).trans (by linarith)
    · exact (abs_sub (g p.2) (g p.1)).trans (by linarith [hK p.1, hK p.2])
    · simpa only [f, LEANFULLB.cellSlope, abs_neg] using (hK t).trans (show K ≤ 2*K by linarith)
  have hf : Integrable f (cellBase μ) := integrable_of_abs_le hm (ae_of_all _ hb)
  have hcancel :
      (∫ c, f c / cellMass id c ∂cellLaw μ) = ∫ c, f c ∂cellBase μ := by
    rw [cellLaw, withDensity_eq_occupied,
      integral_withDensity_eq_integral_toReal_smul (measurable_cellMass measurable_id).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_legalCells μ] with c hc
    have hpos : 0 < cellMass id c := by
      have hd := density_id_pos c
      rwa [density, piecewise_eq_of_mem _ _ _ hc] at hd
    rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  change (∫ c, f c / cellMass id c ∂cellLaw μ) = _
  rw [hcancel]
  let ν₀ := (firstMeasure μ).map (Sum.inl : ℝ → Cell)
  let ν₁ := (adjacentMeasure μ).map (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell))
  let ν₂ := (lastMeasure μ).map (fun t : ℝ => (Sum.inr (Sum.inr t) : Cell))
  have hs : cellBase μ = ν₀ + ν₁ + ν₂ := cellBase_split μ
  have hν₀ : ν₀ ≤ cellBase μ := by rw [hs]; exact Measure.le_add_right (Measure.le_add_right le_rfl)
  have hν₁ : ν₁ ≤ cellBase μ := by rw [hs]; exact Measure.le_add_right (Measure.le_add_left le_rfl)
  have hν₂ : ν₂ ≤ cellBase μ := by rw [hs]; exact Measure.le_add_left le_rfl
  have hf₀ : Integrable f ν₀ := hf.mono_measure hν₀
  have hf₁ : Integrable f ν₁ := hf.mono_measure hν₁
  have hf₂ : Integrable f ν₂ := hf.mono_measure hν₂
  letI : IsFiniteMeasure (firstMeasure μ) := ⟨by
    have h := (hν₀ univ).trans_lt (measure_lt_top (cellBase μ) univ)
    unfold ν₀ at h
    rwa [Measure.map_apply measurable_inl MeasurableSet.univ, preimage_univ] at h⟩
  letI : IsFiniteMeasure (adjacentMeasure μ) := ⟨by
    have h := (hν₁ univ).trans_lt (measure_lt_top (cellBase μ) univ)
    unfold ν₁ at h
    rwa [Measure.map_apply measurable_middleTag MeasurableSet.univ, preimage_univ] at h⟩
  letI : IsFiniteMeasure (lastMeasure μ) := ⟨by
    have h := (hν₂ univ).trans_lt (measure_lt_top (cellBase μ) univ)
    unfold ν₂ at h
    rwa [Measure.map_apply measurable_lastTag MeasurableSet.univ, preimage_univ] at h⟩
  have hi₀ : Integrable g (firstMeasure μ) := integrable_of_abs_le hg (ae_of_all _ hK)
  have hi₁ : Integrable g ((adjacentMeasure μ).map Prod.fst) :=
    integrable_of_abs_le hg (ae_of_all _ hK)
  have hi₂ : Integrable g ((adjacentMeasure μ).map Prod.snd) :=
    integrable_of_abs_le hg (ae_of_all _ hK)
  have hi₃ : Integrable g (lastMeasure μ) := integrable_of_abs_le hg (ae_of_all _ hK)
  have hd := congrArg (fun ν : Measure ℝ => ∫ t, g t ∂ν) ((LEANMIX.visit_balance μ).1.trans (LEANMIX.visit_balance μ).2.symm)
  dsimp only at hd
  rw [integral_add_measure hi₀ hi₂, integral_add_measure hi₃ hi₁] at hd
  rw [hs, integral_add_measure (hf₀.add_measure hf₁) hf₂, integral_add_measure hf₀ hf₁]
  unfold ν₀ ν₁ ν₂
  rw [integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_middleTag.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_lastTag.aemeasurable hm.aestronglyMeasurable]
  change ((∫ t, g t ∂firstMeasure μ) +
    ∫ p, (g p.2 - g p.1) ∂adjacentMeasure μ) + (∫ t, -g t ∂lastMeasure μ) = _
  have hp :
      (∫ p, (g p.2 - g p.1) ∂adjacentMeasure μ) =
        (∫ t, g t ∂(adjacentMeasure μ).map Prod.snd) -
          (∫ t, g t ∂(adjacentMeasure μ).map Prod.fst) := by
    rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
    exact integral_sub
      (show Integrable (fun p : ℝ × ℝ => g p.2) (adjacentMeasure μ) from
        integrable_of_abs_le (hg.comp measurable_snd) (ae_of_all _ fun p => hK p.2))
      (show Integrable (fun p : ℝ × ℝ => g p.1) (adjacentMeasure μ) from
        integrable_of_abs_le (hg.comp measurable_fst) (ae_of_all _ fun p => hK p.1))
  rw [hp, integral_neg]
  linarith only [hd]

#print axioms mixed_full_oracle_mean_zero

/-- In a retained middle mark, one true gap cancels from the difference
of reciprocals. The two orientations have the same positive secant
coefficient when the trial level is below the true local level. -/
theorem mixed_oracle_gap_secant {t w v : ℝ} (ht : t ≠ v) (hw : w ≠ v)
    (hs : 0 < (t-v)*(w-v)) :
    |t-v| * (1/(w-v) - 1/(t-v)) = (t-w)/|w-v| := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hwt : w-v < 0 := by
      rcases mul_pos_iff.mp hs with h' | h'
      · linarith [h'.1]
      · exact h'.2
    rw [abs_of_neg (sub_neg.mpr h), abs_of_neg hwt, div_neg]
    field_simp [sub_ne_zero.mpr ht, sub_ne_zero.mpr hw]
    ring
  · have hwt : 0 < w-v := by
      rcases mul_pos_iff.mp hs with h' | h'
      · exact h'.2
      · linarith [h'.1]
    rw [abs_of_pos (sub_pos.mpr h), abs_of_pos hwt]
    field_simp [sub_ne_zero.mpr ht, sub_ne_zero.mpr hw]
    ring

/-- The two tail coefficients in the secant use the first and last
intensities individually. -/
theorem mixed_oracle_tail_secant {t w s₀ s₁ : ℝ} (hw : w ∈ U) :
    (s₀*t)*(1/w) + (s₁*(1-t))*(1/(w-1)) - (s₀-s₁) =
      (t-w)*(s₀/w + s₁/(1-w)) := by
  have hw₀ : w ≠ 0 := hw.1.ne'
  have hw₁ : w - 1 ≠ 0 := sub_ne_zero.mpr hw.2.ne
  have hw₂ : 1 - w ≠ 0 := sub_ne_zero.mpr hw.2.ne'
  field_simp [hw₀, hw₁, hw₂]
  ring

#print axioms mixed_oracle_gap_secant
#print axioms mixed_oracle_tail_secant

/-- At the true level, the mixed tail flux cancels the untruncated pair
flux. The remaining two omission integrals are the same as in the
two-visit calculation, so the cutoff bias is of order its radius. -/
theorem mixed_retained_true_level_bias {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y b t : ℝ} (hb : 0 ≤ b)
    (ht : t ∈ U) (hnear : t ∈ Ioo (y-b) (y+b)) {K : ℝ}
    (hK : ∀ p ∈ T, |J p| ≤ K) :
    |mixedOracleMomentDensity s₀ s₁ J y b id 0 t| ≤ 4*K*b := by
  classical
  let A (v : ℝ) := T.indicator J (t,v)
  let B (v : ℝ) := T.indicator J (v,t)
  let L (v : ℝ) := oracleLowerDensity J y b id 0 (t,v)
  let R (v : ℝ) := oracleUpperDensity J y b id 0 (v,t)
  obtain ⟨_, hc₀, hc₁, hs₀, hs₁, hJ, hJP, hfirst, hlast, hpair, _⟩ := hμ
  have hTsub : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hflow := (mixed_visit_density μ hfirst hlast hpair hc₀.continuousOn hc₁.continuousOn
    hJ.continuousOn hs₀ hs₁ hJP).1 (Ioo_subset_Icc_self ht)
  change s₀ t + LEANANC.lowerMass (LEANQR.symmetricRow J) t =
    s₁ t + LEANANC.upperMass (LEANQR.symmetricRow J) t at hflow
  have hM : Measurable (T.indicator J) := by
    rw [← piecewise_eq_indicator]
    exact (hJ.continuousOn.mono hTsub).measurable_piecewise continuousOn_const measurableSet_triangle
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans
    (hK (1/4,3/4) (by norm_num [orderedTriangle, mem_Ioo]))
  have hbound (p : ℝ × ℝ) : |T.indicator J p| ≤ K := by
    by_cases hp : p ∈ T <;> simp [hp, hK, hK₀]
  have hL (v : ℝ) : L v = if y+b ≤ v then -A v else 0 := by
    by_cases hp : (t,v) ∈ T <;> by_cases h : y+b ≤ v
    · simp [L, A, oracleLowerDensity, hp, h]
      field_simp [sub_ne_zero.mpr hp.2.2.ne]
      ring
    · simp [L, A, oracleLowerDensity, hp, h]
    · simp [L, A, oracleLowerDensity, hp, h]
    · simp [L, A, oracleLowerDensity, hp, h]
  have hR (v : ℝ) : R v = if v ≤ y-b then B v else 0 := by
    by_cases hp : (v,t) ∈ T <;> by_cases h : v ≤ y-b
    · have hgap : t-v ≠ 0 := sub_ne_zero.mpr hp.2.2.ne'
      simp [R, B, oracleUpperDensity, hp, h, mul_assoc, mul_inv_cancel₀ hgap]
    · simp [R, B, oracleUpperDensity, hp, h]
    · simp [R, B, oracleUpperDensity, hp, h]
    · simp [R, B, oracleUpperDensity, hp, h]
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hAm : Measurable A := hM.comp (measurable_const.prodMk measurable_id)
  have hBm : Measurable B := hM.comp (measurable_id.prodMk measurable_const)
  have hAi : Integrable A V := integrable_of_abs_le hAm (ae_of_all _ fun v => hbound (t,v))
  have hBi : Integrable B V := integrable_of_abs_le hBm (ae_of_all _ fun v => hbound (v,t))
  have hLi : Integrable L V := by
    apply integrable_of_abs_le (f := L) (M := K)
    · rw [show L = _ from funext hL]
      exact hAm.neg.ite (measurableSet_le measurable_const measurable_id) measurable_const
    · exact ae_of_all _ fun v => by rw [hL]; split <;> simp [A, hbound, hK₀]
  have hRi : Integrable R V := by
    apply integrable_of_abs_le (f := R) (M := K)
    · rw [show R = _ from funext hR]
      exact hBm.ite (measurableSet_le measurable_id measurable_const) measurable_const
    · exact ae_of_all _ fun v => by rw [hR]; split <;> simp [B, hbound, hK₀]
  have hA : (∫ v, A v ∂V) = LEANANC.upperMass (LEANQR.symmetricRow J) t := by
    unfold LEANANC.upperMass
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with v hv
    by_cases h : t < v
    · simp [A, show (t,v) ∈ T from ⟨ht,hv,h⟩, h, LEANQR.symmetricRow,
        min_eq_left h.le, max_eq_right h.le]
    · simp [A, show (t,v) ∉ T from fun hp => h hp.2.2, h]
  have hB : (∫ v, B v ∂V) = LEANANC.lowerMass (LEANQR.symmetricRow J) t := by
    unfold LEANANC.lowerMass
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with v hv
    by_cases h : v < t
    · simp [B, show (v,t) ∈ T from ⟨hv,ht,h⟩, h, LEANQR.symmetricRow,
        min_eq_right h.le, max_eq_left h.le]
    · simp [B, show (v,t) ∉ T from fun hp => h hp.2.2, h]
  have hlow (v : ℝ) :
      T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * LEANH2.lowerKernel id y b 1 t p) (t,v)
        = A v + L v := by
    rw [hL]
    by_cases hp : (t,v) ∈ T
    · rw [indicator_of_mem hp, (LEANH2.true_level_kernels hp).1, Real.coe_toNNReal _]
      · by_cases hh : y+b ≤ v <;> simp [hh, A, hp]
      · exact hJP _ (hTsub hp)
    · simp [hp, A]
  have hupp (v : ℝ) :
      T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * LEANH2.upperKernel id y b 1 t p) (v,t)
        = -B v + R v := by
    rw [hR]
    by_cases hp : (v,t) ∈ T
    · rw [indicator_of_mem hp, (LEANH2.true_level_kernels hp).2, Real.coe_toNNReal _]
      · by_cases hh : v ≤ y-b <;> simp [hh, B, hp]
      · exact hJP _ (hTsub hp)
    · simp [hp, B]
  have hbiased := LEANH2.true_level_density_bias hK (r := 1) zero_le_one hb hnear
  dsimp only at hbiased
  simp_rw [hlow, hupp] at hbiased
  have hright := integral_add hBi.neg hRi
  simp only [Pi.neg_apply] at hright
  rw [integral_add hAi hLi, hright, integral_neg, hA, hB, mul_one] at hbiased
  have ht₀ : t ≠ 0 := ht.1.ne'
  have ht₁ : t-1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
  have htail₀ : s₀ t * t * (1/t) = s₀ t := by field_simp [ht₀]
  have htail₁ : s₁ t * (1-t) * (1/(t-1)) = -s₁ t := by
    field_simp [ht₁]
    ring
  unfold mixedOracleMomentDensity
  simp only [id_eq, zero_add, pow_one]
  rw [htail₀, htail₁]
  change |s₀ t + (∫ v, L v ∂V) + (∫ v, R v ∂V) + -s₁ t| ≤ _
  have he : s₀ t + (∫ v, L v ∂V) + (∫ v, R v ∂V) + -s₁ t =
    (LEANANC.upperMass (LEANQR.symmetricRow J) t + ∫ v, L v ∂V) +
      (-LEANANC.lowerMass (LEANQR.symmetricRow J) t + ∫ v, R v ∂V) := by linear_combination hflow
  rw [he]
  exact hbiased

#print axioms mixed_retained_true_level_bias


open LEANG1 (reduce visitPair)

private theorem mixedMovingOracle_reduce (y b : ℝ) (S : Set ℝ) (w : ℝ → ℝ)
    (o : LEANG1.Observation) :
    mixedMovingOracle y b S w (reduce o) = movingOracle y b S w (visitPair o.1) o.2 := by
  classical
  obtain ⟨s,j⟩ := o
  fin_cases j
  · change mixedMovingOracle y b S w (reduce (s, (0 : Fin 3))) =
      movingOracle y b S w (visitPair s) 0
    rw [show reduce (s,(0 : Fin 3)) = .inl (s.val 0) from occupied_zero s]
    simp [mixedMovingOracle, movingOracle, visitPair, indicator_apply]
  · change mixedMovingOracle y b S w (reduce (s, (1 : Fin 3))) =
      movingOracle y b S w (visitPair s) 1
    rw [show reduce (s,(1 : Fin 3)) = .inr (.inl (s.val 0,s.val 1)) from occupied_middle s 0]
    rfl
  · change mixedMovingOracle y b S w (reduce (s, (2 : Fin 3))) =
      movingOracle y b S w (visitPair s) 2
    rw [show reduce (s,(2 : Fin 3)) = .inr (.inr (s.val 1)) from occupied_last s]
    simp [mixedMovingOracle, movingOracle, visitPair, indicator_apply]

/-- A two-visit representative evaluates the same retained prefix as its
underlying mixed sample, including when a visit is at the right cut. -/
theorem mixed_retained_prefix_eq {n : ℕ} {row : CellSample n}
    {s : LEANG1.Sample n} (hs : reduce ∘ s = row) {y Δ b c : ℝ}
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) :
    retainedPrefixScore s id y Δ b c =
      ∑ i, mixedMovingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ) (row i) := by
  rw [retainedPrefixScore_id s hΔ hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hs]
  exact (mixedMovingOracle_reduce _ _ _ _ (s i)).symm

#print axioms mixed_retained_prefix_eq

end GW.LEANFULLA
