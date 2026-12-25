import GW.LEANFULLA.RetainedMark
import GW.LEANFULLA.OracleVariance
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Weighted second moments for the damping penalty. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL
open LEANG1 (orderedTriangle)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

open Classical in
/-- Restricting a retained score to a subset only filters its
informative coordinate. -/
theorem mixed_retained_mark_restrict {S A : Set ℝ} {y b : ℝ}
    (hS : S ⊆ Iio (y+b)) (w : ℝ → ℝ) (c : Cell) :
    mixedMovingOracle y b (S ∩ A) w c =
      if mixedRetainedCoordinate y b S c ∈ A then mixedMovingOracle y b S w c else 0 := by
  classical
  rcases c with v | p | v
  · by_cases hv : v ∈ S <;> by_cases ht : v ∈ A <;>
      simp [mixedMovingOracle, mixedRetainedCoordinate, hv, ht]
  · by_cases hp : p.1 ∈ S ∧ y+b ≤ p.2
    · have hremote : p.2 ∉ S := fun hm => (not_lt_of_ge hp.2) (hS hm)
      by_cases ht : p.1 ∈ A <;>
        simp [mixedMovingOracle, mixedRetainedCoordinate, movingOracle, hp, hp.1, hp.2, ht, hremote]
    · have hp' : ¬ ((p.1 ∈ S ∧ p.1 ∈ A) ∧ y+b ≤ p.2) :=
        fun h => hp ⟨h.1.1,h.2⟩
      by_cases ht : p.2 ∈ A <;>
        simp [mixedMovingOracle, mixedRetainedCoordinate, movingOracle, hp, hp', ht]
  · by_cases hv : v ∈ S <;> by_cases ht : v ∈ A <;>
      simp [mixedMovingOracle, mixedRetainedCoordinate, hv, ht]

/-- The second-moment measure of the retained scores, transported to
their informative coordinates, is dominated by the uniform row bound. -/
theorem mixed_retained_second_measure_le
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y b : ℝ} (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} (hS : MeasurableSet S) (hSU : S ⊆ Ioo 0 1)
    (ht : ∀ t ∈ S, |t-y| ≤ b/2)
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ S, |w t-y| ≤ b/2)
    {B : ℝ} (hB : ∀ t ∈ S, mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B) :
    let Y := mixedMovingOracle y b S w
    let T := mixedRetainedCoordinate y b S
    ((cellLaw μ).withDensity (fun o => ENNReal.ofReal ((Y o)^2))).map T ≤
      ENNReal.ofReal B • (volume.restrict S : Measure ℝ) := by
  classical
  dsimp only
  let Y := mixedMovingOracle y b S w
  let T := mixedRetainedCoordinate y b S
  have hT : Measurable T := measurable_mixedRetainedCoordinate hS y b
  have hS' : S ⊆ Iio (y+b) := fun t ht' => by
    have h := (abs_le.mp (ht t ht')).2
    change t < y+b
    linarith
  apply Measure.le_iff.mpr
  intro A hA
  let U := S ∩ A
  let Z := mixedMovingOracle y b U w
  have hU : MeasurableSet U := hS.inter hA
  have hUS : U ⊆ S := inter_subset_left
  have hZ : Measurable Z := measurable_mixedMovingOracle hU hw y b
  have hZint : Integrable (fun o => (Z o)^2) (cellLaw μ) := by
    apply integrable_of_abs_le (M := (2/b)^2) (hZ.pow_const 2)
    exact ae_of_all _ fun o => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_mixedMovingOracle_le hb hy₀ hy₁
        (fun t hh => hwS t (hUS hh)) o) 2
  have hpre : MeasurableSet (T ⁻¹' A) := hT hA
  have hmass : (∫⁻ o in T ⁻¹' A, ENNReal.ofReal ((Y o)^2) ∂cellLaw μ) =
      ENNReal.ofReal (∫ o, (Z o)^2 ∂cellLaw μ) := by
    rw [← lintegral_indicator hpre, ofReal_integral_eq_lintegral_ofReal hZint
      (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_congr
    intro o
    rw [show Z o = (if T o ∈ A then Y o else 0) from mixed_retained_mark_restrict hS' w o]
    by_cases ho : T o ∈ A <;> simp [ho, indicator_apply]
  obtain ⟨hm,hint⟩ := mixed_retained_moment hμ hb hy₀ hy₁ hU
    (hUS.trans hSU) (fun t hh => ht t (hUS hh)) hw (fun t hh => hwS t (hUS hh)) 1
  have hfin : (volume : Measure ℝ) U < ⊤ :=
    (measure_mono (hUS.trans hSU)).trans_lt measure_Ioo_lt_top
  have hmon := setIntegral_mono_on hint (integrableOn_const.2 (Or.inr hfin))
    hU (fun t hh => hB t (hUS hh))
  rw [Measure.map_apply hT hA, withDensity_apply _ hpre, hmass,
    show (∫ o, (Z o)^2 ∂cellLaw μ) = ∫ t in U, mixedOracleMomentDensity s₀ s₁ J y b w 1 t
      from hm, Measure.smul_apply, Measure.restrict_apply hA, inter_comm A S]
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hmon
  refine (ENNReal.ofReal_le_ofReal hmon).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne, smul_eq_mul, mul_comm]

/-- The same row bound can be integrated against a nonnegative weight
on the informative visit. -/
theorem mixed_retained_weighted_second_le
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y b : ℝ} (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} (hS : MeasurableSet S) (hSU : S ⊆ Ioo 0 1)
    (ht : ∀ t ∈ S, |t-y| ≤ b/2)
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ S, |w t-y| ≤ b/2)
    {B : ℝ} (hB : ∀ t ∈ S, mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    let Y := mixedMovingOracle y b S w
    let T := mixedRetainedCoordinate y b S
    (∫⁻ o, ENNReal.ofReal ((Y o)^2) * g (T o) ∂cellLaw μ) ≤
      ENNReal.ofReal B * ∫⁻ t in S, g t := by
  dsimp only
  let Y := mixedMovingOracle y b S w
  let T := mixedRetainedCoordinate y b S
  have hY : Measurable Y := measurable_mixedMovingOracle hS hw y b
  have hT : Measurable T := measurable_mixedRetainedCoordinate hS y b
  let P := (cellLaw μ).withDensity (fun o => ENNReal.ofReal ((Y o)^2))
  have hle : P.map T ≤ ENNReal.ofReal B • (volume.restrict S : Measure ℝ) :=
    mixed_retained_second_measure_le hμ hb hy₀ hy₁ hS hSU ht hw hwS hB
  change (∫⁻ o, ENNReal.ofReal ((Y o)^2) * g (T o) ∂cellLaw μ) ≤ _
  calc
    _ = ∫⁻ t, g t ∂(P.map T) := by
      rw [lintegral_map hg hT]
      exact (lintegral_withDensity_eq_lintegral_mul (cellLaw μ)
        ((hY.pow_const 2).ennreal_ofReal) (hg.comp hT)).symm
    _ ≤ ∫⁻ t, g t ∂(ENNReal.ofReal B • (volume.restrict S : Measure ℝ)) :=
      lintegral_mono' hle (le_refl g)
    _ = _ := lintegral_smul_measure _ _

/-- Integration of the damping factor contributes one more factor
of the local scale. -/
theorem retained_damping_integral_le {r l u x : ℝ} (hr : 0 < r) (hlu : l ≤ u) :
    (∫⁻ t in Ico l u, ENNReal.ofReal (Real.exp (-(t-x)/(2*r)))) ≤
      ENNReal.ofReal (2*r*Real.exp (-(l-x)/(2*r))) := by
  let f (t : ℝ) := Real.exp ((t-x)/(-(2*r)))
  have hf : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ioc l u) := (hf.intervalIntegrable l u).1
  have hp (t : ℝ) : -(t-x)/(2*r) = (t-x)/(-(2*r)) := by ring
  simp_rw [hp]
  rw [restrict_Ico_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => (Real.exp_pos _).le), ← intervalIntegral.integral_of_le hlu]
  apply ENNReal.ofReal_le_ofReal
  change (∫ t in l..u, Real.exp ((t-x)/(-(2*r)))) ≤ _
  have hr' : -(2*r) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hr.ne')
  rw [intervalIntegral.integral_comp_sub_right
    (fun t => Real.exp (t/(-(2*r)))) x, intervalIntegral.integral_comp_div _ hr',
    integral_exp, smul_eq_mul]
  have hnonneg : 0 ≤ (2*r)*Real.exp ((u-x)/(-(2*r))) := by positivity
  nlinarith only [hnonneg]

/-- The deterministic damping majorant has the required expectation
once its derivative envelope is compared to the squared oracle. -/
theorem mixed_retained_damped_second_le
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y b r l u x : ℝ} (hb : 0 < b) (hr : 0 < r) (hlu : l ≤ u)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) (hSU : Ico l u ⊆ Ioo 0 1)
    (ht : ∀ t ∈ Ico l u, |t-y| ≤ b/2)
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ Ico l u, |w t-y| ≤ b/2)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ t ∈ Ico l u, mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B) :
    let Y := mixedMovingOracle y b (Ico l u) w
    let T := mixedRetainedCoordinate y b (Ico l u)
    (∫⁻ o, ENNReal.ofReal ((Y o)^2 * Real.exp (-(T o-x)/(2*r))) ∂cellLaw μ) ≤
      ENNReal.ofReal (B*(2*r*Real.exp (-(l-x)/(2*r)))) := by
  dsimp only
  let g (t : ℝ) := ENNReal.ofReal (Real.exp (-(t-x)/(2*r)))
  have hg : Measurable g := by unfold g; fun_prop
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  refine (mixed_retained_weighted_second_le hμ hb hy₀ hy₁ measurableSet_Ico hSU ht hw hwS
    hrow hg).trans ?_
  rw [ENNReal.ofReal_mul hB]
  exact mul_le_mul_left' (retained_damping_integral_le hr hlu) _

/-- The exponential bound for the retained part of the penalty on
the actual sample after multiplication by the local scale. -/
theorem mixed_retained_sample_damping_le
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    (n : ℕ) {y b r l u x L B : ℝ} (hb : 0 < b) (hr : 0 < r) (hlu : l ≤ u)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) (hSU : Ico l u ⊆ Ioo 0 1)
    (ht : ∀ t ∈ Ico l u, |t-y| ≤ b/2)
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ Ico l u, |w t-y| ≤ b/2)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hrow : ∀ t ∈ Ico l u,
      mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B*L)
    (hnorm : (n:ℝ)*r^3*L = 1) :
    let Y := mixedMovingOracle y b (Ico l u) w
    let T := mixedRetainedCoordinate y b (Ico l u)
    (∫⁻ s : CellSample n, ∑ i, ENNReal.ofReal (r^2*((Y (s i))^2 *
        Real.exp (-(T (s i)-x)/(2*r)))) ∂cellSampleLaw μ n) ≤
      ENNReal.ofReal (2*B*Real.exp (-(l-x)/(2*r))) := by
  dsimp only
  let Y := mixedMovingOracle y b (Ico l u) w
  let T := mixedRetainedCoordinate y b (Ico l u)
  let f (o : Cell) := ENNReal.ofReal (Y o ^ 2 * Real.exp (-(T o-x)/(2*r)))
  have hY : Measurable Y := measurable_mixedMovingOracle measurableSet_Ico hw y b
  have hT : Measurable T := measurable_mixedRetainedCoordinate measurableSet_Ico y b
  have hf : Measurable f := by unfold f; fun_prop
  have hm := mixed_retained_damped_second_le (x := x) hμ hb hr hlu hy₀ hy₁ hSU ht hw hwS
    (mul_nonneg hB hL) hrow
  change (∫⁻ o, f o ∂cellLaw μ) ≤ _ at hm
  simp_rw [ENNReal.ofReal_mul (sq_nonneg r)]
  change (∫⁻ s : CellSample n, ∑ i, ENNReal.ofReal (r^2) * f (s i) ∂cellSampleLaw μ n) ≤ _
  have hmean (i : Fin n) :
      (∫⁻ s : CellSample n, ENNReal.ofReal (r^2) * f (s i) ∂cellSampleLaw μ n) =
        ENNReal.ofReal (r^2) * ∫⁻ o, f o ∂cellLaw μ := by
    have hf' : Measurable (fun o => ENNReal.ofReal (r^2) * f o) := measurable_const.mul hf
    have hproj := lintegral_map (μ := cellSampleLaw μ n) hf'
      (measurable_pi_apply i : Measurable (fun s : CellSample n => s i))
    rw [(cell_sample_iid μ n).2 i] at hproj
    rw [← hproj, lintegral_const_mul _ hf]
  rw [lintegral_finset_sum (μ := cellSampleLaw μ n) Finset.univ
    (f := fun (i : Fin n) (s : CellSample n) => ENNReal.ofReal (r^2) * f (s i))
    (fun i _ => measurable_const.mul (hf.comp (measurable_pi_apply i)))]
  simp_rw [hmean]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ n * (ENNReal.ofReal (r^2) *
        ENNReal.ofReal ((B*L)*(2*r*Real.exp (-(l-x)/(2*r))))) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (sq_nonneg r),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      linear_combination (2*B*Real.exp (-(l-x)/(2*r)))*hnorm

/-- A fixed interior margin supplies a uniform damping constant from
the mixed design. Both tail intensities enter through the same bound
on the row second moment. -/
theorem mixed_retained_sample_damping_of_design
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y q : ℝ} (hq : 0 < q) (hq₀ : q ≤ y) (hq₁ : q ≤ 1-y) :
    ∃ C ≥ 0, ∀ (n : ℕ) {b r l u x L : ℝ}, 0 < b → 0 < r → l ≤ u →
      b ≤ q → b < 1-y → 1 ≤ L → Real.log (1/b) ≤ L → (n:ℝ)*r^3*L = 1 →
      (∀ t ∈ Ico l u, |t-y| ≤ b/2) → ∀ {w : ℝ → ℝ}, Measurable w →
      (∀ t ∈ Ico l u, |w t-y| ≤ b/2) →
      let Y := mixedMovingOracle y b (Ico l u) w
      let T := mixedRetainedCoordinate y b (Ico l u)
      (∫⁻ s : CellSample n, ∑ i, ENNReal.ofReal (r^2*((Y (s i))^2 *
        Real.exp (-(T (s i)-x)/(2*r)))) ∂cellSampleLaw μ n) ≤
        ENNReal.ofReal (C*Real.exp (-(l-x)/(2*r))) := by
  obtain ⟨M,hM,hs₀,hs₁,hJM⟩ := mixed_density_caps hμ
  let B := 3*(4*M/q+4*M)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2*B, by positivity, ?_⟩
  intro n b r l u x L hb hr hlu hbq hby hL hlog hnorm ht w hw hwS
  have hSU : Ico l u ⊆ Ioo 0 1 := by
    intro t h
    obtain ⟨hl,hu⟩ := abs_le.mp (ht t h)
    exact ⟨by linarith,by linarith⟩
  have hrow (t : ℝ) (hh : t ∈ Ico l u) :
      mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B*L := by
    have hpositive (d : ℝ) (hd : d ∈ Icc b b) : 0 ≤ J (t,y+d) := by
      obtain ⟨htl,htr⟩ := abs_le.mp (ht t hh)
      apply hμ.2.2.2.2.2.2.1
      change t ∈ Icc 0 1 ∧ y+d ∈ Icc 0 1 ∧ t ≤ y+d
      exact ⟨Ioo_subset_Icc_self (hSU hh), ⟨by linarith [hd.1],by linarith [hd.2]⟩,
        by linarith [hd.1]⟩
    have hi := (mixed_oracle_information_of_design hμ hJM (hs₀ t (hSU hh)) (hs₁ t (hSU hh))
      (le_refl 0) hq hq₀ hq₁ hb hbq le_rfl hby (hwS t hh) (ht t hh) hpositive).2
    have hm := mixed_retained_row_second_le hμ hb (hbq.trans hq₀) hby.le (ht t hh) (hwS t hh)
    have htail := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*M/q by positivity)
    have hmiddle := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*M by positivity)
    change mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w t) 1 t ≤ B*L
    dsimp only [B]
    nlinarith only [hm, hi, htail, hmiddle]
  exact mixed_retained_sample_damping_le hμ n hb hr hlu (hbq.trans hq₀) hby.le hSU ht hw hwS
    (zero_le_one.trans hL) hB hrow hnorm

#print axioms mixed_retained_mark_restrict
#print axioms mixed_retained_second_measure_le
#print axioms mixed_retained_weighted_second_le
#print axioms retained_damping_integral_le
#print axioms mixed_retained_damped_second_le
#print axioms mixed_retained_sample_damping_le
#print axioms mixed_retained_sample_damping_of_design

end GW.LEANFULLA
