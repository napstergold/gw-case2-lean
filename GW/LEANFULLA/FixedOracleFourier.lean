import GW.LEANFULLA.FixedOracleCovariance
import GW.LEANFCLT.TriangularCLT

/-! The finite-dimensional laws of the mixed oracle increments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open private scale_pos from GW.LEANJ2.SecondMoment

/-- The probability law of the observed occupied cells in a sample. -/
def mixedOracleSampleProbability {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (n : ℕ) :
    ProbabilityMeasure (CellSample n) := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  exact ⟨cellSampleLaw μ n, inferInstance⟩

/-- The sample scores obtained by summing each single-subject increment. -/
def mixedOracleIncrementSum {m : ℕ} (y α z : ℝ) (s t : Fin m → ℝ)
    (n : ℕ) (w : CellSample n) (j : Fin m) : ℝ :=
  ∑ i, mixedOracleIncrement y α z (s j) (t j) n (w i)

theorem measurable_mixedOracleIncrementSum {m : ℕ} (y α z : ℝ) (s t : Fin m → ℝ)
    (n : ℕ) : Measurable (mixedOracleIncrementSum y α z s t n) :=
  measurable_pi_lambda _ fun j => Finset.measurable_sum _ fun i _ =>
    (measurable_mixedOracleIncrement y α z (s j) (t j) n).comp (measurable_pi_apply i)

/-- Increments of the limiting Brownian score with its quadratic drift. -/
def mixedBrownianIncrement {m : ℕ} (σ z : ℝ) (s t : Fin m → ℝ)
    (w : LEANI1.BrownianPair) (j : Fin m) : ℝ :=
  LEANI1.brownianCell σ (s j) (t j) w +
    σ^2/2*((t j-z)^2-(s j-z)^2)

theorem measurable_mixedBrownianIncrement {m : ℕ} (σ z : ℝ) (s t : Fin m → ℝ) :
    Measurable (mixedBrownianIncrement σ z s t) := by
  apply measurable_pi_lambda
  intro j
  have h₁ := LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic σ z (t j)
  have h₂ := LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic σ z (s j)
  convert h₁.sub h₂ using 1
  funext w
  unfold mixedBrownianIncrement LEANI1.brownianCell LEANG5.oracleScore
  ring

-- The sample space has one coordinate per subject, so it varies with n.
private theorem tendsto_mixed_trace_of_incrementLaw
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {Θ : Type*} [MeasurableSpace Θ]
    {E I : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (Q : ProbabilityMeasure Θ)
    {A : ∀ n, Ω n → E} {B : Θ → E} (hA : ∀ n, Measurable (A n)) (hB : Measurable B)
    (hweak : Tendsto (fun n => (P n).map (hA n).aemeasurable) atTop
      (𝓝 (Q.map hB.aemeasurable)))
    (read : E → I → ℝ) (hread : Continuous read)
    {drift : ℕ → I → ℝ} {D : I → ℝ}
    (hdrift : ∀ i, Tendsto (fun n => drift n i) atTop (𝓝 (D i))) :
    Tendsto (fun n => (P n).map ((hread.measurable.comp (hA n)).add
      (measurable_const (a := drift n))).aemeasurable) atTop
      (𝓝 (Q.map ((hread.measurable.comp hB).add (measurable_const (a := D))).aemeasurable)) := by
  let read' (x : E) := read x + D
  have hread' : Continuous read' := hread.add continuous_const
  have hfixed := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hread'
  have hw : Tendsto (fun n => (P n).map (hread'.measurable.comp (hA n)).aemeasurable)
      atTop (𝓝 (Q.map (hread'.measurable.comp hB).aemeasurable)) := by
    convert hfixed using 2 <;> apply Subtype.ext <;>
      simp [ProbabilityMeasure.toMeasure_map, Measure.map_map, hread'.measurable,hA,hB]
  apply LEANFCLT2.tendsto_law_of_approximating_laws
  intro ε hε
  refine ⟨_, _, hw, ?_, ?_⟩
  · filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mpr hdrift) ε hε] with n hn
    simp only [ProbabilityMeasure.toMeasure_map]
    apply LEANFCLT2.levyProkhorovDist_le_of_coupling
      ((hread.measurable.comp (hA n)).add measurable_const)
      (hread'.measurable.comp (hA n)) hε.le
    have hz : {w : Ω n | ε < dist (read (A n w) + drift n) (read (A n w) + D)} = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro w hw
      change ε < dist (read (A n w) + drift n) (read (A n w) + D) at hw
      rw [dist_add_left] at hw
      exact (not_lt_of_ge hn.le) hw
    change (P n : Measure (Ω n)) {w | ε < dist (read (A n w) + drift n) (read (A n w) + D)} ≤ _
    rw [hz, measure_empty]
    exact zero_le _
  · simpa only [levyProkhorovDist_self] using hε.le

private theorem mixed_oracle_increment_limits {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    {R : ℝ} {m : ℕ} {s t : Fin m → ℝ}
    (ht : ∀ j, t j ≤ R)
    (hst : ∀ j, s j ≤ t j) (horder : ∀ i j, i < j → t i ≤ s j)
    (z : ℝ) :
    let g := fun n j => mixedOracleIncrement y α z (s j) (t j) n
    (∀ a : Fin m → ℝ,
      Tendsto (fun n : ℕ => charFun ((cellSampleLaw μ n).map (fun w =>
        ∑ i, ∑ j, a j * (g n j (w i) - ∫ c, g n j c ∂cellLaw μ))) 1)
        atTop (𝓝 (∏ j, charFun (gaussianReal 0 (Real.toNNReal ((2*J (y,y)/3)*(t j-s j)))) (a j)))) ∧
    Tendsto (fun n => (mixedOracleSampleProbability hμ n).map
      (measurable_mixedOracleIncrementSum y α z s t n).aemeasurable) atTop
      (𝓝 (LEANI1.brownianProbability.map
        (measurable_mixedBrownianIncrement (Real.sqrt (2*J (y,y)/3)) z s t).aemeasurable)) := by
  classical
  intro g
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let P := cellSampleLaw μ
  let Good (n : ℕ) : Prop := 1 < (n:ℝ) ∧ 0 < cutoff α n ∧ cutoff α n ≤ y ∧
    cutoff α n ≤ 1-y ∧ |y+LEANI1.scale n*z-y| ≤ cutoff α n/2 ∧
    LEANI1.scale n*|R| < cutoff α n/2
  have hα₀ : 0 < α := by linarith
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgood : ∀ᶠ n in atTop, Good n :=
    (hN.eventually_gt_atTop 1).and (eventually_cutoff_geometry hy.1 hy.2 hα₀)
  let C n (c : Cell) (j : Fin m) := if Good n then g n j c else 0
  let Y n (i : Fin n) (w : CellSample n) := C n (w i)
  have hC n j : Measurable (fun c => C n c j) := by
    by_cases h : Good n
    · simpa only [C,if_pos h] using measurable_mixedOracleIncrement y α z (s j) (t j) n
    · simp only [C,if_neg h,measurable_const]
  have hCm n : Measurable (C n) := measurable_pi_lambda _ (hC n)
  have hY n i : Measurable (Y n i) := (hCm n).comp (measurable_pi_apply i)
  have heval n (i : Fin n) : (P n).map (fun w => w i) = cellLaw μ := by
    ext S hS
    rw [Measure.map_apply (measurable_pi_apply i) hS]
    change Measure.pi (fun _ : Fin n => cellLaw μ) (Function.eval i ⁻¹' S) = cellLaw μ S
    rw [← Set.univ_pi_update_univ, Measure.pi_pi,
      Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      rw [Function.update_of_ne hj, measure_univ]
  have hind n : iIndepFun (Y n) (P n) := by
    have hh : iIndepFun (fun (i : Fin n) (w : CellSample n) => w i) (P n) := by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
      change (P n).map id = Measure.pi (fun i : Fin n => (P n).map (fun w => w i))
      rw [Measure.map_id]
      have he : (fun i : Fin n => (P n).map (fun w => w i)) =
          (fun _ => cellLaw μ) := funext (heval n)
      rw [he]
      rfl
    exact hh.comp (fun _ => C n) (fun _ => hCm n)
  have hint n (i : Fin n) (f : Cell → ℝ) (hf : Measurable f) :
      (∫ w : CellSample n, f (w i) ∂P n) = ∫ c, f c ∂cellLaw μ := by
    rw [← heval n i, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  let ζ n := if Good n then 2*LEANI1.scale n/cutoff α n else 0
  have hζ n : 0 ≤ ζ n := by
    by_cases h : Good n
    · rw [show ζ n = _ from if_pos h]
      exact div_nonneg (mul_nonneg (by norm_num) (scale_pos h.1).le) h.2.1.le
    · simp [ζ,h]
  have hlog := Real.tendsto_log_atTop.comp hN
  have hζ₀ : Tendsto ζ atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop hα₀).comp hlog).const_mul 2
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hgood] with n h
    have hl := Real.log_pos h.1
    change 2*Real.log n ^ (-α) = ζ n
    simp only [ζ,if_pos h,cutoff,Real.rpow_neg hl.le]
    field_simp [(scale_pos h.1).ne',(Real.rpow_pos_of_pos hl α).ne']
    ring
  have hcap n i j : ∀ᵐ w ∂P n, |Y n i w j| ≤ ζ n := ae_of_all _ fun w => by
    by_cases h : Good n
    · change |C n (w i) j| ≤ ζ n
      simp only [C,if_pos h,ζ]
      change |LEANI1.scale n * mixedMovingOracle y (cutoff α n) _
        (fun _ => y+LEANI1.scale n*z) (w i)| ≤ _
      rw [abs_mul,abs_of_pos (scale_pos h.1),
        show 2*LEANI1.scale n/cutoff α n = LEANI1.scale n*(2/cutoff α n) by ring]
      exact mul_le_mul_of_nonneg_left
        (abs_mixedMovingOracle_le h.2.1 h.2.2.1 h.2.2.2.1
          (fun _ _ => h.2.2.2.2.1) (w i)) (scale_pos h.1).le
    · simp [Y,C,ζ,h]
  have hex n i j l (hjl : j ≠ l) : ∀ᵐ w ∂P n, Y n i w j * Y n i w l = 0 :=
    ae_of_all _ fun w => by
      by_cases h : Good n
      · let r := LEANI1.scale n
        let b := cutoff α n
        let S j := Ioc (y+r*s j) (y+r*t j)
        have hmem j : S j ⊆ Iio (y+b) := fun u hu => by
          have hh := mul_le_mul_of_nonneg_left ((ht j).trans (le_abs_self R)) (scale_pos h.1).le
          exact (hu.2.trans (add_le_add_left hh _)).trans_lt (by
            have hg : r*|R| < b/2 := h.2.2.2.2.2
            have hb : 0 < b := h.2.1
            linarith only [hg,hb])
        have hd j l (hl : j < l) : Disjoint (S j) (S l) :=
          Set.disjoint_left.mpr fun _ hj hl' => (not_lt_of_ge (hj.2.trans
            (add_le_add_left (mul_le_mul_of_nonneg_left (horder j l hl) (scale_pos h.1).le) _))) hl'.1
        have hdis : Disjoint (S j) (S l) := (lt_or_gt_of_ne hjl).elim
          (hd j l) (fun hl => (hd l j hl).symm)
        simp only [Y,C,if_pos h]
        change (r*mixedMovingOracle y b (S j) (fun _ => y+r*z) (w i)) *
          (r*mixedMovingOracle y b (S l) (fun _ => y+r*z) (w i)) = 0
        rw [mul_mul_mul_comm,mixed_retained_disjoint_product Subset.rfl (hmem j) (hmem l) hdis,mul_zero]
      · simp [Y,C,h]
  let v (j : Fin m) := Real.toNNReal ((2*J (y,y)/3)*(t j-s j))
  have hv j : (v j : ℝ) = (2*J (y,y)/3)*(t j-s j) := by
    have hj := hμ.2.2.2.2.2.2.1 (y,y) (⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy,le_rfl⟩)
    exact Real.coe_toNNReal _ (mul_nonneg (by positivity) (sub_nonneg.mpr (hst j)))
  have hvar j : Tendsto (fun n => ∑ i, ∫ w, Y n i w j ^ 2 ∂P n) atTop (𝓝 (v j : ℝ)) := by
    rw [hv]
    refine (tendsto_mixed_retained_oracle_second hμ hy hα (hst j) z).congr' ?_
    filter_upwards [hgood] with n h
    have he (i : Fin n) : (∫ w, Y n i w j ^ 2 ∂P n) =
        LEANI1.scale n ^ 2 * (∫ c, mixedMovingOracle y (cutoff α n)
          (Ioc (y+LEANI1.scale n*s j) (y+LEANI1.scale n*t j))
          (fun _ => y+LEANI1.scale n*z) c ^ 2 ∂cellLaw μ) := by
      rw [show (fun w => Y n i w j ^ 2) = (fun w => C n (w i) j ^ 2) from rfl,
        hint n i _ ((hC n j).pow_const 2)]
      simp only [C,if_pos h,g,mixedOracleIncrement,mul_pow,integral_const_mul]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hfirst j := tendsto_mixed_retained_oracle_mean hμ hy hα hα' (hst j) z
  have hfirst' j : Tendsto (fun n : ℕ => (n:ℝ)*∫ c, g n j c ∂cellLaw μ) atTop
      (𝓝 ((2*J (y,y)/3)/2*((t j-z)^2-(s j-z)^2))) := by
    simpa only [g,mixedOracleIncrement,integral_const_mul,mul_assoc] using hfirst j
  have hmean j l : Tendsto (fun n => ∑ i,
      (∫ w, Y n i w j ∂P n)*(∫ w, Y n i w l ∂P n)) atTop (𝓝 0) := by
    have hh := ((hfirst' j).mul (hfirst' l)).mul (tendsto_inv_atTop_zero.comp hN)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hgood] with n h
    have he (i : Fin n) (k : Fin m) : (∫ w, Y n i w k ∂P n) =
        ∫ c, g n k c ∂cellLaw μ := by
      rw [show (fun w => Y n i w k) = (fun w => C n (w i) k) from rfl, hint n i _ (hC n k)]
      simp only [C,if_pos h]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn : (n:ℝ) ≠ 0 := (zero_lt_one.trans h.1).ne'
    field_simp
    ring
  constructor
  · intro a
    refine (LEANFCLT.tendsto_charFun_exclusive_mark_array P Y hY hind hζ hζ₀ hcap hex
      v hvar hmean a).congr' ?_
    filter_upwards [hgood] with n h
    have he (i : Fin n) (j : Fin m) : (∫ w, Y n i w j ∂P n) = ∫ c, g n j c ∂cellLaw μ := by
      rw [show (fun w => Y n i w j) = (fun w => C n (w i) j) from rfl, hint n i _ (hC n j)]
      simp only [C,if_pos h]
    simp_rw [he]
    simp only [Y,C,if_pos h, P]

  · let σ := Real.sqrt (2*J (y,y)/3)
    have hk : 0 ≤ 2*J (y,y)/3 := by
      have hj := hμ.2.2.2.2.2.2.1 (y,y) (⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy,le_rfl⟩)
      positivity
    have hσ : σ^2 = 2*J (y,y)/3 := Real.sq_sqrt hk
    let Q := LEANI1.brownianProbability
    let Prob := mixedOracleSampleProbability hμ
    let B j := LEANI1.brownianCell σ (s j) (t j)
    have hB := LEANI1.brownianCell_kernel hst horder σ
    have hGaussian (a : Fin m → ℝ) :
        charFun ((Q : Measure LEANI1.BrownianPair).map (fun w => ∑ j, a j * B j w)) 1 =
          Complex.exp (-(↑(∑ j, a j ^ 2 * (v j : ℝ)) : ℂ) / 2) := by
      have hchar := hB.2 (Fin m) id a
      simp only [id_eq] at hchar
      change charFun ((LEANI1.brownianProbability : Measure LEANI1.BrownianPair).map
        (fun w => ∑ j, a j * LEANI1.brownianCell σ (s j) (t j) w)) 1 = _
      rw [hchar]
      congr 4
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp [hv,hσ,pow_two]
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    let drift (n : ℕ) j := (n:ℝ)*∫ w, g n j w ∂cellLaw μ
    let D j := σ^2/2*((t j-z)^2-(s j-z)^2)
    have hdrift j : Tendsto (fun n => drift n j) atTop (𝓝 (D j)) := by
      simpa only [drift,D,hσ] using hfirst' j
    let mean n i j := ∫ w, Y n i w j ∂P n
    let center n i (u : Fin m → ℝ) : Fin m → ℝ := fun j => u j - mean n i j
    let X n i := center n i ∘ Y n i
    have hcenter n i : Measurable (center n i) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j).sub measurable_const
    have hcoord n i j : Measurable (fun w => Y n i w j) :=
      (measurable_pi_apply j).comp (hY n i)
    have hInt n i j : Integrable (fun w => Y n i w j) (P n) :=
      ⟨(hcoord n i j).aestronglyMeasurable,
        hasFiniteIntegral_of_bounded (by simpa only [Real.norm_eq_abs] using hcap n i j)⟩
    have hzero n i j : ∫ w, X n i w j ∂P n = 0 := by
      change (∫ w, Y n i w j - mean n i j ∂P n) = 0
      rw [integral_sub (hInt n i j) (integrable_const (mean n i j))]
      simp [mean]
    have hX n i j : ∀ᵐ w ∂P n, |X n i w j| ≤ 2*ζ n := by
      have hmabs : |mean n i j| ≤ ζ n := by
        rw [← Real.norm_eq_abs]
        have h : ∀ᵐ w ∂P n, ‖Y n i w j‖ ≤ ζ n := by
          simpa only [Real.norm_eq_abs] using hcap n i j
        simpa [mean] using norm_integral_le_of_norm_le (integrable_const (ζ n)) h
      filter_upwards [hcap n i j] with w hw
      exact (abs_sub _ _).trans (by linarith)
    have hraw j l : Tendsto (fun n => ∑ i, ∫ w, Y n i w j * Y n i w l ∂P n)
        atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
      by_cases hjl : j = l
      · subst l
        simpa only [if_pos rfl,pow_two] using hvar j
      · have hz n i : ∫ w, Y n i w j * Y n i w l ∂P n = 0 := by
          rw [integral_congr_ae (hex n i j l hjl),integral_zero]
        simpa only [if_neg hjl,hz,Finset.sum_const_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hcov j l : Tendsto (fun n => ∑ i, ∫ w, X n i w j * X n i w l ∂P n)
        atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
      have hprod n i : (∫ w, X n i w j * X n i w l ∂P n) =
          (∫ w, Y n i w j * Y n i w l ∂P n) - mean n i j * mean n i l := by
        apply LEANFCLT.integral_centered_mul (hInt n i j) (hInt n i l)
        refine ⟨((hcoord n i j).mul (hcoord n i l)).aestronglyMeasurable,
          hasFiniteIntegral_of_bounded (C := ζ n * ζ n) ?_⟩
        filter_upwards [hcap n i j,hcap n i l] with w hj hl
        simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul hj hl (abs_nonneg _) (hζ n)
      simp_rw [hprod,Finset.sum_sub_distrib]
      simpa only [sub_zero,mean] using (hraw j l).sub (hmean j l)
    let target (w : LEANI1.BrownianPair) :=
      (WithLp.equiv 2 (Fin m → ℝ)).symm (fun j => B j w)
    have htarget : Measurable target :=
      (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ hB.1)
    have hchar := LEANFCLT3.charFun_of_diagonal_gaussian_kernel Q v hB.1 hGaussian
    obtain ⟨hm,hweak⟩ := LEANFCLT2.tendsto_incrementLaw_bounded_array
      (Ω := CellSample) P X (fun n i => (hcenter n i).comp (hY n i))
      (fun n => (hind n).comp (center n) (hcenter n)) hzero
      (fun n => mul_nonneg (by norm_num) (hζ n))
      (by simpa only [mul_zero] using hζ₀.const_mul 2) hX v hcov
      (Q.map htarget.aemeasurable) hchar
    have hlim := tendsto_mixed_trace_of_incrementLaw Prob Q hm htarget hweak
      (WithLp.equiv 2 _) (PiLp.continuous_equiv 2 _) hdrift
    change Tendsto _ _ (𝓝 (Q.map _))
    refine hlim.congr' ?_
    filter_upwards [hgood] with n hn
    apply Subtype.ext
    change Measure.map _ (P n) = Measure.map _ (P n)
    apply Measure.map_congr
    refine ae_of_all _ fun w => ?_
    funext j
    change (∑ i, (Y n i w j - ∫ x, Y n i x j ∂P n)) + drift n j = _
    have he (i : Fin n) : (∫ x, Y n i x j ∂P n) = ∫ c, g n j c ∂cellLaw μ := by
      rw [show (fun x => Y n i x j) = (fun x => C n (x i) j) from rfl, hint n i _ (hC n j)]
      simp only [C,if_pos hn]
    simp_rw [Finset.sum_sub_distrib,he]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,drift,sub_add_cancel,Y,C,if_pos hn,g,mixedOracleIncrementSum]

/-- The centered increment arrays have the joint characteristic functions
of independent Gaussian increments in the limit. -/
theorem tendsto_mixed_oracle_increment_charFun {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    {R : ℝ} {m : ℕ} {s t : Fin m → ℝ}
    (ht : ∀ j, t j ≤ R)
    (hst : ∀ j, s j ≤ t j) (horder : ∀ i j, i < j → t i ≤ s j)
    (z : ℝ) (a : Fin m → ℝ) :
    let g := fun n j => mixedOracleIncrement y α z (s j) (t j) n
    Tendsto (fun n : ℕ => charFun ((cellSampleLaw μ n).map (fun w =>
      ∑ i, ∑ j, a j * (g n j (w i) - ∫ c, g n j c ∂cellLaw μ))) 1)
      atTop (𝓝 (∏ j, charFun (gaussianReal 0 (Real.toNNReal ((2*J (y,y)/3)*(t j-s j)))) (a j))) :=
  (mixed_oracle_increment_limits hμ hy hα hα' ht hst horder z).1 a

/-- The sample increment vector converges weakly to Brownian increments
with the quadratic drift. Coordinates may have zero length. -/
theorem tendsto_mixed_oracle_increments {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    {R : ℝ} {m : ℕ} {s t : Fin m → ℝ} (ht : ∀ j, t j ≤ R)
    (hst : ∀ j, s j ≤ t j) (horder : ∀ i j, i < j → t i ≤ s j) (z : ℝ) :
    Tendsto (fun n => (mixedOracleSampleProbability hμ n).map
      (measurable_mixedOracleIncrementSum y α z s t n).aemeasurable) atTop
      (𝓝 (LEANI1.brownianProbability.map
        (measurable_mixedBrownianIncrement (Real.sqrt (2*J (y,y)/3)) z s t).aemeasurable)) :=
  (mixed_oracle_increment_limits hμ hy hα hα' ht hst horder z).2

#print axioms tendsto_mixed_oracle_increment_charFun
#print axioms tendsto_mixed_oracle_increments

end GW.LEANFULLA
