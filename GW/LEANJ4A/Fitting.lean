import GW.LEANH1.Sampling
import GW.LEANINT2.Experiment
import GW.LEANG3.WeightedBall
import GW.LEANJ4A.Gap
import GW.LEANJ4A.Monotone

/-! Preliminary likelihood peeling on the finite compact-design rows. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GW.LEANJ4A

open LEANG1 LEANH1 LEANINT2 LEANMIX

noncomputable def preliminaryRadius (B : ℝ) (n : ℕ) : ℝ :=
  B * (n : ℝ) ^ (-(1 / 3) : ℝ) * (Real.log n) ^ (1 / 6 : ℝ)

noncomputable def midpointDistance (μ : Measure (Schedule 1)) (F : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ o, (Real.sqrt ((density F o + density id o) / 2) -
    Real.sqrt (density id o)) ^ 2 ∂observationBase μ)

private theorem density_unit (G : ℝ → ℝ) (hG : ValidCDF G) (o : Observation) :
    0 ≤ density G o ∧ density G o ≤ 1 := by
  refine ⟨cellMass_nonneg hG o.1 o.2, ?_⟩
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => cellMass G (occupied o.1 i))
    (fun i _ => cellMass_nonneg hG o.1 i) (Finset.mem_univ o.2)
  rw [sum_cellMass] at h
  exact h

/-- The finite maximal inequality yields an arbitrarily small fitting exception
on the padded rows, provided the model's midpoint-root cover is available. -/
theorem eventual_preliminary_ball
    (d : Observation) (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 12 ≤ A)
    (cover : ∀ t > 0, ∃ m : ℕ,
      (m : ℝ) ≤ Real.exp (C / t * Real.sqrt (Real.log (A / t))) ∧
      ∃ lo hi : Fin m → Observation → ℝ,
        (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
          (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o)^2) ∂observationBase μ) ≤
            ENNReal.ofReal (t^2/2)) ∧
        ∀ F : {F // ValidCDF F}, ∃ i,
          lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o)/2)) ∧
            (fun o => Real.sqrt ((density F.val o + density id o)/2)) ≤ hi i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d μ hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), midpointDistance μ F ≤ preliminaryRadius B n) := by
  letI := hprob
  let η : ℝ := 1 / 10^8
  have hη : 0 < η := by norm_num [η]
  have hsqrt : Real.sqrt (11 * η) ≤ 1 / 1000 := by
    apply (Real.sqrt_le_iff).2
    norm_num [η]
  have hsmall : 45 * 3 * Real.sqrt (11 * η) + 8 * η ≤ 1 / 4 := by
    dsimp [η] at *
    linarith only [hsqrt]
  let B := max 1 (max A (C / (3 * η)))
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  have hAB : A ≤ 3 * B := by
    have ha : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hCB : C ≤ η * 3 * B ^ 3 := by
    have hq : C / (3 * η) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hmul := (div_le_iff₀ (by positivity : 0 < 3 * η)).1 hq
    have hpow : B ≤ B ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB₁),
        mul_nonneg hB.le (sub_nonneg.mpr hB₁)]
    nlinarith [mul_le_mul_of_nonneg_left hpow hη.le]
  let entropy : ℝ → ℝ := fun t => C / t * Real.sqrt (Real.log (A / t))
  have hEntropy : ∀ u : ℝ, 0 < u → u ≤ 2 * 3 →
      0 ≤ entropy u ∧ entropy u ≤ C / u * Real.sqrt (Real.log (A / u)) :=
    fun u hu _ => ⟨mul_nonneg (div_nonneg hC hu.le) (Real.sqrt_nonneg _), le_rfl⟩
  have hroot := midpoint_root_cover_to_entropy μ entropy cover
  have hsize : Tendsto (fun n : ℕ => η * (B ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) atTop atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (sq_pos_of_pos hB)).const_mul_atTop hη
  have hApos : 0 < A := by linarith
  refine ⟨B, hB, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1),
    hsize.eventually_ge_atTop (max 1 (Real.log (6 / ε)))] with n hn hlarge
  have hnpos : 0 < n := by
    exact_mod_cast (Real.exp_pos 1).trans_le hn
  obtain ⟨hb, hbsize, hbase, hpower⟩ :=
    LEANEMP2.midpoint_scale_conditions hn hB (by norm_num : (0 : ℝ) < 3) hC hApos hη hAB hCB
      (by simpa only [mul_assoc] using (le_max_left _ _).trans hlarge)
  have hlog : Real.log (6 / ε) ≤ η * ((n : ℝ) * preliminaryRadius B n ^ 2) :=
    ((le_max_right _ _).trans hlarge).trans (mul_le_mul_of_nonneg_left hpower hη.le)
  have htail : 6 * Real.exp (-(η * ((n : ℝ) * preliminaryRadius B n ^ 2))) ≤ ε := by
    have he := Real.exp_le_exp.mpr (neg_le_neg hlog)
    conv at he => rhs; rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num : (0 : ℝ) < 6) hε)]
    simpa [div_eq_mul_inv, mul_comm] using
      (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 6)).trans_eq
        (show 6 * (6 / ε)⁻¹ = ε by field_simp)
  have hf := sample_hellinger_exception μ hnpos entropy 3 (preliminaryRadius B n) C A η
    (by norm_num) hb hC (by linarith) hη hsmall hbsize hbase hEntropy hroot
  obtain ⟨bad, hbad, hgood, hmass⟩ := hf
  refine ⟨samplePrefix n ⁻¹' bad, measurable_prefix n hbad, fun ω hω =>
    hgood (samplePrefix n ω) hω, ?_⟩
  rw [← Measure.map_apply (measurable_prefix n) hbad, rowProbability_prefix d μ hprob n]
  exact hmass.trans (ENNReal.ofReal_le_ofReal htail)

/-- The model-level all-width root cover required by likelihood peeling.
Large widths use the single bracket [0,1]. Small widths rescale the
dyadic cover through the logarithmic middle-mark integral. -/
theorem compact_midpoint_root_cover (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M) :
    ∃ C A : ℝ, 0 ≤ C ∧ 12 ≤ A ∧
      ∀ t > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (C / t * Real.sqrt (Real.log (A / t))) ∧
        ∃ lo hi : Fin m → Observation → ℝ,
          (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
            (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o) ^ 2) ∂observationBase μ) ≤
              ENNReal.ofReal (t ^ 2 / 2)) ∧
          ∀ F : {F // ValidCDF F}, ∃ i,
            lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o) / 2)) ∧
              (fun o => Real.sqrt ((density F.val o + density id o) / 2)) ≤ hi i := by
  let Q := 16 * (M + 1)
  have hQ : 16 ≤ Q := by dsimp [Q]; linarith
  have hQpos : 0 < Q := by linarith
  refine ⟨1080 * Q, 4 * Q, by positivity, by linarith, ?_⟩
  intro t ht
  by_cases ht' : 3 ≤ t
  · have hmeasure : observationBase μ Set.univ = 3 := by
      have hmap (i : Fin 3) : (μ.map (fun v => (v, i))) Set.univ = 1 := by
        have hm : Measurable (fun v : Schedule 1 => (v, i)) :=
          measurable_id.prodMk measurable_const
        rw [Measure.map_apply hm MeasurableSet.univ]
        simp
      rw [observationBase, Measure.finset_sum_apply]
      calc
        _ = ∑ _ : Fin 3, (1 : ℝ≥0∞) := Finset.sum_congr rfl (fun i _ => hmap i)
        _ = _ := by simp
    refine ⟨1, ?_, fun _ _ => 0, fun _ _ => 1, ?_, ?_⟩
    · simpa using Real.one_le_exp_iff.mpr
        (mul_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ 1080 * Q) ht.le) (Real.sqrt_nonneg _))
    · intro i
      refine ⟨measurable_const, measurable_const, fun _ => zero_le_one, ?_⟩
      simp only [sub_zero, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul, hmeasure]
      rw [← ENNReal.ofReal_ofNat (n := 3)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (by positivity : 0 ≤ t + 3)]
    · intro F
      refine ⟨0, fun _ => Real.sqrt_nonneg _, fun o => Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩⟩
      nlinarith [(density_unit F.val F.property o).2, (density_unit id validCDF_id o).2]
  · let a := t / Q
    let e := a / (4 * Real.sqrt (Real.log (4 / a)))
    have ha : 0 < a := div_pos ht hQpos
    have ha₁ : a ≤ 1 := (div_le_iff₀ hQpos).2 (by linarith)
    have hlog₀ : 1 ≤ Real.log (4 : ℝ) := by
      have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      norm_num at h
      linarith
    have hlog : 1 ≤ Real.log (4 / a) := hlog₀.trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ ha).2 (by linarith)))
    obtain ⟨he, he₁, hwidth, hinv⟩ := LEANPRE.middle_mark_resolution ha ha₁ hlog
    change 0 < e at he
    change e ≤ 1 at he₁
    obtain ⟨m, hm, l, u, hbr, hcov⟩ := monotone_brackets he he₁
    obtain ⟨L, U, hbound, hcover⟩ := compact_root_brackets μ hj hμ hM he he₁ l u hbr hcov
    refine ⟨m ^ 3, ?_, L, U, ?_, hcover⟩
    · have heq : 4 / a = 4 * Q / t := by dsimp [a]; field_simp
      have hinv' : 1 / e = 4 * Real.sqrt (Real.log (4 * Q / t)) * Q / t := by
        change 1 / e = _
        calc
          _ = 4 * Real.sqrt (Real.log (4 / a)) / a := hinv
          _ = _ := by rw [heq]; dsimp [a]; field_simp
      calc
        ((m ^ 3 : ℕ) : ℝ) = (m : ℝ) ^ 3 := by push_cast; rfl
        _ ≤ (Real.exp (90 / e)) ^ 3 := pow_le_pow_left₀ (by positivity) hm 3
        _ = Real.exp (1080 * Q / t * Real.sqrt (Real.log (4 * Q / t))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          calc
            _ = 270 * (1 / e) := by push_cast; ring
            _ = _ := by rw [hinv']; ring
    · intro i
      obtain ⟨hL, hU, hLU, hW⟩ := hbound i
      refine ⟨hL, hU, hLU, hW.trans ?_⟩
      rw [← ENNReal.ofReal_mul hM₀]
      apply ENNReal.ofReal_le_ofReal
      have hln : 0 ≤ Real.log (1 / e) := Real.log_nonneg ((le_div_iff₀ he).2 (by simpa using he₁))
      have hW' : e ^ 2 * (2 + 4 * Real.log (1 / e)) ≤ a ^ 2 := hwidth
      have htimes := mul_le_mul_of_nonneg_left hW' (show 0 ≤ 4 * M by positivity)
      have hQsq : 8 * M ≤ Q ^ 2 := by
        dsimp [Q]
        nlinarith [sq_nonneg M]
      have hres : a ^ 2 * Q ^ 2 = t ^ 2 := by dsimp [a]; field_simp
      have hqa := mul_le_mul_of_nonneg_left hQsq (sq_nonneg a)
      have hnear := mul_nonneg (mul_nonneg hM₀ (sq_nonneg e)) hln
      nlinarith only [htimes, hres, hqa, hnear]

/-- Simultaneous preliminary fitting from the actual bounded compact pair law. -/
theorem eventual_compact_preliminary_ball
    (d : Observation) (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d μ hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), midpointDistance μ F ≤ preliminaryRadius B n) := by
  letI := hprob
  obtain ⟨C, A, hc, ha, hcover⟩ := compact_midpoint_root_cover μ hj hμ hM₀ hM
  exact eventual_preliminary_ball d μ hprob hc ha hcover hε

/-- Identify the squared real-valued midpoint distance used by peeling with
the extended-real reduced Hellinger loss used by the weighted error bound. -/
theorem midpoint_distance_sq {design : Design} (htwo : ∀ n ≠ 1, design n = 0)
    [IsProbabilityMeasure (design 1)] {F : ℝ → ℝ} (hF : ValidCDF F) :
    reducedHellingerSq design (fun x => (F x + x) / 2) id =
      ENNReal.ofReal ((midpointDistance (design 1) F) ^ 2) := by
  let μ := design 1
  let u : Observation → ℝ := fun o => Real.sqrt ((density F o + density id o) / 2)
  let v : Observation → ℝ := fun o => Real.sqrt (density id o)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hm (G : ℝ → ℝ) (hG : ValidCDF G) : Measurable (density G) :=
    (measurable_cellMass hG.1.measurable).comp measurable_reduce
  have hmeas : Measurable (fun o => (u o - v o) ^ 2) :=
    ((((hm F hF).add (hm id validCDF_id)).div_const 2).sqrt.sub
      (hm id validCDF_id).sqrt).pow_const 2
  have hbounded (o : Observation) : (u o - v o) ^ 2 ≤ 1 := by
    have hu : u o ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num,
      by nlinarith [(density_unit F hF o).2, (density_unit id validCDF_id o).2]⟩
    have hv : v o ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num,
      by simpa using (density_unit id validCDF_id o).2⟩
    have h₁ : u o - v o ≤ 1 := by linarith [Real.sqrt_nonneg (density id o)]
    have h₂ : -(u o - v o) ≤ 1 := by
      linarith [Real.sqrt_nonneg ((density F o + density id o) / 2)]
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, h₁⟩)
  letI : IsFiniteMeasure (observationBase μ) := by unfold observationBase; infer_instance
  have hint : Integrable (fun o => (u o - v o) ^ 2) (observationBase μ) :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun o => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hbounded o)
  rw [← midpoint_hellinger_eq_reduced design htwo hF]
  change (∫⁻ o, ENNReal.ofReal ((u o - v o) ^ 2) ∂observationBase μ) =
    ENNReal.ofReal (Real.sqrt (∫ o, (u o - v o) ^ 2 ∂observationBase μ) ^ 2)
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]

/-- On any preliminary ball the exact two-visit fit fiber lies in the
global weighted ball, with the manuscript's visit weight. -/
theorem weighted_ball_of_preliminary
    (d : Observation) (design : Design) (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ j ≠ 1, design j = 0) {n : ℕ} {b : ℝ} {budget : ℝ≥0∞}
    (hball : LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) budget
      (fun ω => ∀ F ∈ fits (samplePrefix n ω), midpointDistance (design 1) F ≤ b)) :
    LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) budget
      (fun ω => ∀ F ∈ fits (samplePrefix n ω),
        (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ 128 * ENNReal.ofReal (b ^ 2)) := by
  letI := hprob
  have hH : LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) budget
      (fun ω => ∀ F ∈ fits (samplePrefix n ω),
        reducedHellingerSq design (fun x => (F x + x) / 2) id ≤ ENNReal.ofReal (b ^ 2)) := by
    refine hball.mono le_rfl ?_
    intro ω hω F hF
    rw [midpoint_distance_sq htwo hF.1]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hω F hF) 2)
  have hdom : visitMeasure design ≤ (1 : ℝ≥0∞) • (firstMeasure design + lastMeasure design) := by
    rw [two_visit_tail_domination design htwo, one_smul]
  simpa only [show (8 : ℝ≥0∞) * 16 = 128 by norm_num] using LEANG3.weighted_ball_exception design (fun ω => fits (samplePrefix n ω))
    validCDF_id (fun _ _ hF => hF.1) (K := 8) (Or.inr ⟨hdom, by norm_num⟩) hH

#print axioms eventual_preliminary_ball
#print axioms compact_midpoint_root_cover
#print axioms eventual_compact_preliminary_ball
#print axioms midpoint_distance_sq
#print axioms weighted_ball_of_preliminary

end GW.LEANJ4A
