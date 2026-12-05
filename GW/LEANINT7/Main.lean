import GW.LEANINT6.Main
import GW.LEANJ5A.Minimal

/-! A one-sided finite-row comparison suffices for the compact Chernoff limit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT7

open LEANG1 LEANG2 LEANG3 LEANI2 LEANINT2 LEANINT3 LEANMIX

noncomputable section

/-- Compare the fitted cut with any near-minimizer of the true-exterior
score. A witness may depend on the fit and cut. -/
def CutComparison {n : ℕ} (w : Sample n) (F : ℝ → ℝ)
    (y z : ℝ) (R : ℕ) (ξ : ℝ) : Prop :=
  let x := LEANINT.testLevel y z n
  let raw := sampleScore (observations w) F x y (radius n) R
  let truth := sampleScore (observations w) id x y (radius n) R
  ∀ cut ∈ Icc (-(R : ℝ)) R, (∀ s ∈ Icc (-(R : ℝ)) R, raw cut ≤ raw s) →
    ∃ t ∈ Icc (-(R : ℝ)) R,
      truth t ≤ sInf (truth '' Icc (-(R : ℝ)) R) + ξ ∧
      truth cut - truth t ≤ raw cut - raw t + ξ

/-- The two sampling estimates consumed by the cut-based proof. -/
def FiniteRowCutBudgets (μ : Measure (Schedule 1)) (y : ℝ) : Prop :=
  (∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    Except (sampleLaw μ id n) (ENNReal.ofReal ε)
      (fun w => ∀ F ∈ fits w, F (y - radius n * R) ≤ LEANINT.testLevel y z n ∧
        LEANINT.testLevel y z n ≤ F (y + radius n * R))) ∧
  (∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    Except (sampleLaw μ id n) (ENNReal.ofReal ε)
      (fun w => ∀ F ∈ fits w, CutComparison w F y z R ξ))

/-- The predecessor's uniform comparison supplies the one-sided increment
between the fitted cut and any near-minimizer of the true-exterior score. -/
theorem cut_budgets_of_finite_row_budgets {μ : Measure (Schedule 1)} {y : ℝ}
    (h : LEANINT6.FiniteRowBudgets μ y) : FiniteRowCutBudgets μ y := by
  have both (z ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ R : ℕ in atTop, ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
          ∀ F ∈ fits w,
            (F (y - radius n * R) < LEANINT.testLevel y z n ∧
              LEANINT.testLevel y z n < F (y + radius n * R)) ∧
            (∀ s ∈ Icc (-(R : ℝ)) R,
              |sampleScore (observations w) F (LEANINT.testLevel y z n) y (radius n) R s -
                sampleScore (observations w) id (LEANINT.testLevel y z n) y (radius n) R s| ≤ ξ)) := by
    have he := div_pos hε (show (0 : ℝ) < 3 by norm_num)
    obtain ⟨balls, hb, hR⟩ := h z (ε / 3) he
    filter_upwards [hR] with R hR
    intro ξ hξ
    filter_upwards [hb, hR ξ hξ] with n hballs hrow
    have hsum := hballs.union (hrow.1.union hrow.2)
    have heq : ε / 3 + (ε / 3 + ε / 3) = ε := by ring
    rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add he.le (by positivity), heq] at hsum
    exact hsum.mono le_rfl (fun _ hw F hF =>
      ⟨(hw.2.1 F hF (hw.1 F hF)).symm, hw.2.2 F hF (hw.1 F hF)⟩)
  constructor
  · intro z ε hε
    filter_upwards [both z ε hε] with R hR
    filter_upwards [hR 1 one_pos] with n hn
    exact hn.mono le_rfl (fun _ hw F hF => ⟨(hw F hF).1.1.le, (hw F hF).1.2.le⟩)
  · intro z ε hε
    filter_upwards [both z ε hε] with R hR
    intro ξ hξ
    filter_upwards [hR (ξ / 2) (half_pos hξ)] with n hn
    refine hn.mono le_rfl (fun w hw F hF => ?_)
    let x := LEANINT.testLevel y z n
    let raw := sampleScore (observations w) F x y (radius n) R
    let truth := sampleScore (observations w) id x y (radius n) R
    change ∀ cut ∈ Icc (-(R : ℝ)) R, (∀ s ∈ Icc (-(R : ℝ)) R, raw cut ≤ raw s) →
      ∃ t ∈ Icc (-(R : ℝ)) R, truth t ≤ sInf (truth '' Icc (-(R : ℝ)) R) + ξ ∧
        truth cut - truth t ≤ raw cut - raw t + ξ
    intro cut hcut _
    obtain ⟨_, ⟨t, ht, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt
      (Set.Nonempty.image (f := truth) ⟨cut, hcut⟩) (lt_add_of_pos_right _ hξ)
    have hc : |raw cut - truth cut| ≤ ξ / 2 := (hw F hF).2 cut hcut
    have ht' : |raw t - truth t| ≤ ξ / 2 := (hw F hF).2 t ht
    exact ⟨t, ht, hnear.le, by linarith [(abs_le.mp hc).1, (abs_le.mp ht').2]⟩

/-- The two signs passed to the CDF sandwich. -/
def GapSigns (oracle : ℝ → ℝ) (y x R δ ξ : ℝ) (F : ℝ → ℝ) : Prop :=
  (2 * ξ < sInf (oracle '' Icc (-R) δ) - sInf (oracle '' Icc (-R) R) → F y ≤ x) ∧
  (2 * ξ < sInf (oracle '' Icc (-δ) R) - sInf (oracle '' Icc (-R) R) → x < F y)

/-- The finite-row comparisons imply the two oracle-gap decisions on
the padded experiment. Geometry and cutoff equality follow from sampling. -/
theorem gap_signs_of_cut_budgets
    (d : Observation) (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hcj : ContinuousAt j (y, y)) (hjp : 0 < j (y, y))
    (hbudgets : FiniteRowCutBudgets μ y) :
    ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n : ℕ in atTop,
        Except (rowProbability d μ hprob n : Measure Outcomes) (ENNReal.ofReal ε)
          (fun ω => ∀ F ∈ fits (samplePrefix n ω),
            GapSigns (retainedOracle y (5 / 12) z R n ω) y (LEANINT.testLevel y z n) R δ ξ F) := by
  letI := hprob
  intro z ε hε
  let e := ε / 5
  have he : 0 < e := div_pos hε (by norm_num)
  filter_upwards [hbudgets.1 (z - 1) e he, hbudgets.1 (z + 1) e he,
    hbudgets.2 z e he] with R hleft hright hcompare
  intro δ ξ hδ hδR hξ
  filter_upwards [hleft, hright, hcompare ξ hξ,
    eventual_geometry μ hj hμ hy hcj hjp z R δ hδ hδR he,
    LEANINT6.eventual_raw_score_eq_retained μ hj hμ hcj z R he,
    eventually_gt_atTop (1 : ℕ)] with n hl hr hcmp hgeom hcut hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < radius n :=
    inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.log_pos hn')) _)
  have hshift : LEANINT.testLevel y (z - 1) n < LEANINT.testLevel y z n ∧
      LEANINT.testLevel y z n < LEANINT.testLevel y (z + 1) n := by
    change y + radius n * (z - 1) < y + radius n * z ∧
      y + radius n * z < y + radius n * (z + 1)
    constructor <;> exact add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) hp) y
  have heq : e + (e + (e + (e + e))) = ε := by dsimp [e]; ring
  have hsum := hl.union (hr.union (hcmp.union (hgeom.union hcut)))
  rw [← ENNReal.ofReal_add he.le he.le,
    ← ENNReal.ofReal_add he.le (add_nonneg he.le he.le),
    ← ENNReal.ofReal_add he.le (by positivity),
    ← ENNReal.ofReal_add he.le (by positivity), heq] at hsum
  rw [← rowProbability_prefix d μ hprob n] at hsum
  have hpad := LEANJ4B.except_map_pullback (measurable_prefix n) hsum
  refine hpad.mono le_rfl ?_
  rintro ω ⟨hl, hr, hcmp, ⟨ha, hb, hg⟩, htruth⟩ F hF
  have heqTruth (s : ℝ) (hs : s ∈ Icc (-(R : ℝ)) R) :
      sampleScore (observations (samplePrefix n ω)) id (LEANINT.testLevel y z n)
        y (radius n) R s = retainedOracle y (5 / 12) z R n ω s :=
    htruth s hs
  have himage :
      sampleScore (observations (samplePrefix n ω)) id (LEANINT.testLevel y z n)
        y (radius n) R '' Icc (-(R : ℝ)) R =
      retainedOracle y (5 / 12) z R n ω '' Icc (-(R : ℝ)) R :=
    (show EqOn _ _ _ from heqTruth).image_eq
  have := LEANJ5A.compact_threshold_of_raw_comparison
    (oracle := retainedOracle y (5 / 12) z R n ω) (η := ξ) (τ := ξ)
    hF ha hb hg ⟨(hl F hF).1.trans_lt hshift.1, hshift.2.trans_le (hr F hF).2⟩
    (LEANI1.bounded_retainedOracle y (5 / 12) z R n ω) (by
      dsimp only
      intro cut hcut hmin
      obtain ⟨t, ht, hnear, herr⟩ := hcmp F hF cut hcut hmin
      refine ⟨t, ht, ?_, ?_⟩
      · rwa [← heqTruth t ht, ← himage]
      · rwa [← heqTruth cut hcut, ← heqTruth t ht])
  simpa only [GapSigns, two_mul] using this

open LEANH3 LEANG5 in
/-- On the constructed Brownian model, the signs alone suffice for the CDF
sandwich. Choose the gap tolerances before the sample-size limit. -/
private theorem compact_limit_of_gap_signs
    (P : ℕ → ProbabilityMeasure Outcomes) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1)
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hfit : ∀ n, ∀ᵐ ω ∂(P n : Measure Outcomes), chooseFit n (samplePrefix n ω) ∈
      fits (samplePrefix n ω))
    (hvalue : ∀ n, Measurable (fun ω => chooseFit n (samplePrefix n ω) y))
    {σ f₀ k : ℝ} (hf₀ : 0 < f₀) (hk : 0 < k)
    (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * (k / f₀ ^ 2) / 3)
    (hwindow : ∀ z R, 0 < R →
      WindowLimit P LEANI1.brownianProbability R
        (oracleScore (B := continuousDyadic) σ z) (retainedOracle y (5 / 12) z R))
    (hsigns : ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n : ℕ in atTop,
        Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
          (fun ω => ∀ F ∈ fits (samplePrefix n ω),
            GapSigns (retainedOracle y (5 / 12) z R n ω) y (LEANINT.testLevel y z n) R δ ξ F)) :
    let scaled := fun (n : ℕ) ω =>
      ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (chooseFit n (samplePrefix n ω) y - y)
    let dilation := fun x : ℝ => (6 * f₀ ^ 2 / k) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => (P n).map
      (measurable_const.mul ((hvalue n).sub measurable_const) :
        Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  dsimp only
  let Q := dyadicNoiseMeasure.prod dyadicNoiseMeasure
  let score := oracleScore (B := continuousDyadic) σ
  let fitted := fun n ω => fits (samplePrefix n ω)
  have hj : 0 < k / f₀ ^ 2 := by positivity
  have hm (z : ℝ) (q : ℚ) : Measurable (fun ω => score z ω q) :=
    oracleScore_measurable measurable_continuousDyadic σ z q
  have hpaths := oracle_paths measurable_continuousDyadic
    continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
    ae_continuous_continuousDyadic hj hσ hvar
  haveI : NoAtoms (chernoffLaw : Measure ℝ) := dyadic_chernoff_noAtoms
  apply LEANINT.tendsto_of_cdf
  refine LEANBP.compact_design (fun n => (P n : Measure Outcomes)) Q
    (chernoffLaw : Measure ℝ) fitted (fun F => F y) (fun n ω => chooseFit n (samplePrefix n ω))
    y hfit hvalue hσ hf₀ hk hvar rfl
    (fun z R ω => LEANINT.windowMin R (score z ω))
    (fun z ω => LEANINT.wholeMin (score z ω))
    (fun z R => LEANINT.measurable_windowMin (hm z) R)
    (fun z => LEANINT.measurable_wholeMin (hm z)) score ?_
    (dyadic_oracle_whole_law hj hσ hvar) ?_
  · intro z
    filter_upwards [hpaths z] with ω hpath
    exact ⟨LEANINT.wholeMin_unique hpath.1 hpath.2.1 hpath.2.2,
      fun R => (LEANINT.windowMin_spec hpath.1 R).2⟩
  · intro z ε hε
    have he := half_pos hε
    filter_upwards [hsigns z (ε / 2) he, eventually_gt_atTop (0 : ℕ)] with R hR hpos
    obtain ⟨δ, ξ, hd, hdR, hx, hgap⟩ :=
      oracle_gaps_of_window_limit hpos (hwindow z R hpos) (hm z)
        (oracle_window_unique measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
          (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hσ z R)
        (oracle_window_nonzero measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
          (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hσ z hpos) he
    filter_upwards [hgap, hR δ ξ hd hdR hx] with n hgap hsign
    obtain ⟨bad, _, hgood, hbad⟩ := hsign
    let x := LEANINT.testLevel y z n
    let oracle := retainedOracle y (5 / 12) z R n
    let pos := LEANINT.oracleGapSet oracle R ξ (Icc (-(R : ℝ)) δ)
    let neg := LEANINT.oracleGapSet oracle R ξ (Icc (-δ) (R : ℝ))
    have hpos : pos \ bad ⊆ LEANBP.allBelow fitted (fun _ F => F y) n x := by
      intro ω hw F hF
      exact (hgood ω hw.2 F hF).1 hw.1
    have hneg : neg \ bad ⊆ (LEANBP.someBelow fitted (fun _ F => F y) n x)ᶜ := by
      rintro ω hw ⟨F, hF, hle⟩
      exact (not_lt_of_ge hle) ((hgood ω hw.2 F hF).2 hw.1)
    have hsome : MeasurableSet (LEANBP.someBelow fitted (fun _ F => F y) n x) := by
      simpa only [LEANBP.someBelow, fitted, sub_nonpos] using
        measurableSet_someBelow_comp (measurable_prefix n) hy x
    have hp := (le_measureReal_diff (μ := (P n : Measure Outcomes))
      (s₁ := pos) (s₂ := bad)).trans (measureReal_mono hpos)
    have hn := (le_measureReal_diff (μ := (P n : Measure Outcomes))
      (s₁ := neg) (s₂ := bad)).trans (measureReal_mono hneg)
    rw [measureReal_compl hsome, measureReal_univ_eq_one] at hn
    have hb : (P n : Measure Outcomes).real bad ≤ ε / 2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq
      (ENNReal.toReal_ofReal he.le)
    change Q.real {ω | 0 < LEANINT.windowMin R (score z ω)} - ε / 2 ≤
        (P n : Measure Outcomes).real pos ∧
      1 - Q.real {ω | 0 < LEANINT.windowMin R (score z ω)} - ε / 2 ≤
        (P n : Measure Outcomes).real neg at hgap
    change _ ≤ (P n : Measure Outcomes).real (LEANBP.allBelow fitted (fun _ F => F y) n x) ∧
      (P n : Measure Outcomes).real (LEANBP.someBelow fitted (fun _ F => F y) n x) ≤ _
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

open private bounded_quantile_design from GW.LEANINT4.Main
open private padding from GW.LEANINT6.Main

/-- The compact-design Chernoff limit conditional on the weak crossings and
one-sided cut comparison under the actual sample law. -/
theorem compact_design_of_cut_comparison
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀))
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s (cdf ν t₀))) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    FiniteRowCutBudgets μ y →
    (∀ n, ∀ᵐ s ∂sampleLaw μ id n, chooseFit n s ∈ fits s) →
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hbudgets hfit scaled dilation
  let hprob : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
  letI := hprob
  let d := padding
  let P := rowProbability d μ hprob
  obtain ⟨hy, j, hj, hcj, hjpos, hμ⟩ := compact_design_density_version ht hf hpos ν hν k hk hkpos
  obtain ⟨J, K, hJ, hdesign, hK⟩ := bounded_quantile_design ht hf hpos ν hν k hk
  have hf₀ := hpos t₀ (Ioo_subset_Icc_self ht)
  let σ₂ := 2 * (k (t₀, t₀) / f t₀ ^ 2) / 3
  have hσ₂ : 0 < σ₂ := by dsimp [σ₂]; positivity
  have hsq := Real.sq_sqrt hσ₂.le
  have hwindow (z : ℝ) (R : ℕ) (hR : 0 < R) :
      WindowLimit P LEANI1.brownianProbability R
        (LEANG5.oracleScore (B := LEANH3.continuousDyadic) (Real.sqrt σ₂) z)
        (retainedOracle y (5 / 12) z R) := by
    apply LEANI1.windowLimit_of_cell_moments_and_mesh d μ hJ hdesign hK hy.1 hy.2
      (by norm_num) R
    · intro s t hs hst htR
      rw [hsq]
      exact LEANJ1.compact_signed_cell_mean ht hf hpos ν hν k hk hkpos z R s t hs hst htR
    · intro s t _ hst _
      rw [hsq]
      exact LEANJ2.compact_design_cell_second_moment ht hf hpos ν hν k hk hkpos
        (by norm_num : (0 : ℝ) < 5 / 12) (z := z) hst
    · exact LEANJ3.compact_design_mesh ht hf hpos ν hν k hk hkpos d z R hR
  have hpadFit (n : ℕ) :
      ∀ᵐ ω ∂(P n : Measure Outcomes), chooseFit n (samplePrefix n ω) ∈ fits (samplePrefix n ω) := by
    apply ae_of_ae_map (μ := (P n : Measure Outcomes)) (p := fun s => chooseFit n s ∈ fits s)
      (measurable_prefix n).aemeasurable
    change ∀ᵐ s ∂(rowProbability d μ hprob n : Measure Outcomes).map (samplePrefix n),
      chooseFit n s ∈ fits s
    rw [rowProbability_prefix]
    exact hfit n
  have hlim := compact_limit_of_gap_signs P y hy chooseFit hpadFit
    (fun n => (hvalue n).comp (measurable_prefix n)) hf₀ hkpos
    (Real.sqrt_pos.2 hσ₂) hsq hwindow
    (gap_signs_of_cut_budgets d μ hprob hj hμ hy hcj hjpos hbudgets)
  convert hlim using 2 with n
  apply ProbabilityMeasure.toMeasure_injective
  change (sampleLaw μ id n).map (scaled n) =
    (P n : Measure Outcomes).map (scaled n ∘ samplePrefix n)
  rw [← Measure.map_map (measurable_const.mul ((hvalue n).sub measurable_const))
    (measurable_prefix n), rowProbability_prefix]

/-- Specialization to the existing measurable maximizing representative. -/
theorem compact_representative_of_cut_comparison
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    FiniteRowCutBudgets μ y →
    let hvalue (n : ℕ) : Measurable (fun s : Sample n => LEANH4.representative s y) :=
      LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const)
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (LEANH4.representative s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hbudgets
  exact compact_design_of_cut_comparison ht hf hpos ν hν k hk hkpos
    (fun _ => LEANH4.representative)
    (fun _ => LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const))
    hbudgets (fun _ => Filter.Eventually.of_forall LEANH4.representative_mem_fits)

#print axioms cut_budgets_of_finite_row_budgets
#print axioms gap_signs_of_cut_budgets
#print axioms compact_limit_of_gap_signs
#print axioms compact_design_of_cut_comparison
#print axioms compact_representative_of_cut_comparison

end
end GW.LEANINT7
