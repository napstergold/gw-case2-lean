import GW.LEANFULLB.Statement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Compactness.Compact

/-! Deterministic steps in ESM S8. The local event in the finite-cover
theorem and the score events in the lower bound have to be supplied from
the inspection model. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace GW.LEANFULLB

/-- The finite cover uses a single event for the whole maximizing fibre.
The hypothesis is a bound on a neighborhood of each point, with a radius
that can be chosen before specifying the probability budget. -/
theorem supnorm_upper_of_local {α : Type*} [MeasurableSpace α]
    (P : (n : ℕ) → Measure (Rows α n))
    (fits : (n : ℕ) → Rows α n → Set (ℝ → ℝ)) (F₀ : ℝ → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hlocal : ∀ x ∈ K, ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ n in atTop, P n {row | ∃ F ∈ fits n row, ∃ t ∈ Metric.ball x d,
        B * cubeRate n < |F t - F₀ t|} ≤ ENNReal.ofReal ε) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      P n {row | ∃ F ∈ fits n row, C * cubeRate n < supError K F F₀}
        ≤ ENNReal.ofReal ε := by
  classical
  choose d hd hball using hlocal
  obtain ⟨S, hS⟩ := hK.elim_nhds_subcover'
    (fun x h => Metric.ball x (d x h))
    (fun x hx => Metric.ball_mem_nhds _ (hd x hx))
  intro ε hε
  let δ := ε / ((S.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hEach (x : K) : ∃ B > (0 : ℝ), ∀ᶠ n in atTop,
      P n {row | ∃ F ∈ fits n row, ∃ t ∈ Metric.ball x.val (d x.val x.property),
        B * cubeRate n < |F t - F₀ t|} ≤ ENNReal.ofReal δ :=
    hball x.val x.property δ hδ
  choose B hB hbudget using hEach
  let C := 1 + ∑ x ∈ S, B x
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun x _ => (hB x).le)
  refine ⟨C, hC, ?_⟩
  have hbudgets := S.eventually_all.mpr (fun x _ => hbudget x)
  filter_upwards [hbudgets] with n hn
  let bad (x : K) : Set (Rows α n) :=
    {row | ∃ F ∈ fits n row, ∃ t ∈ Metric.ball x.val (d x.val x.property),
      B x * cubeRate n < |F t - F₀ t|}
  have hcovered :
      {row | ∃ F ∈ fits n row, C * cubeRate n < supError K F F₀} ⊆
      ⋃ x ∈ S, bad x := by
    intro row
    rintro ⟨F, hfit, herr⟩
    by_contra hnot
    apply (not_le_of_gt herr)
    apply csSup_le (hne.image fun t => |F t - F₀ t|)
    rintro v ⟨t, ht, rfl⟩
    obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hS ht)
    have hgood : |F t - F₀ t| ≤ B x * cubeRate n :=
      le_of_not_gt fun h => hnot (mem_iUnion₂.mpr ⟨x, hx, F, hfit, t, htx, h⟩)
    have hBC : B x ≤ C :=
      (Finset.single_le_sum (fun v _ => (hB v).le) hx).trans (le_add_of_nonneg_left zero_le_one)
    exact hgood.trans (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  calc
    P n _ ≤ P n (⋃ x ∈ S, bad x) := measure_mono hcovered
    _ ≤ ∑ x ∈ S, P n (bad x) := measure_biUnion_finset_le S bad
    _ ≤ ∑ _x ∈ S, ENNReal.ofReal δ := Finset.sum_le_sum hn
    _ ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ.le)]
      apply ENNReal.ofReal_le_ofReal
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp [δ]
      rw [mul_comm, div_mul_eq_mul_div₀]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)

/-- A Lipschitz bump in fitted-value coordinates preserves monotonicity
for nonnegative steps with step size times Lipschitz constant at most one. -/
theorem value_perturbation_monotone {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {τ : ℝ} (hτ : 0 ≤ τ) (hsize : τ * L ≤ 1) :
    Monotone (fun x => x + τ * g x) := by
  intro x y hxy
  have hd := hg.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hd
  have hdiff : g x - g y ≤ (L : ℝ) * (y - x) := (le_abs_self _).trans hd
  have hscaled := mul_le_mul_of_nonneg_left hdiff hτ
  have hcap := mul_le_mul_of_nonneg_right hsize (sub_nonneg.mpr hxy)
  rw [← mul_assoc] at hscaled
  change x + τ * g x ≤ y + τ * g y
  nlinarith only [hscaled, hcap]

/-- Continuous monotone maps fixing 0 and 1 act on genuine CDFs. -/
theorem isCDF_of_value_map {F φ : ℝ → ℝ} (hF : IsCDF F)
    (hφ : Monotone φ) (hcont : Continuous φ) (hzero : φ 0 = 0) (hone : φ 1 = 1) :
    IsCDF (φ ∘ F) := by
  obtain ⟨ν, hν, rfl⟩ := hF
  let G : StieltjesFunction :=
    ⟨φ ∘ cdf ν, hφ.comp (monotone_cdf ν), fun x =>
      hcont.continuousAt.comp_continuousWithinAt ((cdf ν).right_continuous x)⟩
  have hbot : Tendsto G atBot (𝓝 0) := by
    simpa only [hzero] using (hcont.continuousAt (x := 0)).tendsto.comp (tendsto_cdf_atBot ν)
  have htop : Tendsto G atTop (𝓝 1) := by
    simpa only [hone] using (hcont.continuousAt (x := 1)).tendsto.comp (tendsto_cdf_atTop ν)
  have hprob : IsProbabilityMeasure G.measure :=
    ⟨by rw [G.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨G.measure, hprob, ?_⟩
  rw [cdf_measure_stieltjesFunction G hbot htop]

/-- The value perturbation in S8 is an ordinary CDF competitor. -/
theorem isCDF_value_perturbation {F g : ℝ → ℝ} {L : ℝ≥0} (hF : IsCDF F)
    (hg : LipschitzWith L g) (hzero : g 0 = 0) (hone : g 1 = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hsize : τ * L ≤ 1) :
    IsCDF (fun x => F x + τ * g (F x)) := by
  exact isCDF_of_value_map hF (value_perturbation_monotone hg hτ hsize)
    (continuous_id.add (continuous_const.mul hg.continuous))
    (by simp [hzero]) (by simp [hone])

/-- Derivative of an occupied cell probability in a direction (g). -/
def cellSlope (g : ℝ → ℝ) : GW.LEANMIX.Cell → ℝ
  | .inl t => g t
  | .inr (.inl (t,u)) => g u - g t
  | .inr (.inr u) => -g u

private theorem cellMass_perturbation (F g : ℝ → ℝ) (τ : ℝ) (c : GW.LEANMIX.Cell) :
    GW.LEANMIX.cellMass (fun t => F t + τ * g t) c =
      GW.LEANMIX.cellMass F c + τ * cellSlope g c := by
  rcases c with t | ⟨t,u⟩ | u <;> simp only [GW.LEANMIX.cellMass, cellSlope] <;> ring

/-- A maximizing CDF with positive observed masses has nonpositive
right score in every locally feasible direction. -/
theorem maximizing_direction_score_nonpos {n : ℕ} {row : Rows GW.LEANMIX.Cell n}
    {F g : ℝ → ℝ} (hF : F ∈ maximizingCDFs row)
    (hpos : ∀ i, 0 < GW.LEANMIX.cellMass F (row i))
    {δ : ℝ} (hδ : 0 < δ)
    (hfeasible : ∀ τ ∈ Icc 0 δ, IsCDF (fun t => F t + τ * g t)) :
    (∑ i, cellSlope g (row i) / GW.LEANMIX.cellMass F (row i)) ≤ 0 := by
  let mass (i : Fin n) := GW.LEANMIX.cellMass F (row i)
  let slope (i : Fin n) := cellSlope g (row i)
  let loglik (τ : ℝ) := ∑ i, Real.log (mass i + τ * slope i)
  have hderiv : HasDerivAt loglik (∑ i, slope i / mass i) 0 := by
    apply HasDerivAt.sum
    intro i _
    have hlinear : HasDerivAt (fun τ : ℝ => mass i + τ * slope i) (slope i) 0 :=
      by simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (slope i)).const_add (mass i)
    simpa only [zero_mul, add_zero, div_eq_mul_inv, mul_comm] using
      hlinear.log (by simpa only [zero_mul, add_zero] using (hpos i).ne')
  have hnear : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i : Fin n, 0 < mass i + τ * slope i := by
    rw [eventually_all]
    intro i
    apply (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
    simpa only [mem_setOf_eq, id_eq, zero_mul, add_zero] using hpos i
  have hmax : IsLocalMaxOn loglik (Icc 0 δ) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [hnear] with τ hτ hτI
    have horder := hF.2 _ (hfeasible τ hτI)
    simp only [GW.LEANMIX.reducedLikelihood, cellMass_perturbation] at horder
    have hlog := Real.log_le_log (Finset.prod_pos fun i _ => hτ i) horder
    rw [Real.log_prod _ _ (fun i _ => (hτ i).ne'),
      Real.log_prod _ _ (fun i _ => (hpos i).ne')] at hlog
    simpa only [loglik, mass, slope, zero_mul, add_zero] using hlog
  have hcone : δ ∈ posTangentConeAt (Icc (0 : ℝ) δ) 0 := by
    have hs : segment ℝ (0 : ℝ) δ ⊆ Icc 0 δ := by rw [segment_eq_Icc hδ.le]
    simpa using sub_mem_posTangentConeAt_of_segment_subset hs
  have hsign := hmax.hasFDerivWithinAt_nonpos hderiv.hasFDerivAt.hasFDerivWithinAt hcone
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at hsign
  exact nonpos_of_mul_nonpos_right hsign hδ

/-- One strictly positive bump score rules out the whole close-fit fibre
when the selected event supplies such a direction for every close fit. -/
theorem no_close_fit_of_positive_bump_scores {n : ℕ} {row : Rows GW.LEANMIX.Cell n}
    (K : Set ℝ) (F₀ : ℝ → ℝ) (r : ℝ)
    (hscore : ∀ F ∈ maximizingCDFs row, supError K F F₀ < r →
      (∀ i, 0 < GW.LEANMIX.cellMass F (row i)) ∧
      ∃ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L g ∧ g 0 = 0 ∧ g 1 = 0 ∧
        0 < ∑ i, cellSlope (g ∘ F) (row i) / GW.LEANMIX.cellMass F (row i)) :
    ∀ F ∈ maximizingCDFs row, r ≤ supError K F F₀ := by
  intro F hF
  by_contra! hclose
  obtain ⟨hmass, g, L, hg, hzero, hone, hpos⟩ := hscore F hF hclose
  let δ : ℝ := (1 + (L : ℝ))⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hsize : δ * (L : ℝ) ≤ 1 := by
    dsimp [δ]
    rw [inv_mul_eq_div]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  exact (not_le_of_gt hpos) (maximizing_direction_score_nonpos hF hmass hδ
    (fun τ hτ => isCDF_value_perturbation hF.1 hg hzero hone hτ.1
      ((mul_le_mul_of_nonneg_right hτ.2 L.coe_nonneg).trans hsize)))

open GW.LEANMIX (Schedule occupied cellMass)

/-- The identity truth gives positive mass to every cell of a strictly
ordered interior schedule, including schedules with just one visit. -/
theorem quantile_cellMass_pos {j : ℕ} (v : Schedule j) (i : Fin (j + 2)) :
    0 < cellMass id (occupied v i) := by
  induction i using Fin.cases with
  | zero => exact (v.property.2 _).1
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [GW.LEANMIX.occupied_last]
      exact sub_pos.mpr (v.property.2 _).2
    | cast k =>
      rw [GW.LEANMIX.occupied_middle]
      exact sub_pos.mpr (v.property.1 (Fin.castSucc_lt_succ k))

/-- Conditional on the schedule, untruncated true-denominator scores
have mean zero. Cell probabilities cancel and the endpoint increments
telescope. This applies to every finite visit count. -/
theorem true_score_mean_zero {j : ℕ} (v : Schedule j) (g : ℝ → ℝ) :
    (∑ i, cellMass id (occupied v i) * (cellSlope g (occupied v i) /
      cellMass id (occupied v i))) = 0 := by
  have hslope (i : Fin (j + 2)) :
      cellSlope g (occupied v i) =
        cellMass g (occupied v i) - cellMass (fun _ => 0) (occupied v i) := by
    have h := cellMass_perturbation (fun _ => 0) g 1 (occupied v i)
    simp only [one_mul, zero_add] at h
    linarith
  calc
    _ = ∑ i, cellSlope g (occupied v i) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(quantile_cellMass_pos v i).ne']
    _ = 0 := by
      simp only [hslope, Finset.sum_sub_distrib, GW.LEANMIX.sum_cellMass, sub_self]

/-- A defective set on the quantile experiment bounds the outer
probability of a defective set on the original experiment. -/
theorem outer_of_left_inverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} {g : β → α}
    (hf : Measurable f) (hg : Measurable g) (hinv : LeftInverse g f)
    (hfix : MeasurableSet {y | f (g y) = y}) {A : Set α} {B : Set β} (hA : MeasurableSet A) (hsub : f ⁻¹' B ⊆ A) :
    μ.map f B ≤ μ A := by
  let C : Set β := {y | f (g y) ≠ y} ∪ g ⁻¹' A
  have hC : MeasurableSet C :=
    hfix.compl.union (hg hA)
  have hBC : B ⊆ C := by
    intro y hy
    by_cases he : f (g y) = y
    · apply Or.inr
      apply hsub
      change f (g y) ∈ B
      rwa [he]
    · exact Or.inl he
  have hpre : f ⁻¹' C ⊆ A := by
    intro x hx
    change f (g (f x)) ≠ f x ∨ g (f x) ∈ A at hx
    simpa only [hinv x, ne_self_iff_false, false_or] using hx
  exact (measure_mono hBC).trans
    ((Measure.map_apply hf hC).le.trans (measure_mono hpre))

#print axioms supnorm_upper_of_local
#print axioms value_perturbation_monotone
#print axioms isCDF_of_value_map
#print axioms isCDF_value_perturbation
#print axioms maximizing_direction_score_nonpos
#print axioms no_close_fit_of_positive_bump_scores
#print axioms quantile_cellMass_pos
#print axioms true_score_mean_zero
#print axioms outer_of_left_inverse

end GW.LEANFULLB
