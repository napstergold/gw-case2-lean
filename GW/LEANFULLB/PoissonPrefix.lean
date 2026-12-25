import GW.KMONL_5C.Independence
import GW.KMONL_5C.Prefix
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted compensated prefixes for the retained marked Poisson scores in ESM S8. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace GW.LEANFULLB

open GW.KMONL_5B GW.KMONL_5C

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private def weightedMark (e : α → ℝ) (g : α → ℝ) (s : Set ℝ) : α → ℝ :=
  (e ⁻¹' s).indicator g

private def compensatedMark (μ : Measure α) (f : α → ℝ) (w : Configuration α) : ℝ :=
  markSum f w - ∫ x, f x ∂μ

/-- A mark contributes its signed weight if its selected endpoint lies in
the given prefix. The deterministic centering uses the same intensity. -/
def weightedPrefix (μ : Measure α) (e g : α → ℝ) (a t : ℝ) : Configuration α → ℝ :=
  compensatedMark μ (weightedMark e g (Icc a t))

private theorem weightedMark_measurable {e g : α → ℝ}
    (he : Measurable e) (hg : Measurable g) {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (weightedMark e g s) := hg.indicator (he hs)

omit [MeasurableSpace α] in
private theorem weightedMark_bound {e g : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ x, |g x| ≤ B) (s : Set ℝ) (x : α) :
    |weightedMark e g s x| ≤ B := by
  by_cases hx : e x ∈ s
  · simpa [weightedMark, hx] using hg x
  · simp [weightedMark, hx, hB]

private theorem compensatedMark_moments (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    MemLp (compensatedMark μ f) 2 (intensityPoisson μ) ∧
      (∫ w, compensatedMark μ f w ∂intensityPoisson μ) = 0 ∧
      (∫ w, compensatedMark μ f w ^ 2 ∂intensityPoisson μ) = ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨hp, hm, hv⟩ := intensityPoisson_markSum_moments μ hf hB
  refine ⟨hp.sub (memLp_const _), ?_, ?_⟩
  · unfold compensatedMark
    rw [integral_sub (hp.integrable one_le_two) (integrable_const _), hm, integral_const]
    simp
  · simpa only [variance_eq_integral (measurable_markSum hf).aemeasurable, hm,
      compensatedMark] using hv

private theorem weightedPrefix_split (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    {a t u : ℝ} (hat : a ≤ t) (htu : t ≤ u) (w : Configuration α) :
    weightedPrefix μ e g a u w = weightedPrefix μ e g a t w +
      compensatedMark μ (weightedMark e g (Ioc t u)) w := by
  have hd : Disjoint (e ⁻¹' Icc a t) (e ⁻¹' Ioc t u) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1
  have hsplit : weightedMark e g (Icc a u) =
      weightedMark e g (Icc a t) + weightedMark e g (Ioc t u) := by
    unfold weightedMark
    rw [← Icc_union_Ioc_eq_Icc hat htu]
    rw [preimage_union, indicator_union_of_disjoint hd]
    rfl
  have hint {s : Set ℝ} (hs : MeasurableSet s) : Integrable (weightedMark e g s) μ :=
    Integrable.of_mem_Icc (-B) B (weightedMark_measurable he hg hs).aemeasurable
      (ae_of_all μ fun x => abs_le.mp (weightedMark_bound hB hbound s x))
  simp only [weightedPrefix, compensatedMark, hsplit,
    integral_add (hint measurableSet_Icc) (hint measurableSet_Ioc), markSum,
    Pi.add_apply, Finset.sum_add_distrib]
  ring

private theorem weightedPrefix_increment_indep (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g)
    (a : ℝ) (t : ℕ → ℝ) (ht : Monotone t) (i : ℕ) :
    IndepFun (compensatedMark μ (weightedMark e g (Ioc (t i) (t (i + 1)))))
      (fun w (j : Fin (i + 1)) => weightedPrefix μ e g a (t j) w)
      (intensityPoisson μ) := by
  let W (d : Bool) := if d then Icc a (t i) else Ioc (t i) (t (i + 1))
  let S (d : Bool) (j : Fin (i + 1)) :=
    if d then Icc a (t j) else Ioc (t i) (t (i + 1))
  have hW : Pairwise (Disjoint on fun d => e ⁻¹' W d) := by
    have hd : Disjoint (e ⁻¹' Icc a (t i)) (e ⁻¹' Ioc (t i) (t (i + 1))) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1
    intro d d' hne
    cases d <;> cases d' <;> simp_all [W, Function.onFun, disjoint_comm]
  have hS (d : Bool) (j : Fin (i + 1)) : S d j ⊆ W d := by
    cases d
    · simp [S, W]
    · exact Icc_subset_Icc le_rfl (ht (Nat.le_of_lt_succ j.isLt))
  have hf (d : Bool) (j : Fin (i + 1)) : Measurable (weightedMark e g (S d j)) := by
    apply weightedMark_measurable he hg
    cases d <;> simp [S, measurableSet_Icc, measurableSet_Ioc]
  have hind := (iIndepFun_window_markSums μ (fun d j => weightedMark e g (S d j)) hf hW
    (fun d j x hx => by
      have hx' : x ∉ e ⁻¹' S d j := fun h => hx (hS d j h)
      simp only [weightedMark, indicator_of_not_mem hx'])).indepFun
    (show false ≠ true by decide)
  have hleft : Measurable (fun v : Fin (i + 1) → ℝ =>
      v 0 - ∫ x, weightedMark e g (Ioc (t i) (t (i + 1))) x ∂μ) :=
    (measurable_pi_apply 0).sub_const _
  have hright : Measurable (fun (v : Fin (i + 1) → ℝ) (j : Fin (i + 1)) =>
      v j - ∫ x, weightedMark e g (Icc a (t j)) x ∂μ) :=
    measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub_const _
  simpa [Function.comp_def, S, compensatedMark, weightedPrefix] using hind.comp hleft hright

set_option maxHeartbeats 600000 in
/-- The square of a weighted, compensated endpoint prefix is a
submartingale on any deterministic, increasing grid. -/
theorem weightedPrefix_square_submartingale (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    (a : ℝ) (t : ℕ → ℝ) (ht : Monotone t) (ha : ∀ i, a ≤ t i) :
    ∃ 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Configuration α)),
      Submartingale (fun i w => weightedPrefix μ e g a (t i) w ^ 2) 𝒢 (intensityPoisson μ) := by
  let Ω := Configuration α
  let P := intensityPoisson μ
  let X (i : ℕ) := weightedPrefix μ e g a (t i)
  have hX (i : ℕ) : StronglyMeasurable (X i) :=
    ((measurable_markSum (weightedMark_measurable he hg measurableSet_Icc)).sub_const _).stronglyMeasurable
  have hLp (i : ℕ) : MemLp (X i) 2 P :=
    (compensatedMark_moments μ (weightedMark_measurable he hg measurableSet_Icc)
      (weightedMark_bound hB hbound _)).1
  let 𝒢 := Filtration.natural X hX
  have hAd : Adapted 𝒢 X := Filtration.adapted_natural hX
  refine ⟨𝒢, submartingale_of_condExp_sub_nonneg_nat (fun i => (hAd i).pow 2)
    (fun i => (hLp i).integrable_sq) ?_⟩
  intro i
  let Z := compensatedMark μ (weightedMark e g (Ioc (t i) (t (i + 1))))
  let Y (w : Ω) (j : Fin (i + 1)) := X j w
  have hZ : Measurable Z :=
    (measurable_markSum (weightedMark_measurable he hg measurableSet_Ioc)).sub_const _
  have hY (j : ℕ) (hj : j ≤ i) :
      Measurable[MeasurableSpace.comap Y inferInstance] (X j) := by
    have hEval : Measurable (fun x : Fin (i + 1) → ℝ => x ⟨j, Nat.lt_succ_of_le hj⟩) :=
      measurable_pi_apply _
    exact hEval.comp (measurable_iff_comap_le.mpr le_rfl)
  have h𝒢 : 𝒢 i ≤ MeasurableSpace.comap Y inferInstance :=
    iSup₂_le fun j hj => (hY j hj).comap_le
  have hind : Indep (MeasurableSpace.comap Z inferInstance) (𝒢 i) P :=
    indep_of_indep_of_le_right (weightedPrefix_increment_indep μ he hg a t ht i) h𝒢
  obtain ⟨hZLp, hmean, _⟩ := compensatedMark_moments μ
    (weightedMark_measurable he hg (s := Ioc (t i) (t (i + 1))) measurableSet_Ioc)
    (weightedMark_bound hB hbound _)
  have hZm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] Z :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hzero := condExp_indep_eq hZ.comap_le (𝒢.le i) hZm hind
  change (∫ w, Z w ∂P) = 0 at hmean
  rw [hmean] at hzero
  have hsplit : (fun w => X (i + 1) w ^ 2) - (fun w => X i w ^ 2) =
      (fun w => 2 * X i w) * Z + (fun w => Z w ^ 2) := by
    funext w
    have heq : X (i + 1) w = X i w + Z w :=
      weightedPrefix_split μ he hg hB hbound (ha i) (ht (Nat.le_succ i)) w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, heq]
    ring
  rw [hsplit]
  have h2X : MemLp (fun w => 2 * X i w) 2 P := (hLp i).const_mul 2
  have hcross : Integrable ((fun w => 2 * X i w) * Z) P := h2X.integrable_mul hZLp
  have hprod := condExp_mul_of_stronglyMeasurable_left ((hAd i).const_mul 2)
    hcross (hZLp.integrable one_le_two)
  have hnon := condExp_nonneg (μ := P) (m := 𝒢 i)
    (ae_of_all P (fun w => sq_nonneg (Z w)))
  change 0 ≤ᵐ[P] P[((fun w => 2 * X i w) * Z) + (fun w => Z w ^ 2)|𝒢 i]
  filter_upwards [condExp_add hcross hZLp.integrable_sq (𝒢 i), hprod, hzero, hnon]
    with w hw hwp hwz hwn
  change 0 ≤ P[((fun z => 2 * X i z) * Z) + (fun z => Z z ^ 2)|𝒢 i] w
  rw [hw]
  change 0 ≤ P[((fun z => 2 * X i z) * Z)|𝒢 i] w + P[(fun z => Z z ^ 2)|𝒢 i] w
  rw [hwp]
  change 0 ≤ (2 * X i w) * P[Z|𝒢 i] w + P[(fun z => Z z ^ 2)|𝒢 i] w
  rw [hwz, mul_zero, zero_add]
  exact hwn

/-- Doob's finite-grid inequality with the exact terminal integral of the
squared mark weight. -/
theorem weightedPrefix_grid_maximal (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    (a : ℝ) (t : ℕ → ℝ) (ht : Monotone t) (ha : ∀ i, a ≤ t i) (j : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) ^ 2 * (intensityPoisson μ)
      {w | ∃ i ≤ j, (ε : ℝ) ≤ |weightedPrefix μ e g a (t i) w|} ≤
    ENNReal.ofReal (∫ x in e ⁻¹' Icc a (t j), g x ^ 2 ∂μ) := by
  obtain ⟨𝒢, hsub⟩ := weightedPrefix_square_submartingale μ he hg hB hbound a t ht ha
  refine GW.KMONL_5.poisson_prefix_grid_maximal j hsub ?_
  unfold weightedPrefix
  rw [(compensatedMark_moments μ (weightedMark_measurable he hg measurableSet_Icc)
    (weightedMark_bound hB hbound _)).2.2, ← integral_indicator (he measurableSet_Icc)]
  apply le_of_eq
  congr 1
  funext x
  by_cases hx : e x ∈ Icc a (t j) <;> simp [weightedMark, hx]

omit [MeasurableSpace α] in
private theorem weightedMark_right (e g : α → ℝ) (a t : ℝ) (x : α) :
    Tendsto (fun u => weightedMark e g (Icc a u) x) (𝓝[>] t)
      (𝓝 (weightedMark e g (Icc a t) x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : e x ≤ t
  · filter_upwards [self_mem_nhdsWithin (a := t) (s := Ioi t)] with u hu
    simp [weightedMark, indicator, hx, hx.trans hu.le]
  · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hx)] with u hu
    simp [weightedMark, indicator, hx, not_le_of_gt hu.2]

private theorem weightedPrefix_right (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) (a t : ℝ) (w : Configuration α) :
    Tendsto (fun u => weightedPrefix μ e g a u w) (𝓝[>] t)
      (𝓝 (weightedPrefix μ e g a t w)) := by
  unfold weightedPrefix compensatedMark markSum
  apply Tendsto.sub
  · exact tendsto_finset_sum _ fun i _ => weightedMark_right e g a t (w.2 i)
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun _ => (weightedMark_measurable he hg measurableSet_Icc).aestronglyMeasurable)
      (Eventually.of_forall fun u => ae_of_all μ fun x => by
        simpa only [Real.norm_eq_abs] using weightedMark_bound hB hbound (Icc a u) x)
      (integrable_const B) (ae_of_all μ fun x => weightedMark_right e g a t x)

set_option maxHeartbeats 800000 in
private theorem weightedPrefix_failure_eq (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) {a b : ℝ} (hab : a ≤ b) (ε : ℝ) :
    {w | ∃ t ∈ Icc a b, ε < |weightedPrefix μ e g a t w|} =
      ⋃ t : prefixGrid a b, {w | ε < |weightedPrefix μ e g a t w|} := by
  ext w
  simp only [mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht, hfail⟩
    rcases ht.2.eq_or_lt with heq | htb
    · subst t
      exact ⟨⟨b, mem_insert b _⟩, hfail⟩
    have hnear := (weightedPrefix_right μ he hg hB hbound a t w).abs.eventually
      (lt_mem_nhds hfail)
    rw [eventually_nhdsWithin_iff] at hnear
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp hnear
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (show t < min b (t + δ) from
      lt_min htb (lt_add_of_pos_right _ hδ))
    have hqb := hq.trans_le (min_le_left _ _)
    have hdist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
      linarith [hq.trans_le (min_le_right b (t + δ))]
    exact ⟨⟨q, mem_insert_of_mem _ ⟨⟨q, rfl⟩, ht.1.trans htq.le, hqb.le⟩⟩,
      hδU hdist htq⟩
  · rintro ⟨⟨t, ht⟩, hfail⟩
    rcases mem_insert_iff.mp ht with heq | ht
    · subst t
      exact ⟨b, ⟨hab, le_rfl⟩, hfail⟩
    · exact ⟨t, ht.2, hfail⟩

theorem measurableSet_weightedPrefix_failure (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) {a b : ℝ} (hab : a ≤ b) (ε : ℝ) :
    MeasurableSet {w | ∃ t ∈ Icc a b, ε < |weightedPrefix μ e g a t w|} := by
  haveI : Countable (prefixGrid a b) := (prefixGrid_countable a b).to_subtype
  rw [weightedPrefix_failure_eq μ he hg hB hbound hab]
  refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const ?_
  exact ((measurable_markSum (weightedMark_measurable he hg measurableSet_Icc)).sub_const _).abs

set_option maxHeartbeats 800000 in
/-- Each weighted prefix event can be centered at its own tilted intensity.
They are independent under the original Poisson law when the mark supports
of their score weights are disjoint. -/
theorem iIndepSet_weightedPrefix_failure {ι : Type*} [Fintype ι]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : ι → Measure α) [∀ i, IsFiniteMeasure (ν i)]
    (e g : ι → α → ℝ) (he : ∀ i, Measurable (e i)) (hg : ∀ i, Measurable (g i))
    {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) (hbounded : ∀ i x, |g i x| ≤ M i)
    (a b ε : ι → ℝ) (hab : ∀ i, a i ≤ b i) {W : ι → Set α}
    (hW : Pairwise (Disjoint on W)) (hsupport : ∀ i x, x ∉ W i → g i x = 0) :
    iIndepSet (fun i => {w | ∃ t ∈ Icc (a i) (b i),
      ε i < |weightedPrefix (ν i) (e i) (g i) (a i) t w|}) (intensityPoisson μ) := by
  classical
  let Ω := Configuration α
  let P := intensityPoisson μ
  let G (i : ι) := prefixGrid (a i) (b i)
  let A (i : ι) (t : G i) := {w : Ω | ε i < |weightedPrefix (ν i) (e i) (g i) (a i) t w|}
  let B (i : ι) := {w : Ω | ∃ t ∈ Icc (a i) (b i),
    ε i < |weightedPrefix (ν i) (e i) (g i) (a i) t w|}
  have hB (i : ι) : B i = ⋃ t : G i, A i t :=
    weightedPrefix_failure_eq (ν i) (he i) (hg i) (hM i) (hbounded i) (hab i) (ε i)
  haveI (i : ι) : Countable (G i) := (prefixGrid_countable (a i) (b i)).to_subtype
  let T := (i : ι) → Finset (G i)
  let U (F : T) (i : ι) := ⋃ t ∈ F i, A i t
  have hU (i : ι) : Monotone (fun F : T => U F i) := by
    intro F H h w hw
    obtain ⟨t, ht, hw⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t, h i ht, hw⟩
  have hBU (i : ι) : B i = ⋃ F : T, U F i := by
    rw [hB]
    ext w
    simp only [U, mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      let F : T := fun j => if h : j = i then h.symm ▸ {t} else ∅
      exact ⟨F, t, by simp [F], ht⟩
    · rintro ⟨_, t, _, ht⟩
      exact ⟨t, ht⟩
  apply (iIndepSet_iff_meas_biInter fun i => measurableSet_weightedPrefix_failure
    (ν i) (he i) (hg i) (hM i) (hbounded i) (hab i) (ε i)).2
  intro s
  have hfinite (F : T) : P (⋂ i ∈ s, U F i) = ∏ i ∈ s, P (U F i) := by
    let f (i : ι) (t : F i) := weightedMark (e i) (g i) (Icc (a i) (t.val : ℝ))
    have hind := iIndepFun_window_markSums μ f
      (fun i _ => weightedMark_measurable (he i) (hg i) measurableSet_Icc) hW
      (fun i t x hx => by simp [f, weightedMark, indicator, hsupport i x hx])
    let D (i : ι) : Set (F i → ℝ) := ⋃ t : F i, {v |
      ε i < |v t - ∫ x, f i t x ∂(ν i)|}
    have hD (i : ι) : MeasurableSet (D i) :=
      MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
        ((measurable_pi_apply t).sub_const _).abs
    have hpre (i : ι) : (fun w t => markSum (f i t) w) ⁻¹' D i = U F i := by
      ext w
      simp only [mem_preimage, D, mem_iUnion, mem_setOf_eq, U, A,
        weightedPrefix, compensatedMark, f]
      exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩,
        fun ⟨t, ht, hw⟩ => ⟨⟨t, ht⟩, hw⟩⟩
    simpa only [hpre] using hind.measure_inter_preimage_eq_mul s (fun i _ => hD i)
  have hmono : Monotone (fun F : T => ⋂ i ∈ s, U F i) := by
    intro F H h w hw
    exact mem_iInter₂.mpr fun i hi => hU i h (mem_iInter₂.mp hw i hi)
  have hlimit : (⋃ F : T, ⋂ i ∈ s, U F i) = ⋂ i ∈ s, B i := by
    ext w
    constructor
    · intro hw
      obtain ⟨F, hF⟩ := mem_iUnion.mp hw
      exact mem_iInter₂.mpr fun i hi => (hBU i).symm ▸
        mem_iUnion.mpr ⟨F, mem_iInter₂.mp hF i hi⟩
    · intro hw
      have hchoice (i : ι) : ∃ F : T, i ∈ s → w ∈ U F i := by
        by_cases hi : i ∈ s
        · have hb' := mem_iInter₂.mp hw i hi
          rw [hBU] at hb'
          obtain ⟨F, hF⟩ := mem_iUnion.mp hb'
          exact ⟨F, fun _ => hF⟩
        · exact ⟨⊥, fun h => (hi h).elim⟩
      choose F hF using hchoice
      exact mem_iUnion.mpr ⟨fun i => F i i, mem_iInter₂.mpr fun i hi => hF i hi⟩
  have hleft := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hlimit] at hleft
  have hright := ENNReal.tendsto_finset_prod_of_ne_top s
    (fun i _ => by
      have h := tendsto_measure_iUnion_atTop (μ := P) (hU i)
      rwa [← hBU i] at h)
    (fun i _ => measure_ne_top P (B i))
  exact tendsto_nhds_unique hleft (by simpa only [Function.comp_apply, ← hfinite] using hright)

/-- Doob's bound also holds for all real endpoints of the window. -/
theorem weightedPrefix_maximal (μ : Measure α) [IsFiniteMeasure μ]
    {e g : α → ℝ} (he : Measurable e) (hg : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    {a b : ℝ} (hab : a ≤ b) {ε : ℝ≥0} (hε : ε ≠ 0) :
    (intensityPoisson μ) {w | ∃ t ∈ Icc a b, (ε : ℝ) < |weightedPrefix μ e g a t w|} ≤
      ENNReal.ofReal (∫ x in e ⁻¹' Icc a b, g x ^ 2 ∂μ) / (ε : ℝ≥0∞)^2 := by
  classical
  haveI : Countable (prefixGrid a b) := (prefixGrid_countable a b).to_subtype
  let A (u : prefixGrid a b) := {w | (ε : ℝ) < |weightedPrefix μ e g a u w|}
  let U (T : Finset (prefixGrid a b)) := ⋃ u ∈ T, A u
  have heq : (⋃ u, A u) = ⋃ T, U T := by
    ext w
    simp only [U, mem_iUnion]
    exact ⟨fun ⟨u, hu⟩ => ⟨{u}, u, Finset.mem_singleton_self u, hu⟩,
      fun ⟨_, u, _, hu⟩ => ⟨u, hu⟩⟩
  have hU : Monotone U := fun T₁ T₂ h => by
    intro w hw
    obtain ⟨u, hu, hw⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨u, h hu, hw⟩
  rw [weightedPrefix_failure_eq μ he hg hB hbound hab, show (⋃ u : prefixGrid a b, _) = ⋃ u, A u from rfl,
    heq, hU.measure_iUnion]
  apply iSup_le
  intro T
  let embed := T.orderEmbOfFin (k := T.card) rfl
  have hmem (u : prefixGrid a b) : (u : ℝ) ∈ Icc a b := by
    rcases mem_insert_iff.mp u.property with hu | hu
    · exact ⟨hab.trans hu.ge, hu.le⟩
    · exact hu.2
  let t (i : ℕ) : ℝ := if hi : i < T.card then (embed ⟨i, hi⟩ : ℝ) else b
  have ht (i : ℕ) : t i ∈ Icc a b := by
    by_cases hi : i < T.card
    · simpa only [t, dif_pos hi] using hmem (embed ⟨i, hi⟩)
    · simpa only [t, dif_neg hi] using (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have htmono : Monotone t := by
    intro i j hij
    by_cases hj : j < T.card
    · have hi := hij.trans_lt hj
      simpa only [t, dif_pos hi, dif_pos hj] using
        (embed.monotone (show (⟨i, hi⟩ : Fin T.card) ≤ ⟨j, hj⟩ from hij))
    · simpa only [t, dif_neg hj] using (ht i).2
  have htb : t T.card = b := by simp [t]
  have hmax := weightedPrefix_grid_maximal μ he hg hB hbound a t htmono
    (fun i => (ht i).1) T.card ε
  rw [htb] at hmax
  have hcover : U T ⊆ {w | ∃ i ≤ T.card, (ε : ℝ) ≤ |weightedPrefix μ e g a (t i) w|} := by
    intro w hw
    obtain ⟨u, hu, hbad⟩ := mem_iUnion₂.mp hw
    have hu' : u ∈ range embed := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := hu'
    exact ⟨i, i.isLt.le, by simpa only [t, dif_pos i.isLt] using hbad.le⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (by exact_mod_cast hε)))
    (Or.inl (by simp)), mul_comm]
  exact (mul_le_mul_left' (measure_mono hcover) _).trans hmax

#print axioms weightedPrefix_square_submartingale
#print axioms weightedPrefix_grid_maximal
#print axioms measurableSet_weightedPrefix_failure
#print axioms iIndepSet_weightedPrefix_failure
#print axioms weightedPrefix_maximal

end
end GW.LEANFULLB
