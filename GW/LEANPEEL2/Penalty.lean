import GW.LEANPEEL2.Buckets

/-! A measurable terminal penalty of the actual occupied-cell sample. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANJ4C LEANBRK FG_GWC4

noncomputable section

/-- The discarded count is a fit-free marked rectangle count. -/
theorem shortRow_eq_indicator (W B : Set ℝ) (t : ℝ) (o : Observation) :
    shortRow W B t o = (eligible false (W ∩ Iic t) B).indicator (fun _ => 1) o := by
  classical
  obtain ⟨v,i⟩ := o
  let a := v.val 0
  let c := v.val 1
  have hpair : visitPair v = (a,c) := rfl
  have hlast : occupied v (2 : Fin 3) = .inr (.inr c) := occupied_last v
  have hmiddle : occupied v (1 : Fin 3) = .inr (.inl (a,c)) := occupied_middle v (0 : Fin 1)
  fin_cases i
  · simp [shortRow, reduce, boundaryShort, eligible]
  · change shortRow W B t (v,1) = _
    by_cases h : a ∈ W ∧ c ∈ B
    · by_cases ht : a ≤ t <;>
        simp [shortRow, reduce, hmiddle, boundaryShort, eligible, visits_false, hpair, h.1, h.2,
          indicator_apply, ht]
    · have h' : ¬ ((a ∈ W ∧ a ≤ t) ∧ c ∈ B) := fun ⟨ha,hc⟩ => h ⟨ha.1,hc⟩
      simp [shortRow, reduce, hmiddle, boundaryShort, eligible, visits_false, hpair, h, h',
        indicator_apply]
  · change shortRow W B t (v,2) = _
    simp [shortRow, reduce, hlast, boundaryShort, eligible]

/-- The fit-free marked payoff of a retained record. -/
def retainedPayoff (W B : Set ℝ) (G : Observation → ℝ → ℝ) (o : Observation) : ℝ :=
  ((boundaryMark id W B (reduce o)).map fun (t,_) => G o t).getD 0

open Classical in
private theorem retainedPayoff_eq (W B : Set ℝ) (G : Observation → ℝ → ℝ)
    (o : Observation) :
    retainedPayoff W B G o =
      if o.2 = 0 then if (visitPair o.1).1 ∈ W then G o (visitPair o.1).1 else 0
      else if o.2 = 1 then
        if (visitPair o.1).1 ∈ W ∧ (visitPair o.1).2 ∉ B then G o (visitPair o.1).1
        else if (visitPair o.1).2 ∈ W ∧ (visitPair o.1).1 ∉ B then G o (visitPair o.1).2
        else 0
      else if (visitPair o.1).2 ∈ W then G o (visitPair o.1).2 else 0 := by
  classical
  obtain ⟨v,i⟩ := o
  let a := v.val 0
  let c := v.val 1
  have hpair : visitPair v = (a,c) := rfl
  have hfirst : occupied v (0 : Fin 3) = .inl a := rfl
  have hlast : occupied v (2 : Fin 3) = .inr (.inr c) := occupied_last v
  have hmiddle : occupied v (1 : Fin 3) = .inr (.inl (a,c)) := occupied_middle v (0 : Fin 1)
  fin_cases i
  · change retainedPayoff W B G (v,0) = _
    by_cases h : a ∈ W <;> simp [retainedPayoff, reduce, hfirst, boundaryMark, hpair, h]
  · change retainedPayoff W B G (v,1) = _
    by_cases ha : a ∈ W ∧ c ∉ B <;> by_cases hc : c ∈ W ∧ a ∉ B <;>
      simp [retainedPayoff, reduce, hmiddle, boundaryMark, hpair, ha, hc]
  · change retainedPayoff W B G (v,2) = _
    by_cases h : c ∈ W <;> simp [retainedPayoff, reduce, hlast, boundaryMark, hpair, h]

/-- Decompose the terminal penalty into the fit-free row damping
and the clipped terminal short count. -/
theorem scaled_terminal_penalty_eq {n : ℕ} (s : Sample n) {W B : Set ℝ}
    (H : Observation → ℝ → ℝ) (w : ℝ → ℝ) {x r η t : ℝ} (hr : 0 < r)
    (hcut : W ⊆ Iic t) :
    r * boundaryPenalty s id w W B (fun i => H (s i)) x r η =
      ∑ i, (retainedPayoff W B (fun o v => r^2 * H o v * Real.exp (-(w v-x)/r))
        (s i) + η * shortRow W B t (s i)) := by
  classical
  let G (o : Observation) (v : ℝ) := r^2 * H o v * Real.exp (-(w v-x)/r)
  rw [boundaryPenalty, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let A := boundaryMark id W B (reduce (s i))
  let D := boundaryShort W B (reduce (s i))
  have hd (v : ℝ) (h : D = some v) : v ≤ t := by
    change boundaryShort W B (reduce (s i)) = some v at h
    generalize reduce (s i) = c at h
    rcases c with a | (⟨a,b⟩ | b)
    · simp [boundaryShort] at h
    · by_cases ha : a ∈ W ∧ b ∈ B
      · simp [boundaryShort, ha] at h
        rw [← h]
        exact hcut ha.1
      · simp [boundaryShort, ha] at h
    · simp [boundaryShort] at h
  cases ha : A with
  | none =>
    cases hD : D with
    | none =>
      simp [retainedPayoff, shortRow, show boundaryMark id W B (reduce (s i)) = none from ha,
        show boundaryShort W B (reduce (s i)) = none from hD]
    | some v =>
      simp [retainedPayoff, shortRow, show boundaryMark id W B (reduce (s i)) = none from ha,
        show boundaryShort W B (reduce (s i)) = some v from hD, hd v hD, hr.ne']
      field_simp [hr.ne']
  | some tm =>
    obtain ⟨v,m⟩ := tm
    change A = some (v,m) at ha
    cases hD : D with
    | none =>
      simp [retainedPayoff, shortRow, G, show boundaryMark id W B (reduce (s i)) = _ from ha,
        show boundaryShort W B (reduce (s i)) = none from hD]
      ring
    | some d =>
      simp [retainedPayoff, shortRow, G, show boundaryMark id W B (reduce (s i)) = _ from ha,
        show boundaryShort W B (reduce (s i)) = some d from hD, hd d hD]
      field_simp [hr.ne']
      ring

/-- The terminal penalty is a nonnegative, bounded, measurable sum when
the fit-free row envelope is nonnegative and bounded on both visits. -/
theorem terminal_penalty_integrable (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {W B : Set ℝ} (hW : MeasurableSet W) (hB : MeasurableSet B)
    {H : Observation → ℝ → ℝ} (w : ℝ → ℝ) (hw : Measurable w)
    {x r η t C : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hH : ∀ j : Fin 2, Measurable (fun o : Observation => H o (o.1.val j)))
    (hbound : ∀ (o : Observation) (j : Fin 2),
      0 ≤ r^2 * H o (o.1.val j) * Real.exp (-(w (o.1.val j) - x) / r) ∧
      r^2 * H o (o.1.val j) * Real.exp (-(w (o.1.val j) - x) / r) ≤ C)
    (hcut : W ⊆ Iic t) :
    let penalty (s : Sample n) := r * boundaryPenalty s id w W B (fun i => H (s i)) x r η
    Measurable penalty ∧ Integrable penalty (sampleLaw μ id n) ∧ ∀ s, 0 ≤ penalty s := by
  classical
  dsimp only
  let G (o : Observation) (v : ℝ) := r^2 * H o v * Real.exp (-(w v-x)/r)
  have hv (j : Fin 2) : Measurable (fun o : Observation => o.1.val j) :=
    (measurable_visit j).comp measurable_fst
  have hG (j : Fin 2) : Measurable (fun o : Observation => G o (o.1.val j)) :=
    (measurable_const.mul (hH j)).mul ((((hw.comp (hv j)).sub_const x).neg.div_const r).exp)
  have hmeas : Measurable (retainedPayoff W B G) := by
    have hp (i : Fin 3) : MeasurableSet {o : Observation | o.2 = i} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have he (j : Fin 2) (S : Set ℝ) (hS : MeasurableSet S) :=
      (hv j) hS
    convert ((hG 0).ite (he 0 W hW) measurable_const).ite (hp 0)
      (((hG 0).ite ((he 0 W hW).inter (he 1 B hB).compl)
        ((hG 1).ite ((he 1 W hW).inter (he 0 B hB).compl) measurable_const)).ite
          (hp 1) ((hG 1).ite (he 1 W hW) measurable_const)) using 1
    exact funext (retainedPayoff_eq W B G)
  have hG₀ (o : Observation) : 0 ≤ retainedPayoff W B G o ∧ retainedPayoff W B G o ≤ C := by
    rw [retainedPayoff_eq]
    split_ifs <;> first | exact hbound o 0 | exact hbound o 1 | exact ⟨le_rfl,hC⟩
  have hs (o : Observation) : 0 ≤ shortRow W B t o ∧ shortRow W B t o ≤ 1 := by
    rw [shortRow_eq_indicator, indicator_apply]
    split_ifs <;> norm_num
  have hshort : Measurable (shortRow W B t) := by
    rw [funext (shortRow_eq_indicator W B t)]
    exact measurable_const.indicator (measurable_eligible false (hW.inter measurableSet_Iic) hB)
  have hrow (s : Sample n) :
      r * boundaryPenalty s id w W B (fun i => H (s i)) x r η =
        ∑ i, (retainedPayoff W B G (s i) + η * shortRow W B t (s i)) :=
    scaled_terminal_penalty_eq s H w hr hcut
  simp_rw [hrow]
  have hmeas' : Measurable fun s : Sample n =>
      ∑ i, (retainedPayoff W B G (s i) + η * shortRow W B t (s i)) :=
    Finset.measurable_sum _ fun i _ =>
      (hmeas.comp (measurable_pi_apply i)).add (measurable_const.mul (hshort.comp (measurable_pi_apply i)))
  have hnonneg (s : Sample n) :
      0 ≤ ∑ i, (retainedPayoff W B G (s i) + η * shortRow W B t (s i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (hG₀ (s i)).1 (mul_nonneg hη (hs (s i)).1)
  refine ⟨hmeas', ⟨hmeas'.aestronglyMeasurable, ?_⟩, hnonneg⟩
  letI := sampleLaw_probability μ validCDF_id n
  apply hasFiniteIntegral_of_bounded (C := n*(C+η))
  apply ae_of_all
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg s)]
  calc
    _ ≤ ∑ _ : Fin n, (C+η) := Finset.sum_le_sum fun i _ =>
      add_le_add (hG₀ (s i)).2 (by simpa using mul_le_mul_of_nonneg_left (hs (s i)).2 hη)
    _ = _ := by simp [mul_add]

/-- Under the compact sampling law the short count has expectation
at most a constant times the parent length times the square of the
cutoff. The same terminal count dominates every prefix count. -/
theorem terminal_short_count_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (n : ℕ) {l u y b : ℝ} (hlu : l ≤ u) (hb : 0 ≤ b)
    (hlo : y-b ≤ l) (hhi : u ≤ y+b) :
    (∫ s : Sample n, ∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) u (s i)
      ∂sampleLaw μ id n) ≤ 4 * n * M * (u-l)*b^2 := by
  classical
  let W := Ico l u
  let B := Ioo (y-b) (y+b)
  let E := eligible false (W ∩ Iic u) B
  have hE : MeasurableSet E :=
    measurable_eligible false (measurableSet_Ico.inter measurableSet_Iic) measurableSet_Ioo
  let g : Observation → ℝ := E.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hE
  have heq (o : Observation) : shortRow W B u o = g o := shortRow_eq_indicator W B u o
  change (∫ s : Sample n, ∑ i, shortRow W B u (s i) ∂sampleLaw μ id n) ≤ _
  simp_rw [heq]
  letI := sampleLaw_probability μ validCDF_id n
  have hi (i : Fin n) : Integrable (fun s : Sample n => g (s i)) (sampleLaw μ id n) := by
    apply (integrable_const (1 : ℝ)).mono' (hg.comp (measurable_pi_apply i)).aestronglyMeasurable
    apply ae_of_all
    intro s
    change |E.indicator (fun _ => (1 : ℝ)) (s i)| ≤ 1
    rw [indicator_apply]
    split_ifs <;> norm_num
  rw [integral_finset_sum _ (fun i _ => hi i)]
  have hmean (i : Fin n) :
      (∫ s : Sample n, g (s i) ∂sampleLaw μ id n) = (observationLaw μ id).real E := by
    have hproj : Measurable (fun s : Sample n => s i) := measurable_pi_apply i
    have hm := integral_map (μ := sampleLaw μ id n) hproj.aemeasurable hg.aestronglyMeasurable
    rw [(LEANH1.sample_iid μ n).2 i] at hm
    rw [← hm]
    simp [g, integral_indicator hE, setIntegral_const]
  simp_rw [hmean]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmass := eligible_mass_le μ hJ hμ hM₀ hM false
    (v₀ := y-b) (v₁ := y+b) (D := 2*b) hlu (by linarith) (by positivity)
    (show W ∩ Iic u ⊆ Icc l u from fun _ ht => ⟨ht.1.1, ht.1.2.le⟩)
    Ioo_subset_Icc_self
    (fun t ht v hv => abs_le.mpr ⟨by linarith [ht.2,hv.1], by linarith [ht.1,hv.2]⟩)
  calc
    _ ≤ n * (M * (2*b) * ((u-l) * (y+b-(y-b)))) :=
      mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)
    _ = _ := by ring

/-- Monotonicity at the end of the local ball yields a relative gap
in the remote region. No pointwise fit error in that region is needed. -/
theorem middle_buffer_of_local_ball {F : ℝ → ℝ} (hF : Monotone F)
    {y v D b a m q : ℝ} (hb : 0 < b) (hD : b ≤ D) (hD₁ : D ≤ 1)
    (hbuf : 2*(a+m) ≤ b) (hq : |q-y| ≤ a)
    (hv : |v-y| ≤ 1)
    (hball : ∀ z, |z-y| ≤ D → |F z-z| ≤ m) :
    (y+b ≤ v → D/2*(v-y) ≤ F v-q) ∧
    (v ≤ y-b → D/2*(y-v) ≤ q-F v) := by
  have hmin {z : ℝ} (hz : b ≤ z) (hz₁ : z ≤ 1) :
      b ≤ min z D ∧ D*z ≤ min z D := by
    have hz₀ : 0 ≤ z := hb.le.trans hz
    exact ⟨le_min hz hD, le_min
      (by simpa using mul_le_mul_of_nonneg_right hD₁ hz₀)
      (by simpa using mul_le_mul_of_nonneg_left hz₁ (hb.le.trans hD))⟩
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  constructor
  · intro hv'
    have hv₀ : 0 ≤ v-y := by linarith
    let d := min (v-y) D
    obtain ⟨hb',hDz⟩ := hmin (show b ≤ v-y by linarith) (by rwa [abs_of_nonneg hv₀] at hv)
    change b ≤ d at hb'
    change D*(v-y) ≤ d at hDz
    have hd : 0 ≤ d := hb.le.trans hb'
    have hf := (abs_le.mp (hball (y+d) (by rw [add_sub_cancel_left, abs_of_nonneg hd]; exact min_le_right _ _))).1
    have hmono := hF (show y+d ≤ v by linarith [min_le_left (v-y) D])
    change D/2*(v-y) ≤ F v-q
    linarith only [hb',hDz,hbuf,hf,hmono,hq₂]
  · intro hv'
    have hv₀ : 0 ≤ y-v := by linarith
    let d := min (y-v) D
    obtain ⟨hb',hDz⟩ := hmin (show b ≤ y-v by linarith)
      (by rwa [abs_sub_comm, abs_of_nonneg hv₀] at hv)
    change b ≤ d at hb'
    change D*(y-v) ≤ d at hDz
    have hd : 0 ≤ d := hb.le.trans hb'
    have hf := (abs_le.mp (hball (y-d) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd]; exact min_le_right _ _))).2
    have hmono := hF (show v ≤ y-d by linarith [min_le_left (y-v) D])
    change D/2*(y-v) ≤ q-F v
    linarith only [hb',hDz,hbuf,hf,hmono,hq₁]

/-- The lower bound on a retained gap extends over the full comparison
segment, so it gives a deterministic damping envelope for the two
middle marks. -/
theorem retained_middle_direction_of_ball {F : ℝ → ℝ} (hF : Monotone F)
    {x r η y v t w D b a m : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hx : x < w)
    (hb : 0 < b) (hD : b ≤ D) (hD₁ : D ≤ 1) (hbuf : 2*(a+m) ≤ b)
    (hlev : ∀ q ∈ uIcc w (F t), |q-y| ≤ a) (hv : |v-y| ≤ 1)
    (hball : ∀ z, |z-y| ≤ D → |F z-z| ≤ m) :
    let G := (D/2*|v-y|)^2
    let remainder := r * G⁻¹ * Real.exp (-(w-x)/r)
    (y+b ≤ v →
      LeanHalv.psi x r η (F t) * (LEANSW.Mark.upperPartner (F v)).score w - remainder ≤
        LeanHalv.psi x r η (F t) * (LEANSW.Mark.upperPartner (F v)).score (F t)) ∧
    (v ≤ y-b →
      LeanHalv.psi x r η (F t) * (LEANSW.Mark.lowerPartner (F v)).score w - remainder ≤
        LeanHalv.psi x r η (F t) * (LEANSW.Mark.lowerPartner (F v)).score (F t)) := by
  dsimp only
  constructor
  · intro hv'
    rw [abs_of_nonneg (show 0 ≤ v-y by linarith)]
    exact retained_score_of_gap _ hr hη hx
      (show 0 < D/2*(v-y) from mul_pos (by linarith) (by linarith))
      (fun q hq => (middle_buffer_of_local_ball hF hb hD hD₁ hbuf (hlev q hq) hv hball).1 hv')
  · intro hv'
    rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ y-v by linarith)]
    exact retained_score_of_gap _ hr hη hx
      (show 0 < D/2*(y-v) from mul_pos (by linarith) (by linarith))
      (fun q hq => (middle_buffer_of_local_ball hF hb hD hD₁ hbuf (hlev q hq) hv hball).2 hv')

/-- A short mark in a true prefix belongs to a covering parent ending
strictly later. Only the two deterministic endpoint comparisons enter. -/
theorem shortRow_le_covering_parent {l t u v : ℝ} {B : Set ℝ}
    (htv : t ≤ v) (o : Observation)
    (hend : o.1.val 0 ≠ v) :
    shortRow (Ico l u) B t o ≤ shortRow (Ico l v) B v o := by
  classical
  simp only [shortRow_eq_indicator]
  rw [indicator_apply, indicator_apply]
  split_ifs with h h'
  · exact le_rfl
  · exfalso
    apply h'
    have hc : (visits false o).1 ≠ v := hend
    have hl : (visits false o).1 ≤ v := h.2.1.2.trans htv
    exact ⟨h.1, ⟨⟨h.2.1.1.1, lt_of_le_of_ne hl hc⟩,hl⟩, h.2.2⟩
  · exact zero_le_one
  · exact le_rfl

/-- The exponential damping uses an effective window of length `2*r`,
even when the terminal point is at a growing distance. -/
theorem midpoint_exponential_integral_le {l u x r : ℝ} (hr : 0 < r) (hlu : l ≤ u) :
    (∫ v in Ioc l u, Real.exp (-(v-x)/(2*r))) ≤
      2*r * Real.exp (-(l-x)/(2*r)) := by
  let f (v : ℝ) := -(2*r) * Real.exp (-(v-x)/(2*r))
  have hdiff (v : ℝ) : HasDerivAt f (Real.exp (-(v-x)/(2*r))) v := by
    have h := ((((hasDerivAt_id v).sub_const x).neg.div_const (2*r)).exp).const_mul (-(2*r))
    convert h using 1
    field_simp [hr.ne']
  have hfc (v : ℝ) : ContinuousAt (fun v => Real.exp (-(v-x)/(2*r))) v := by
    fun_prop
  rw [← intervalIntegral.integral_of_le hlu,
    intervalIntegral.integral_deriv_eq_sub' f (funext (fun v => (hdiff v).deriv))
      (fun v _ => (hdiff v).differentiableAt) (fun v _ => (hfc v).continuousWithinAt)]
  dsimp [f]
  have hnonneg : 0 ≤ 2*r*Real.exp (-(u-x)/(2*r)) := by positivity
  linarith only [hnonneg]

#print axioms shortRow_eq_indicator
#print axioms scaled_terminal_penalty_eq
#print axioms terminal_penalty_integrable
#print axioms terminal_short_count_mean
#print axioms middle_buffer_of_local_ball
#print axioms retained_middle_direction_of_ball
#print axioms shortRow_le_covering_parent
#print axioms midpoint_exponential_integral_le

end
end GW.LEANPEEL2
