import GW.LEANFCLT3.Reconstruction

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology

namespace GW.LEANG4

variable {T : Type*}

/-- A witness anywhere in the window beats the whole comparison set by a
uniform margin. For bounded scores this gives a strict difference of infima. -/
def Beats (S : Set T) (a : ℝ) (f : T → ℝ) : Prop :=
  ∃ t : T, ∃ m > a, ∀ s ∈ S, f t + m ≤ f s

theorem beats_imp_gap {S : Set T} {a : ℝ} {f : T → ℝ} (hS : S.Nonempty)
    (hb : BddBelow (range f)) (h : Beats S a f) :
    a < sInf (f '' S) - sInf (range f) := by
  obtain ⟨t, m, hm, ht⟩ := h
  have hl := le_csInf (hS.image f) (show ∀ b ∈ f '' S, f t + m ≤ b from
    fun _ ⟨s, hs, he⟩ ↦ he ▸ ht s hs)
  have hu := csInf_le hb (mem_range_self t)
  linarith

private theorem beats_of_close {S : Set T} {a η : ℝ} {f g : T → ℝ}
    (h : Beats S (a + 2 * η) f) (hd : ∀ t, dist (f t) (g t) ≤ η) :
    Beats S a g := by
  obtain ⟨t, m, hm, ht⟩ := h
  refine ⟨t, m - 2 * η, by linarith, fun s hs ↦ ?_⟩
  have h₁ := (abs_le.mp (by simpa only [Real.dist_eq] using hd t)).1
  have h₂ := (abs_le.mp (by simpa only [Real.dist_eq] using hd s)).2
  linarith [ht s hs]

variable [MetricSpace T] [CompactSpace T]

theorem isOpen_beats (S : Set T) (a : ℝ) :
    IsOpen {f : C(T, ℝ) | Beats S a f} := by
  apply Metric.isOpen_iff.mpr
  rintro f ⟨t, m, hm, ht⟩
  refine ⟨(m - a) / 4, by linarith, fun g hg ↦ ?_⟩
  apply beats_of_close (η := (m - a) / 4) ⟨t, m, by linarith, ht⟩
  intro s
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hnorm : ‖f - g‖ ≤ (m - a) / 4 := by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hg).le
  exact (ContinuousMap.norm_coe_le_norm (f - g) s).trans hnorm

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)]

/-- Portmanteau on a reconstruction, with slack for its outer-probability
error. The original score itself need not be a measurable path-valued map. -/
theorem eventually_gap_of_reconstruction
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    {F : ℕ → Ω → T → ℝ} {G : ℕ → Ω → C(T, ℝ)} {X : Θ → C(T, ℝ)}
    (hG : ∀ n, Measurable (G n)) (hX : Measurable X)
    (hw : Tendsto (fun n ↦ (P n).map (hG n).aemeasurable) atTop
      (𝓝 (Q.map hX.aemeasurable)))
    (hb : ∀ n ω, BddBelow (range (F n ω)))
    {S : Set T} (hS : S.Nonempty) {a η ε : ℝ} (hε : 0 < ε)
    (herr : ∀ᶠ n in atTop, (P n : Measure Ω)
      {ω | ∃ t, η < dist (G n ω t) (F n ω t)} ≤ ENNReal.ofReal (ε / 2)) :
    ∀ᶠ n in atTop,
      (Q : Measure Θ).real {ω | Beats S (a + 2 * η) (X ω)} - ε ≤
        (P n : Measure Ω).real
          {ω | a < sInf (F n ω '' S) - sInf (range (F n ω))} := by
  let U : Set C(T, ℝ) := {f | Beats S (a + 2 * η) f}
  have ho : IsOpen U := isOpen_beats _ _
  let q := (Q : Measure Θ).real (X ⁻¹' U)
  by_cases hq : q ≤ ε
  · exact Eventually.of_forall fun n ↦ (sub_nonpos.mpr hq).trans measureReal_nonneg
  have hm (n : ℕ) : ((P n).map (hG n).aemeasurable : Measure C(T, ℝ)) U =
      (P n : Measure Ω) ((G n) ⁻¹' U) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hG n) ho.measurableSet]
  have hmQ : (Q.map hX.aemeasurable : Measure C(T, ℝ)) U =
      (Q : Measure Θ) (X ⁻¹' U) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hX ho.measurableSet]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho
  simp_rw [hm, hmQ] at hlim
  have hlt : ENNReal.ofReal (q - ε / 2) < (Q : Measure Θ) (X ⁻¹' U) := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < q)).mpr (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hlim), herr] with n hn he
  let A := {ω | a < sInf (F n ω '' S) - sInf (range (F n ω))}
  let B := {ω | ∃ t, η < dist (G n ω t) (F n ω t)}
  have hsub : (G n) ⁻¹' U ⊆ A ∪ B := by
    intro ω hω
    by_cases hbad : ω ∈ B
    · exact Or.inr hbad
    exact Or.inl (beats_imp_gap hS (hb n ω)
      (beats_of_close hω (fun t ↦ le_of_not_gt (fun ht ↦ hbad ⟨t, ht⟩))))
  have hmass := ((measure_mono hsub).trans (measure_union_le A B) :
      (P n : Measure Ω) ((G n) ⁻¹' U) ≤ (P n : Measure Ω) A + (P n : Measure Ω) B)
  have hn' := ENNReal.toReal_mono (measure_ne_top _ _) hn.le
  have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hm' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmass
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q - ε / 2)] at hn'
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 2)] at he'
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm'
  change q - ε ≤ ((P n : Measure Ω) A).toReal
  linarith

omit [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] in
/-- Exhaust one sign event by a countable family of strict gaps. The comparison
set shrinks while the threshold decreases. The compact path minimum may
depend on the outcome and only needs to be strict almost surely. -/
private theorem exists_gap_budget (Q : ProbabilityMeasure Θ)
    (X : Θ → C(T, ℝ)) (Y : Θ → T) (coord : T → ℝ) (hc : Continuous coord)
    (hS : ∃ t, coord t ≤ 0)
    (hmin : ∀ᵐ ω ∂(Q : Measure Θ), ∀ t ≠ Y ω, X ω (Y ω) < X ω t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, (Q : Measure Θ).real {ω | 0 < coord (Y ω)} - ε ≤
      (Q : Measure Θ).real {ω | Beats {t | coord t ≤ d} (4 * d) (X ω)} := by
  let d (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  let E (k : ℕ) : Set Θ := {ω | Beats {t | coord t ≤ d k} (4 * d k) (X ω)}
  have hmono : Monotone E := by
    intro k l hkl ω hω
    have hdk : d l ≤ d k := one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (by exact_mod_cast hkl) 1)
    obtain ⟨t, m, hm, ht⟩ := hω
    exact ⟨t, m, by linarith, fun s hs ↦ ht s (hs.trans hdk)⟩
  have hsub : (Q : Measure Θ) {ω | 0 < coord (Y ω)} ≤ (Q : Measure Θ) (⋃ k, E k) := by
    apply measure_mono_ae
    filter_upwards [hmin] with ω hω hsign
    change 0 < coord (Y ω) at hsign
    let S := {t | coord t ≤ coord (Y ω) / 2}
    have hcompact : IsCompact S := (isClosed_le hc continuous_const).isCompact
    have hnonempty : S.Nonempty := by
      obtain ⟨t, ht⟩ := hS
      exact ⟨t, ht.trans (by linarith)⟩
    obtain ⟨v, hv, hvmin⟩ := hcompact.exists_isMinOn hnonempty (X ω).continuous.continuousOn
    have hne : v ≠ Y ω := by
      intro he
      have hv' : coord v ≤ coord (Y ω) / 2 := hv
      rw [he] at hv'
      linarith
    have hpos := sub_pos.mpr (hω v hne)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (lt_min (by positivity : 0 < coord (Y ω) / 2)
        (by positivity : 0 < (X ω v - X ω (Y ω)) / 4))
    change d k < _ at hk
    apply mem_iUnion.mpr
    refine ⟨k, Y ω, X ω v - X ω (Y ω), by linarith [lt_of_lt_of_le hk (min_le_right _ _)],
      fun s hs ↦ ?_⟩
    have hs' : s ∈ S := hs.trans (lt_of_lt_of_le hk (min_le_left _ _)).le
    have hvs : X ω v ≤ X ω s := hvmin hs'
    linarith
  have ht : Tendsto (fun k ↦ (Q : Measure Θ).real (E k)) atTop
      (𝓝 ((Q : Measure Θ).real (⋃ k, E k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  have hlt : (Q : Measure Θ).real {ω | 0 < coord (Y ω)} - ε <
      (Q : Measure Θ).real (⋃ k, E k) := by
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) hsub
    exact (sub_lt_self _ hε).trans_le hh
  obtain ⟨k, hk⟩ := (ht.eventually_const_lt hlt).exists
  exact ⟨d k, hd k, hk.le⟩

/-- For both signs, choose one pair of positive tolerances in the fixed window.
The same pair works eventually for the original scores. -/
theorem eventually_two_strict_gaps
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    {F : ℕ → Ω → T → ℝ} {G : ℕ → Ω → C(T, ℝ)} {X : Θ → C(T, ℝ)}
    (hG : ∀ n, Measurable (G n)) (hX : Measurable X)
    (hw : Tendsto (fun n ↦ (P n).map (hG n).aemeasurable) atTop
      (𝓝 (Q.map hX.aemeasurable)))
    (hb : ∀ n ω, BddBelow (range (F n ω)))
    (herr : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∀ᶠ n in atTop, (P n : Measure Ω)
      {ω | ∃ t, a < dist (G n ω t) (F n ω t)} ≤ e)
    (Y : Θ → T) (coord : T → ℝ) (hc : Continuous coord)
    (hleft : ∃ t, coord t ≤ 0) (hright : ∃ t, 0 ≤ coord t)
    (hmin : ∀ᵐ ω ∂(Q : Measure Θ), ∀ t ≠ Y ω, X ω (Y ω) < X ω t)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ δ ξ : ℝ, 0 < δ ∧ δ < D ∧ 0 < ξ ∧ ∀ᶠ n in atTop,
      (Q : Measure Θ).real {ω | 0 < coord (Y ω)} - ε ≤
        (P n : Measure Ω).real {ω | 2 * ξ <
          sInf (F n ω '' {t | coord t ≤ δ}) - sInf (range (F n ω))} ∧
      (Q : Measure Θ).real {ω | coord (Y ω) < 0} - ε ≤
        (P n : Measure Ω).real {ω | 2 * ξ <
          sInf (F n ω '' {t | -coord t ≤ δ}) - sInf (range (F n ω))} := by
  have hright' : ∃ t, -coord t ≤ 0 := by simpa only [neg_nonpos] using hright
  obtain ⟨d₁, hd₁, hp₁⟩ := exists_gap_budget Q X Y coord hc hleft hmin (half_pos hε)
  obtain ⟨d₂, hd₂, hp₂⟩ := exists_gap_budget Q X Y (fun t ↦ -coord t)
    hc.neg hright' hmin (half_pos hε)
  let d := min (D / 2) (min d₁ d₂)
  have hd : 0 < d := lt_min (half_pos hD) (lt_min hd₁ hd₂)
  have hdD : d < D := (min_le_left _ _).trans_lt (half_lt_self hD)
  refine ⟨d, d, hd, hdD, hd, ?_⟩
  have hside (c : T → ℝ) (hcs : ∃ t, c t ≤ 0) {b : ℝ} (hb' : 0 < b)
      (hdb : d ≤ b)
      (hp : (Q : Measure Θ).real {ω | 0 < c (Y ω)} - ε / 2 ≤
        (Q : Measure Θ).real {ω | Beats {t | c t ≤ b} (4 * b) (X ω)}) :
      ∀ᶠ n in atTop, (Q : Measure Θ).real {ω | 0 < c (Y ω)} - ε ≤
        (P n : Measure Ω).real {ω | 2 * d <
          sInf (F n ω '' {t | c t ≤ d}) - sInf (range (F n ω))} := by
    have hne (x : ℝ) (hx : 0 ≤ x) : ({t | c t ≤ x} : Set T).Nonempty := by
      obtain ⟨t, ht⟩ := hcs
      exact ⟨t, ht.trans hx⟩
    have he := eventually_gap_of_reconstruction P Q hG hX hw hb
      (hne b hb'.le) (a := 2 * b) (η := b) (half_pos hε)
      (herr b hb' _ (ENNReal.ofReal_pos.mpr (by positivity)))
    rw [show 2 * b + 2 * b = 4 * b by ring] at he
    filter_upwards [he] with n hn
    have hbudget : (Q : Measure Θ).real {ω | 0 < c (Y ω)} - ε ≤
        (P n : Measure Ω).real {ω | 2 * b <
          sInf (F n ω '' {t | c t ≤ b}) - sInf (range (F n ω))} := by linarith
    refine hbudget.trans (measureReal_mono ?_)
    intro ω hω
    have hsubset : F n ω '' {t | c t ≤ d} ⊆ F n ω '' {t | c t ≤ b} :=
        image_mono (fun t ht ↦ ht.trans hdb)
    have hle := csInf_le_csInf ((hb n ω).mono (image_subset_range _ _))
      ((hne d hd.le).image _) hsubset
    change 2 * b < _ at hω
    change 2 * d < _
    linarith
  filter_upwards [hside coord hleft hd₁ ((min_le_right _ _).trans (min_le_left _ _)) hp₁,
    hside (fun t ↦ -coord t) hright' hd₂ ((min_le_right _ _).trans (min_le_right _ _)) hp₂]
    with n h₁ h₂
  exact ⟨h₁, by simpa only [neg_pos] using h₂⟩

abbrev Window (R : ℝ) := Icc (-R) R

noncomputable local instance (R : ℝ) : MeasurableSpace C(Window R, ℝ) := borel _
local instance (R : ℝ) : BorelSpace C(Window R, ℝ) := ⟨rfl⟩

open GW.LEANFCLT3 in
/-- The two fixed-window inequalities consumed by the likelihood switch.
Finite-trace convergence and oscillation suffice. The left-hand side of the
second inequality is the complement of the positive-minimizer probability
when the limiting minimizer assigns zero probability to the origin. -/
theorem oracle_gap_probabilities
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    {R : ℝ} (hR : 0 < R)
    (F : ℕ → Ω → ℝ → ℝ) (X : Θ → C(Window R, ℝ)) (Y : Θ → Window R)
    (hF : ∀ n t, Measurable (fun ω ↦ F n ω t)) (hX : Measurable X)
    (hb : ∀ n ω, BddBelow (F n ω '' Icc (-R) R))
    (hY : Measurable fun ω ↦ (Y ω : ℝ))
    (hzero : (Q : Measure Θ) {ω | (Y ω : ℝ) = 0} = 0)
    (hmin : ∀ᵐ ω ∂(Q : Measure Θ), ∀ t ≠ Y ω, X ω (Y ω) < X ω t)
    (hfd : ∀ {I : Type} [Fintype I] (t : I → Window R),
      Tendsto (fun n ↦ (P n).map (measurable_pi_lambda _
        (fun i ↦ hF n (t i))).aemeasurable) atTop
        (𝓝 (Q.map (measurable_pi_lambda _
          (fun i ↦ (continuous_windowEval (t i)).measurable.comp hX)).aemeasurable)))
    (hOsc : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∃ d > 0,
      ∀ᶠ n in atTop, (P n : Measure Ω)
        (oscFailure (fun ω (s : Window R) ↦ F n ω s) d a) ≤ e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ξ : ℝ, 0 < δ ∧ δ < R ∧ 0 < ξ ∧ ∀ᶠ n in atTop,
      (Q : Measure Θ).real {ω | 0 < (Y ω : ℝ)} - ε ≤
        (P n : Measure Ω).real {ω | 2 * ξ <
          sInf (F n ω '' Icc (-R) δ) - sInf (F n ω '' Icc (-R) R)} ∧
      1 - (Q : Measure Θ).real {ω | 0 < (Y ω : ℝ)} - ε ≤
        (P n : Measure Ω).real {ω | 2 * ξ <
          sInf (F n ω '' Icc (-δ) R) - sInf (F n ω '' Icc (-R) R)} := by
  let f (n : ℕ) (ω : Ω) (s : Window R) := F n ω s
  have hrange n ω : range (f n ω) = F n ω '' Icc (-R) R := by
    ext v
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, t.property, ht⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨⟨t, ht⟩, he⟩
  obtain ⟨G, hG, hw, herr⟩ := exists_reconstruction_tendsto P Q f X
    (fun n t ↦ hF n t) hX hfd hOsc
  let origin : Window R := ⟨0, ⟨by linarith, hR.le⟩⟩
  obtain ⟨δ, ξ, hδ, hδR, hξ, he⟩ := eventually_two_strict_gaps P Q hG hX hw
    (fun n ω ↦ by rw [hrange]; exact hb n ω) herr Y Subtype.val continuous_subtype_val
    ⟨origin, le_rfl⟩ ⟨origin, le_rfl⟩ hmin hε hR
  have hpos : MeasurableSet {ω | 0 < (Y ω : ℝ)} := measurableSet_lt measurable_const hY
  have hneg : (Q : Measure Θ).real {ω | (Y ω : ℝ) < 0} =
      1 - (Q : Measure Θ).real {ω | 0 < (Y ω : ℝ)} := by
    have hc := measureReal_compl (μ := (Q : Measure Θ)) hpos
    rw [measureReal_univ_eq_one] at hc
    rw [← hc]
    apply measureReal_congr
    have hne : ∀ᵐ ω ∂(Q : Measure Θ), (Y ω : ℝ) ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff] using hzero
    filter_upwards [hne] with ω hω
    change ((Y ω : ℝ) < 0) = (¬ 0 < (Y ω : ℝ))
    exact propext ⟨fun h ↦ not_lt_of_ge h.le,
      fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hω⟩
  refine ⟨δ, ξ, hδ, hδR, hξ, ?_⟩
  filter_upwards [he] with n hn
  have hfirst ω : f n ω '' {s | (s : ℝ) ≤ δ} = F n ω '' Icc (-R) δ := by
    ext v
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, ⟨t.property.1, ht⟩, hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨⟨t, ⟨ht.1, ht.2.trans hδR.le⟩⟩, ht.2, hv⟩
  have hsecond ω : f n ω '' {s | -(s : ℝ) ≤ δ} = F n ω '' Icc (-δ) R := by
    ext v
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, ⟨neg_le.mp ht, t.property.2⟩, hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨⟨t, ⟨(neg_le_neg hδR.le).trans ht.1, ht.2⟩⟩, neg_le.mpr ht.1, hv⟩
  simpa only [hfirst, hsecond, hrange, hneg] using hn

#print axioms beats_imp_gap
#print axioms beats_of_close
#print axioms isOpen_beats
#print axioms eventually_gap_of_reconstruction
#print axioms exists_gap_budget
#print axioms eventually_two_strict_gaps
#print axioms oracle_gap_probabilities

end GW.LEANG4
