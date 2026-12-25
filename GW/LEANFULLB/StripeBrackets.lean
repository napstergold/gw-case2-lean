import GW.LEANFULLA.Brackets
import GW.LEANH4.StripeSampling
import GW.LEANI4.Brackets

/-! Pointwise midpoint-root brackets for the singular component of the design. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLB

open LEANCEX (explicitStripe explicitStripe_probability)
open LEANCEX2 (stripe_atomless_marginals)
open LEANH4 (uniformEvent)
open private stripe_ae_unit_visits from GW.LEANI4.Brackets

private def bracketVisits : Measure ℝ :=
  (3 : ℝ≥0∞)⁻¹ • (uniformEvent + explicitStripe.map Prod.fst + explicitStripe.map Prod.snd)

private instance : IsProbabilityMeasure explicitStripe := explicitStripe_probability

private instance : IsProbabilityMeasure bracketVisits := by
  letI : IsProbabilityMeasure (explicitStripe.map Prod.fst) :=
    isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure (explicitStripe.map Prod.snd) :=
    isProbabilityMeasure_map measurable_snd.aemeasurable
  refine ⟨?_⟩
  simp only [bracketVisits, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    MeasurableSet.univ, measure_univ]
  rw [show (1 + 1 + 1 : ℝ≥0∞) = 3 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private instance : NoAtoms bracketVisits := by
  letI : NoAtoms (explicitStripe.map Prod.fst) := stripe_atomless_marginals.1
  letI : NoAtoms (explicitStripe.map Prod.snd) := stripe_atomless_marginals.2
  refine ⟨fun x => ?_⟩
  simp [bracketVisits, uniformEvent]

private theorem bracketVisits_dominates :
    uniformEvent ≤ (3 : ℝ≥0∞) • bracketVisits ∧
      explicitStripe.map Prod.fst ≤ (3 : ℝ≥0∞) • bracketVisits ∧
        explicitStripe.map Prod.snd ≤ (3 : ℝ≥0∞) • bracketVisits := by
  have h : (3 : ℝ≥0∞) • bracketVisits =
      uniformEvent + explicitStripe.map Prod.fst + explicitStripe.map Prod.snd := by
    rw [bracketVisits, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · exact (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
  · exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  · exact le_add_of_nonneg_left bot_le

private theorem bracketVisits_supported : bracketVisits (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have ht : explicitStripe.map Prod.fst (Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp ((ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mpr
      (stripe_ae_unit_visits.mono fun _ p => p.1))
  have hu : explicitStripe.map Prod.snd (Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp ((ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mpr
      (stripe_ae_unit_visits.mono fun _ p => p.2))
  simp [bracketVisits, ht, hu, uniformEvent, Measure.restrict_apply measurableSet_Icc.compl]

private theorem bracketVisits_strict : StrictMonoOn (cdf bracketVisits) (Icc 0 1) := by
  intro x hx y hy hxy
  have hsubset : Ioc x y ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩
  have hvol : 0 < uniformEvent (Ioc x y) := by
    rw [uniformEvent, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsubset,
      Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  have hpos : 0 < bracketVisits (Ioc x y) := by
    by_contra! hzero
    have hm := bracketVisits_dominates.1 (Ioc x y)
    rw [Measure.smul_apply, hzero.antisymm bot_le, smul_zero] at hm
    exact (not_le_of_gt hvol) hm
  have hadd : bracketVisits (Iic x) + bracketVisits (Ioc x y) = bracketVisits (Iic y) := by
    rw [← measure_union _ measurableSet_Ioc, Iic_union_Ioc_eq_Iic hxy.le]
    exact Set.disjoint_left.mpr fun _ hx' hy' => (not_le_of_gt hy'.1) hx'
  apply lt_of_not_ge
  intro h
  have hle := ENNReal.ofReal_le_ofReal h
  rw [ofReal_cdf, ofReal_cdf, ← hadd] at hle
  exact (not_le_of_gt (ENNReal.lt_add_right (measure_ne_top bracketVisits (Iic x)) hpos.ne')) hle

private def unitClamp (x : ℝ) := max 0 (min 1 x)

private theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem unitClamp_mono : Monotone unitClamp :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

set_option maxHeartbeats 1500000 in
private theorem bracketVisits_cdf_clamp (q : ℝ) :
    cdf bracketVisits (unitClamp q) = cdf bracketVisits q := by
  have h₀ : cdf bracketVisits 0 = 0 := by
    have hz : bracketVisits (Iic 0) = 0 := by
      have hsub : Iio (0 : ℝ) ⊆ (Icc (0 : ℝ) 1)ᶜ := by
        intro x hx hx'
        exact (not_le_of_gt (show x < 0 from hx)) (show 0 ≤ x from hx'.1)
      have hi : bracketVisits (Iio (0 : ℝ)) = 0 := measure_mono_null hsub bracketVisits_supported
      rw [← Iio_union_right]
      exact measure_union_null hi (measure_singleton (0 : ℝ))
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp ((ofReal_cdf _ _).trans hz)) (cdf_nonneg _ _)
  have h₁ : cdf bracketVisits 1 = 1 := by
    rw [cdf_eq_real, measureReal_def]
    have hz : bracketVisits (Iic 1)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr Icc_subset_Iic_self) bracketVisits_supported
    have hmass := measure_add_measure_compl (μ := bracketVisits) (measurableSet_Iic (a := (1 : ℝ)))
    rw [hz, add_zero, measure_univ] at hmass
    simp [hmass]
  rcases le_total q 0 with hq | hq
  · have hq₁ : q ≤ 1 := hq.trans zero_le_one
    have hc := monotone_cdf bracketVisits hq
    rw [h₀] at hc
    simpa [unitClamp, min_eq_right hq₁, max_eq_left hq, h₀]
      using (hc.antisymm (cdf_nonneg _ _)).symm
  · rcases le_total q 1 with hq' | hq'
    · simp [unitClamp, min_eq_right hq', max_eq_right hq]
    · have hc := monotone_cdf bracketVisits hq'
      rw [h₁] at hc
      simpa [unitClamp, min_eq_left hq', h₁] using (hc.antisymm' (cdf_le_one _ _)).symm

/-- The same pointwise monotone brackets control both stripe visit laws.
The uniform summand makes the shared inspection CDF strictly increasing
on the whole unit interval, so the pointwise cover survives transport. -/
theorem stripe_visit_brackets {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.exp (90 / e) ∧ ∃ l u : Fin m → ℝ → ℝ,
      (∀ i, Monotone (l i) ∧ Measurable (u i) ∧ l i ≤ u i ∧
        (∀ t, 0 ≤ l i t ∧ u i t ≤ 1) ∧
        (∫⁻ t, ENNReal.ofReal ((u i t - l i t) ^ 2) ∂explicitStripe.map Prod.fst) ≤
          3 * ENNReal.ofReal (e ^ 2) ∧
        (∫⁻ t, ENNReal.ofReal ((u i t - l i t) ^ 2) ∂explicitStripe.map Prod.snd) ≤
          3 * ENNReal.ofReal (e ^ 2)) ∧
      ∀ F : ℝ → ℝ, Monotone F → (∀ t, F t ∈ Icc (0 : ℝ) 1) →
        ∃ i, (∀ t ∈ Icc (0 : ℝ) 1, l i t ≤ F t ∧ F t ≤ u i t) := by
  obtain ⟨Q, hQ, hinv, hLaw⟩ := LEANI4.exists_visit_quantile bracketVisits
    zero_le_one bracketVisits_supported
  have hc := (monotone_cdf bracketVisits).measurable
  have hae : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), cdf bracketVisits (Q r) = r :=
    (ae_restrict_mem measurableSet_Icc).mono hinv
  have hback (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      unitClamp (Q (cdf bracketVisits t)) = t := by
    apply bracketVisits_strict.injOn (unitClamp_mem _) ht
    rw [bracketVisits_cdf_clamp]
    exact hinv _ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  obtain ⟨m, hm, L, U, hbr, hcov⟩ := LEANJ4A.monotone_brackets he he₁
  refine ⟨m, hm, fun i => L i ∘ cdf bracketVisits, fun i => U i ∘ cdf bracketVisits, ?_, ?_⟩
  · intro i
    obtain ⟨hl, hu, hle, hunit, hw⟩ := hbr i
    let g (x : ℝ) := ENNReal.ofReal ((U i (cdf bracketVisits x) - L i (cdf bracketVisits x)) ^ 2)
    have hg : Measurable g := (((hu.comp hc).sub (hl.measurable.comp hc)).pow_const 2).ennreal_ofReal
    have hwidth : (∫⁻ x, g x ∂bracketVisits) ≤ ENNReal.ofReal (e ^ 2) := by
      rw [← hLaw, lintegral_map hg hQ.measurable]
      refine (lintegral_congr_ae (hae.mono fun r hr => by simp [g, Function.comp_apply, hr])).le.trans hw
    have hdom (μ : Measure ℝ) (hμ : μ ≤ (3 : ℝ≥0∞) • bracketVisits) :
        (∫⁻ x, g x ∂μ) ≤ 3 * ENNReal.ofReal (e ^ 2) := by
      refine (lintegral_mono' hμ le_rfl).trans ?_
      rw [lintegral_smul_measure]
      exact mul_le_mul_left' hwidth 3
    exact ⟨hl.comp (monotone_cdf _), hu.comp hc, fun x => hle _, fun _ => hunit _,
      hdom _ bracketVisits_dominates.2.1, hdom _ bracketVisits_dominates.2.2⟩
  · intro F hF hF01
    obtain ⟨i, hlo, hhi⟩ := hcov (F ∘ unitClamp ∘ Q) (hF.comp (unitClamp_mono.comp hQ)) (fun _ => hF01 _)
    refine ⟨i, fun t ht => ?_⟩
    simpa only [Function.comp_apply, hback t ht] using
      And.intro (hlo (cdf bracketVisits t)) (hhi (cdf bracketVisits t))

#print axioms stripe_visit_brackets

open LEANMIX (Cell ValidCDF)
open LEANG1 (orderedTriangle)
open LEANFULLA (density density_unit legalCells measurableSet_legalCells)
open LEANPRE (midpointRoot middle_midpoint_bracket)

/-- The stripe contribution to the occupied-cell reference measure, before
multiplication by its mixture weight. -/
def stripeCells : Measure Cell :=
  explicitStripe.map (fun p => Sum.inl p.1) +
    explicitStripe.map (fun p => Sum.inr (Sum.inl p)) +
    explicitStripe.map (fun p => Sum.inr (Sum.inr p.2))

set_option maxHeartbeats 1500000 in
/-- The positive-gap component has a pointwise bracket on every occupied
cell, with squared width at most (42 e^2) and log count at most (270/e). -/
theorem stripe_component_root_cover {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.exp (270 / e) ∧ ∃ lo hi : Fin m → Cell → ℝ,
      (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
        (∫⁻ c, ENNReal.ofReal ((hi i c - lo i c) ^ 2) ∂stripeCells) ≤
          42 * ENNReal.ofReal (e ^ 2)) ∧
      ∀ F : {F // ValidCDF F}, ∃ i,
        lo i ≤ (fun c => midpointRoot (density F.val c) (density id c)) ∧
        (fun c => midpointRoot (density F.val c) (density id c)) ≤ hi i := by
  classical
  obtain ⟨m, hm, l, u, hbr, hcov⟩ := stripe_visit_brackets he he₁
  let T := Fin m × Fin m × Fin m
  let φ : Fin (m ^ 3) ≃ T := (Fintype.equivFinOfCardEq (by simp [T, pow_succ, mul_assoc])).symm
  let midLo (i : Fin m) (p : ℝ × ℝ) :=
    midpointRoot (max 0 (l i p.2 - u i p.1)) (p.2 - p.1)
  let midHi (i : Fin m) (p : ℝ × ℝ) :=
    midpointRoot (u i p.2 - l i p.1) (p.2 - p.1)
  let L (p : T) : Cell → ℝ := legalCells.piecewise
    (Sum.elim (l p.1) (Sum.elim (midLo p.2.1) (fun x => 1 - u p.2.2 x))) (fun _ => 1)
  let U (p : T) : Cell → ℝ := legalCells.piecewise
    (Sum.elim (u p.1) (Sum.elim (midHi p.2.1) (fun x => 1 - l p.2.2 x))) (fun _ => 1)
  have hml (i : Fin m) : Measurable (midLo i) := by
    have hl := (hbr i).1.measurable
    have hu := (hbr i).2.1
    unfold midLo midpointRoot
    fun_prop
  have hmu (i : Fin m) : Measurable (midHi i) := by
    have hl := (hbr i).1.measurable
    have hu := (hbr i).2.1
    unfold midHi midpointRoot
    fun_prop
  have hL (p : T) : Measurable (L p) :=
    (((hbr p.1).1.measurable).sumElim ((hml p.2.1).sumElim
      (measurable_const.sub (hbr p.2.2).2.1))).piecewise
      measurableSet_legalCells measurable_const
  have hU (p : T) : Measurable (U p) :=
    (((hbr p.1).2.1).sumElim ((hmu p.2.1).sumElim
      (measurable_const.sub (hbr p.2.2).1.measurable))).piecewise
      measurableSet_legalCells measurable_const
  have hcount : ((m ^ 3 : ℕ) : ℝ) ≤ Real.exp (270 / e) := by
    calc
      _ = (m : ℝ) ^ 3 := by push_cast; rfl
      _ ≤ Real.exp (90 / e) ^ 3 := pow_le_pow_left₀ (by positivity) hm 3
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨m ^ 3, hcount, L ∘ φ, U ∘ φ, ?_, ?_⟩
  · intro i
    let p := φ i
    refine ⟨hL p, hU p, ?_, ?_⟩
    · intro c
      change L p c ≤ U p c
      by_cases hc : c ∈ legalCells
      · simp only [L, U, piecewise_eq_of_mem _ _ _ hc]
        rcases c with x | (⟨t, v⟩ | x)
        · exact (hbr p.1).2.2.1 _
        · have hd := sub_pos.mpr (show (t, v) ∈ orderedTriangle 0 1 from hc).2.2
          have hmon := (hbr p.2.1).1 (sub_pos.mp hd).le
          have hle := (hbr p.2.1).2.2.1
          obtain ⟨hlo, hhi, _⟩ := middle_midpoint_bracket le_rfl (hle t) le_rfl (hle v) hmon hd
          exact hlo.trans hhi
        · exact sub_le_sub_left ((hbr p.2.2).2.2.1 _) _
      · simp [L, U, piecewise_eq_of_not_mem _ _ _ hc]
    · let g (c : Cell) := ENNReal.ofReal ((U p c - L p c) ^ 2)
      have hg : Measurable g := (((hU p).sub (hL p)).pow_const 2).ennreal_ofReal
      change (∫⁻ c, g c ∂stripeCells) ≤ _
      rw [stripeCells, lintegral_add_measure, lintegral_add_measure,
        lintegral_map hg (show Measurable (fun q : ℝ × ℝ => (Sum.inl q.1 : Cell))
          from measurable_inl.comp measurable_fst),
        lintegral_map hg (show Measurable (fun q : ℝ × ℝ => (Sum.inr (Sum.inl q) : Cell))
          from measurable_inr.comp measurable_inl),
        lintegral_map hg (show Measurable (fun q : ℝ × ℝ => (Sum.inr (Sum.inr q.2) : Cell))
          from measurable_inr.comp (measurable_inr.comp measurable_snd))]
      have hleft : (∫⁻ q : ℝ × ℝ, g (Sum.inl q.1) ∂explicitStripe) ≤
          3 * ENNReal.ofReal (e ^ 2) := by
        have hw := (hbr p.1).2.2.2.2.1
        rw [lintegral_map
          ((((hbr p.1).2.1.sub (hbr p.1).1.measurable).pow_const 2).ennreal_ofReal) measurable_fst] at hw
        refine (lintegral_mono fun q => ?_).trans hw
        by_cases hq : (Sum.inl q.1 : Cell) ∈ legalCells
        · simp [g, U, L, piecewise_eq_of_mem _ _ _ hq]
        · simp [g, U, L, piecewise_eq_of_not_mem _ _ _ hq]
      have hright : (∫⁻ q : ℝ × ℝ, g (Sum.inr (Sum.inr q.2)) ∂explicitStripe) ≤
          3 * ENNReal.ofReal (e ^ 2) := by
        have hw := (hbr p.2.2).2.2.2.2.2
        rw [lintegral_map
          ((((hbr p.2.2).2.1.sub (hbr p.2.2).1.measurable).pow_const 2).ennreal_ofReal) measurable_snd] at hw
        refine (lintegral_mono fun q => ?_).trans hw
        by_cases hq : (Sum.inr (Sum.inr q.2) : Cell) ∈ legalCells
        · simp only [g, U, L, piecewise_eq_of_mem _ _ _ hq, Sum.elim_inr, sub_sub_sub_cancel_left]
          exact le_rfl
        · simp [g, U, L, piecewise_eq_of_not_mem _ _ _ hq]
      have hmiddle : (∫⁻ q : ℝ × ℝ, g (Sum.inr (Sum.inl q)) ∂explicitStripe) ≤
          36 * ENNReal.ofReal (e ^ 2) := by
        obtain ⟨hl, hu, hle, _, hw₁, hw₂⟩ := hbr p.2.1
        have ht : ∀ᵐ t ∂explicitStripe.map Prod.fst, l p.2.1 t ≤ l p.2.1 t ∧ l p.2.1 t ≤ u p.2.1 t :=
          ae_of_all _ fun t => ⟨le_rfl, hle t⟩
        have hs : ∀ᵐ t ∂explicitStripe.map Prod.snd, l p.2.1 t ≤ l p.2.1 t ∧ l p.2.1 t ≤ u p.2.1 t :=
          ae_of_all _ fun t => ⟨le_rfl, hle t⟩
        have hw := (LEANI3.stripe_middle_l2_bracket hl hl.measurable hu hl.measurable hu ht hs).2
        calc
          _ ≤ ∫⁻ q, ENNReal.ofReal ((midHi p.2.1 q - midLo p.2.1 q) ^ 2) ∂explicitStripe := by
            apply lintegral_mono
            intro q
            by_cases hq : (Sum.inr (Sum.inl q) : Cell) ∈ legalCells
            · simp [g, U, L, piecewise_eq_of_mem _ _ _ hq]
            · simp [g, U, L, piecewise_eq_of_not_mem _ _ _ hq]
          _ ≤ 6 * (3 * ENNReal.ofReal (e ^ 2) + 3 * ENNReal.ofReal (e ^ 2)) :=
            hw.trans (mul_le_mul_left' (add_le_add hw₁ hw₂) _)
          _ = _ := by rw [← add_mul, ← mul_assoc]; norm_num
      calc
        _ ≤ 3 * ENNReal.ofReal (e ^ 2) + 36 * ENNReal.ofReal (e ^ 2) +
            3 * ENNReal.ofReal (e ^ 2) := add_le_add (add_le_add hleft hmiddle) hright
        _ = _ := by simp only [← add_mul]; norm_num
  · intro F
    let f := unitClamp ∘ F.val
    have hf : Monotone f := unitClamp_mono.comp F.property.1
    let left (t : ℝ) := midpointRoot (f t) (unitClamp t)
    let right (t : ℝ) := 1 - midpointRoot (1 - f t) (1 - unitClamp t)
    have hleft : Monotone left := by
      intro x y h
      change Real.sqrt ((f x + unitClamp x) / 2) ≤ Real.sqrt ((f y + unitClamp y) / 2)
      exact Real.sqrt_le_sqrt (by linarith [hf h, unitClamp_mono h])
    have hright : Monotone right := by
      intro x y h
      change 1 - Real.sqrt (((1 - f x) + (1 - unitClamp x)) / 2) ≤
        1 - Real.sqrt (((1 - f y) + (1 - unitClamp y)) / 2)
      exact sub_le_sub_left (Real.sqrt_le_sqrt (by linarith [hf h, unitClamp_mono h])) 1
    have hleftUnit (t : ℝ) : left t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨zero_le_one, by
        dsimp [left, midpointRoot, f]
        linarith [(unitClamp_mem (F.val t)).2, (unitClamp_mem t).2]⟩⟩
    have hrightUnit (t : ℝ) : right t ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨zero_le_one, by
        dsimp [midpointRoot, f]
        linarith [(unitClamp_mem (F.val t)).1, (unitClamp_mem t).1]⟩),
        sub_le_self _ (Real.sqrt_nonneg _)⟩
    obtain ⟨a, ha⟩ := hcov left hleft hleftUnit
    obtain ⟨b, hb⟩ := hcov f hf (fun t => unitClamp_mem (F.val t))
    obtain ⟨d, hd⟩ := hcov right hright hrightUnit
    have hclamp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : unitClamp t = t := by
      simp [unitClamp, min_eq_right ht.2, max_eq_right ht.1]
    refine ⟨φ.symm (a, b, d), ?_⟩
    have hpoint (c : Cell) :
        L (a, b, d) c ≤ midpointRoot (density F.val c) (density id c) ∧
        midpointRoot (density F.val c) (density id c) ≤ U (a, b, d) c := by
      by_cases hc : c ∈ legalCells
      · simp only [L, U, density, piecewise_eq_of_mem _ _ _ hc]
        rcases c with t | (⟨t, v⟩ | t)
        · have ht := Ioo_subset_Icc_self (show t ∈ Ioo (0 : ℝ) 1 from hc)
          simpa [left, f, hclamp t ht, hclamp _ (F.property.2 _ (show t ∈ Ioo (0 : ℝ) 1 from hc)),
            LEANMIX.cellMass] using ha t ht
        · have htv : (t, v) ∈ orderedTriangle 0 1 := hc
          have ht := Ioo_subset_Icc_self htv.1
          have hv := Ioo_subset_Icc_self htv.2.1
          have hbt := hb t ht
          have hbv := hb v hv
          simp only [f, Function.comp_apply, hclamp _ (F.property.2 _ htv.1),
            hclamp _ (F.property.2 _ htv.2.1)] at hbt hbv
          obtain ⟨hh₁, hh₂, _⟩ := middle_midpoint_bracket hbt.1 hbt.2 hbv.1 hbv.2
            (F.property.1 htv.2.2.le) (sub_pos.mpr htv.2.2)
          exact ⟨hh₁, hh₂⟩
        · have ht := Ioo_subset_Icc_self (show t ∈ Ioo (0 : ℝ) 1 from hc)
          have hh := hd t ht
          simp only [right, f, Function.comp_apply, hclamp t ht,
            hclamp _ (F.property.2 _ (show t ∈ Ioo (0 : ℝ) 1 from hc))] at hh
          change 1 - u d t ≤ midpointRoot (1 - F.val t) (1 - t) ∧
            midpointRoot (1 - F.val t) (1 - t) ≤ 1 - l d t
          exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
      · simp [L, U, density, piecewise_eq_of_not_mem _ _ _ hc, midpointRoot]
    exact ⟨fun c => by simpa only [Function.comp_apply, φ.apply_symm_apply] using (hpoint c).1,
      fun c => by simpa only [Function.comp_apply, φ.apply_symm_apply] using (hpoint c).2⟩

#print axioms stripeCells
#print axioms stripe_component_root_cover

end GW.LEANFULLB
