import GW.LEANFULLB.FixedTruthShiftScales
import GW.LEANFULLB.FixedTruthScoreComparison
import GW.LEANFULLB.FixedTruthReflection

/-! Assemble the events for the fitted shift in the replacement coupling. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellMass visitMeasure reduced_mass_univ validCDF_id)
open LEANFULLA (legalCells RectangleCounts taggedCell)
open LEANG3 (Except)
open private rowLaw rightMark from GW.LEANFULLB.FixedTruthReplacementModel
open private precedingCell_one from GW.LEANFULLB.FixedTruthJumpExclusion
open private ae_mixed_valid truth_mass_pos from GW.LEANFULLB.MixedFibre

private theorem shift_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} {f : Y → X} (hf : Measurable f)
    {p : X → Prop} {b : ℝ≥0∞} (h : Except P b p) (hmap : Q.map f = P) :
    Except Q b (p ∘ f) := by
  obtain ⟨bad, hbad, hgood, hbudget⟩ := h
  refine ⟨f ⁻¹' bad, hf hbad, fun x hx => hgood (f x) hx, ?_⟩
  rwa [← Measure.map_apply hf hbad, hmap]

/-- A common event described by a measurable exceptional set transfers
to the modified law, with precisely the discrepancy budget added. -/
theorem fixed_truth_except_of_discrepancy {X : Type*} [MeasurableSpace X]
    {P P' : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {p : X → Prop} {ε : ℝ} {b : ℝ≥0∞}
    (h : Except P b p)
    (hδ : ∀ A : Set X, MeasurableSet A → |P.real A - P'.real A| ≤ ε) :
    Except P' (b + ENNReal.ofReal ε) p := by
  obtain ⟨bad, hbad, hgood, hbudget⟩ := h
  refine ⟨bad, hbad, hgood, ?_⟩
  have h' : P'.real bad ≤ P.real bad + ε := by
    linarith only [(abs_le.mp (hδ bad hbad)).1]
  calc
    P' bad = ENNReal.ofReal (P'.real bad) := (ENNReal.ofReal_toReal (measure_ne_top P' bad)).symm
    _ ≤ ENNReal.ofReal (P.real bad + ε) := ENNReal.ofReal_le_ofReal h'
    _ ≤ ENNReal.ofReal (P.real bad) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ b + ENNReal.ofReal ε := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P bad)]
      exact add_le_add_right hbudget _

private theorem fixed_truth_legal_except {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (n : ℕ) :
    Except (mixedSamples μ n) 0 (fun row => ∀ i, row i ∈ legalCells) := by
  apply Except.of_outer
  rw [le_zero_iff, ← ae_iff]
  filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
  intro i
  have hi := hrow i
  generalize row i = cell at hi ⊢
  rcases cell with t | p | u <;> exact hi

private theorem fixed_truth_shift_fit_legal {n : ℕ} {row : Rows Cell n}
    (hrow : ∀ i, row i ∈ legalCells) :
    (labelledGrid row : Set ℝ) ⊆ Ioo 0 1 ∧ (∀ i, 0 < cellMass id (row i)) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← fixed_truth_grid_eq_labelledGrid]
    exact fixed_truth_grid_subset_unit hrow
  · apply truth_mass_pos
    have hi := hrow i
    generalize row i = cell at hi ⊢
    rcases cell with t | p | u <;> exact hi

private theorem fixed_truth_first_cell_jump_except {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ t ∈ Ioc (y-precedingCellWidth n) y, ¬ leastOccupiedJump row t) := by
  filter_upwards [eventual_fixed_truth_first_cell_hit_small hμ hvisit hy hzero htail h₀ h₁ ε hε]
    with n ⟨_, hn⟩
  let P := mixedSamples μ n
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  letI : IsProbabilityMeasure P := mixedSamples_probability μ n
  refine ⟨precedingCellHit y n 1, ?_, ?_, ?_⟩
  · simpa only [precedingCellHit] using
      measurableSet_leastOccupiedJump_hit (n := n) (S := precedingCell y n 1)
        (by rw [precedingCell_one]; exact measurableSet_Ioc)
  · intro row hrow t ht hj
    exact hrow ⟨t, precedingCell_one.symm ▸ ht, hj⟩
  · change P (precedingCellHit y n 1) ≤ ENNReal.ofReal ε
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (precedingCellHit y n 1))]
    exact ENNReal.ofReal_le_ofReal hn

private theorem fixed_truth_replacement_pair_exception {n : ℕ} {P : Measure Cell}
    [IsProbabilityMeasure P] {Z : Set Cell} (hZ : MeasurableSet Z)
    {θ : ℝ≥0∞} (hR : P fixedTruthRightRows ≠ 0)
    (hprob : fixedTruthReplacementProbability P fixedTruthRightRows Z θ ≤ 1)
    (hleft : ∀ x ∈ Z, ∃ v, x = Sum.inl v) :
    Except (Measure.pi fun _ : Fin n => fixedTruthReplacement P fixedTruthRightRows Z θ) 0
      (fun row => ∀ i, (row i).1 = (row i).2 ∨
        ∃ u v, (row i).1 = Sum.inr (Sum.inr u) ∧ (row i).2 = Sum.inl v) := by
  let Γ := fixedTruthReplacement P fixedTruthRightRows Z θ
  have hm := (fixed_truth_replacement_marginals P measurableSet_fixedTruthRightRows hR hprob).1
  letI : IsProbabilityMeasure Γ := ⟨by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] using
      congrArg (fun m : Measure Cell => m univ) hm |>.trans measure_univ⟩
  have htag : Injective taggedCell := by
    intro x y h
    rcases x with x | ⟨x, x'⟩ | x <;> rcases y with y | ⟨y, y'⟩ | y <;>
      simp [taggedCell] at h ⊢ <;> exact h
  have hdiag : MeasurableSet {p : Cell × Cell | p.1 = p.2} := by
    have h₁ : Measurable (fun p : Cell × Cell => taggedCell p.1) :=
      LEANFULLA.measurable_taggedCell.comp measurable_fst
    have h₂ : Measurable (fun p : Cell × Cell => taggedCell p.2) :=
      LEANFULLA.measurable_taggedCell.comp measurable_snd
    convert (measurableSet_eq_fun_of_countable h₁.fst h₂.fst).inter
      ((measurableSet_eq_fun h₁.snd.fst h₂.snd.fst).inter
       (measurableSet_eq_fun h₁.snd.snd h₂.snd.snd)) using 1
    ext p
    simp only [mem_setOf_eq, mem_inter_iff]
    exact ⟨fun h => ⟨congrArg (fun x => (taggedCell x).1) h,
      congrArg (fun x => (taggedCell x).2.1) h, congrArg (fun x => (taggedCell x).2.2) h⟩,
      fun h => htag (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))⟩
  have hrow := fixed_truth_replacement_rows P measurableSet_fixedTruthRightRows hZ hdiag θ
  apply Except.of_outer
  rw [le_zero_iff, ← ae_iff, ae_all_iff]
  intro i
  have hi := (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => Γ) (i := i)).eventually hrow
  refine hi.mono fun row h => h.imp_right ?_
  rintro ⟨⟨u, hu⟩, hz⟩
  obtain ⟨v, hv⟩ := hleft _ hz
  exact ⟨u, v, hu.symm, hv⟩

private theorem shift_grid_anchor {n : ℕ} {row : Rows Cell n} {right : Bool}
    {a b y r e c : ℝ} (hn : 0 < (n : ℝ)) (he : 0 < e) (hc : 0 < c)
    (hab : b-a = e) (ha : a ∈ Icc (y-r) (y+r)) (hb : b ∈ Icc (y-r) (y+r))
    (hemesh : Real.log n^2 = (n : ℝ)*e)
    (hcount : ∀ u v : ℝ, u ∈ Icc (y-r) (y+r) → v ∈ Icc (y-r) (y+r) → u ≤ v →
      Real.log n ^ 2 ≤ (n : ℝ)*(v-u) → c*((n : ℝ)*(v-u)) ≤
        fixedTruthTailCount row right (Ioc u v)) :
    ∃ t ∈ labelledGrid row, t ∈ Icc a b := by
  have h := hcount a b ha hb (by linarith only [hab, he]) (by rw [hab, hemesh])
  rw [hab] at h
  obtain ⟨t, ht, hI⟩ := fixed_truth_grid_hit_of_tail_count
    ((mul_pos hc (mul_pos hn he)).trans_le h)
  exact ⟨t, fixed_truth_grid_eq_labelledGrid row ▸ ht, Ioc_subset_Icc_self hI⟩

/-- For each fixed positive tilt and each error allowance, the product
coupling eventually puts both least fits on the shift event. The shift
constant can be chosen before the tilt and the error allowance. -/
theorem eventual_fixed_truth_replacement_shift_event {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (hleft : 0 < s₀ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∃ c > 0, ∀ {K ε : ℝ}, 0 < K → 0 < ε → ∀ᶠ n : ℕ in atTop,
      let w := cubeRate n * Real.log n^(1/2 : ℝ)
      let Z := fixedTruthLeftRows (Icc (y-w) (y+w))
      let θ := ENNReal.ofReal (K/logScale n)
      let Q := Measure.pi fun _ : Fin n =>
        fixedTruthReplacement (rowLaw μ) fixedTruthRightRows Z θ
      IsProbabilityMeasure Q ∧
        Q.map (fun row i => (row i).1) = mixedSamples μ n ∧
        Q.map (fun row i => (row i).2) =
          (Measure.pi fun _ : Fin n => fixedTruthModified (rowLaw μ) fixedTruthRightRows Z θ) ∧
        Except Q (ENNReal.ofReal ε) (fun row =>
          c*K/logScale n ≤
            leastOccupiedValue (fun i => (row i).2) y - leastOccupiedValue (fun i => (row i).1) y) := by
  classical
  have htail : 0 < s₀ y+s₁ y :=
    add_pos_of_pos_of_nonneg hleft (hμ.2.2.2.2.1 y (Ioo_subset_Icc_self hy))
  obtain ⟨right, r, hr, k₀, hk₀, C, hC, hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  obtain ⟨B, hB, hlocal⟩ := eventual_fixed_truth_grid_absolute_error hμ hvisit hy hzero htail
  obtain ⟨M, hM, hcurve⟩ := eventual_fixed_truth_curvature_event hμ (Ioo_subset_Icc_self hy) hzero
  obtain ⟨k, hk, hins⟩ := eventual_fixed_truth_insertion_event hμ hy hleft
  let c := min y (1-y)/2
  have hc : 0 < c := half_pos (lt_min hy.1 (sub_pos.mpr hy.2))
  have hc₀ : c < y := by dsimp only [c]; linarith only [min_le_left y (1-y), hy.1]
  have hc₁ : y+c < 1 := by dsimp only [c]; linarith only [min_le_right y (1-y), hy.2]
  let D := k/((1/c^2)*(2*C)+4*M)
  refine ⟨D, by dsimp only [D]; positivity, fun {K ε} hK hε => ?_⟩
  let d := ε/8
  let q := ENNReal.ofReal d
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨A, _, hglobal⟩ := eventual_fixed_truth_coarse_and_short_gap hμ hvisit
    (Ioo_subset_Icc_self hy) hzero hB.le d hd
  let P := rowLaw μ
  let pR := P.real fixedTruthRightRows
  have hpR : 0 < pR := fixed_truth_replacement_right_pos hμ
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hPR : P fixedTruthRightRows ≠ 0 := fun hz => by
    simp [pR, measureReal_def, hz] at hpR
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hScale : Tendsto logScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))).comp (hN.atTop_mul_atTop₀ hL)
  filter_upwards [hcounts, hlocal d hd, hglobal, hcurve hB hd, hins K B d hK hd,
    fixed_truth_first_cell_jump_except hμ hvisit hy hzero htail h₀ h₁ hd,
    eventual_fixed_truth_replacement_model_events hμ hy h₀ h₁ hK.le hd,
    eventual_fixed_truth_shift_scales hy hr hc₀ hc₁ hB A,
    hScale.eventually_ge_atTop (K/pR)] with
    n hcounts hlocal hglobal hcurve hins hjump hdist hscales htilt
  intro w Z θ Q
  let δ := B*slowerRate n
  let e := tailAnchorRadius n
  let s := precedingCellWidth n
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let E := A*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
  change 1 < (n : ℝ) ∧ 0 < δ ∧ 0 < e ∧ 0 < s ∧
    2*e < δ ∧ e ≤ s ∧ 4*E+3*δ ≤ ρ/2 ∧ c ≤ y-e-δ ∧ y+δ+c ≤ 1 ∧
    3*δ+e ≤ r ∧ Icc (y-3*δ) (y+3*δ) ⊆ Ioo 0 1 ∧ Real.log n^2 = (n : ℝ)*e at hscales
  obtain ⟨hn, hδ, he, hs, hsmall, hes, hfar, hlo, hhi, hw, hyI, hemesh⟩ := hscales
  have hn₀ := zero_lt_one.trans hn
  have hn' : 0 < n := Nat.cast_pos.mp hn₀
  have hscale : 0 < logScale n := Real.rpow_pos_of_pos (mul_pos hn₀ (Real.log_pos hn)) _
  have hrate : K/logScale n ≤ pR := by
    apply (div_le_iff₀ hscale).mpr
    simpa only [mul_comm] using (div_le_iff₀ hpR).mp htilt
  have hrate' : θ ≤ P fixedTruthRightRows := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P fixedTruthRightRows)]
    exact ENNReal.ofReal_le_ofReal hrate
  have hprob : fixedTruthReplacementProbability P fixedTruthRightRows Z θ ≤ 1 := calc
    _ ≤ (P fixedTruthRightRows / P fixedTruthRightRows) * P Z :=
      mul_le_mul_right' (ENNReal.div_le_div_right hrate' _) _
    _ ≤ 1 := by rw [ENNReal.div_self hPR (measure_ne_top _ _), one_mul]; exact prob_le_one
  obtain ⟨hQ, hfst, hsnd⟩ := fixed_truth_replacement_sample_marginals P
    measurableSet_fixedTruthRightRows (Z := Z) hPR hprob n
  refine ⟨hQ, hfst, hsnd, ?_⟩
  letI : IsProbabilityMeasure Q := hQ
  let f : Rows (Cell × Cell) n → Rows Cell n := fun row i => (row i).1
  let g : Rows (Cell × Cell) n → Rows Cell n := fun row i => (row i).2
  have hf : Measurable f := measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)
  let P' := Measure.pi fun _ : Fin n => fixedTruthModified P fixedTruthRightRows Z θ
  letI : IsProbabilityMeasure P' := by
    have hm : Q.map g = P' := hsnd
    rw [← hm]
    exact isProbabilityMeasure_map hg.aemeasurable
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  letI : IsProbabilityMeasure (mixedSamples μ n) := mixedSamples_probability μ n
  let F := leastOccupiedValue (n := n)
  have hfit := (hlocal.union hglobal).union (fixed_truth_legal_except hμ n)
  have hpull₀ := shift_pullback hf hfit hfst
  have hpull₁ := shift_pullback hg (fixed_truth_except_of_discrepancy hfit hdist) hsnd
  obtain ⟨G, hG, hGbudget, hGgood⟩ := hcurve
  have hcurv : Except (mixedSamples μ n) q (fun row =>
      ∀ a ∈ Icc (y-3*δ) (y-s), ∀ b ∈ Ioc y (y+3*δ),
        fixedTruthBlockCurvature row (Ico a b) ≤ M*((n : ℝ)*(b-a))) :=
    ⟨Gᶜ, hG.compl, fun row hrow a ha b hb =>
      hGgood row (by simpa using hrow) ha.1 ha.2 hb.1 hb.2, hGbudget⟩
  have hchange := fixed_truth_replacement_pair_exception (n := n)
    (measurableSet_fixedTruthLeftRows (S := Icc (y-w) (y+w)) measurableSet_Icc) hPR hprob
    (fun _ ⟨v, _, hv⟩ => ⟨v, hv.symm⟩)
  have hgood := (((((hpull₀.union hpull₁).union (shift_pullback hf hjump hfst)).union
    (shift_pullback hf hcurv hfst)).union hins).union hchange)
  refine hgood.mono ?_ ?_
  · change (q + q + 0 + (q + q + 0 + q) + q + q + q + 0) ≤ ENNReal.ofReal ε
    simp only [add_zero, q]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [d]
    linarith
  · rintro row ⟨⟨⟨⟨⟨⟨⟨⟨hrect, hloc⟩, ⟨_, hshort, hglobal⟩⟩, hlegal⟩,
        ⟨⟨⟨hrect', hloc'⟩, ⟨_, _, hglobal'⟩⟩, hlegal'⟩⟩, hj⟩, hcurv⟩, hi⟩, hchg⟩
    obtain ⟨hg₀, ht₀⟩ := fixed_truth_shift_fit_legal hlegal
    obtain ⟨hg₁, ht₁⟩ := fixed_truth_shift_fit_legal hlegal'
    have hF₀ := (leastOccupiedValue_maximizes hg₀ ht₀).1
    have hF₁ := (leastOccupiedValue_maximizes hg₁ ht₁).1
    have hloc₀ (t : ℝ) (ht : t ∈ labelledGrid (f row)) (hy' : t ∈ Icc (y-ρ/2) (y+ρ/2)) :
        |F (f row) t-t| ≤ δ :=
      hloc _ hF₀ t ((fixed_truth_grid_eq_labelledGrid _).symm ▸ ht)
        (abs_le.mpr ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩)
    have hloc₁ (t : ℝ) (ht : t ∈ labelledGrid (g row)) (hy' : t ∈ Icc (y-ρ/2) (y+ρ/2)) :
        |F (g row) t-t| ≤ δ :=
      hloc' _ hF₁ t ((fixed_truth_grid_eq_labelledGrid _).symm ▸ ht)
        (abs_le.mpr ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩)
    have hglob (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        |F (f row) t-t| ≤ E ∧ |F (g row) t-t| ≤ E :=
      ⟨(hglobal _ hF₀).1 t ht, (hglobal' _ hF₁).1 t ht⟩
    have hregion : Icc (y-3*δ-e) (y+3*δ+e) ⊆ Icc (y-r) (y+r) := by
      intro t ht
      exact ⟨by linarith only [ht.1, hw], by linarith only [ht.2, hw]⟩
    have hanchor {z : Rows Cell n} (hl : ∀ i, z i ∈ legalCells) (hrct : RectangleCounts μ z)
        {a b : ℝ} (hab : b-a = e) (ha : a ∈ Icc (y-3*δ-e) (y+3*δ+e))
        (hb : b ∈ Icc (y-3*δ-e) (y+3*δ+e)) : ∃ t ∈ labelledGrid z, t ∈ Icc a b :=
      shift_grid_anchor hn₀ he hk₀ hab (hregion ha) (hregion hb) hemesh
        (fun u v hu hv huv hm => (hcounts z hl hrct u v hu hv huv hm).1)
    have hmidL : y-e ∈ Icc (y-3*δ-e) (y+3*δ+e) := ⟨by linarith, by linarith⟩
    have hmidR : y ∈ Icc (y-3*δ-e) (y+3*δ+e) := ⟨by linarith, by linarith⟩
    have hcenter := hanchor hlegal hrect (show y-(y-e) = e by ring) hmidL hmidR
    have hcenter' := hanchor hlegal' hrect' (show y-(y-e) = e by ring) hmidL hmidR
    have hleft' := hanchor hlegal hrect (a := y-3*δ) (b := y-3*δ+e)
      (by ring) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hright' := hanchor hlegal' hrect' (a := y+3*δ-e) (b := y+3*δ)
      (by ring) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hshort' (i : Fin n) (u v : ℝ) (hu : f row i = .inr (.inl (u,v)))
        (hI : u ∈ Icc (y-3*δ) (y+3*δ) ∨ v ∈ Icc (y-3*δ) (y+3*δ)) :
        4*δ ≤ v-u := by
      by_contra! hgap
      apply hshort i
      have hp := ht₀ i
      rw [hu] at hp
      change 0 < v-u at hp
      have hE : 0 ≤ E := (abs_nonneg _).trans (hglob 0 (by simp)).1
      have hI' : Icc (y-3*δ) (y+3*δ) ⊆ Icc (y-ρ) (y+ρ) :=
        fun _ ht => ⟨by linarith only [ht.1, hfar, hE, hδ], by linarith only [ht.2, hfar, hE, hδ]⟩
      rw [hu, fixedTruthShortCells]
      refine ⟨.inl (u,v), ⟨(u,v), ⟨⟨hp.le, ?_⟩, hI.imp (fun h => hI' h) (fun h => hI' h)⟩, rfl⟩, rfl⟩
      exact hgap.le.trans_eq (by dsimp only [δ]; ring)
    have hcount (a : ℝ) (ha : a ∈ Icc (y-3*δ) (y-s))
        (b : ℝ) (hb : b ∈ Ioc y (y+3*δ)) :
        (∑ i : Fin n, ((Ico a b).indicator (fun _ => (1 : ℝ)) (taggedCell (f row i)).2.1 +
          (Ico a b).indicator (fun _ => 1) (taggedCell (f row i)).2.2)) ≤
            (2*C)*((n : ℝ)*(b-a)) := by
      apply fixed_truth_tracking_window_count (f row) (e := e) (s := s) (y := y) (r := r) he hes (by linarith only [ha.2, hb.1]) hC.le
        (hregion ⟨by linarith only [ha.1], by linarith only [ha.2, he, hs, hδ]⟩)
        (hregion ⟨by linarith only [hb.1, hδ, he], by linarith only [hb.2, he]⟩) hemesh.le
      exact fun u v hu hv huv hm => (hcounts (f row) hlegal hrect u v hu hv huv hm).2
    have hsft := fixed_truth_replacement_shift hn' hg₀ hg₁ ht₀ ht₁ hchg hδ he hsmall hs
      hfar hc (show 0 ≤ 2*C by positivity) hM hlo hhi hyI hloc₀ hloc₁ hglob hcenter hcenter'
      hleft' hright' hj hshort' hcount hcurv hi
    simpa only [D, mul_div_assoc] using hsft

end GW.LEANFULLB
