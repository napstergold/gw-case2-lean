import GW.LEANFULLB.FixedTruthOrderType
import GW.LEANFULLB.MixedFibre

/-! A measurable ordinary least fit and the jumps of its lower step extension. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design reducedLikelihood)
open private ae_mixed_valid endpoints_quantileCell truth_mass_pos from GW.LEANFULLB.MixedFibre
open private cdf_restriction from GW.LEANFULLB.FixedTruthOrder
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation

private noncomputable def leastPrefixTerm {n : ℕ} (r : ℝ → ℝ → Prop)
    (row : Rows Cell n) (t : ℝ) : Option (VisitLabel n) → ℝ := by
  classical
  exact fun
    | none => 0
    | some i => if r (rowCoord row i) t then leastOrderVector (visitOrderType row) i else 0

private noncomputable def leastPrefix {n : ℕ} (r : ℝ → ℝ → Prop)
    (row : Rows Cell n) (t : ℝ) : ℝ :=
  Finset.univ.sup' (⟨none, Finset.mem_univ _⟩ : (Finset.univ : Finset (Option (VisitLabel n))).Nonempty)
    (leastPrefixTerm r row t)

private theorem leastPrefix_nonneg {n : ℕ} (r : ℝ → ℝ → Prop) (row : Rows Cell n) (t : ℝ) :
    0 ≤ leastPrefix r row t :=
  Finset.le_sup' (leastPrefixTerm r row t) (Finset.mem_univ none)

private theorem val_le_leastPrefix {n : ℕ} (r : ℝ → ℝ → Prop) {row : Rows Cell n}
    {t : ℝ} {i : VisitLabel n} (h : r (rowCoord row i) t) :
    leastOrderVector (visitOrderType row) i ≤ leastPrefix r row t := by
  have hle := Finset.le_sup' (leastPrefixTerm r row t) (Finset.mem_univ (some i))
  simpa [leastPrefix, leastPrefixTerm, h] using hle

private theorem leastPrefix_le {n : ℕ} (r : ℝ → ℝ → Prop) {row : Rows Cell n} {t z : ℝ}
    (hz : 0 ≤ z) (h : ∀ i, r (rowCoord row i) t → leastOrderVector (visitOrderType row) i ≤ z) :
    leastPrefix r row t ≤ z := by
  classical
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact hz
  · by_cases hi : r (rowCoord row i) t
    · simpa [leastPrefixTerm, hi] using h i hi
    · simpa [leastPrefixTerm, hi] using hz

private theorem leastPrefix_congr {n : ℕ} {r s : ℝ → ℝ → Prop}
    {row : Rows Cell n} {t u : ℝ} (h : ∀ i, r (rowCoord row i) t ↔ s (rowCoord row i) u) :
    leastPrefix r row t = leastPrefix s row u := by
  apply le_antisymm
  · exact leastPrefix_le _ (leastPrefix_nonneg ..) fun i hi => val_le_leastPrefix _ ((h i).mp hi)
  · exact leastPrefix_le _ (leastPrefix_nonneg ..) fun i hi => val_le_leastPrefix _ ((h i).mpr hi)

private theorem measurable_leastPrefix {n : ℕ} {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) :
    Measurable (fun p : Rows Cell n × ℝ => leastPrefix r p.1 p.2) := by
  classical
  have h := Finset.measurable_sup' (α := ℝ) (⟨none, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Option (VisitLabel n))).Nonempty)
    (f := fun i (p : Rows Cell n × ℝ) => leastPrefixTerm r p.1 p.2 i)
  rw [show (fun p : Rows Cell n × ℝ => leastPrefix r p.1 p.2) =
    Finset.univ.sup' (⟨none, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Option (VisitLabel n))).Nonempty)
      (fun i p => leastPrefixTerm r p.1 p.2 i) by
    funext p
    rw [Finset.sup'_apply]
    rfl]
  apply h
  rintro (_ | i) _
  · exact measurable_const
  · have hval : Measurable (fun k : VisitOrderType n => leastOrderVector k i) := measurable_of_finite _
    have hm := hval.comp (measurable_visitOrderType.comp
      (measurable_fst : Measurable (Prod.fst : Rows Cell n × ℝ → Rows Cell n)))
    have hs : MeasurableSet {p : Rows Cell n × ℝ | r (rowCoord p.1 i) p.2} :=
      ((measurable_rowCoord i).comp measurable_fst |>.prodMk measurable_snd) hr
    exact hm.piecewise hs measurable_const

/-- The lower extension to the right of each occupied coordinate. Put
the unassigned mass at 1 to obtain an ordinary CDF on the real line. -/
noncomputable def leastOccupiedValue {n : ℕ} (row : Rows Cell n) (t : ℝ) : ℝ :=
  if 1 ≤ t then 1 else leastPrefix (· ≤ ·) row t

theorem measurable_leastOccupiedValue {n : ℕ} :
    Measurable (fun p : Rows Cell n × ℝ => leastOccupiedValue p.1 p.2) :=
  measurable_const.piecewise (measurableSet_le measurable_const measurable_snd)
    (measurable_leastPrefix (measurableSet_le measurable_fst measurable_snd))

private theorem leastOccupiedValue_isCDF {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1) : IsCDF (leastOccupiedValue row) := by
  have hcoord (i : VisitLabel n) : rowCoord row i ∈ Ioo 0 1 :=
    hgrid (mem_labelledGrid.mpr ⟨i, rfl⟩)
  have hmono : Monotone (leastOccupiedValue row) := by
    intro x y hxy
    by_cases hy : 1 ≤ y
    · by_cases hx : 1 ≤ x
      · simp [leastOccupiedValue, hx, hy]
      · simp only [leastOccupiedValue, if_pos hy, if_neg hx]
        exact leastPrefix_le _ zero_le_one fun i _ => (leastOrderVector_range _ i).2
    · have hx : ¬1 ≤ x := fun h => hy (h.trans hxy)
      simp only [leastOccupiedValue, if_neg hy, if_neg hx]
      exact leastPrefix_le _ (leastPrefix_nonneg ..) fun i hi =>
        val_le_leastPrefix _ (hi.trans hxy)
  have hright (x : ℝ) : ContinuousWithinAt (leastOccupiedValue row) (Ici x) x := by
    have hw : ∀ᶠ y : ℝ in 𝓝 x, ∀ i : VisitLabel n, x < rowCoord row i → y < rowCoord row i :=
      Filter.eventually_all.mpr fun i => by
        by_cases h : x < rowCoord row i
        · exact   (show ∀ᶠ y in 𝓝 x, y < _ from Iio_mem_nhds h).mono fun _ hy _ => hy
        · exact Eventually.of_forall fun _ hi => (h hi).elim
    have hb : ∀ᶠ y : ℝ in 𝓝 x, x < 1 → y < 1 := by
      by_cases h : x < 1
      · exact   (show ∀ᶠ y in 𝓝 x, y < _ from Iio_mem_nhds h).mono fun _ hy _ => hy
      · exact Eventually.of_forall fun _ hi => (h hi).elim
    have heq : leastOccupiedValue row =ᶠ[𝓝[Ici x] x] (fun _ => leastOccupiedValue row x) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hw, mem_nhdsWithin_of_mem_nhds hb,
        self_mem_nhdsWithin] with y hy hyb hxy
      have hs (u : ℝ) (hu : x < u → y < u) : u ≤ y ↔ u ≤ x :=
        ⟨fun huy => le_of_not_gt fun hxu => (not_lt_of_ge huy) (hu hxu),
          fun hux => hux.trans hxy⟩
      simp only [leastOccupiedValue, hs 1 hyb]
      congr 1
      exact leastPrefix_congr (fun i => hs _ (hy i))
    exact continuousWithinAt_const.congr_of_eventuallyEq heq rfl
  let H : StieltjesFunction := ⟨leastOccupiedValue row, hmono, hright⟩
  have hbot : Tendsto H atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    change 0 = leastOccupiedValue row t
    rw [leastOccupiedValue, if_neg (not_le.mpr (ht.trans_lt zero_lt_one))]
    exact le_antisymm (leastPrefix_nonneg ..) (leastPrefix_le _ le_rfl fun i hi =>
      ((not_lt_of_ge (hi.trans ht)) (hcoord i).1).elim)
  have htop : Tendsto H atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp [H, leastOccupiedValue, ht]
  have hprob : IsProbabilityMeasure H.measure :=
    ⟨by rw [H.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨H.measure, hprob, ?_⟩
  rw [cdf_measure_stieltjesFunction H hbot htop]

theorem leastOccupiedValue_maximizes {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < LEANMIX.cellMass id (row i)) :
    leastOccupiedValue row ∈ maximizingCDFs row ∧
      ∀ F ∈ maximizingCDFs row, ∀ t ∈ labelledGrid row, leastOccupiedValue row t ≤ F t := by
  obtain ⟨F, hF, hvec, hleast⟩ := exists_CDF_eq_leastOrderVector hgrid htruth
  obtain ⟨hmono, hbounds⟩ := cdf_restriction hF.1
  have heq : EqOn (leastOccupiedValue row) F (labelledGrid row) := by
    intro t ht
    rw [leastOccupiedValue, if_neg (not_le.mpr (hgrid ht).2)]
    obtain ⟨i, hi⟩ := mem_labelledGrid.mp ht
    apply le_antisymm
    · exact leastPrefix_le _ (hbounds t).1 fun j hj => (congrFun hvec j).ge.trans (hmono hj)
    · rw [← hi]
      exact (congrFun hvec i).le.trans (val_le_leastPrefix _ le_rfl)
  have hlik : reducedLikelihood row (leastOccupiedValue row) = reducedLikelihood row F := by
    apply Finset.prod_congr rfl
    intro i _
    exact cellMass_eq_of_agree _ fun _ ht => heq (cellEndpoints_subset_labelledGrid row i ht)
  exact ⟨⟨leastOccupiedValue_isCDF hgrid, fun G hG => hlik ▸ hF.2 G hG⟩,
    fun G hG t ht => (heq ht).le.trans (hleast G hG t ht)⟩

theorem mixed_leastOccupied_selection (μ : Design) (hμ : (∑' j, μ j univ) = 1) (t : ℝ) :
    IsSelection (mixedSamples μ) (fun _ => maximizingCDFs) (fun _ => leastOccupiedValue) t := by
  refine ⟨fun _ => measurable_leastOccupiedValue.comp (measurable_id.prodMk measurable_const), ?_⟩
  intro n
  filter_upwards [ae_mixed_valid μ n hμ] with row hr
  refine (leastOccupiedValue_maximizes ?_ (fun i => truth_mass_pos (hr i))).1
  intro x hx
  obtain ⟨⟨i, b⟩, rfl⟩ := mem_labelledGrid.mp hx
  apply endpoints_quantileCell (hr i)
  apply mem_cellEndpoints_iff_labelled.mpr
  exact ⟨b, rfl⟩

theorem mixed_original_leastOccupied_selection {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b))
    (ha : e a = 0) (hb : e b = 1) (μ : Design) (hμ : (∑' j, μ j univ) = 1) (t : ℝ) :
    IsSelection (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν)
      (fun _ row => leastOccupiedValue row ∘ e) t := by
  obtain ⟨hm, hfit⟩ := mixed_leastOccupied_selection μ hμ (e t)
  refine ⟨hm, fun n => ?_⟩
  filter_upwards [hfit n, mixed_ae_maximizers_transport ν e he ha hb μ n hμ] with row hrow htrans
  apply (htrans _).mpr
  simpa only [Function.comp_def, e.apply_symm_apply] using hrow

/-- The value just before a coordinate uses the strictly earlier
labels. This comparison gives the interior jumps of the lower step fit. -/
def leastOccupiedJump {n : ℕ} (row : Rows Cell n) (t : ℝ) : Prop :=
  t < 1 ∧ leastPrefix (· < ·) row t < leastPrefix (· ≤ ·) row t

private theorem eventuallyEq_leastOccupiedValue_left {n : ℕ} (row : Rows Cell n)
    {t : ℝ} (ht : t < 1) :
    leastOccupiedValue row =ᶠ[𝓝[Iio t] t] (fun _ => leastPrefix (· < ·) row t) := by
  have hw : ∀ᶠ x : ℝ in 𝓝 t, ∀ i : VisitLabel n, rowCoord row i < t → rowCoord row i < x :=
    Filter.eventually_all.mpr fun i => by
      by_cases h : rowCoord row i < t
      · exact (show ∀ᶠ x in 𝓝 t, rowCoord row i < x from Ioi_mem_nhds h).mono fun _ hx _ => hx
      · exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [mem_nhdsWithin_of_mem_nhds hw, self_mem_nhdsWithin] with x hx hxt
  have hxt' : x < t := hxt
  rw [leastOccupiedValue, if_neg (not_le.mpr (hxt'.trans ht))]
  exact leastPrefix_congr fun i => ⟨fun hi => hi.trans_lt hxt', fun hi => (hx i hi).le⟩

theorem leastOccupiedValue_hasLeftLimit {n : ℕ} (row : Rows Cell n)
    {t : ℝ} (ht : t < 1) :
    ∃ l : ℝ, Tendsto (leastOccupiedValue row) (𝓝[Iio t] t) (𝓝 l) ∧
      (leastOccupiedJump row t ↔ l < leastOccupiedValue row t) := by
  refine ⟨leastPrefix (· < ·) row t, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventuallyEq_leastOccupiedValue_left row ht).symm
  · simp [leastOccupiedJump, leastOccupiedValue, ht, not_le.mpr ht]

theorem leastOccupiedJump_increases {n : ℕ} {row : Rows Cell n} {x t : ℝ}
    (h : leastOccupiedJump row t) (hxt : x < t) :
    leastOccupiedValue row x < leastOccupiedValue row t := by
  rw [leastOccupiedValue, leastOccupiedValue, if_neg (not_le.mpr (hxt.trans h.1)),
    if_neg (not_le.mpr h.1)]
  exact (leastPrefix_le _ (leastPrefix_nonneg ..) fun _ hi =>
    val_le_leastPrefix _ (hi.trans_lt hxt)).trans_lt h.2

theorem leastOccupiedJump_value_pos {n : ℕ} {row : Rows Cell n} {t : ℝ}
    (h : leastOccupiedJump row t) : 0 < leastOccupiedValue row t := by
  rw [leastOccupiedValue, if_neg (not_le.mpr h.1)]
  exact (leastPrefix_nonneg ..).trans_lt h.2

theorem exists_label_of_leastOccupiedJump {n : ℕ} {row : Rows Cell n} {t : ℝ}
    (h : leastOccupiedJump row t) : ∃ i, rowCoord row i = t := by
  by_contra! hne
  exact h.2.ne (leastPrefix_congr fun i => ⟨le_of_lt, fun hi => lt_of_le_of_ne hi (hne i)⟩)

set_option maxHeartbeats 600000 in
theorem measurableSet_leastOccupiedJump_hit {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {row : Rows Cell n | ∃ t ∈ S, leastOccupiedJump row t} := by
  let A (i : VisitLabel n) : Set (Rows Cell n) :=
    {row | rowCoord row i ∈ S ∧ leastOccupiedJump row (rowCoord row i)}
  have hEq : {row : Rows Cell n | ∃ t ∈ S, leastOccupiedJump row t} = ⋃ i, A i := by
    ext row
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, hj⟩
      obtain ⟨i, rfl⟩ := exists_label_of_leastOccupiedJump hj
      exact mem_iUnion.mpr ⟨i, ht, hj⟩
    · intro h
      obtain ⟨i, hi, hj⟩ := mem_iUnion.mp h
      exact ⟨rowCoord row i, hi, hj⟩
  rw [hEq]
  apply MeasurableSet.iUnion
  intro i
  have hmeas := (measurable_id : Measurable (id : Rows Cell n → Rows Cell n)).prodMk
    (measurable_rowCoord i)
  exact ((measurable_rowCoord i) hS).inter ((measurableSet_lt (measurable_rowCoord i)
    measurable_const).inter (measurableSet_lt
      ((measurable_leastPrefix (measurableSet_lt measurable_fst measurable_snd)).comp hmeas)
      ((measurable_leastPrefix (measurableSet_le measurable_fst measurable_snd)).comp hmeas)))

/-- If the fit increases between two points, the first occupied
coordinate above the starting level is a jump. -/
theorem leastOccupiedValue_eq_of_noJump {n : ℕ} {row : Rows Cell n} {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1) (h : ∀ t ∈ Ioc a b, ¬ leastOccupiedJump row t) :
    leastOccupiedValue row a = leastOccupiedValue row b := by
  classical
  have ha := hab.trans_lt hb
  have hFa : leastOccupiedValue row a = leastPrefix (· ≤ ·) row a :=
    if_neg (not_le.mpr ha)
  have hFb : leastOccupiedValue row b = leastPrefix (· ≤ ·) row b :=
    if_neg (not_le.mpr hb)
  have hFapos : 0 ≤ leastOccupiedValue row a := hFa.symm ▸ leastPrefix_nonneg ..
  have hmono : leastOccupiedValue row a ≤ leastOccupiedValue row b := by
    rw [hFa, hFb]
    exact leastPrefix_le _ (leastPrefix_nonneg ..) fun _ hi => val_le_leastPrefix _ (hi.trans hab)
  apply le_antisymm hmono
  by_contra! hlt
  let S := (labelledGrid row).filter (fun t => t ∈ Ioc a b ∧
    leastOccupiedValue row a < leastOccupiedValue row t)
  have hne : S.Nonempty := by
    have hv : ∃ i : VisitLabel n, rowCoord row i ≤ b ∧
        leastOccupiedValue row a < leastOrderVector (visitOrderType row) i := by
      by_contra! hno
      apply not_le_of_gt hlt
      rw [hFb]
      exact leastPrefix_le _ hFapos hno
    obtain ⟨i, hib, hil⟩ := hv
    have hai : a < rowCoord row i := by
      by_contra! hia
      apply not_le_of_gt hil
      rw [hFa]
      exact val_le_leastPrefix _ hia
    refine ⟨rowCoord row i, Finset.mem_filter.mpr ⟨mem_labelledGrid.mpr ⟨i, rfl⟩, ⟨hai, hib⟩, ?_⟩⟩
    have hFi : leastOccupiedValue row (rowCoord row i) = leastPrefix (· ≤ ·) row (rowCoord row i) :=
      if_neg (not_le.mpr (hib.trans_lt hb))
    exact hil.trans_le ((val_le_leastPrefix _ le_rfl).trans_eq hFi.symm)
  let t := S.min' hne
  have htS : t ∈ S := S.min'_mem hne
  have ⟨_, ht, hv⟩ := Finset.mem_filter.mp htS
  have ht1 := ht.2.trans_lt hb
  have hleft : leastPrefix (· < ·) row t ≤ leastOccupiedValue row a := by
    refine leastPrefix_le _ hFapos fun i hi => ?_
    by_cases hia : rowCoord row i ≤ a
    · rw [hFa]
      exact val_le_leastPrefix _ hia
    · apply le_of_not_gt
      intro hgt
      have hib := hi.le.trans ht.2
      have hFi : leastOccupiedValue row (rowCoord row i) = leastPrefix (· ≤ ·) row (rowCoord row i) :=
        if_neg (not_le.mpr (hi.trans ht1))
      have hmem : rowCoord row i ∈ S := Finset.mem_filter.mpr
        ⟨mem_labelledGrid.mpr ⟨i, rfl⟩, ⟨lt_of_not_ge hia, hib⟩,
          hgt.trans_le ((val_le_leastPrefix _ le_rfl).trans_eq hFi.symm)⟩
      exact (not_lt_of_ge (S.min'_le _ hmem)) hi
  have hFt : leastOccupiedValue row t = leastPrefix (· ≤ ·) row t := if_neg (not_le.mpr ht1)
  exact h t ht ⟨ht1, hleft.trans_lt (hv.trans_eq hFt)⟩

private theorem leastPrefix_mapped {n : ℕ} {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    (row : Rows Cell n) (t : ℝ) {r : ℝ → ℝ → Prop}
    (hr : ∀ x, r (ψ x) (ψ t) ↔ r x t) :
    leastPrefix r (mapOccupiedCoords ψ ∘ row) (ψ t) = leastPrefix r row t := by
  classical
  have hterm : leastPrefixTerm r (mapOccupiedCoords ψ ∘ row) (ψ t) = leastPrefixTerm r row t := by
    funext i
    cases i with
    | none => rfl
    | some i => simp [leastPrefixTerm, visitOrderType_mapped hψ, hr]
  rw [leastPrefix, leastPrefix, hterm]

theorem leastOccupiedValue_mapped {n : ℕ} {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    (h1 : ψ 1 = 1) (row : Rows Cell n) (t : ℝ) :
    leastOccupiedValue (mapOccupiedCoords ψ ∘ row) (ψ t) = leastOccupiedValue row t := by
  have h : 1 ≤ ψ t ↔ 1 ≤ t := by
    simpa only [h1] using hψ.le_iff_le (a := 1) (b := t)
  simp only [leastOccupiedValue, h]
  rw [leastPrefix_mapped hψ row t (fun _ => hψ.le_iff_le)]

theorem leastOccupiedJump_mapped {n : ℕ} {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    (h1 : ψ 1 = 1) (row : Rows Cell n) (t : ℝ) :
    leastOccupiedJump (mapOccupiedCoords ψ ∘ row) (ψ t) ↔ leastOccupiedJump row t := by
  have h : ψ t < 1 ↔ t < 1 := by
    simpa only [h1] using hψ.lt_iff_lt (a := t) (b := 1)
  rw [leastOccupiedJump, leastOccupiedJump, h,
    leastPrefix_mapped hψ row t (fun _ => hψ.lt_iff_lt),
    leastPrefix_mapped hψ row t (fun _ => hψ.le_iff_le)]

#print axioms measurable_leastOccupiedValue
#print axioms leastOccupiedValue_maximizes
#print axioms mixed_leastOccupied_selection
#print axioms mixed_original_leastOccupied_selection

#print axioms leastOccupiedValue_hasLeftLimit
#print axioms leastOccupiedValue_eq_of_noJump
#print axioms leastOccupiedJump_increases
#print axioms leastOccupiedJump_value_pos
#print axioms measurableSet_leastOccupiedJump_hit
#print axioms leastOccupiedValue_mapped
#print axioms leastOccupiedJump_mapped

end GW.LEANFULLB
