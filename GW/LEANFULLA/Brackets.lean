import GW.LEANFULLA.Experiment
import GW.LEANJ4A.Fitting

/-! Midpoint root brackets for the mixed occupied-cell law of ESM S1–S2. -/

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANG1

/-- The cells that can be occupied by a strict interior schedule. -/
def legalCells : Set Cell :=
  Sum.elim (fun x => x ∈ Ioo (0 : ℝ) 1)
    (Sum.elim (fun p => p ∈ orderedTriangle 0 1) (fun x => x ∈ Ioo (0 : ℝ) 1))

private theorem triangle_measurable : MeasurableSet (orderedTriangle 0 1) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

theorem measurableSet_legalCells : MeasurableSet legalCells :=
  measurableSet_sum_iff.mpr ⟨measurableSet_Ioo,
    measurableSet_sum_iff.mpr ⟨triangle_measurable, measurableSet_Ioo⟩⟩

theorem occupied_legal {m : ℕ} (s : Schedule m) (i : Fin (m + 2)) :
    occupied s i ∈ legalCells := by
  induction i using Fin.cases with
  | zero => exact s.property.2 0
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [occupied_last]
      exact s.property.2 (Fin.last m)
    | cast i =>
      rw [occupied_middle]
      exact ⟨s.property.2 _, s.property.2 _,
        s.property.1 (by change i.val < i.val + 1; omega)⟩

theorem ae_legalCells (μ : Design) : ∀ᵐ c ∂cellBase μ, c ∈ legalCells := by
  rw [ae_iff]
  change cellBase μ legalCellsᶜ = 0
  rw [cellBase, Measure.sum_apply _ measurableSet_legalCells.compl]
  simp only [Measure.finset_sum_apply]
  have hz (m : ℕ) (i : Fin (m + 2)) :
      (μ m).map (fun v => occupied v i) legalCellsᶜ = 0 := by
    rw [Measure.map_apply (measurable_occupied i) measurableSet_legalCells.compl]
    have he : (fun v => occupied v i) ⁻¹' legalCellsᶜ = ∅ :=
      eq_empty_iff_forall_not_mem.mpr (fun s hs => hs (occupied_legal s i))
    rw [he, measure_empty]
  exact ENNReal.tsum_eq_zero.mpr fun m => Finset.sum_eq_zero fun i _ => hz m i

/-- Extend the mass by a fixed positive value off the support, so the
midpoint log score is defined everywhere on the ambient marked space. -/
def density (F : ℝ → ℝ) : Cell → ℝ := legalCells.piecewise (cellMass F) (fun _ => 1)

theorem measurable_density {F : ℝ → ℝ} (hF : Measurable F) : Measurable (density F) :=
  (measurable_cellMass hF).piecewise measurableSet_legalCells measurable_const

theorem density_occupied {m : ℕ} (F : ℝ → ℝ) (s : Schedule m) (i : Fin (m + 2)) :
    density F (occupied s i) = cellMass F (occupied s i) :=
  piecewise_eq_of_mem _ _ _ (occupied_legal s i)

theorem density_unit {F : ℝ → ℝ} (hF : ValidCDF F) (c : Cell) :
    density F c ∈ Icc (0 : ℝ) 1 := by
  by_cases hc : c ∈ legalCells
  · rw [density, piecewise_eq_of_mem _ _ _ hc]
    rcases c with x | (⟨x, y⟩ | y)
    · exact hF.2 x hc
    · change x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ x < y at hc
      exact ⟨sub_nonneg.mpr (hF.1 hc.2.2.le),
        sub_le_iff_le_add.mpr (by linarith [(hF.2 x hc.1).1, (hF.2 y hc.2.1).2])⟩
    · change y ∈ Ioo (0 : ℝ) 1 at hc
      exact ⟨sub_nonneg.mpr (hF.2 y hc).2, sub_le_self 1 (hF.2 y hc).1⟩
  · simp [density, piecewise_eq_of_not_mem _ _ _ hc]

theorem density_id_pos (c : Cell) : 0 < density id c := by
  by_cases hc : c ∈ legalCells
  · rw [density, piecewise_eq_of_mem _ _ _ hc]
    rcases c with x | (⟨x, y⟩ | y)
    · exact (show x ∈ Ioo (0 : ℝ) 1 from hc).1
    · exact sub_pos.mpr (show (x,y) ∈ orderedTriangle 0 1 from hc).2.2
    · exact sub_pos.mpr (show y ∈ Ioo (0 : ℝ) 1 from hc).2
  · simp [density, piecewise_eq_of_not_mem _ _ _ hc]

private theorem weighted_integral_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {R : Set X} (hR : MeasurableSet R) (μ : Measure X)
    {j : X → ℝ} (hj : ContinuousOn j R)
    {M : ℝ} (hM : ∀ x ∈ R, j x ≤ M)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂(μ.restrict R).withDensity (ENNReal.ofReal ∘ j)) ≤
      ENNReal.ofReal M * ∫⁻ x in R, g x ∂μ := by
  have hm : Measurable (R.piecewise j (fun _ => 0)) :=
    hj.measurable_piecewise continuousOn_const hR
  have hae := ae_restrict_mem (μ := μ) hR
  have he : ENNReal.ofReal ∘ j =ᵐ[μ.restrict R]
      ENNReal.ofReal ∘ R.piecewise j (fun _ => 0) :=
    hae.mono (fun x hx => by simp [piecewise_eq_of_mem _ _ _ hx])
  rw [withDensity_congr_ae he]
  change (∫⁻ x, g x ∂(μ.restrict R).withDensity
    (fun x => ENNReal.ofReal (R.piecewise j (fun _ => 0) x))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg,
    ← lintegral_const_mul _ hg]
  exact lintegral_mono_ae (hae.mono fun x hx => by
    simp only [Pi.mul_apply, Function.comp_apply, piecewise_eq_of_mem _ _ _ hx]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hM x hx)) _)

private theorem middle_width {J : ℝ × ℝ → ℝ} (hJ : ContinuousOn J (orderedTriangle 0 1))
    {M : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (w : ℝ → ℝ) (hw : Measurable w) (V : ℝ × ℝ → ℝ) (hV : Measurable V)
    (hwidth : ∀ t u : ℝ, 0 < u - t → u - t ≤ 1 →
      V (t,u) ^ 2 ≤ min (w t + w u) ((w t + w u) ^ 2 / (u - t)))
    (hw₂ : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (w t ^ 2)) ≤ ENNReal.ofReal (e ^ 2)) :
    (∫⁻ p, ENNReal.ofReal (V p ^ 2) ∂originalDesign 0 1 J) ≤
      ENNReal.ofReal M * ENNReal.ofReal (6 * e ^ 2 * (1 + Real.log (1 / e))) := by
  refine (weighted_integral_le triangle_measurable volume hJ hM
    (hV.pow_const 2).ennreal_ofReal).trans (mul_le_mul_left' ?_ _)
  let g (p : ℝ × ℝ) := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
    (p.2 - p.1) * ENNReal.ofReal (V p ^ 2)
  calc
    _ = ∫⁻ p in orderedTriangle 0 1, g p := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) triangle_measurable]
        with p hp
      have hd : p.2 - p.1 ∈ Ioc (0 : ℝ) 1 :=
        ⟨sub_pos.mpr hp.2.2, by linarith [hp.1.1, hp.2.1.2]⟩
      simp [g, indicator_of_mem hd]
    _ ≤ ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p := by
      have hsub : orderedTriangle 0 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
      exact lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
    _ ≤ _ := by
      rw [Measure.volume_eq_prod]
      exact LEANJ4A.middle_root_gap_integral he he₁ w hw V hwidth hw₂

private theorem tail_width {s : ℝ → ℝ} (hs : ContinuousOn s (Ioo 0 1))
    {M : ℝ} (hM : ∀ x ∈ Ioo 0 1, s x ≤ M)
    {e : ℝ} (l u q : ℝ → ℝ)
    (hl : Measurable l) (hu : Measurable u) (hq : Measurable q)
    (hl₀ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ l t)
    (hq₀ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ q t) (hlu : l ≤ u)
    (hw : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u t - l t) ^ 2)) ≤ ENNReal.ofReal (e ^ 2)) :
    (∫⁻ t, ENNReal.ofReal ((LEANPRE.midpointRoot (u t ^ 2) (q t) -
      LEANPRE.midpointRoot (l t ^ 2) (q t)) ^ 2) ∂tailDensity s) ≤
      ENNReal.ofReal M * ENNReal.ofReal (e ^ 2) := by
  let g (t : ℝ) := ENNReal.ofReal ((LEANPRE.midpointRoot (u t ^ 2) (q t) -
    LEANPRE.midpointRoot (l t ^ 2) (q t)) ^ 2)
  have hg : Measurable g := by unfold g LEANPRE.midpointRoot; fun_prop
  refine (weighted_integral_le measurableSet_Ioo volume hs hM hg).trans
    (mul_le_mul_left' (?_ : (∫⁻ t in Ioo (0 : ℝ) 1, g t) ≤ ENNReal.ofReal (e ^ 2)) _)
  calc
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((u t - l t) ^ 2) :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        ENNReal.ofReal_le_ofReal (LEANPRE.tail_midpoint_width (hl₀ t ht) (hlu t) (hq₀ t ht)).2)
    _ ≤ _ := (lintegral_mono' (Measure.restrict_mono_set _ Ioo_subset_Icc_self) le_rfl).trans hw

/-- Independent brackets for the two tail roots and the middle gap lift
to one bracket on the occupied-cell space. -/
theorem mixed_root_brackets (μ : Design) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : ContinuousOn s₀ (Ioo 0 1)) (hs₁ : ContinuousOn s₁ (Ioo 0 1))
    (hJ : ContinuousOn J (orderedTriangle 0 1))
    {M : ℝ}
    (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M) (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M)
    (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) {m : ℕ} (l u : Fin m → ℝ → ℝ)
    (hbr : ∀ k, Monotone (l k) ∧ Measurable (u k) ∧ l k ≤ u k ∧
      (∀ t, 0 ≤ l k t ∧ u k t ≤ 1) ∧
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u k t - l k t) ^ 2)) ≤ ENNReal.ofReal (e ^ 2))
    (hcov : ∀ F : ℝ → ℝ, Monotone F → (∀ t, F t ∈ Icc (0 : ℝ) 1) →
      ∃ k, l k ≤ F ∧ F ≤ u k) :
    ∃ lo hi : Fin (m ^ 3) → Cell → ℝ,
      (∀ k, Measurable (lo k) ∧ Measurable (hi k) ∧ lo k ≤ hi k ∧
        (∫⁻ c, ENNReal.ofReal ((hi k c - lo k c) ^ 2) ∂cellBase μ) ≤
          ENNReal.ofReal M * ENNReal.ofReal (8 * e ^ 2 * (1 + Real.log (1 / e)))) ∧
      ∀ F : {F // ValidCDF F}, ∃ k,
        lo k ≤ (fun c => LEANPRE.midpointRoot (density F.val c) (density id c)) ∧
        (fun c => LEANPRE.midpointRoot (density F.val c) (density id c)) ≤ hi k := by
  classical
  let left (f : ℝ → ℝ) (x : ℝ) := LEANPRE.midpointRoot (f x ^ 2) x
  let right (f : ℝ → ℝ) (x : ℝ) := LEANPRE.midpointRoot ((1 - f x) ^ 2) (1 - x)
  let midLo (k : Fin m) (p : ℝ × ℝ) :=
    LEANPRE.midpointRoot (max 0 (l k p.2 - u k p.1)) (p.2 - p.1)
  let midHi (k : Fin m) (p : ℝ × ℝ) :=
    LEANPRE.midpointRoot (u k p.2 - l k p.1) (p.2 - p.1)
  let raw (f : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ → ℝ) : Cell → ℝ :=
    Sum.elim f (Sum.elim g h)
  let T := Fin m × Fin m × Fin m
  let φ : Fin (m ^ 3) ≃ T := (Fintype.equivFinOfCardEq (by simp [T, pow_succ, mul_assoc])).symm
  let L (p : T) := legalCells.piecewise (raw (left (l p.1)) (midLo p.2.1) (right (u p.2.2))) (fun _ => 1)
  let U (p : T) := legalCells.piecewise (raw (left (u p.1)) (midHi p.2.1) (right (l p.2.2))) (fun _ => 1)
  have hleft (f : ℝ → ℝ) (hf : Measurable f) : Measurable (left f) := by
    unfold left LEANPRE.midpointRoot; fun_prop
  have hright (f : ℝ → ℝ) (hf : Measurable f) : Measurable (right f) := by
    unfold right LEANPRE.midpointRoot; fun_prop
  have hmidLo (k : Fin m) : Measurable (midLo k) := by
    have hl := (hbr k).1.measurable
    have hu := (hbr k).2.1
    unfold midLo LEANPRE.midpointRoot; fun_prop
  have hmidHi (k : Fin m) : Measurable (midHi k) := by
    have hl := (hbr k).1.measurable
    have hu := (hbr k).2.1
    unfold midHi LEANPRE.midpointRoot; fun_prop
  have hL (p : T) : Measurable (L p) :=
    ((hleft _ (hbr p.1).1.measurable).sumElim
      ((hmidLo p.2.1).sumElim (hright _ (hbr p.2.2).2.1))).piecewise
      measurableSet_legalCells measurable_const
  have hU (p : T) : Measurable (U p) :=
    ((hleft _ (hbr p.1).2.1).sumElim
      ((hmidHi p.2.1).sumElim (hright _ (hbr p.2.2).1.measurable))).piecewise
      measurableSet_legalCells measurable_const
  have hmid (k : Fin m) (t v : ℝ) (hd : 0 < v - t) (F : ℝ → ℝ)
      (hF : Monotone F) (hl : l k ≤ F) (hu : F ≤ u k) :=
    LEANPRE.middle_midpoint_bracket (hl t) (hu t) (hl v) (hu v) (hF (sub_pos.mp hd).le) hd
  refine ⟨L ∘ φ, U ∘ φ, ?_, ?_⟩
  · intro k
    let p := φ k
    refine ⟨hL p, hU p, ?_, ?_⟩
    · intro c
      change L p c ≤ U p c
      by_cases hc : c ∈ legalCells
      · simp only [L, U, piecewise_eq_of_mem _ _ _ hc]
        rcases c with t | (⟨t,v⟩ | t)
        · exact (LEANPRE.tail_midpoint_width ((hbr p.1).2.2.2.1 t).1
            ((hbr p.1).2.2.1 t) (show t ∈ Ioo (0 : ℝ) 1 from hc).1.le).1
        · have hd := sub_pos.mpr (show (t,v) ∈ orderedTriangle 0 1 from hc).2.2
          have hb := hmid p.2.1 t v hd (l p.2.1) (hbr p.2.1).1 le_rfl (hbr p.2.1).2.2.1
          exact hb.1.trans hb.2.1
        · exact (LEANPRE.tail_midpoint_width (sub_nonneg.mpr ((hbr p.2.2).2.2.2.1 t).2)
            (sub_le_sub_left ((hbr p.2.2).2.2.1 t) 1)
            (sub_nonneg.mpr (show t ∈ Ioo (0 : ℝ) 1 from hc).2.le)).1
      · simp [L, U, piecewise_eq_of_not_mem _ _ _ hc]
    · let g (c : Cell) := ENNReal.ofReal ((U p c - L p c) ^ 2)
      have hg := (((hU p).sub (hL p)).pow_const 2).ennreal_ofReal
      change (∫⁻ c, g c ∂cellBase μ) ≤ _
      rw [hbase, lintegral_add_measure, lintegral_add_measure, lintegral_map hg measurable_inl,
        lintegral_map hg (show Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) from
          measurable_inr.comp measurable_inl),
        lintegral_map hg (show Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) from
          measurable_inr.comp measurable_inr)]
      have hs {X : Type} [MeasurableSpace X] (ν : Measure X) {R : Set X}
          (hR : MeasurableSet R) (f : X → ℝ) :
          ∀ᵐ x ∂(ν.restrict R).withDensity (ENNReal.ofReal ∘ f), x ∈ R :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hR)
      have he₀ : (∫⁻ t, g (.inl t) ∂tailDensity s₀) =
          ∫⁻ t, ENNReal.ofReal ((left (u p.1) t - left (l p.1) t) ^ 2) ∂tailDensity s₀ := by
        apply lintegral_congr_ae
        filter_upwards [show ∀ᵐ t ∂tailDensity s₀, t ∈ Ioo 0 1 from
          hs (volume : Measure ℝ) measurableSet_Ioo s₀] with t ht
        have hc : (Sum.inl t : Cell) ∈ legalCells := ht
        simp [g, L, U, raw, piecewise_eq_of_mem _ _ _ hc]
      have heJ : (∫⁻ v, g (.inr (.inl v)) ∂originalDesign 0 1 J) =
          ∫⁻ v, ENNReal.ofReal ((midHi p.2.1 v - midLo p.2.1 v) ^ 2) ∂originalDesign 0 1 J := by
        apply lintegral_congr_ae
        filter_upwards [show ∀ᵐ v ∂originalDesign 0 1 J, v ∈ orderedTriangle 0 1 from
          hs (volume : Measure (ℝ × ℝ)) triangle_measurable J] with v hv
        have hc : (Sum.inr (.inl v) : Cell) ∈ legalCells := hv
        simp [g, L, U, raw, piecewise_eq_of_mem _ _ _ hc]
      have he₁' : (∫⁻ t, g (.inr (.inr t)) ∂tailDensity s₁) =
          ∫⁻ t, ENNReal.ofReal ((right (l p.2.2) t - right (u p.2.2) t) ^ 2) ∂tailDensity s₁ := by
        apply lintegral_congr_ae
        filter_upwards [show ∀ᵐ t ∂tailDensity s₁, t ∈ Ioo 0 1 from
          hs (volume : Measure ℝ) measurableSet_Ioo s₁] with t ht
        have hc : (Sum.inr (.inr t) : Cell) ∈ legalCells := ht
        simp [g, L, U, raw, piecewise_eq_of_mem _ _ _ hc]
      rw [he₀, heJ, he₁']
      have hw₀ := tail_width hs₀ hm₀ (l p.1) (u p.1) id (hbr p.1).1.measurable
        (hbr p.1).2.1 measurable_id (fun t _ => ((hbr p.1).2.2.2.1 t).1)
        (fun _ ht => ht.1.le) (hbr p.1).2.2.1 (hbr p.1).2.2.2.2
      have hwJ := middle_width hJ hmJ he he₁ (u p.2.1 - l p.2.1)
        ((hbr p.2.1).2.1.sub (hbr p.2.1).1.measurable) (midHi p.2.1 - midLo p.2.1)
        ((hmidHi p.2.1).sub (hmidLo p.2.1))
        (fun t v hd _ => (hmid p.2.1 t v hd (l p.2.1) (hbr p.2.1).1 le_rfl (hbr p.2.1).2.2.1).2.2)
        (hbr p.2.1).2.2.2.2
      have hw₁ := tail_width hs₁ hm₁ (fun t => 1 - u p.2.2 t) (fun t => 1 - l p.2.2 t)
        (fun t => 1 - t) (measurable_const.sub (hbr p.2.2).2.1)
        (measurable_const.sub (hbr p.2.2).1.measurable) (measurable_const.sub measurable_id)
        (fun t _ => sub_nonneg.mpr ((hbr p.2.2).2.2.2.1 t).2)
        (fun _ ht => sub_nonneg.mpr ht.2.le) (fun t => sub_le_sub_left ((hbr p.2.2).2.2.1 t) 1)
        (by simpa only [sub_sub_sub_cancel_left] using (hbr p.2.2).2.2.2.2)
      have hlog := Real.log_nonneg ((le_div_iff₀ he).2 (by simpa using he₁))
      refine (add_le_add (add_le_add hw₀ hwJ) hw₁).trans ?_
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_left' _ _
      rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sq_nonneg e) hlog])
  · intro F
    let f (x : ℝ) := max 0 (min 1 (F.val x))
    have hf : Monotone f := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (F.property.1 h))
    have hf₁ (x : ℝ) : f x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hfEq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : f x = F.val x := by
      rcases F.property.2 x hx with ⟨h₀, h₁⟩
      simp [f, min_eq_right h₁, max_eq_right h₀]
    obtain ⟨i, hli, hui⟩ := hcov _ (fun _ _ h => Real.sqrt_le_sqrt (hf h))
      (fun t => ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt (hf₁ t).2⟩)
    obtain ⟨j, hlj, huj⟩ := hcov f hf hf₁
    obtain ⟨k, hlk, huk⟩ := hcov (fun t => 1 - Real.sqrt (1 - f t))
      (fun _ _ h => sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left (hf h) 1)) 1)
      (fun t => by
        have ht : 1 - f t ≤ 1 := sub_le_self _ (hf₁ t).1
        refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (Real.sqrt_nonneg _)⟩
        simpa using Real.sqrt_le_sqrt ht)
    let p : T := (i,j,k)
    refine ⟨φ.symm p, ?_⟩
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    suffices ∀ c, L p c ≤ LEANPRE.midpointRoot (density F.val c) (density id c) ∧
        LEANPRE.midpointRoot (density F.val c) (density id c) ≤ U p c from
      ⟨fun c => (this c).1, fun c => (this c).2⟩
    intro c
    by_cases hc : c ∈ legalCells
    · simp only [L, U, density, piecewise_eq_of_mem _ _ _ hc]
      rcases c with t | (⟨t,v⟩ | t)
      · have ht : t ∈ Ioo (0 : ℝ) 1 := hc
        have hsq := Real.sq_sqrt (F.property.2 t ht).1
        have hlo : l i t ≤ Real.sqrt (F.val t) := by simpa only [hfEq t ht] using hli t
        have hhi : Real.sqrt (F.val t) ≤ u i t := by simpa only [hfEq t ht] using hui t
        change left (l i) t ≤ LEANPRE.midpointRoot (F.val t) t ∧
          LEANPRE.midpointRoot (F.val t) t ≤ left (u i) t
        rw [← hsq]
        exact ⟨(LEANPRE.tail_midpoint_width ((hbr i).2.2.2.1 t).1 hlo ht.1.le).1,
          (LEANPRE.tail_midpoint_width (Real.sqrt_nonneg _) hhi ht.1.le).1⟩
      · have ht : (t,v) ∈ orderedTriangle 0 1 := hc
        change midLo j (t,v) ≤ LEANPRE.midpointRoot (F.val v - F.val t) (v - t) ∧
          LEANPRE.midpointRoot (F.val v - F.val t) (v - t) ≤ midHi j (t,v)
        rw [← hfEq t ht.1, ← hfEq v ht.2.1]
        exact ⟨(hmid j t v (sub_pos.mpr ht.2.2) f hf hlj huj).1,
          (hmid j t v (sub_pos.mpr ht.2.2) f hf hlj huj).2.1⟩
      · have ht : t ∈ Ioo (0 : ℝ) 1 := hc
        have ht' := sub_nonneg.mpr ht.2.le
        have hsq := Real.sq_sqrt (sub_nonneg.mpr (F.property.2 t ht).2)
        have hlo : 1 - u k t ≤ Real.sqrt (1 - F.val t) := by
          have h : 1 - Real.sqrt (1 - f t) ≤ u k t := huk t
          rw [hfEq t ht] at h
          linarith
        have hhi : Real.sqrt (1 - F.val t) ≤ 1 - l k t := by
          have h : l k t ≤ 1 - Real.sqrt (1 - f t) := hlk t
          rw [hfEq t ht] at h
          linarith
        change right (u k) t ≤ LEANPRE.midpointRoot (1 - F.val t) (1 - t) ∧
          LEANPRE.midpointRoot (1 - F.val t) (1 - t) ≤ right (l k) t
        rw [← hsq]
        exact ⟨(LEANPRE.tail_midpoint_width (sub_nonneg.mpr ((hbr k).2.2.2.1 t).2) hlo ht').1,
          (LEANPRE.tail_midpoint_width (Real.sqrt_nonneg _) hhi ht').1⟩
    · simp [L, U, density, piecewise_eq_of_not_mem _ _ _ hc, LEANPRE.midpointRoot]

theorem cellBase_mass_le (μ : Design) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : ContinuousOn s₀ (Ioo 0 1)) (hs₁ : ContinuousOn s₁ (Ioo 0 1))
    (hJ : ContinuousOn J (orderedTriangle 0 1))
    {M : ℝ} (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M) (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M)
    (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    cellBase μ univ ≤ 3 * ENNReal.ofReal M := by
  have htail (s : ℝ → ℝ) (hs : ContinuousOn s (Ioo 0 1)) (hb : ∀ x ∈ Ioo 0 1, s x ≤ M) :
      tailDensity s univ ≤ ENNReal.ofReal M := by
    have h := weighted_integral_le measurableSet_Ioo volume hs hb
      (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞)))
    simpa [tailDensity, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] using h
  have hvol : (volume : Measure (ℝ × ℝ)) (orderedTriangle 0 1) ≤ 1 := by
    calc
      _ ≤ (volume : Measure (ℝ × ℝ)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        measure_mono fun _ hp => ⟨hp.1, hp.2.1⟩
      _ = 1 := by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num
  have hmid : originalDesign 0 1 J univ ≤ ENNReal.ofReal M := by
    have h := weighted_integral_le triangle_measurable volume hJ hmJ
      (measurable_const : Measurable (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)))
    rw [lintegral_const, one_mul, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_of_le_one_right' hvol)
  rw [hbase, Measure.add_apply, Measure.add_apply, Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply (show Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) from
          measurable_inr.comp measurable_inl) MeasurableSet.univ,
    Measure.map_apply (show Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) from
          measurable_inr.comp measurable_inr) MeasurableSet.univ]
  simp only [preimage_univ]
  simpa only [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, one_mul] using
    add_le_add (add_le_add (htail _ hs₀ hm₀) hmid) (htail _ hs₁ hm₁)

/-- The model-level all-width root cover required by likelihood peeling.
Large widths use the single bracket [0,1]. Small widths rescale the
dyadic cover through the logarithmic middle-mark integral. -/
theorem mixed_midpoint_root_cover (μ : Design) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : ContinuousOn s₀ (Ioo 0 1)) (hs₁ : ContinuousOn s₁ (Ioo 0 1))
    (hJ : ContinuousOn J (orderedTriangle 0 1))
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M) (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M)
    (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    ∃ C A : ℝ, 0 ≤ C ∧ 12 ≤ A ∧
      ∀ t > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (C / t * Real.sqrt (Real.log (A / t))) ∧
        ∃ lo hi : Fin m → Cell → ℝ,
          (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
            (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o) ^ 2) ∂cellBase μ) ≤
              ENNReal.ofReal (t ^ 2 / 2)) ∧
          ∀ F : {F // ValidCDF F}, ∃ i,
            lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o) / 2)) ∧
              (fun o => Real.sqrt ((density F.val o + density id o) / 2)) ≤ hi i := by
  let Q := 16 * (M + 1)
  have hQ : 16 ≤ Q := by dsimp [Q]; linarith
  have hQpos : 0 < Q := by linarith
  refine ⟨1080 * Q, 4 * Q, by positivity, by linarith, ?_⟩
  intro t ht
  by_cases ht' : Q ≤ t
  · refine ⟨1, ?_, fun _ _ => 0, fun _ _ => 1, ?_, ?_⟩
    · simpa using Real.one_le_exp_iff.mpr
        (mul_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ 1080 * Q) ht.le) (Real.sqrt_nonneg _))
    · intro i
      refine ⟨measurable_const, measurable_const, fun _ => zero_le_one, ?_⟩
      simp only [sub_zero, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul]
      refine (cellBase_mass_le μ hbase hs₀ hs₁ hJ hm₀ hm₁ hmJ).trans ?_
      rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      apply ENNReal.ofReal_le_ofReal
      have hq : Q ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hQpos.le ht' 2
      nlinarith [sq_nonneg M, show Q = 16 * (M + 1) from rfl]
    · intro F
      refine ⟨0, fun _ => Real.sqrt_nonneg _, fun o => Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩⟩
      nlinarith [(density_unit F.property o).2, (density_unit validCDF_id o).2]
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
    obtain ⟨m, hm, l, u, hbr, hcov⟩ := LEANJ4A.monotone_brackets he he₁
    obtain ⟨L, U, hbound, hcover⟩ := mixed_root_brackets μ hbase hs₀ hs₁ hJ hm₀ hm₁ hmJ he he₁ l u hbr hcov
    refine ⟨m ^ 3, ?_, L, U, ?_, by simpa only [LEANPRE.midpointRoot] using hcover⟩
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

#print axioms cellBase_mass_le
#print axioms mixed_midpoint_root_cover
#print axioms mixed_root_brackets

end GW.LEANFULLA
