import GW.FG_GWC4.Inner
import GW.FG_GWC4.Bridge
import GW.LEANM1.Slab
import GW.FG_GWC2.Link
import GW.LEANQR.Exclusion
import GW.LEANPEEL.Bernstein

/-! Signed assembly of the inner, intermediate and remote scores. -/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace GW.LEANPEEL

open GW.LEANG1 GW.LEANMIX GW.LEANBRK GW.FG_GWC4 GW.LEANEMP
open private observations_eq informative from GW.LEANI2.Geometry

noncomputable section

/-- When the partner belongs to a single band, cutting on that band and then
summing over bands agrees row by row with cutting on their union. -/
theorem sum_cellScore_eq_union {J : Type*} [Fintype J] (upper : Bool)
    (S : Set ℝ) (V : J → Set ℝ) (hdisj : Pairwise fun j k => Disjoint (V j) (V k))
    (F w : ℝ → ℝ) (o : Observation) :
    ∑ j, cellScore upper S (V j) F w o = cellScore upper S (⋃ j, V j) F w o := by
  classical
  by_cases h : o ∈ eligible upper S (⋃ j, V j)
  · obtain ⟨j, hj⟩ := mem_iUnion.mp h.2.2
    have hj' : o ∈ eligible upper S (V j) := ⟨h.1, h.2.1, hj⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [cellScore, indicator_of_mem hj', indicator_of_mem h]
    · intro k _ hkj
      have hk : o ∉ eligible upper S (V k) :=
        fun hm => Set.disjoint_left.mp (hdisj hkj) hm.2.2 hj
      simp only [cellScore, indicator_of_not_mem hk]
  · rw [cellScore, indicator_of_not_mem h]
    apply Finset.sum_eq_zero
    intro j _
    have hj : o ∉ eligible upper S (V j) :=
      fun hm => h ⟨hm.1, hm.2.1, mem_iUnion.mpr ⟨j, hm.2.2⟩⟩
    simp only [cellScore, indicator_of_not_mem hj]

/-- The radial coordinate is positive for the eligible orientation of a
retained pair. The lower partners correspond to `upper = true`. -/
def partnerDistance (upper : Bool) (y v : ℝ) : ℝ :=
  if upper then y - v else v - y

def partnerBand (upper : Bool) (y b D : ℝ) (k : ℕ) : Set ℝ :=
  partnerDistance upper y ⁻¹'
    (Ico (FG_GWC2.dyad b k) (FG_GWC2.dyad b k + FG_GWC2.dyad b k) ∩ Iio D)

/-- Truncation at an arbitrary outer radius preserves disjointness. -/
theorem partnerBand_disjoint (upper : Bool) (y b D : ℝ) (hb : 0 ≤ b) :
    Pairwise fun j k => Disjoint (partnerBand upper y b D j) (partnerBand upper y b D k) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro v hj hk
  exact hjk (FG_GWC2.dyad_band_unique hb hj.1 hk.1)

/-- The clipped dyadic bands cover exactly the half-open radial annulus,
including when the last band is clipped to the outer radius. -/
theorem partnerBand_union (upper : Bool) (y b D : ℝ) (hb : 0 ≤ b) {N : ℕ}
    (hN : D ≤ FG_GWC2.dyad b N) :
    (⋃ k : Fin N, partnerBand upper y b D k) = partnerDistance upper y ⁻¹' Ico b D := by
  ext v
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := mem_iUnion.mp hv
    exact ⟨(FG_GWC2.le_dyad hb k).trans hk.1.1, hk.2⟩
  · intro hv
    obtain ⟨k, hk, hlo, hhi⟩ := FG_GWC2.dyad_band_exists N hv.1 (hv.2.trans_le hN)
    exact mem_iUnion.mpr ⟨⟨k, hk⟩, ⟨⟨hlo, hhi⟩, hv.2⟩⟩

/-- The finite scores on dyadic bands sum to the exact annulus score. -/
theorem dyadic_cellScore_eq_annulus (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ)
    (o : Observation) {y b D : ℝ} (hb : 0 ≤ b) {N : ℕ}
    (hN : D ≤ FG_GWC2.dyad b N) :
    (∑ k : Fin N, cellScore upper S (partnerBand upper y b D k) F w o) =
      cellScore upper S (partnerDistance upper y ⁻¹' Ico b D) F w o := by
  rw [sum_cellScore_eq_union upper S (fun k : Fin N => partnerBand upper y b D k)
    (fun j k hjk => partnerBand_disjoint upper y b D hb (fun he => hjk (Fin.ext he))),
    partnerBand_union upper y b D hb hN]

theorem partnerBand_ordConnected (upper : Bool) (y b D : ℝ) (k : ℕ) :
    (partnerBand upper y b D k).OrdConnected := by
  have h : (Ico (FG_GWC2.dyad b k) (FG_GWC2.dyad b k + FG_GWC2.dyad b k) ∩ Iio D).OrdConnected :=
    ordConnected_Ico.inter ordConnected_Iio
  cases upper
  · exact h.preimage_mono (fun _ _ hxy => by simpa [partnerDistance] using sub_le_sub_right hxy y)
  · exact h.preimage_anti (fun _ _ hxy => by simpa [partnerDistance] using sub_le_sub_left hxy y)

/-- Under the compact sampling law, a dyadic cell with slab length
`s₁-s₀` has mass at most `3 M (s₁-s₀) (2^k b)^2`. The middle likelihood
contributes one of the two powers of the radius. -/
theorem compact_partnerBand_mass (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {S : Set ℝ} {s₀ s₁ y a b D : ℝ} (hs : s₀ ≤ s₁) (hS : S ⊆ Icc s₀ s₁)
    (hs₀ : y - a ≤ s₀) (hs₁ : s₁ ≤ y + a) (ha : a ≤ b) (hb : 0 ≤ b) (k : ℕ) :
    (observationLaw μ id).real (eligible upper S (partnerBand upper y b D k)) ≤
      (3 * M * (s₁ - s₀)) * (b * 2 ^ k) ^ 2 := by
  let q := FG_GWC2.dyad b k
  have hq : 0 ≤ q := hb.trans (FG_GWC2.le_dyad hb k)
  have haq : a ≤ q := ha.trans (FG_GWC2.le_dyad hb k)
  have hnorm : q = b * 2 ^ k := by unfold q FG_GWC2.dyad; ring
  rw [← hnorm]
  cases upper
  · have hsub : partnerBand false y b D k ⊆ Icc (y + q) (y + 2 * q) := by
      intro v hv
      change (v - y ∈ Ico q (q + q) ∩ Iio D) at hv
      exact ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
    have h := eligible_mass_le μ hJ hμ hM₀ hM false hs
      (show y + q ≤ y + 2 * q by linarith) (show 0 ≤ 3 * q by positivity) hS hsub
      (fun t ht v hv => abs_le.mpr
        ⟨by linarith [ht.1, ht.2, hv.1, hv.2], by linarith [ht.1, ht.2, hv.1, hv.2]⟩)
    exact h.trans_eq (by ring)
  · have hsub : partnerBand true y b D k ⊆ Icc (y - 2 * q) (y - q) := by
      intro v hv
      change (y - v ∈ Ico q (q + q) ∩ Iio D) at hv
      exact ⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩
    have h := eligible_mass_le μ hJ hμ hM₀ hM true hs
      (show y - 2 * q ≤ y - q by linarith) (show 0 ≤ 3 * q by positivity) hS hsub
      (fun t ht v hv => abs_le.mpr
        ⟨by linarith [ht.1, ht.2, hv.1, hv.2], by linarith [ht.1, ht.2, hv.1, hv.2]⟩)
    exact h.trans_eq (by ring)

/-- The joint rectangle and weighted-count event for actual dyadic
parents of the compact design, with the parent masses supplied by the
design density bound. -/
theorem compact_peeling_events {Q : Type*} [Fintype Q]
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3) (K : ℕ)
    (upper : Q → Bool) (s₀ s₁ : Q → ℝ)
    {y a b D x : ℝ} (hab : a ≤ b) (hb : 0 < b) (hx : 0 < x)
    (h₀ : ∀ q, y - a ≤ s₀ q) (h₁ : ∀ q, s₁ q ≤ y + a) (hle : ∀ q, s₀ q ≤ s₁ q) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4) +
        Fintype.card Q * ENNReal.ofReal (Real.exp (-x)))
      (fun row => EligibleCounts (observationLaw μ id) row (20 * Real.log ((n : ℝ) + 1)) ∧
        ∀ q, innerCount (upper q) (Ioc (s₀ q) (s₁ q)) (partnerBand (upper q) y b D) b K row ≤
          2 * (n * (3 * M * (s₁ q - s₀ q)) * K) + 3 * (b ^ 2)⁻¹ * x) := by
  exact peeling_events μ hJ hμ hM₀ hM hn hlarge K upper (fun q => Ioc (s₀ q) (s₁ q))
    (fun q => partnerBand (upper q) y b D) (fun _ => measurableSet_Ioc)
    (fun q k => (partnerBand_ordConnected (upper q) y b D k).measurableSet)
    (fun q => partnerBand_disjoint (upper q) y b D hb.le) hb hx
    (fun q => 3 * M * (s₁ q - s₀ q)) fun q k _ =>
      compact_partnerBand_mass μ hJ hμ hM₀ hM (upper q) (hle q) Ioc_subset_Icc_self
        (h₀ q) (h₁ q) hab hb.le k

/-- The same weighted absolute error that controls the remote fluctuation
controls the remote mean. This uses a hull gap, so no remote sup-ball is needed. -/
theorem remote_mean_le (P : Measure Observation) [IsFiniteMeasure P] (n : ℕ)
    (upper : Bool) {S V : Set ℝ} (hS : MeasurableSet S) (hV : MeasurableSet V)
    {F w : ℝ → ℝ} (hF : Measurable F) (hw : Measurable w) {g lo hi : ℝ} (hg : 0 < g)
    (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (hband : ∀ v ∈ V, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) :
    |n * ∫ o, cellScore upper S V F w o ∂P| ≤
      (g ^ 2)⁻¹ * (n * ∫ o in eligible upper S V,
        |F (visits upper o).2 - (visits upper o).2| ∂P) := by
  let E := eligible upper S V
  let z (o : Observation) := (visits upper o).2
  let L (o : Observation) := w (visits upper o).1
  let f (o : Observation) := (L o - F (z o))⁻¹ - (L o - z o)⁻¹
  let h (o : Observation) := |F (z o) - z o|
  have hE : MeasurableSet E := measurable_eligible upper hS hV
  have hz : Measurable z := measurable_snd.comp (measurable_visits upper)
  have hL : Measurable L := hw.comp (measurable_fst.comp (measurable_visits upper))
  have hf : Measurable f := ((hL.sub (hF.comp hz)).inv).sub ((hL.sub hz).inv)
  have hh : Measurable h := (hF.comp hz |>.sub hz).abs
  have hi : IntegrableOn h E P := by
    apply (integrable_const (hi - lo)).mono' hh.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hE] with o ho
    have hv := hband (z o) ho.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact abs_le.mpr ⟨by linarith [hv.1.2, hv.2.1], by linarith [hv.1.1, hv.2.2]⟩
  have hpoint : ∀ᵐ o ∂P.restrict E, |f o| ≤ (g ^ 2)⁻¹ * h o := by
    filter_upwards [ae_restrict_mem hE] with o ho
    have hv := hband (z o) ho.2.2
    simpa only [f, h, div_eq_mul_inv, mul_comm] using
      abs_jump_le_of_gap hg (hgap (visits upper o).1 (z o) hv.1)
        (hgap (visits upper o).1 (F (z o)) hv.2) (le_refl |F (z o) - z o|)
  have hfi : IntegrableOn f E P :=
    (hi.const_mul ((g ^ 2)⁻¹)).mono' hf.aestronglyMeasurable
      (hpoint.mono fun _ ho => by rwa [Real.norm_eq_abs])
  have hmean : |∫ o in E, f o ∂P| ≤ (g ^ 2)⁻¹ * ∫ o in E, h o ∂P := by
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae hfi.abs (hi.const_mul _) hpoint)
  change |(n : ℝ) * ∫ o, E.indicator f o ∂P| ≤ _
  rw [integral_indicator hE, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  convert mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n) using 1; ring

private theorem signed_kernel_linearization {v f w y a m d : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hbuf : 8 * (a + m) ≤ d)
    (ha : |w - y| ≤ a) (herr : |f - v| ≤ m) (hv : d ≤ |v - y|) :
    |((w - f)⁻¹ - (w - v)⁻¹) - (f - v) / |v - y| ^ 2| ≤
      6 * m * (a + m) / d ^ 3 := by
  have hap : 0 ≤ a := (abs_nonneg _).trans ha
  have hrad := hd.trans_le hv
  have hlevel := abs_le.mp ha
  have hfit := abs_le.mp herr
  have hsign : (w < v ∧ w < f) ∨ (v < w ∧ f < w) := by
    by_cases hvy : y ≤ v
    · rw [abs_of_nonneg (sub_nonneg.mpr hvy)] at hv
      exact Or.inl ⟨by linarith [hlevel.2], by linarith [hlevel.2, hfit.1]⟩
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hvy))] at hv
      exact Or.inr ⟨by linarith [hlevel.1], by linarith [hlevel.1, hfit.2]⟩
  have hv₀ : w - v ≠ 0 := hsign.elim (fun h => sub_ne_zero.mpr h.1.ne)
    (fun h => sub_ne_zero.mpr h.1.ne')
  have hf₀ : w - f ≠ 0 := hsign.elim (fun h => sub_ne_zero.mpr h.2.ne)
    (fun h => sub_ne_zero.mpr h.2.ne')
  have hprod : (w - f) * (w - v) = |v - w| * |f - w| := by
    rcases hsign with h | h
    · rw [abs_of_pos (sub_pos.mpr h.1), abs_of_pos (sub_pos.mpr h.2)]
      ring
    · rw [abs_of_neg (sub_neg.mpr h.1), abs_of_neg (sub_neg.mpr h.2)]
      ring
  rw [inv_sub_inv hf₀ hv₀, show w - v - (w - f) = f - v by ring, hprod]
  refine (LEANP13.linearization_error hm herr (add_le_add_right ha m) hrad
    (show 4 * (a + m) ≤ |v - y| by linarith)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hd.le hv 3)

/-- The nonlinear deterministic correction to the signed linearized
population integral, summed over the middle dyadic bands. -/
theorem middle_population_remainder (P : Measure Observation) [IsFiniteMeasure P]
    (upper : Bool) {S : Set ℝ} (hS : MeasurableSet S)
    (V : ℕ → Set ℝ) (hV : ∀ k, MeasurableSet (V k))
    {F w : ℝ → ℝ} {y a m d c : ℝ} (K : ℕ)
    (hm : 0 ≤ m) (hd : 0 < d) (hc : 0 ≤ c) (hbuf : 8 * (a + m) ≤ d)
    (hlevel : ∀ t, |w t - y| ≤ a)
    (hband : ∀ k < K, ∀ v ∈ V k, d * 2 ^ k ≤ |v - y| ∧ |F v - v| ≤ m)
    (hmass : ∀ k < K, P.real (eligible upper S (V k)) ≤ c * (d * 2 ^ k) ^ 2) :
    let z (o : Observation) := (visits upper o).2
    let L (o : Observation) := w (visits upper o).1
    (∑ k ∈ Finset.range K, |∫ o in eligible upper S (V k),
      ((L o - F (z o))⁻¹ - (L o - z o)⁻¹) -
        (F (z o) - z o) / |z o - y| ^ 2 ∂P|) ≤
          12 * m * (a + m) * c / d := by
  dsimp only
  have ha : 0 ≤ a := (abs_nonneg _).trans (hlevel y)
  let A := 6 * m * (a + m)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ k ∈ Finset.range K, A * c / d * (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      let q := d * (2 : ℝ) ^ k
      have hq : 0 < q := by dsimp [q]; positivity
      have hdq : d ≤ q := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
      have hpoint : ∀ᵐ o ∂P.restrict (eligible upper S (V k)),
          ‖((w (visits upper o).1 - F (visits upper o).2)⁻¹ -
              (w (visits upper o).1 - (visits upper o).2)⁻¹) -
            (F (visits upper o).2 - (visits upper o).2) / |(visits upper o).2 - y| ^ 2‖ ≤
                A / q ^ 3 := by
        filter_upwards [ae_restrict_mem (measurable_eligible upper hS (hV k))] with o ho
        have hb := hband k hk' _ ho.2.2
        rw [Real.norm_eq_abs]
        exact signed_kernel_linearization hm hq (hbuf.trans hdq) (hlevel _) hb.2 hb.1
      have hv := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top P _) hpoint
      rw [Real.norm_eq_abs] at hv
      refine hv.trans ((mul_le_mul_of_nonneg_left (hmass k hk') (div_nonneg hA (by positivity))).trans_eq ?_)
      change A / (d * 2 ^ k) ^ 3 * (c * (d * 2 ^ k) ^ 2) = _
      rw [one_div, inv_pow]
      field_simp [hd.ne']
      ring
    _ = A * c / d * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ A * c / d * 2 := mul_le_mul_of_nonneg_left (geom_sum_half K) (by positivity)
    _ = _ := by dsimp [A]; ring

/-- Combine one orientation of the three-region statistic. The inner score
is used uncentered, so it needs just the weighted count of the parent. The
bounded errors on the middle and remote cells come from the level-set theorem. -/
theorem signed_partition_bound (P : Measure Observation) [IsFiniteMeasure P]
    {n K H : ℕ} (row : Sample n) (upper : Bool) (S : Set ℝ)
    (Vinner : Fin K → Set ℝ) (Vmid : Fin H → Set ℝ) (Vrem : Set ℝ)
    (F w : ℝ → ℝ) {I M D tilt E : ℝ}
    (hinner : (∑ j, |∑ i, cellScore upper S (Vinner j) F w (row i)|) ≤ I)
    (hmid : (∑ j, |centeredCount P row (cellScore upper S (Vmid j) F w)|) ≤ M)
    (hremote : |centeredCount P row (cellScore upper S Vrem F w)| ≤ D)
    (hpop : |(∑ j, n * ∫ o, cellScore upper S (Vmid j) F w o ∂P) - tilt| ≤ E)
    {remoteMean : ℝ}
    (hrpop : |n * ∫ o, cellScore upper S Vrem F w o ∂P| ≤ remoteMean) :
    |(∑ j, ∑ i, cellScore upper S (Vinner j) F w (row i)) +
      (∑ j, ∑ i, cellScore upper S (Vmid j) F w (row i)) +
      (∑ i, cellScore upper S Vrem F w (row i)) - tilt| ≤
      I + M + D + E + remoteMean := by
  let f (j : Fin H) := cellScore upper S (Vmid j) F w
  let g := cellScore upper S Vrem F w
  let inner := ∑ j, ∑ i, cellScore upper S (Vinner j) F w (row i)
  change |inner + (∑ j, ∑ i, f j (row i)) + (∑ i, g (row i)) - tilt| ≤ _
  have hinner' : |inner| ≤ I := (Finset.abs_sum_le_sum_abs _ _).trans hinner
  have hmid' : |∑ j, centeredCount P row (f j)| ≤ M :=
    (Finset.abs_sum_le_sum_abs _ _).trans hmid
  have heq : (∑ j, ∑ i, f j (row i)) =
      (∑ j, centeredCount P row (f j)) + ∑ j, n * ∫ o, f j o ∂P := by
    simp only [centeredCount, Finset.sum_sub_distrib]
    ring
  have hrem' : (∑ i, g (row i)) = centeredCount P row g + n * ∫ o, g o ∂P := by
    unfold centeredCount
    ring
  rw [heq, hrem']
  rw [show inner + ((∑ j, centeredCount P row (f j)) + ∑ j, n * ∫ o, f j o ∂P) +
      (centeredCount P row g + n * ∫ o, g o ∂P) - tilt =
      ((inner + ∑ j, centeredCount P row (f j)) + centeredCount P row g) +
        ((∑ j, n * ∫ o, f j o ∂P) - tilt) + n * ∫ o, g o ∂P by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hinner' hmid')) hremote)) hpop)) hrpop)

/-- An error bounded by a vanishing linear-plus-square-root envelope fits
all growing-prefix dyadic blocks at one tolerance, independently of how
many blocks are active. -/
theorem dyadic_prefix_envelope {a κ η : ℝ} (ha : 1 ≤ a)
    (hη : 0 ≤ η) (hsmall : 7 * η < κ) (j : ℕ) {p : ℝ}
    (hp₁ : a * 2 ^ j ≤ p) (hp₂ : p ≤ 2 * (a * 2 ^ j)) :
    η * (p + Real.sqrt p + 1) < κ * (a * 2 ^ j) ^ 2 := by
  let b := a * (2 : ℝ) ^ j
  change b ≤ p at hp₁
  change p ≤ 2 * b at hp₂
  have hb : 1 ≤ b :=
    ha.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  have hp : 1 ≤ p := hb.trans hp₁
  have hs : Real.sqrt p ≤ p := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, ?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ p - 1 by linarith)]
  calc
    _ ≤ η * (5 * b) := mul_le_mul_of_nonneg_left (by linarith only [hp₂, hb, hs]) hη
    _ ≤ 7 * η * b ^ 2 := by
      have hbb : b ≤ b ^ 2 := by nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b - 1 by linarith)]
      calc
        _ ≤ η * (7 * b ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith only [hbb, hb]) hη
        _ = _ := by ring
    _ < _ := mul_lt_mul_of_pos_right hsmall (by positivity)

/-- On the shared count events, the inner and middle bands contribute their
explicit budgets to the signed exterior bound, with the remote cell controlled
by its weighted population error. -/
theorem signed_levelset_side (P : Measure Observation) [IsFiniteMeasure P]
    {n : ℕ} (row : Sample n) (upper : Bool) {I S : Set ℝ} (hSI : S ⊆ I)
    (hS : S.OrdConnected) (Vi Vm : ℕ → Set ℝ) {K H : ℕ} {F w : ℝ → ℝ}
    (hF : Monotone F) (hw : Monotone w)
    {y a m b d c U T : ℝ} (hm : 0 ≤ m) (hb : 0 < b) (hbd : b ≤ d)
    (hbuf : 8 * (a + m) ≤ b) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hlevel : ∀ t, |w t - y| ≤ a)
    (hsidei : (∀ k, Vi k ⊆ Icc (y + b * 2 ^ k) (y + 2 * (b * 2 ^ k))) ∨
      (∀ k, Vi k ⊆ Icc (y - 2 * (b * 2 ^ k)) (y - b * 2 ^ k)))
    (hsidem : (∀ k, Vm k ⊆ Icc (y + d * 2 ^ k) (y + 2 * (d * 2 ^ k))) ∨
      (∀ k, Vm k ⊆ Icc (y - 2 * (d * 2 ^ k)) (y - d * 2 ^ k)))
    (hVm : ∀ k, (Vm k).OrdConnected)
    (hierr : ∀ k < K, ∀ v ∈ Vi k, |F v - v| ≤ m)
    (hmerr : ∀ k < H, ∀ v ∈ Vm k, |F v - v| ≤ m)
    (hmass : ∀ k < H, P.real (eligible upper S (Vm k)) ≤ c * (d * 2 ^ k) ^ 2)
    (hrect : EligibleCounts P row U) (hinner : innerCount upper I Vi b K row ≤ T)
    {Vr : Set ℝ} (hVr : Vr.OrdConnected) {g lo hi : ℝ} (hg : 0 < g)
    (hlohi : lo ≤ hi) (hlen : hi - lo ≤ 1)
    (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (hband : ∀ v ∈ Vr, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    {tilt E remoteMean : ℝ}
    (hpop : |(∑ j : Fin H, n * ∫ o, cellScore upper S (Vm j) F w o ∂P) - tilt| ≤ E)
    (hrpop : |n * ∫ o, cellScore upper S Vr F w o ∂P| ≤ remoteMean) :
    |(∑ j : Fin K, ∑ i, cellScore upper S (Vi j) F w (row i)) +
      (∑ j : Fin H, ∑ i, cellScore upper S (Vm j) F w (row i)) +
      (∑ i, cellScore upper S Vr F w (row i)) - tilt| ≤
      (64 / 49 * m * T) + (11 * Real.sqrt (U * m * n * c / d) + 18 * U / d) +
        (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (n * ∫ o in eligible upper S Vr,
          |F (visits upper o).2 - (visits upper o).2| ∂P)) + 5 * U) + E + remoteMean := by
  have hi := inner_abs_le row upper hSI Vi K hm hb hbuf hlevel hsidei hierr
  have hmid := centered_dyadic P row hU hrect upper hS Vm hVm hF hw H hm
    (hb.trans_le hbd) (hbuf.trans hbd) hc hlevel hsidem hmerr hmass
  have hremote := centered_remote P row hU hrect upper hS hVr hF hw hg hlohi hlen hgap hband
  refine signed_partition_bound P row upper S (fun j : Fin K => Vi j)
    (fun j : Fin H => Vm j) Vr F w ?_ ?_ hremote hpop hrpop
  · have hi' := hi.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
    rwa [← Fin.sum_univ_eq_sum_range] at hi'
  · rwa [← Fin.sum_univ_eq_sum_range] at hmid

/-- The finitely many truncated dyadic parents suffice for every real
prefix. A covering parent is at most twice the prefix length, or one for
the initial short prefixes. -/
theorem dyadic_parents_cover {p P : ℝ} (hp : p ≤ P) :
    ∃ j : Fin (Nat.clog 2 ⌈max P 1⌉₊ + 1),
      p ≤ min ((2 : ℝ) ^ (j : ℕ)) P ∧ min ((2 : ℝ) ^ (j : ℕ)) P ≤ max 1 (2 * p) := by
  let N := Nat.clog 2 ⌈max P 1⌉₊
  have hnp : p ≤ (2 : ℝ) ^ N := by
    have hpow : (⌈max P 1⌉₊ : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈max P 1⌉₊
    exact (hp.trans (le_max_left _ _)).trans ((Nat.le_ceil _).trans hpow)
  have hx : ∃ k : ℕ, p ≤ (2 : ℝ) ^ k := ⟨N, hnp⟩
  have hcap : Nat.find hx ≤ N := Nat.find_min' hx hnp
  refine ⟨⟨Nat.find hx, Nat.lt_succ_of_le hcap⟩, le_min (Nat.find_spec hx) hp, ?_⟩
  change min ((2 : ℝ) ^ Nat.find hx) P ≤ max 1 (2 * p)
  apply (min_le_left _ _).trans
  cases hj : Nat.find hx with
  | zero => simpa only [pow_zero] using (le_max_left (1 : ℝ) (2 * p))
  | succ j =>
    have hprev : ¬ p ≤ (2 : ℝ) ^ j := Nat.find_min hx (by rw [hj]; exact Nat.lt_succ_self j)
    rw [pow_succ]
    exact le_max_of_le_right (by linarith [lt_of_not_ge hprev])

/-- The finite-parent failure budget vanishes whenever the number of
parents is bounded by a constant times the logarithmic clock. -/
theorem peeling_parent_failure_vanishes {t : ℕ → ℝ} {J : ℕ → ℕ} {C : ℝ}
    (hC : 0 ≤ C) (ht : Tendsto t atTop atTop)
    (hJ : ∀ᶠ n in atTop, (J n : ℝ) ≤ C * t n) :
    Tendsto (fun n => (J n : ℝ) * Real.exp (-(t n) ^ 3)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul C
  have h' : Tendsto (fun n => (C * t n) * Real.exp (-t n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, mul_zero, mul_assoc] using h
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ h'
  filter_upwards [ht.eventually_ge_atTop (1 : ℝ), hJ] with n htn hj
  have htN : 0 ≤ t n := zero_le_one.trans htn
  have hcub : t n ≤ t n ^ 3 := by
    calc t n = t n * 1 ^ 2 := by ring
      _ ≤ t n * t n ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one htn 2) htN
      _ = t n ^ 3 := by ring
  exact mul_le_mul hj (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (mul_nonneg hC htN)

/-- The inner Bernstein budget at `t = (log n)^(1/12)`, with local error
`B r t^4`, cutoff `r t^5` and Bernstein parameter `t^3`. -/
theorem inner_budget_scaling {n r t B C p K : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hnorm : n * r ^ 3 * t ^ 12 = 1) :
    r * (B * (r * t ^ 4)) *
      (2 * (n * (C * (p * r)) * K) + 3 * ((r * t ^ 5) ^ 2)⁻¹ * t ^ 3) =
        2 * B * C * p * K / t ^ 8 + 3 * B / t ^ 3 := by
  have hnr : n * r ^ 3 = 1 / t ^ 12 := (eq_div_iff (by positivity)).mpr hnorm
  calc
    _ = 2 * B * C * p * K * ((n * r ^ 3) * t ^ 4) + 3 * B / t ^ 3 := by
      field_simp [hr.ne', ht.ne']; ring
    _ = _ := by
      rw [hnr]
      field_simp [hr.ne', ht.ne']; ring

/-- At the middle-band radius `r t^24 = r (log n)^2`, the scaled square-root
and additive Bernstein terms both vanish. This is the exact normalization
before taking the square root. -/
theorem middle_budget_scaling {n r t A B C p : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hnorm : n * r ^ 3 * t ^ 12 = 1) :
    r * (11 * Real.sqrt ((A * t ^ 12) * (B * (r * t ^ 4)) * n * (C * (p * r)) /
        (r * t ^ 24)) + 18 * (A * t ^ 12) / (r * t ^ 24)) =
      11 * Real.sqrt (A * B * C * p / t ^ 20) + 18 * A / t ^ 12 := by
  have hnr : n * r ^ 3 = 1 / t ^ 12 := (eq_div_iff (by positivity)).mpr hnorm
  let Q := (A * t ^ 12) * (B * (r * t ^ 4)) * n * (C * (p * r)) / (r * t ^ 24)
  have hrad : r ^ 2 * Q = A * B * C * p / t ^ 20 := by
    calc
      _ = (A * B * C * p * (n * r ^ 3)) / t ^ 8 := by
        dsimp [Q]
        field_simp [hr.ne', ht.ne']; ring
      _ = _ := by
        rw [hnr, mul_one_div, show t ^ 20 = t ^ 12 * t ^ 8 by ring]
        simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hroot : r * Real.sqrt Q = Real.sqrt (A * B * C * p / t ^ 20) := by
    rw [← hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  change r * (11 * Real.sqrt Q + 18 * (A * t ^ 12) / (r * t ^ 24)) = _
  rw [show r * (11 * Real.sqrt Q + 18 * (A * t ^ 12) / (r * t ^ 24)) =
      11 * (r * Real.sqrt Q) + 18 * A / t ^ 12 by field_simp [hr.ne', ht.ne']; ring, hroot]

open LEANG2 (sampleScore observations)
open LEANG3 (Except)
open LEANI2 (radius)

def prefixSlab (y r R s : ℝ) : Set ℝ :=
  Ioc (y - r * R) (y + r * R) ∩ Ioc (y - r * R) (y + r * s)

/-- The two retained cells give the exact signed difference of the raw
fixed-window scores. Endpoint exclusions are needed only for this identity. -/
theorem raw_prefix_eq_cell_scores {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    {x y r R s b : ℝ} (hb : r * R ≤ b)
    (hsep : ∀ u v, LEANSW.Observation.middle u v ∈ observations row →
      (u ∈ Ioo (y - r * R) (y + r * R) → v ∉ Ioo (y - b) (y + b)) ∧
      (v ∈ Ioo (y - r * R) (y + r * R) → u ∉ Ioo (y - b) (y + b)))
    (hend : ∀ i q, (row i).1.val q ≠ y + r * R) :
    sampleScore (observations row) F x y r R s - sampleScore (observations row) id x y r R s =
      r * ∑ i, (cellScore false (prefixSlab y r R s) (Ico (y + b) 1) F (fun _ => x) (row i) +
        cellScore true (prefixSlab y r R s) (Ioc 0 (y - b)) F (fun _ => x) (row i)) := by
  rw [LEANJ4C.raw_score_partner_sum, observations_eq, List.map_map, List.map_ofFn, List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ((LEANJ4C.cutPartner (Ioo (y - r * R) (y + r * R)) (y + r * s)
    (informative (row i))).map (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).getD 0 = _
  rw [FG_GWC2.link_pointwise hb F (row i)
    (fun hm => hsep _ _ (FG_GWC2.middle_mem_observations row i hm))
    (fun _ => ⟨hend i 0, hend i 1⟩)]
  have htip : y - r * R + 2 * (r * R) = y + r * R := by ring
  have hcell (upper : Bool) (V : Set ℝ) :
      (if upper then FG_GWC2.rowDown (y - r * R) (2 * (r * R)) (fun _ => x) V F
        (y - r * R) (y + r * s) (row i)
      else FG_GWC2.rowUp (y - r * R) (2 * (r * R)) (fun _ => x) V F
        (y - r * R) (y + r * s) (row i)) =
        cellScore upper (prefixSlab y r R s) V F (fun _ => x) (row i) := by
    cases upper <;>
      simp only [Bool.false_eq_true, if_false, if_true, FG_GWC2.rowUp, FG_GWC2.rowDown,
        cellScore, prefixSlab, visits, orient, FG_GWC2.pair, htip, Prod.fst_swap, Prod.snd_swap,
        indicator, mem_inter_iff, mem_preimage, FG_GWC2.rows, eligible, mem_setOf_eq, mem_prod]
    · congr 1
      exact propext (by
        simp only [Bool.false_eq_true, if_false, if_true, htip, mem_inter_iff, mem_preimage,
          mem_setOf_eq, mem_prod, Prod.fst_swap, Prod.snd_swap]
        tauto)
    · congr 1
      exact propext (by
        simp only [Bool.false_eq_true, if_false, if_true, htip, mem_inter_iff, mem_preimage,
          mem_setOf_eq, mem_prod, Prod.fst_swap, Prod.snd_swap]
        tauto)
  exact congrArg₂ (· + ·) (hcell false _) (hcell true _)

/-- The raw-prefix transfer uses the actual compact-design separation event.
The exterior event may bound the two signed orientations jointly. -/
theorem prefix_transfer_of_cell_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n : ℕ) {x y r R b M δ : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hb : r * R ≤ b)
    (hM : 0 ≤ M) (hupper : ∀ p ∈ Ioo (y-b) (y+b) ×ˢ Ioo (y-b) (y+b), J p ≤ M)
    {β : ℝ≥0∞} (ball : Sample n → (ℝ → ℝ) → Prop)
    (hcell : Except (sampleLaw μ id n) β
      (fun row => ∀ F ∈ fits row, ball row F → ∀ s ∈ Icc (-R) R,
        r * |∑ i, (cellScore false (prefixSlab y r R s) (Ico (y + b) 1) F (fun _ => x) (row i) +
          cellScore true (prefixSlab y r R s) (Ioc 0 (y - b)) F (fun _ => x) (row i))| ≤ δ)) :
    Except (sampleLaw μ id n) (β + ENNReal.ofReal (16 * (n : ℝ) * M * (r * R) * b ^ 2))
      (fun row => ∀ F ∈ fits row, ball row F → ∀ s ∈ Icc (-R) R,
        |sampleScore (observations row) F x y r R s -
          sampleScore (observations row) id x y r R s| ≤ δ) := by
  have hsep := LEANQR.separated_window μ hJ hμ n hr hR hb hM hupper
  refine (hcell.union hsep).mono le_rfl ?_
  intro row hrow F hF hball s hs
  rw [raw_prefix_eq_cell_scores row F hb hrow.2.2.1 (fun i q => (hrow.2.1 i q).2),
    abs_mul, abs_of_nonneg hr]
  exact hrow.1 F hF hball s hs

/-- At the manuscript cutoff, separation of a fixed window has a vanishing
probability cost. The same geometry enters the raw fitted score. -/
theorem eventual_peeling_separation {J : ℝ × ℝ → ℝ} {y ε : ℝ}
    (hJ : ContinuousAt J (y, y)) (hε : 0 < ε) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let b := radius n * Real.log n ^ (5 / 12 : ℝ)
      ∃ M : ℝ, 0 ≤ M ∧ radius n * R ≤ b ∧
        (∀ p ∈ Ioo (y - b) (y + b) ×ˢ Ioo (y - b) (y + b), J p ≤ M) ∧
        16 * (n : ℝ) * M * (radius n * R) * b ^ 2 ≤ ε := by
  let α : ℝ := 5 / 12
  let b (n : ℕ) := radius n * Real.log n ^ α
  let M := max 0 (J (y,y) + 1)
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hJ 1 zero_lt_one
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hwidth := ((tendsto_rpow_atTop (show 0 < α by norm_num [α])).comp
    (Real.tendsto_log_atTop.comp hnat)).eventually_ge_atTop (R : ℝ)
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (LeanHalv.power_log_vanishes (by norm_num : -(1 / 3 : ℝ) < 0)
      (α - 1/3)).comp hnat
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    dsimp [b, radius]
    rw [Real.mul_rpow hn₀.le hl.le, mul_inv, ← Real.rpow_neg hn₀.le,
      ← Real.rpow_neg hl.le, mul_assoc, ← Real.rpow_add hl]
    ring_nf
  have hsmall := ((LeanHalv.log_power_vanishes (show 2 * α - 1 < 0 by norm_num [α])).comp
    hnat).const_mul (16 * M * R)
  have hsmall' : Tendsto (fun n : ℕ => (16 * M * R) * (Real.log n) ^ (2 * α - 1))
      atTop (𝓝 0) := by simpa only [Function.comp_apply, mul_zero] using hsmall
  filter_upwards [hwidth, (tendsto_order.1 hb).2 d hd,
    (tendsto_order.1 hsmall').2 ε hε, eventually_gt_atTop (1 : ℕ)] with n hw hnD hbudget hn
  dsimp only
  change ∃ M : ℝ, 0 ≤ M ∧ radius n * R ≤ b n ∧
    (∀ p ∈ Ioo (y - b n) (y + b n) ×ˢ Ioo (y - b n) (y + b n), J p ≤ M) ∧ _
  have hr : 0 ≤ radius n := by unfold radius; positivity
  refine ⟨M, hM, mul_le_mul_of_nonneg_left hw hr, ?_, ?_⟩
  · intro p hp
    have hp' : dist p (y, y) < d := by
      change max (dist p.1 y) (dist p.2 y) < d
      rw [max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hp'' := (abs_lt.mp (show |J p - J (y,y)| < 1 by
      simpa only [Real.dist_eq] using hnear hp')).2
    exact (show J p ≤ J (y,y) + 1 by linarith).trans (le_max_right _ _)
  · have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn'
    have hL := Real.log_pos hn'
    have hcube : (n : ℝ) * radius n ^ 3 * Real.log n = 1 := by
      have heq : (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
          (n : ℝ) * Real.log n := by
        rw [← Real.rpow_mul_natCast (mul_nonneg hn₀.le hL.le) (1 / 3) 3]
        norm_num
      rw [radius, inv_pow, heq]
      field_simp
    change 16 * (n : ℝ) * M * (radius n * R) * (radius n * Real.log n ^ α) ^ 2 ≤ ε
    rw [LEANQR.short_budget_scaling hL hcube]
    exact hbudget.le

/-- At scale `5/12`, the signed retained-cell bound implies the exact
LEANINT8 slab budget. Separation and window endpoints are supplied by
the compact design, with half the requested probability budget. -/
theorem slabBudget_of_peeling_cells
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y : ℝ} (hcont : ContinuousAt J (y,y))
    (hcell : ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let b := r * Real.log n ^ (5 / 12 : ℝ)
      let w := fun _ : ℝ => LEANINT.testLevel y z n
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, ∀ s ∈ Icc (-(R : ℝ)) R,
          r * |∑ i, (cellScore false (prefixSlab y r R s) (Ico (y + b) 1) F w (row i) +
            cellScore true (prefixSlab y r R s) (Ioc 0 (y - b)) F w (row i))| ≤ δ)) :
    LEANINT8.SlabBudget μ y := by
  apply LEANM1.slabBudget_of_prefix_transfer
  intro z ε hε
  filter_upwards [hcell z (ε / 2) (half_pos hε)] with R hR
  intro δ hδ
  filter_upwards [hR δ hδ, eventual_peeling_separation hcont (half_pos hε) R] with n hn hsep
  obtain ⟨M, hM, hb, hupper, hbudget⟩ := hsep
  have h := prefix_transfer_of_cell_event μ hJ hμ n
    (show 0 ≤ radius n by unfold radius; positivity) (Nat.cast_nonneg R) hb hM hupper
    (fun _ _ => True) (hn.mono le_rfl (fun _ h F hF _ s hs => h F hF s hs))
  apply h.mono ?_ (fun _ hw F hF => hw F hF trivial)
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add_left (ENNReal.ofReal_le_ofReal hbudget) _
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- The growing-prefix bound can be passed to the existing oracle noise and
directional comparison with a deterministic block threshold. Every active
prefix is tested on the same exterior event. -/
theorem strict_right_of_peeling_event
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (T Y : ℕ → Observation → ℝ)
    (hT : ∀ j, Measurable (T j)) (hY : ∀ j, Measurable (Y j))
    (K : ℕ → ℝ) (hK₀ : ∀ j, 0 ≤ K j) (hK : ∀ j o, |Y j o| ≤ K j)
    {a κ A M l e u x r η ε : ℝ} (ha : 1 ≤ a) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hr : 0 < r) (hη : η ≤ 1/2) (hε : 0 ≤ ε) (hsmall : 7 * ε < κ)
    (henergy : ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y j o ^ 2 ∂observationLaw μ id)) ^ 2) ≤ A * (a * 2^j)^2)
    (good : Sample n → Prop) {β : ℝ≥0∞} (hgood : Except (sampleLaw μ id n) β good)
    (tilt : Sample n → (ℝ → ℝ) → ℝ)
    (penalty : Sample n → ℝ) (hpen : Measurable penalty)
    (hpeni : Integrable penalty (sampleLaw μ id n)) (hpen₀ : ∀ s, 0 ≤ penalty s)
    (hpenmean : (∫ s, penalty s ∂sampleLaw μ id n) ≤ M)
    (ball : Sample n → (ℝ → ℝ) → Prop)
    (score : Sample n → (ℝ → ℝ) → ℝ → ℝ)
    (hbuckets : ∀ s F, F ∈ fits s → ball s F →
      LEANP11.DirectionalBuckets (score s F) (F e) x r η a u (penalty s))
    (S : ℕ → ℝ → Sample n → ℝ)
    (hS : ∀ j t s, S j t s = ∑ i, if T j (s i) ≤ t then Y j (s i) else 0)
    (hmean : ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) u →
      4 * κ * (p * (2*a + p)) ≤ ∫ s, S j (l+r*p) s ∂sampleLaw μ id n)
    (htilt : ∀ s, good s → ∀ F, F ∈ fits s → ball s F → |tilt s F| ≤ κ * a)
    (hcompare : ∀ s, good s → ∀ F, F ∈ fits s → ball s F →
      ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) u →
      S j (l+r*p) s - p * |tilt s F| - ε * (p + Real.sqrt p + 1) ≤ score s F p) :
    Except (sampleLaw μ id n)
      (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)) + β + ENNReal.ofReal (M / (κ * a^2)))
      (fun s => ∀ F ∈ fits s, ball s F → x < F e) := by
  let H (j : ℕ) := ε * (5 * (a * (2 : ℝ) ^ j))
  refine sample_strict_right_of_dyadic_event μ n T Y hT hY K hK₀ hK ha hκ hA hr hη
    henergy good hgood (fun j _ _ => H j) tilt penalty hpen hpeni hpen₀ hpenmean ball
    score hbuckets S hS hmean (fun _ _ _ _ _ j => ?_) htilt ?_
  · let b := a * (2 : ℝ) ^ j
    have hb : 1 ≤ b :=
      ha.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
    have hbb : b ≤ b ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b - 1 by linarith)]
    change ε * (5 * b) < κ * b ^ 2
    calc
      _ ≤ ε * (7 * b ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith only [hbb, hb]) hε
      _ = (7 * ε) * b ^ 2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hsmall (by positivity)
  · intro s hs F hF hball j p h₁ h₂
    have hb : 1 ≤ a * (2 : ℝ) ^ j :=
      ha.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
    have hp : 1 ≤ p := hb.trans h₁
    have hsq : Real.sqrt p ≤ p := (Real.sqrt_le_iff).mpr
      ⟨by linarith, by nlinarith only [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ p - 1 by linarith)]⟩
    have hm : p ≤ 2 * (a * (2 : ℝ) ^ j) := h₂.trans (min_le_left _ _)
    have hE : ε * (p + Real.sqrt p + 1) ≤ H j :=
      mul_le_mul_of_nonneg_left (by linarith only [hm, hb, hsq]) hε
    linarith only [hE, hcompare s hs F hF hball j p h₁ h₂]

/-- Fit and strict crossing events combine in the order of limits used by
LEANINT8. The finite-window crossing event may be supplied by
`strict_right_of_peeling_event`, with its three explicit failure terms. -/
theorem rightCrossings_of_peeling_and_balls
    (μ : Measure (Schedule 1)) {y : ℝ}
    (h : ∀ z ε : ℝ, 0 < ε →
      ∃ ball : (n : ℕ) → Sample n → (ℝ → ℝ) → Prop,
        (∀ᶠ n : ℕ in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal (ε / 2))
          (fun row => ∀ F ∈ fits row, ball n row F)) ∧
        (∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
          Except (sampleLaw μ id n) (ENNReal.ofReal (ε / 2))
            (fun row => ∀ F ∈ fits row, ball n row F →
              LEANINT.testLevel y z n < F (y + radius n * R)))) :
    LEANINT8.RightCrossings μ y := by
  intro z ε hε
  obtain ⟨ball, hball, hcross⟩ := h z ε hε
  filter_upwards [hcross] with R hR
  filter_upwards [hball, hR] with n hbn hcn
  have hsum := hbn.union hcn
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] at hsum
  exact hsum.mono le_rfl (fun _ hg F hF => (hg.2 F hF (hg.1 F hF)).le)

#print axioms sum_cellScore_eq_union
#print axioms partnerBand_disjoint
#print axioms partnerBand_union
#print axioms dyadic_cellScore_eq_annulus
#print axioms partnerBand_ordConnected
#print axioms compact_partnerBand_mass
#print axioms compact_peeling_events
#print axioms remote_mean_le
#print axioms middle_population_remainder
#print axioms signed_partition_bound
#print axioms signed_levelset_side
#print axioms dyadic_prefix_envelope
#print axioms dyadic_parents_cover
#print axioms peeling_parent_failure_vanishes
#print axioms inner_budget_scaling
#print axioms middle_budget_scaling
#print axioms raw_prefix_eq_cell_scores
#print axioms prefix_transfer_of_cell_event
#print axioms strict_right_of_peeling_event
#print axioms eventual_peeling_separation
#print axioms slabBudget_of_peeling_cells
#print axioms rightCrossings_of_peeling_and_balls

end
end GW.LEANPEEL
