import GW.LEANFULLB.WindowVisitCounts
import GW.LEANFULLB.MarkedLaw
import GW.LEANFULLB.FixedTruthLocalCut
import GW.LEANFULLA.Coarse

/-! Local tail counts and occupied-grid density from the common rectangles. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANFULLA (RectangleCounts cellLaw legalCells taggedCell tailDensity)
open LEANG1 (orderedTriangle originalDesign)
open private partnerRectangle from GW.LEANFULLB.PartnerRectangle
open private bounded_design from GW.LEANFULLA.Coarse

/-- The first and last occupied marks, indexed by the two choices of tail. -/
def fixedTruthTailTag (right : Bool) : Fin 3 := if right then 2 else 0

def fixedTruthTailDensity (s₀ s₁ : ℝ → ℝ) (right : Bool) (x : ℝ) : ℝ :=
  if right then s₁ x * (1-x) else s₀ x * x

noncomputable def fixedTruthTailCount {n : ℕ} (row : Rows Cell n) (right : Bool)
    (S : Set ℝ) : ℝ :=
  ∑ i, ({fixedTruthTailTag right} ×ˢ (S ×ˢ S)).indicator (fun _ => (1 : ℝ))
    (taggedCell (row i))

private theorem fixed_truth_tail_mass {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) (right : Bool)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ((cellLaw μ).map taggedCell) ({fixedTruthTailTag right} ×ˢ (S ×ˢ S)) =
      densityOn (Ioo 0 1) (fixedTruthTailDensity s₀ s₁ right) S := by
  have hm : Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) :=
    measurable_inr.comp measurable_inl
  have hr : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
    measurable_inr.comp measurable_inr
  have hE := (measurableSet_singleton (fixedTruthTailTag right)).prod (hS.prod hS)
  rw [Measure.map_apply LEANFULLA.measurable_taggedCell hE, LEANFULLA.cellLaw,
    LEANFULLA.withDensity_eq_occupied, mixed_marked_law hμ,
    Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_inl (LEANFULLA.measurable_taggedCell hE),
    Measure.map_apply hm (LEANFULLA.measurable_taggedCell hE),
    Measure.map_apply hr (LEANFULLA.measurable_taggedCell hE)]
  cases right <;>
    simp [fixedTruthTailTag, fixedTruthTailDensity, taggedCell, preimage, Set.prod] <;> rfl

private theorem fixed_truth_local_tail_intensity {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y + s₁ y) :
    ∃ right : Bool, ∃ r > 0, ∃ k > 0, ∀ x ∈ Icc (y-r) (y+r),
      x ∈ Ioo 0 1 ∧ k ≤ fixedTruthTailDensity s₀ s₁ right x := by
  let right := s₀ y ≤ 0
  let tag : Bool := decide right
  let p := fixedTruthTailDensity s₀ s₁ tag
  have hp : 0 < p y := by
    by_cases h : s₀ y ≤ 0
    · change 0 < fixedTruthTailDensity s₀ s₁ (decide (s₀ y ≤ 0)) y
      simpa [fixedTruthTailDensity, h] using mul_pos (show 0 < s₁ y by linarith) (sub_pos.mpr hy.2)
    · change 0 < fixedTruthTailDensity s₀ s₁ (decide (s₀ y ≤ 0)) y
      simpa [fixedTruthTailDensity, h] using mul_pos (lt_of_not_ge h) hy.1
  have hy' : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
  have hc : ContinuousOn p (Icc 0 1) := by
    cases htag : tag with
    | false =>
      simpa only [p, htag, fixedTruthTailDensity, Bool.false_eq_true, if_false] using
        hμ.2.1.continuousOn.mul continuous_id.continuousOn
    | true =>
      simpa only [p, htag, fixedTruthTailDensity, if_true] using
        hμ.2.2.1.continuousOn.mul (continuous_const.sub continuous_id).continuousOn
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 y := mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self
  have hnear := (hc y hy').continuousAt hI
  have hevent : {x | x ∈ Ioo (0 : ℝ) 1 ∧ p y / 2 < p x} ∈ 𝓝 y :=
    inter_mem (Ioo_mem_nhds hy.1 hy.2) (hnear (Ioi_mem_nhds (by linarith)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨tag, r/2, by positivity, p y/2, by positivity, fun x hx => ?_⟩
  have hx' : x ∈ Metric.ball y r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact ⟨(hsub hx').1, (hsub hx').2.le⟩

private theorem fixed_truth_interval_mass_lower {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsProbabilityMeasure (cellLaw μ)] (right : Bool)
    {a b k : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) (hI : Ioc a b ⊆ Ioo 0 1)
    (hpos : ∀ x ∈ Ioc a b, k ≤ fixedTruthTailDensity s₀ s₁ right x) :
    k*(b-a) ≤ ((cellLaw μ).map taggedCell).real
      ({fixedTruthTailTag right} ×ˢ (Ioc a b ×ˢ Ioc a b)) := by
  let S := Ioc a b
  let P := (cellLaw μ).map taggedCell
  letI : IsProbabilityMeasure P :=
    isProbabilityMeasure_map LEANFULLA.measurable_taggedCell.aemeasurable
  have h := fixed_truth_tail_mass hμ right (S := S) measurableSet_Ioc
  have hl : ENNReal.ofReal (k*(b-a)) ≤ P ({fixedTruthTailTag right} ×ˢ (S ×ˢ S)) := by
    rw [show P ({fixedTruthTailTag right} ×ˢ (S ×ˢ S)) = _ from h, densityOn,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hI]
    rw [ENNReal.ofReal_mul hk, ← Real.volume_Ioc,
      ← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun x hx => ENNReal.ofReal_le_ofReal (hpos x hx))
  exact (ENNReal.toReal_ofReal (mul_nonneg hk (sub_nonneg.mpr hab))).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top P _) hl)

/-- If the expected tail count is large compared with the logarithmic
rectangle budget, at least half its lower bound survives in the sample. -/
theorem fixed_truth_tail_count_lower {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row) (right : Bool)
    {a b k : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) (hk : 0 ≤ k)
    (hI : Ioc a b ⊆ Ioo 0 1) (hpos : ∀ x ∈ Ioc a b, k ≤ fixedTruthTailDensity s₀ s₁ right x)
    (hsize : 100 * (20*Real.log ((n : ℝ)+1)) ≤ k*((n : ℝ)*(b-a))) :
    k/2 * ((n : ℝ)*(b-a)) ≤ fixedTruthTailCount row right (Ioc a b) := by
  let R := partnerRectangle (fixedTruthTailTag right) ha hb ha hb
  let P := (cellLaw μ).map taggedCell
  let u := 20 * Real.log ((n : ℝ)+1)
  let X := (n : ℝ) * P.real R.event
  have hmass := mul_le_mul_of_nonneg_left
    (fixed_truth_interval_mass_lower hμ right hab hk hI hpos) (Nat.cast_nonneg (α := ℝ) n)
  have hX : k*((n : ℝ)*(b-a)) ≤ X := by
    rw [mul_left_comm]
    exact hmass
  have hX₀ : 0 ≤ X := (mul_nonneg hk (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab))).trans hX
  have hrad : Real.sqrt (X*u) ≤ X/10 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hu := (hsize.trans hX)
    change 100*u ≤ X at hu
    have := mul_le_mul_of_nonneg_left hu hX₀
    nlinarith only [this]
  have hD := (neg_abs_le (fixedTruthTailCount row right (Ioc a b) - X)).trans' (neg_le_neg (hrect R))
  change -(2*Real.sqrt (X*u) + 5*u) ≤ fixedTruthTailCount row right (Ioc a b) - X at hD
  change 100*u ≤ k*((n : ℝ)*(b-a)) at hsize
  linarith only [hD, hrad, hX, hX₀, hsize]

/-- The occupied grid includes each coordinate of every observed cell. -/
noncomputable def fixedTruthGrid {n : ℕ} (row : Rows Cell n) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (fun i => cellEndpoints (row i))

theorem fixed_truth_endpoints_subset_grid {n : ℕ} (row : Rows Cell n) (i : Fin n) :
    (cellEndpoints (row i) : Set ℝ) ⊆ fixedTruthGrid row := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

theorem fixed_truth_grid_subset_unit {n : ℕ} {row : Rows Cell n}
    (hrow : ∀ i, row i ∈ legalCells) : (fixedTruthGrid row : Set ℝ) ⊆ Ioo 0 1 := by
  classical
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  have h := hrow i
  generalize row i = c at hi h
  rcases c with t | ⟨t,u⟩ | t
  · have he : x = t := by simpa [cellEndpoints] using hi
    exact he ▸ h
  · have he : x = t ∨ x = u := by simpa [cellEndpoints] using hi
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2.1
  · have he : x = t := by simpa [cellEndpoints] using hi
    exact he ▸ h

theorem fixed_truth_grid_hit_of_tail_count {n : ℕ} {row : Rows Cell n}
    {right : Bool} {S : Set ℝ} (hcount : 0 < fixedTruthTailCount row right S) :
    ∃ x ∈ fixedTruthGrid row, x ∈ S := by
  classical
  by_contra! h
  have hz (i : Fin n) :
      ({fixedTruthTailTag right} ×ˢ (S ×ˢ S)).indicator (fun _ => (1 : ℝ))
        (taggedCell (row i)) = 0 := by
    apply indicator_of_not_mem
    intro hi
    have hmem : (taggedCell (row i)).2.1 ∈ cellEndpoints (row i) := by
      generalize row i = c
      rcases c with t | ⟨t,u⟩ | t <;> simp [taggedCell, cellEndpoints]
    exact h _ (fixed_truth_endpoints_subset_grid row i hmem) hi.2.1
  simp only [fixedTruthTailCount, hz, Finset.sum_const_zero, lt_self_iff_false] at hcount

/-- Intervals on the logarithmic mesh have a uniform lower count for
the locally abundant tail and a uniform upper count for all coordinates. -/
theorem fixed_truth_local_grid_counts {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y + s₁ y) :
    ∃ right : Bool, ∃ r > 0, ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ row : Rows Cell n, (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
        ∀ a b : ℝ, a ∈ Icc (y-r) (y+r) → b ∈ Icc (y-r) (y+r) → a ≤ b →
          Real.log n ^ 2 ≤ (n : ℝ)*(b-a) →
          c*((n : ℝ)*(b-a)) ≤ fixedTruthTailCount row right (Ioc a b) ∧
          (∑ i, ((Ioc a b).indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
            (Ioc a b).indicator (fun _ => 1) (taggedCell (row i)).2.2)) ≤ C*((n : ℝ)*(b-a)) := by
  obtain ⟨right, r, hr, k, hk, hint⟩ := fixed_truth_local_tail_intensity hμ hy htail
  have hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    obtain ⟨_, _, _, _, _, _, _, h₀, h₁, hJ, _⟩ := hμ
    rw [cellBase_split, h₀, hJ, h₁]
    rfl
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]
  obtain ⟨M, hM, hm₀, hm₁, hmJ⟩ := bounded_design hμ.2.1.continuousOn
    hμ.2.2.1.continuousOn hμ.2.2.2.2.2.1.continuousOn
  let C := 6*(6*M+6)
  refine ⟨right, r, hr, k/2, by positivity, C, by dsimp only [C]; positivity, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  filter_upwards [hn.eventually_ge_atTop 2, hl.eventually_ge_atTop (max 40 (4000/k))] with n hn hl
  change (2 : ℝ) ≤ n at hn
  change max 40 (4000/k) ≤ Real.log n at hl
  intro row hrow hrect a b ha hb hab hlen
  have hI : Ioc a b ⊆ Icc (y-r) (y+r) := fun x hx => ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
  let u := 20 * Real.log ((n : ℝ)+1)
  let L := Real.log (n : ℝ)
  let X := (n : ℝ)*(b-a)
  have hL : 40 ≤ L := (le_max_left _ _).trans hl
  have hlog : u ≤ 40*L := by
    have h := Real.log_le_log (show 0 < (n : ℝ)+1 by linarith)
      (show (n : ℝ)+1 ≤ (n : ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h
    dsimp only [u,L]
    norm_num at h
    linarith
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have huX : u ≤ X :=
    (hlog.trans (by nlinarith only [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)])).trans hlen
  have hkL : 4000 ≤ k*L := by
    have h := (le_max_right (40 : ℝ) (4000/k)).trans hl
    exact (div_le_iff₀ hk).mp h |>.trans_eq (mul_comm _ _)
  have hsize : 100*u ≤ k*X := calc
    100*u ≤ 4000*L := by linarith
    _ ≤ k*L^2 := by
      have h := mul_le_mul_of_nonneg_right hkL (show 0 ≤ L by linarith)
      nlinarith only [h]
    _ ≤ k*X := mul_le_mul_of_nonneg_left hlen hk.le
  have ha' := Ioo_subset_Icc_self (hint a ha).1
  have hb' := Ioo_subset_Icc_self (hint b hb).1
  refine ⟨fixed_truth_tail_count_lower hμ hrect right ha' hb' hab hk.le
    (fun x hx => (hint x (hI hx)).1) (fun x hx => (hint x (hI hx)).2) hsize, ?_⟩
  have hcount := mixed_window_visit_counts hbase hM hm₀ hm₁ hmJ hrow hrect ha' hb' hab
  let V := (n : ℝ)*((3*M)*(b-a))
  have hV : 0 ≤ V :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
  have hs : 2*Real.sqrt (V*u) ≤ V+u := by
    have hsq := Real.sq_sqrt (mul_nonneg hV hu)
    have hB := sq_nonneg (V-u)
    have hC := sq_nonneg (V+u)
    have hD := Real.sqrt_nonneg (V*u)
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 2*Real.sqrt (V*u)+(V+u) by linarith)
    nlinarith only [hsq, hB, hh]
  have hcount' : _ ≤ 6*(V+(2*Real.sqrt (V*u)+5*u)) := hcount
  refine hcount'.trans ?_
  have hVX : V = (3*M)*X := by dsimp only [V,X]; ring
  change _ ≤ C*X
  rw [hVX] at hs ⊢
  dsimp only [C]
  linarith only [hs, huX]

/-- A single logarithmic-mesh hit gives the earlier point required
by the penalized jump comparison. -/
theorem fixed_truth_local_grid_predecessor {n : ℕ} {row : Rows Cell n} {right : Bool}
    {y ρ c : ℝ} (hn : 0 < (n : ℝ)) (hρ : 0 < ρ) (hc : 0 < c)
    (hscale : Real.log n ^ 2 ≤ (n : ℝ)*(ρ/8))
    (hcount : ∀ a b : ℝ, a ∈ Icc (y-ρ) (y+ρ) → b ∈ Icc (y-ρ) (y+ρ) → a ≤ b →
      Real.log n ^ 2 ≤ (n : ℝ)*(b-a) →
      c*((n : ℝ)*(b-a)) ≤ fixedTruthTailCount row right (Ioc a b)) :
    ∀ a ∈ fixedTruthGrid row, |a-y| < 3*ρ/4 →
      ∃ p ∈ fixedTruthGrid row, |p-y| ≤ ρ ∧ p < a := by
  intro a _ ha
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  let l := a-ρ/4
  let r := a-ρ/8
  have hl' : l ∈ Icc (y-ρ) (y+ρ) := ⟨by dsimp [l]; linarith, by dsimp [l]; linarith⟩
  have hr' : r ∈ Icc (y-ρ) (y+ρ) := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hlen : r-l = ρ/8 := by dsimp only [l,r]; ring
  have hx := hcount l r hl' hr' (sub_nonneg.mp (hlen.symm ▸ (by positivity : 0 ≤ ρ/8))) (by rwa [hlen])
  obtain ⟨p, hp, hpr⟩ := fixed_truth_grid_hit_of_tail_count
    ((show 0 < c*((n : ℝ)*(r-l)) by rw [hlen]; positivity).trans_le hx)
  refine ⟨p, hp, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [hl'.1, hpr.1]
  · linarith [hr'.2, hpr.2]
  · dsimp [r] at hpr
    linarith [hpr.2]

#print axioms fixed_truth_tail_count_lower
#print axioms fixed_truth_endpoints_subset_grid
#print axioms fixed_truth_grid_subset_unit
#print axioms fixed_truth_grid_hit_of_tail_count
#print axioms fixed_truth_local_grid_counts
#print axioms fixed_truth_local_grid_predecessor

end GW.LEANFULLB
