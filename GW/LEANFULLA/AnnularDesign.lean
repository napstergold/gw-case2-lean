import GW.LEANFULLA.AnchorRows

/-! The annular estimates only evaluate the three densities on their
supports. Use measurable extensions to integrate them on the ambient spaces. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (orderedTriangle originalDesign)
open private measurableSet_triangle from GW.LEANG1.Design
open LEANMIX (cellBase)
open LEANQR (symmetricRow)

open private bounded_design from GW.LEANFULLA.Coarse
open private ordered_subset_closed tailDensity_congr_unit from GW.LEANFULLA.Marginals
open private supportedPair supportedPair_measurable symmetricRow_comm from GW.LEANFULLA.AnchorGeometry

private abbrev I := Icc (0 : ℝ) 1

private def supportedTail (s : ℝ → ℝ) : ℝ → ℝ := I.indicator s

private theorem supportedTail_eq (s : ℝ → ℝ) {x : ℝ} (hx : x ∈ I) :
    supportedTail s x = s x := indicator_of_mem hx s

private theorem supportedPair_eq (J : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ closedTriangle 0 1) : supportedPair J p = J p :=
  indicator_of_mem hp J

/-- Extending the densities by zero preserves the occupied-cell base. The
extended densities have the same bounds on each of the three supports. -/
theorem mixed_annular_supported_base {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    let l := supportedTail s₀
    let r := supportedTail s₁
    let P := supportedPair J
    let μ := transformDesign η hH hI
    (cellBase μ = (tailDensity l).map Sum.inl +
      (originalDesign 0 1 P).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity r).map (fun x => Sum.inr (Sum.inr x))) ∧
    Measurable l ∧ Measurable r ∧ Measurable P ∧
    ∃ C ≥ (0 : ℝ), (∀ x ∈ Ioo 0 1, l x ∈ Icc 0 C) ∧
      (∀ x ∈ Ioo 0 1, r x ∈ Icc 0 C) ∧ ∀ p ∈ orderedTriangle 0 1, P p ∈ Icc 0 C := by
  let l := supportedTail s₀
  let r := supportedTail s₁
  let P := supportedPair J
  have htail (s : ℝ → ℝ) (hs : ContinuousOn s I) : Measurable (supportedTail s) := by
    rw [supportedTail, ← piecewise_eq_indicator]
    exact hs.measurable_piecewise continuousOn_const measurableSet_Icc
  have hlν : tailDensity l = tailDensity s₀ :=
    tailDensity_congr_unit fun _ hx => supportedTail_eq s₀ (Ioo_subset_Icc_self hx)
  have hrν : tailDensity r = tailDensity s₁ :=
    tailDensity_congr_unit fun _ hx => supportedTail_eq s₁ (Ioo_subset_Icc_self hx)
  have hPν : originalDesign 0 1 P = originalDesign 0 1 J := by
    apply withDensity_congr_ae
    exact (ae_restrict_mem (measurableSet_triangle 0 1)).mono fun _ hp =>
      congrArg ENNReal.ofReal (supportedPair_eq J (ordered_subset_closed hp))
  have hbase := occupied_base_of_mixed_design hm hH hI hd
  obtain ⟨hc₀, hc₁, hcJ, hn₀, hn₁, hnJ, _⟩ := hd
  obtain ⟨C, hC, hC₀, hC₁, hCJ⟩ := bounded_design hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn
  refine ⟨?_, htail s₀ hc₀.continuousOn, htail s₁ hc₁.continuousOn,
    supportedPair_measurable hcJ.continuousOn, C, hC, ?_, ?_, ?_⟩
  · change cellBase (transformDesign η hH hI) = (tailDensity l).map Sum.inl +
        (originalDesign 0 1 P).map (fun p => Sum.inr (Sum.inl p)) +
        (tailDensity r).map (fun x => Sum.inr (Sum.inr x))
    rw [hlν, hrν, hPν]
    exact hbase
  · intro x hx
    rw [supportedTail_eq s₀ (Ioo_subset_Icc_self hx)]
    exact ⟨hn₀ x (Ioo_subset_Icc_self hx), hC₀ x hx⟩
  · intro x hx
    rw [supportedTail_eq s₁ (Ioo_subset_Icc_self hx)]
    exact ⟨hn₁ x (Ioo_subset_Icc_self hx), hC₁ x hx⟩
  · intro p hp
    rw [supportedPair_eq J (ordered_subset_closed hp)]
    exact ⟨hnJ p (ordered_subset_closed hp), hCJ p hp⟩

/-- A single Lipschitz constant controls both annular charts and the sum
of the two diagonal rows. -/
theorem mixed_annular_row_comparisons {J : ℝ × ℝ → ℝ}
    (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1)) :
    ∃ A ≥ (0 : ℝ), ∀ {y s D : ℝ}, 0 < s → 8*s ≤ D → 0 < y-D → y+D < 1 →
      (∀ x ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
        |supportedPair J (x,y+d)-supportedPair J (y,y+d)| ≤ A*|x-y|) ∧
      (∀ x ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
        |supportedPair J (y-d,x)-supportedPair J (y-d,y)| ≤ A*|x-y|) ∧
      ∀ d ∈ Icc (8*s) D,
        |supportedPair J (y,y+d)+supportedPair J (y-d,y)-2*supportedPair J (y,y)| ≤ A*d := by
  obtain ⟨_, _, L, _, _, hL, _⟩ := mixed_row_regular_of_contDiffOn hJ
  refine ⟨2*(L : ℝ), by positivity, ?_⟩
  intro y s D hs hsD hlo hhi
  have hy : y ∈ I := ⟨by linarith, by linarith⟩
  have hxI {x : ℝ} (hx : x ∈ Icc (y-3*s) (y+3*s)) : x ∈ I :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpI {d : ℝ} (hd : d ∈ Icc (8*s) D) : y+d ∈ I :=
    ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hmI {d : ℝ} (hd : d ∈ Icc (8*s) D) : y-d ∈ I :=
    ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hrow {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
      supportedPair J (u,v) = symmetricRow J u v := by
    rw [supportedPair_eq J (show (u,v) ∈ closedTriangle 0 1 from ⟨hu, hv, huv⟩)]
    simp only [symmetricRow, min_eq_left huv, max_eq_right huv]
  have hLA : (L : ℝ) ≤ 2*(L : ℝ) := le_mul_of_one_le_left L.coe_nonneg (by norm_num)
  have hL' {x z v : ℝ} (hx : x ∈ I) (hz : z ∈ I) (hv : v ∈ I) :
      |symmetricRow J x v - symmetricRow J z v| ≤ (L : ℝ)*|x-z| := by
    simpa only [Real.dist_eq] using (hL v hv).dist_le_mul x hx z hz
  refine ⟨?_, ?_, ?_⟩
  · intro x hx d hd
    rw [hrow (hxI hx) (hpI hd) (by linarith [hx.2, hd.1]),
      hrow hy (hpI hd) (by linarith [hd.1])]
    exact (hL' (hxI hx) hy (hpI hd)).trans
      (mul_le_mul_of_nonneg_right hLA (abs_nonneg _))
  · intro x hx d hd
    rw [hrow (hmI hd) (hxI hx) (by linarith [hx.1, hd.1]),
      hrow (hmI hd) hy (by linarith [hd.1]), symmetricRow_comm J _ x, symmetricRow_comm J _ y]
    exact (hL' (hxI hx) hy (hmI hd)).trans
      (mul_le_mul_of_nonneg_right hLA (abs_nonneg _))
  · intro d hd
    have hd₀ : 0 ≤ d := by linarith [hd.1]
    rw [hrow hy (hpI hd) (by linarith), hrow (hmI hd) hy (by linarith), hrow hy hy le_rfl,
      symmetricRow_comm J y (y+d)]
    have hp := hL' (hpI hd) hy hy
    have hm := hL' (hmI hd) hy hy
    simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_nonneg hd₀] at hp hm
    calc
      _ = |(symmetricRow J (y+d) y - symmetricRow J y y) +
          (symmetricRow J (y-d) y - symmetricRow J y y)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

#print axioms mixed_annular_supported_base
#print axioms mixed_annular_row_comparisons

end GW.LEANFULLA
