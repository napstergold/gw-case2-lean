import GW.LEANFULLA.AnchorCoefficients
import GW.LEANWHIT.Extension

/-! The intrinsic triangle regularity supplies the smooth half-rows used
by the mixed anchor. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANQR (symmetricRow)

open private orderedPair_mem from GW.LEANFULLA.VisitDensity
open private isCompact_closedTriangle from GW.LEANFULLA.Marginals

private abbrev I := Icc (0 : ℝ) 1

private theorem sectionDerivative {G : ℝ × ℝ → ℝ} (hG : Differentiable ℝ G) (x v : ℝ) :
    HasDerivAt (fun z => G (z,v)) (fderiv ℝ G (x,v) (1,0)) x ∧
    HasDerivAt (fun z => G (v,z)) (fderiv ℝ G (v,x) (0,1)) x :=
  ⟨(hG (x,v)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x v)),
    (hG (v,x)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x v).prodMk (hasDerivAt_id x))⟩

/-- The symmetrized row is Lipschitz, with a bounded derivative that is
continuous away from the diagonal, including one-sided limits at the boundaries. -/
theorem mixed_row_regular_of_contDiffOn {J : ℝ × ℝ → ℝ} (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1)) :
    ∃ (dS : ℝ → ℝ → ℝ) (A L B : ℝ≥0),
      (∀ p ∈ closedTriangle 0 1, |J p| ≤ A) ∧
      (∀ v ∈ I, LipschitzOnWith L (fun x => symmetricRow J x v) I) ∧
      (∀ x ∈ I, ∀ v ∈ I, v ≠ x → HasDerivWithinAt (fun z => symmetricRow J z v) (dS x v) I x) ∧
      (∀ x ∈ I, AEStronglyMeasurable (dS x) LEANANC.rowMeasure) ∧
      (∀ x ∈ I, ∀ v ∈ I, v ≠ x → |dS x v| ≤ B) ∧
      ∀ x ∈ I, ∀ v ∈ I, v ≠ x → ContinuousWithinAt (fun z => dS z v) I x := by
  obtain ⟨G, hG, hGJ⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  let P₁ := fun p : ℝ × ℝ => fderiv ℝ G p (1,0)
  let P₂ := fun p : ℝ × ℝ => fderiv ℝ G p (0,1)
  let dS := fun x v : ℝ => if x < v then P₁ (x,v) else P₂ (v,x)
  have hEq (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) :
      symmetricRow J x v = symmetricRow G x v := (hGJ (orderedPair_mem hx hv)).symm
  have hGd := hG.differentiable (by norm_num)
  have hGdc := hG.continuous_fderiv (by norm_num)
  have hP₁ : Continuous P₁ := hGdc.clm_apply continuous_const
  have hP₂ : Continuous P₂ := hGdc.clm_apply continuous_const
  have hcompact : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L, hL⟩ := hcompact.exists_bound_of_continuousOn hGdc.continuousOn
  have hlip : LipschitzOnWith (Real.toNNReal L) G (I ×ˢ I) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hGd x)
      (fun p hp => NNReal.coe_le_coe.mp ((hL p hp).trans (Real.le_coe_toNNReal L)))
      ((convex_Icc ..).prod (convex_Icc ..))
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image (hP₁.abs.max hP₂.abs).continuousOn
  obtain ⟨C, hC⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hJ.continuousOn
  refine ⟨dS, Real.toNNReal C, Real.toNNReal L, Real.toNNReal M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := (hC p hp).trans (Real.le_coe_toNNReal C)
    simpa only [Real.norm_eq_abs] using h
  · intro v hv
    have hid : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
    have hfold : LipschitzWith 1 (fun x : ℝ => (min x v, max x v)) := by
      simpa using (hid.min_const v).prodMk (hid.max_const v)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [hEq x v hx hv, hEq z v hz hv]
    exact (hlip.dist_le_mul _ ⟨(orderedPair_mem hx hv).1, (orderedPair_mem hx hv).2.1⟩
      _ ⟨(orderedPair_mem hz hv).1, (orderedPair_mem hz hv).2.1⟩).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using hfold.dist_le_mul x z)
        (Real.toNNReal L).coe_nonneg)
  · intro x hx v hv hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show dS x v = P₂ (v,x) from if_neg (not_lt_of_ge h.le)]
      refine (sectionDerivative hGd x v).2.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with z hz hz'
      rw [hEq z v hz hv]
      simp only [symmetricRow, min_eq_right (mem_Ioi.mp hz').le, max_eq_left (mem_Ioi.mp hz').le]
    · rw [show dS x v = P₁ (x,v) from if_pos h]
      refine (sectionDerivative hGd x v).1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with z hz hz'
      rw [hEq z v hz hv]
      simp only [symmetricRow, min_eq_left (mem_Iio.mp hz').le, max_eq_right (mem_Iio.mp hz').le]
  · intro x _
    exact ((hP₁.measurable.comp (measurable_const.prodMk measurable_id)).ite measurableSet_Ioi
      (hP₂.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · intro x hx v hv _
    have h (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : max |P₁ p| |P₂ p| ≤ (Real.toNNReal M : ℝ) :=
      (hM (mem_image_of_mem _ hp)).trans (Real.le_coe_toNNReal M)
    dsimp only [dS]
    split
    · exact (le_max_left _ _).trans (h _ ⟨hx,hv⟩)
    · exact (le_max_right _ _).trans (h _ ⟨hv,hx⟩)
  · intro x hx v _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hc : ContinuousWithinAt (fun z => P₂ (v,z)) I x :=
        (hP₂.comp (continuous_const.prodMk continuous_id)).continuousWithinAt
      refine hc.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with z hz
      exact if_neg (not_lt_of_ge (mem_Ioi.mp hz).le)
    · have hc : ContinuousWithinAt (fun z => P₁ (z,v)) I x :=
        (hP₁.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      refine hc.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with z hz
      exact if_pos (mem_Iio.mp hz)

/-- The multiplication coefficient has a bounded continuous derivative
under the exact smoothness assumptions of the mixed model. -/
theorem mixed_anchorBeta_derivative_of_mixed_design {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    ∃ β' : ℝ → ℝ, ∃ P ≥ (0 : ℝ), ContinuousOn β' I ∧
      (∀ x ∈ I, HasDerivWithinAt (LEANANC.anchorBeta (symmetricRow J) s₀ s₁) (β' x) I x) ∧
      ∀ x ∈ I, |β' x| ≤ P := by
  obtain ⟨_, _, _, _, hb, hl, hder, hm, hcap, hc⟩ := mixed_row_regular_of_contDiffOn hd.2.2.1
  exact mixed_anchorBeta_derivative hd.1 hd.2.1 hd.2.2.1.continuousOn hb hl hder hm hcap hc

/-- A positive diagonal value gives a positive square for the anchor and
annular windows. The square can be chosen at any fixed multiple of the radius. -/
theorem mixed_positive_square {J : ℝ × ℝ → ℝ} {y L : ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < J (y,y)) (hL : 0 < L) :
    ∃ D > 0, ∃ κ > 0, 0 < y - L*D ∧ y + L*D < 1 ∧
      ∀ x v, |x-y| ≤ L*D → |v-y| ≤ L*D → κ ≤ symmetricRow J x v := by
  let κ := J (y,y) / 2
  have hκ : 0 < κ := half_pos hpos
  have hyI : y ∈ I := Ioo_subset_Icc_self hy
  have hyy : (y,y) ∈ closedTriangle 0 1 := ⟨hyI, hyI, le_rfl⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hJ _ hyy) κ hκ
  let b := min δ (min y (1-y))
  let D := b / (2*L)
  have hb : 0 < b := lt_min hδ (lt_min hy.1 (sub_pos.mpr hy.2))
  have hLD : L*D = b/2 := by
    dsimp only [D]
    field_simp [hL.ne']
    ring
  have habδ : L*D < δ := by rw [hLD]; linarith [min_le_left δ (min y (1-y))]
  have hab₀ : 0 < y - L*D := by
    rw [hLD]
    linarith [(min_le_right δ (min y (1-y))).trans (min_le_left y (1-y)), hy.1]
  have hab₁ : y + L*D < 1 := by
    rw [hLD]
    linarith [(min_le_right δ (min y (1-y))).trans (min_le_right y (1-y)), hy.2]
  refine ⟨D, div_pos hb (by positivity), κ, hκ, hab₀, hab₁, ?_⟩
  intro x v hx hv
  obtain ⟨hxl, hxh⟩ := abs_le.mp hx
  obtain ⟨hvl, hvh⟩ := abs_le.mp hv
  have hx' : x ∈ I := ⟨by linarith, by linarith⟩
  have hv' : v ∈ I := ⟨by linarith, by linarith⟩
  have hdist : dist (min x v, max x v) (y,y) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Prod.fst, Prod.snd, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith [le_min (show y-L*D ≤ x by linarith) (show y-L*D ≤ v by linarith)],
      by linarith [min_le_left x v]⟩,
      abs_lt.mpr ⟨by linarith [le_max_left x v],
        by linarith [max_le (show x ≤ y+L*D by linarith) (show v ≤ y+L*D by linarith)]⟩⟩
  have h := hclose (orderedPair_mem hx' hv') hdist
  have he : J (min x v, max x v) - J (y,y) > -κ := by
    exact (abs_lt.mp (by simpa only [Real.dist_eq] using h)).1
  change κ ≤ J (min x v, max x v)
  dsimp [κ] at he ⊢
  linarith

#print axioms mixed_row_regular_of_contDiffOn
#print axioms mixed_anchorBeta_derivative_of_mixed_design
#print axioms mixed_positive_square

end GW.LEANFULLA
