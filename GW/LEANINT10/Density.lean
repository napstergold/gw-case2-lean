import GW.LEANINT10.Quantile

/-! The smooth ordered density and its bounded symmetric representative. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace GW.LEANINT10

open LEANG1 LEANUNIF

noncomputable section

/-- Clip and sort the two coordinates to extend an ordered density
without changing any of its values on the closed triangle. -/
theorem bounded_symmetric_density {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hG₀ : ∀ p ∈ closedTriangle, 0 ≤ G p) :
    ∃ J : ℝ × ℝ → ℝ, Continuous J ∧ EqOn J G closedTriangle ∧
      ∃ K > (0 : ℝ), (∀ p, 0 ≤ J p) ∧ (∀ p, |J p| ≤ K) ∧
        (∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q) := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let clip (x : ℝ) := max 0 (min x 1)
  let P (p : ℝ × ℝ) := (min (clip p.1) (clip p.2), max (clip p.1) (clip p.2))
  have hclip (x) : clip x ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hP (p) : P p ∈ closedTriangle :=
    ⟨⟨le_min (hclip p.1).1 (hclip p.2).1, (min_le_left _ _).trans (hclip p.1).2⟩,
      ⟨(hclip p.1).1.trans (le_max_left _ _), max_le (hclip p.1).2 (hclip p.2).2⟩,
      (min_le_left _ _).trans (le_max_left _ _)⟩
  have hPcont : Continuous P := by unfold P clip; fun_prop
  have hfix (p) (hp : p ∈ closedTriangle) : P p = p := by
    obtain ⟨h₁, h₂, h₁₂⟩ := hp
    simp [P, clip, min_eq_left h₁.2, min_eq_left h₂.2, max_eq_right h₁.1,
      max_eq_right h₂.1, min_eq_left h₁₂, max_eq_right h₁₂]
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hG.continuous.continuousOn
  have hG₁ : ContDiff ℝ 1 G := hG.of_le (by decide)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hG₁.continuous_fderiv le_rfl).continuousOn
  let K := max 1 (max B C)
  refine ⟨G ∘ P, hG.continuous.comp hPcont, fun p hp => congrArg G (hfix p hp),
    K, zero_lt_one.trans_le (le_max_left _ _), fun p => hG₀ _ (hP p), ?_, ?_⟩
  · intro p
    rw [← Real.norm_eq_abs]
    exact (hB _ ⟨(hP p).1, (hP p).2.1⟩).trans ((le_max_left B C).trans (le_max_right _ _))
  · intro p hp q hq
    change |G (P p) - G (P q)| ≤ K * dist p q
    rw [hfix p hp, hfix q hq, ← Real.norm_eq_abs, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun _ _ => (hG₁.differentiable le_rfl).differentiableAt)
      (fun x hx => (hC x hx).trans ((le_max_right B C).trans (le_max_right _ _)))
      ((convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1)) ⟨hq.1, hq.2.1⟩ ⟨hp.1, hp.2.1⟩

/-- The Jacobian of the smooth clock gives the inspected-pair law, the
closed-triangle density used in both signed estimates, and its diagonal. -/
theorem transport_inspection_density
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < f x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ 2 k)
    (hk₀ : ∀ p, p.1 ∈ Icc a b → p.2 ∈ Icc a b → p.1 ≤ p.2 → 0 ≤ k p)
    (e : ℝ ≃o ℝ) (hQ : ContDiff ℝ 2 e.symm) (he : EqOn e (cdf ν) (Icc a b))
    (ha : e a = 0) (hb : e b = 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg₀ : ∀ x, 0 < g x) (hgf : EqOn g f (Icc a b)) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν t₀
    ∃ (J G : ℝ × ℝ → ℝ) (K : ℝ), Continuous J ∧ ContDiff ℝ 2 G ∧ EqOn J G closedTriangle ∧
      0 < K ∧ (∀ p, 0 ≤ J p) ∧ (∀ p, |J p| ≤ K) ∧
      (∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p - J q| ≤ K * dist p q) ∧
      μ.map visitPair = originalDesign 0 1 J ∧ J (y,y) = k (t₀,t₀) / f t₀ ^ 2 ∧
      μ.map (Prod.map e.symm e.symm ∘ visitPair) = originalDesign a b k ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, cdf ν (e.symm x) = x) := by
  intro μ y
  have ha' : e.symm 0 = a := e.symm_apply_eq.mpr ha.symm
  have hb' : e.symm 1 = b := e.symm_apply_eq.mpr hb.symm
  have hmaps (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : e.symm x ∈ Icc a b := by
    rw [← ha', ← hb']
    exact ⟨e.symm.monotone hx.1, e.symm.monotone hx.2⟩
  have hbij : BijOn e.symm (Ioo (0:ℝ) 1) (Ioo a b) :=
    ⟨fun x hx => by simpa only [← ha', ← hb'] using
        (show e.symm x ∈ Ioo (e.symm 0) (e.symm 1) from
          ⟨e.symm.strictMono hx.1, e.symm.strictMono hx.2⟩),
      e.symm.injective.injOn, by change Ioo a b ⊆ e.symm '' Ioo 0 1; rw [e.symm.image_Ioo, ha', hb']⟩
  have hright (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : cdf ν (e.symm x) = x :=
    (he (hmaps x (Ioo_subset_Icc_self hx))).symm.trans (e.apply_symm_apply x)
  let G := quantileDensity e.symm g k
  have hg₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g (e.symm p.1)) := hg.comp (hQ.comp contDiff_fst)
  have hg₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g (e.symm p.2)) := hg.comp (hQ.comp contDiff_snd)
  have hG : ContDiff ℝ 2 G :=
    (hk.comp ((hQ.comp contDiff_fst).prodMk (hQ.comp contDiff_snd))).div (hg₁.mul hg₂)
      (fun p => mul_ne_zero (hg₀ (e.symm p.1)).ne' (hg₀ (e.symm p.2)).ne')
  have hG₀ (p) (hp : p ∈ closedTriangle) : 0 ≤ G p :=
    div_nonneg (hk₀ _ (hmaps _ hp.1) (hmaps _ hp.2.1) (e.symm.monotone hp.2.2))
      (mul_nonneg (hg₀ _).le (hg₀ _).le)
  obtain ⟨J, hJ, hJG, K, hK, hJ₀, hcap, hLip⟩ := bounded_symmetric_density hG hG₀
  obtain ⟨_, _, _, hderiv⟩ := compact_event_cdf (ht.1.trans ht.2) hf (fun x hx => (hpos x hx).le) ν hν
  have hleft (x : ℝ) (hx : x ∈ Ioo a b) : e.symm (cdf ν x) = x := by
    rw [← he (Ioo_subset_Icc_self hx), e.symm_apply_apply]
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (cdf ν) (f (e.symm x)) (e.symm x) ∧ 0 < f (e.symm x) :=
    ⟨hderiv _ (hbij.mapsTo hx), hpos _ (hmaps _ (Ioo_subset_Icc_self hx))⟩
  have hp := compactScheduleLaw_pair (k := k) (monotone_cdf ν).measurable hbij
    (e.symm.strictMono.strictMonoOn _) hright (fun _ _ => hQ.continuous.continuousAt)
    hd
  have horig := compactScheduleLaw_original_pair (k := k) (monotone_cdf ν).measurable hbij
    (e.symm.strictMono.strictMonoOn _) hright hQ.continuous hleft hd
  refine ⟨J, G, K, hJ, hG, hJG, hK, hJ₀, hcap, hLip, ?_, ?_, horig, hright⟩
  · change (compactScheduleLaw a b k (cdf ν)).map visitPair = _
    rw [hp]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    have hp' : p ∈ closedTriangle := ⟨Ioo_subset_Icc_self hp.1,
      Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
    rw [hJG hp']
    simp [G, quantileDensity, hgf (hmaps _ hp'.1), hgf (hmaps _ hp'.2.1)]
  · have ht' := Ioo_subset_Icc_self ht
    have hy : y ∈ Icc (0:ℝ) 1 := by
      rw [show y = e t₀ from (he ht').symm, ← ha, ← hb]
      exact ⟨e.monotone ht'.1, e.monotone ht'.2⟩
    have hleft : e.symm y = t₀ := by rw [show y = e t₀ from (he ht').symm, e.symm_apply_apply]
    rw [hJG (show (y,y) ∈ closedTriangle from ⟨hy, hy, le_rfl⟩)]
    simp [G, quantileDensity, hleft, hgf ht', pow_two]

#print axioms bounded_symmetric_density
#print axioms transport_inspection_density

end
end GW.LEANINT10
