import GW.LEANFULLA.RetainedTilt
import GW.LEANFULLA.ProfilePropagation

/-! The signed population correction at the retained cutoff for a pinned fit. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A
open LEANANCH (fitScale)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)
open private retained_tilt_scales from GW.LEANFULLA.RetainedTilt

/-- The signed population correction on the two fitting balls has the
normalized bound (S.16), uniformly over the true-pinned CDF maxima. -/
theorem mixed_pinned_retained_window_tilt {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    {y D κ B BLoc : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hlo : 0 < y-4*D) (hhi : y+4*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 4*D → |v-y| ≤ 4*D → κ ≤ symmetricRow J x v)
    (hBLoc : 1 ≤ BLoc) :
    let μ := transformDesign η hH hI
    ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ cells : CellSample n,
      (∀ i, cells i ∈ legalCells) → RectangleCounts μ cells →
      ∀ F, IsCDF F → F y = y →
        (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
        weightedError μ F ≤ preliminaryRadius B n →
        GW.LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) →
        let L := Real.log n
        |radialTilt (foldedRow (symmetricRow J) F y) D (LEANI1.cutoff (5/12) n) /
          (LEANI1.scale n * L)| ≤ C*(B*L^(-1/2 : ℝ)+BLoc*L^(-2/3 : ℝ)*(1+Real.log L)) := by
  let μ := transformDesign η hH hI
  obtain ⟨hfinite,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsFiniteMeasure (cellBase μ) := hfinite
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨C,hC,hprop⟩ := mixed_pinned_signed_propagation hm hH hI hd hD hκ hD hlo hhi hpositive B
  refine ⟨C,hC,?_⟩
  filter_upwards [hprop, retained_tilt_scales hBLoc] with n hprop hsc
  dsimp only at hsc
  obtain ⟨hL,hr,hh,hΔ,hcut⟩ := hsc
  intro cells hlegal hrect F hF hpin hmax hweight hlocal
  let L := Real.log n
  let r := LEANI1.scale n
  let Δ := BLoc * LEANFULLB.cubeRate n
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hlocal' t (ht : |t-y| ≤ D) : |F t-t| ≤ Δ := by
    obtain ⟨hleft,hright⟩ := abs_le.mp ht
    exact hlocal t ⟨by linarith,by linarith⟩
  have hc₀ : 0 ≤ coarseRadius n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hΔ' : Δ ∈ Icc (fitScale n) (2*coarseRadius n) := ⟨hΔ.1,
    hΔ.2.trans (by linarith only [hc₀])⟩
  have hraw := hprop y (by simp [hD.le]) cells hlegal hrect F hF hpin hmax hweight Δ hΔ'
    (fun t ht => hlocal' t (ht.trans (div_le_self hD.le hL)))
    (fun t ht => (hlocal' t ht.2).trans hΔ.2) (LEANI1.cutoff (5/12) n) hcut
  have hΔeq : Δ = BLoc*r*L^(1/3 : ℝ) := by rw [mul_assoc, hh]
  have hweight' : weightedError μ F ≤ B*r*L^(1/2 : ℝ) := by
    refine hweight.trans_eq ?_
    calc
      preliminaryRadius B n = B*r*(L^(1/3 : ℝ)*L^(1/6 : ℝ)) := by
        change B*(n:ℝ)^(-(1/3) : ℝ)*L^(1/6 : ℝ) = _
        rw [show (n:ℝ)^(-(1/3) : ℝ) = r*L^(1/3 : ℝ) from hh.symm]
        ring
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  exact GW.LEANP11.tilt_bound hL hr hC hΔeq.le hweight' hraw

#print axioms mixed_pinned_retained_window_tilt

end GW.LEANFULLA
