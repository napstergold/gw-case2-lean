import GW.LEANFULLA.Anchor
import GW.LEANFULLA.AnnularUniform
import GW.LEANFULLA.PropagationScales

/-! Propagate the signed population score down to the retained radius. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX (cellBase reducedLikelihood)
open LEANQR (symmetricRow)
open LEANFBALL (weightedError)
open LEANJ4A (coarseRadius preliminaryRadius)
open LEANANCH (anchorScale fitScale)
open LEANTILT (foldedRow radialTilt)

open private supportedPair supportedPair_row_eq supportedRow_measurable symmetricRow_comm
  from GW.LEANFULLA.AnchorGeometry
open private supported_tilt_eq from GW.LEANFULLA.AnnularUniform
open private orderedPair_mem from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 900000 in
/-- The signed anchor and the annular score give (S.11) on the preliminary
fitting ball, including every eligible retained radius before halving. -/
theorem mixed_signed_propagation {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v)
    (b₀ : ℝ) :
    let μ := transformDesign η hH hI
    ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F ∈ maximizingFits reducedLikelihood row, weightedError μ F ≤ preliminaryRadius b₀ n →
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ r ∈ Icc (Δ/L) (Δ*L^6),
          |radialTilt (foldedRow (symmetricRow J) F y) D r| ≤
            C*(Δ+weightedError μ F) + C*Δ*Real.log L := by
  let μ := transformDesign η hH hI
  let P := supportedPair J
  let S := symmetricRow P
  let θ : ℝ := 1/1200
  have hθ : 0 < θ := by norm_num [θ]
  obtain ⟨φ, hφ, C₁, hC₁, hannular⟩ :=
    mixed_annular_equation_uniform hm hH hI hd hD hκ hc hlo hhi hpositive
  obtain ⟨K, hK, R, hR, hanchor⟩ := mixed_anchor_of_fitting hm hH hI hd hD hκ hlo hhi hpositive b₀
  obtain ⟨_, M, A, _, hM, hA, _⟩ := mixed_row_regular_of_contDiffOn hd.2.2.1
  let C := C₁+4*K+Real.sqrt (4*K)/D+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCC : C₁ ≤ C := by
    dsimp only [C]
    linarith only [hK, show 0 ≤ Real.sqrt (4*K)/D by positivity]
  let Q := 2*(C+2*A+4*M*Real.log 2)/θ
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let B := Q+14*M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hre := hnat.eventually (hR.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hannular, hanchor, hre, mixed_eventual_propagation_scales hc hD]
    with n hann hanc hre hscale
  dsimp only at hscale
  intro y hy row hlegal hrect F hF hfit
  dsimp only
  intro Δ hΔ hlocal hcoarse r hr
  let L := Real.log n
  let b := c/L
  let s := anchorScale n
  let E := weightedError μ F
  let T (u : ℝ) := radialTilt (foldedRow (symmetricRow J) F y) D u
  let T' (u : ℝ) := radialTilt (foldedRow S F y) D u
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  obtain ⟨hn, hL, hs₀, hsb, hbD, hsc⟩ := hscale
  obtain ⟨hΔ₀, hsep, hclock⟩ := hsc Δ hΔ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hsD : s ≤ D := by linarith
  have h2sD : 2*s ≤ D := by linarith
  have h2sb : 2*s ≤ b := by linarith
  have hs₁ : s ≤ 1 := by linarith only [hsD, hD, hlo, hhi]
  have hy₀ : 0 < y-D := by linarith [(abs_le.mp hy).1]
  have hy₁ : y+D < 1 := by linarith [(abs_le.mp hy).2]
  have hyI : y ∈ I := ⟨by linarith, by linarith⟩
  have hvI (v : ℝ) (hv : |v-y| ≤ D) : v ∈ I :=
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  have htie {u : ℝ} (hu : 0 ≤ u) (huD : u ≤ D) : T' u = T u := by
    dsimp only [T']
    rw [LEANUNIF.folded_tilt_eq_annular P F hu huD]
    exact supported_tilt_eq F hu huD hy₀ hy₁
  have hdiag : S y y = J (y,y) := by
    change symmetricRow P y y = J (y,y)
    rw [supportedPair_row_eq J hyI hyI]
    simp only [symmetricRow, min_self, max_self]
  have hmeas : Measurable (S y) :=
    (supportedRow_measurable hd.2.2.1.continuousOn).comp (measurable_const.prodMk measurable_id)
  have hM' (v : ℝ) (hv : |v-y| ≤ D) : |S y v| ≤ M := by
    change |symmetricRow P y v| ≤ _
    rw [supportedPair_row_eq J hyI (hvI v hv)]
    exact hM _ (orderedPair_mem hyI (hvI v hv))
  have hrow (v : ℝ) (hv : |v-y| ≤ D) : |S y v-S y y| ≤ (A : ℝ)*|v-y| := by
    change |symmetricRow P y v-symmetricRow P y y| ≤ _
    rw [supportedPair_row_eq J hyI (hvI v hv), supportedPair_row_eq J hyI hyI, symmetricRow_comm J y v]
    simpa only [Real.dist_eq] using (hA y hyI).dist_le_mul v (hvI v hv) y hyI
  have hRΔ : R n ≤ Δ :=
    ((div_le_iff₀ (show 0 < fitScale n from Real.rpow_pos_of_pos hn _)).mp hre).trans
      (by simpa only [one_mul] using hΔ.1)
  have hanchor' : |T' s| ≤ C*(Δ+E) := by
    rw [htie hs₀.le hsD]
    have hh := hanc y hy row hlegal hrect F hF hfit Δ hΔ₀.le
      (fun x _ hx => hlocal x (hx.trans h2sb))
    refine hh.trans ?_
    have h₁ := mul_nonneg (show 0 ≤ Real.sqrt (4*K)/D by positivity) hΔ₀.le
    have h₂ := mul_nonneg (show 0 ≤ 4*K by positivity) hE
    have h₃ := mul_nonneg hC₁ (add_nonneg hΔ₀.le hE)
    dsimp only [C]
    nlinarith only [h₁, h₂, h₃, hE, hRΔ]
  have hscore (u : ℝ) (hu : u ∈ Icc (Δ*L^6) s) :
      |2*S y y*Real.log (1/u)*LEANTILT.annularAverage φ (LEANTILT.foldedError F y) D u -
        T' u| ≤ C*(Δ+E) := by
    have hu₀ := (mul_pos hΔ₀ (pow_pos hL₀ _)).le.trans hu.1
    rw [hdiag, htie hu₀ (hu.2.trans hsD)]
    exact (hann y hy row hlegal hrect F hF Δ hΔ hlocal hcoarse u hu).trans
      (mul_le_mul_of_nonneg_right hCC (add_nonneg hΔ₀.le hE))
  have hfitD (t : ℝ) (ht : |t-y| ≤ D) : |F t-t| ≤ max Δ (coarseRadius n) := by
    by_cases hb : |t-y| ≤ b
    · exact (hlocal t hb).trans (le_max_left _ _)
    · exact (hcoarse t ⟨lt_of_not_ge hb, ht⟩).trans (le_max_right _ _)
  have hsexp : Real.exp (-(θ*L)) = s := by
    dsimp only [s]
    rw [anchorScale, Real.rpow_def_of_pos hn]
    congr 1
    dsimp [θ, L]
    ring
  have hlocal' (v : ℝ) (hv : |v-y| ≤ 2*s) : |F v-v| ≤ Δ :=
    hlocal v (hv.trans h2sb)
  have hprop :
      |T' r| ≤ 2*(C*(Δ+E)+(A : ℝ)*(2*Δ)*s+|S y y| *(2*(2*Δ)*Real.log 2))/θ +
        7*(2*(M : ℝ)*Δ)*Real.log L := by
    have hsep' : Δ*L^6 ≤ Real.exp (-(θ*L)) := by
      rw [hsexp]
      exact hsep
    rw [← hsexp] at h2sD hlocal' hanchor' hscore ⊢
    exact LEANTILT.fitted_population_tilt hF.1.1.measurable hmeas hθ hL hΔ₀ A.coe_nonneg M.coe_nonneg
      (mul_nonneg hC (add_nonneg hΔ₀.le hE)) hr.1 hr.2 hsep' h2sD hclock hφ hfitD
      hM' hlocal' hrow hanchor' hscore
  change |T r| ≤ B*(Δ+E)+B*Δ*Real.log L
  rw [← htie (show 0 ≤ r from (div_nonneg hΔ₀.le hL₀.le).trans hr.1)
    (hr.2.trans (hsep.trans hsD))]
  refine hprop.trans ?_
  have ha : (A : ℝ)*(2*Δ)*s ≤ (2*A)*(Δ+E) :=
    (mul_le_of_le_one_right (by positivity) hs₁).trans (by
      ring_nf
      linarith only [mul_nonneg A.coe_nonneg hE])
  have hlog₂ : 0 ≤ Real.log 2 := by positivity
  have hyy := hM' y (by simpa using hD.le)
  have hj : |S y y| *(2*(2*Δ)*Real.log 2) ≤ (4*M*Real.log 2)*(Δ+E) := calc
    _ ≤ (M : ℝ)*(2*(2*Δ)*Real.log 2) :=
      mul_le_mul_of_nonneg_right hyy (by positivity)
    _ = (4*M*Real.log 2)*Δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) (by positivity)
  have hfirst :
      2*(C*(Δ+E)+(A : ℝ)*(2*Δ)*s+|S y y| *(2*(2*Δ)*Real.log 2))/θ ≤ Q*(Δ+E) := by
    calc
      _ ≤ 2*(C*(Δ+E)+(2*A)*(Δ+E)+(4*M*Real.log 2)*(Δ+E))/θ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add_left ha _) hj) (by norm_num)) hθ.le
      _ = _ := by dsimp only [Q]; ring
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  exact add_le_add
    (hfirst.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (add_nonneg hΔ₀.le hE))) (by
    calc
      _ = 14*(M : ℝ)*Δ*Real.log L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) hΔ₀.le) hlog)

#print axioms mixed_signed_propagation

end GW.LEANFULLA
