import GW.LEANFULLC.PrefixAnnuli
import GW.LEANFULLC.PrefixRemote

/-! The full halving prefix comparison combines the two population zones,
the distant marked mean and the existing rectangle estimates. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace GW.LEANFULLC

open FG_GWC4 LEANBRK LEANFBALL LEANFBALL2 LEANG1 LEANHALV2 LEANJ4A LEANMIX LEANTERM
  LEANPEEL2 LEANQR LEANTILT LEANUNIF

set_option maxHeartbeats 600000 in
/-- The remote population bound on the actual preliminary cut is uniform
in the two orientations and uses (R2) only on the local prefix rows. -/
theorem rough_preliminary_remote_energy
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M C E y Δ c D : ℝ} (hM : 0 ≤ M)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 M)
    (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1) (hD : 3*Δ ≤ D)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (upper : Bool) :
    (∫ o in eligible upper (preliminaryPrefix y Δ c) (exterior upper y D),
      |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id) ≤
      (c-(y-Δ/8))*(Real.sqrt C*(Real.sqrt 2*E)) := by
  let S := preliminaryPrefix y Δ c
  have hS : MeasurableSet S := measurableSet_Ico.inter measurableSet_Iic
  have hcut : S ⊆ Icc (y-Δ/8) c := fun _ hx => ⟨hx.1.1,hx.2⟩
  have hsub : Icc (y-Δ/8) c ⊆ Icc (y-D) (y+D) := fun _ hx =>
    ⟨by linarith [hx.1],by linarith [hx.2,hc.2]⟩
  have hSI : S ⊆ Icc 0 1 := (hcut.trans hsub).trans
    (fun _ hx => ⟨hy₀.le.trans hx.1,hx.2.trans hy₁.le⟩)
  have hA : MeasurableSet (exterior upper y D) := by
    cases upper
    · exact measurableSet_Ico
    · exact measurableSet_Ioc
  have hR2' := hR2.mono fun _ hx hxS => hx (hsub (hcut hxS))
  have h := marked_partner_error_of_row_bound μ hJ hμ hsym hM hcap hS hSI hA hR2' hF hE upper
  have hlen : volume.real S ≤ c-(y-Δ/8) := by
    refine (measureReal_mono hcut measure_Icc_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hc.1])]
  have hE₀ : 0 ≤ E := by
    unfold weightedError at hE
    exact (Real.sqrt_nonneg _).trans hE
  exact h.trans (mul_le_mul_of_nonneg_right hlen (by positivity))

set_option maxHeartbeats 900000 in
/-- A signed tilt bound pays for the full exterior contribution once
the explicit centered, near-population and distant costs fit the margin. -/
theorem rough_fittedExterior_of_sharp_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M C f w : ℝ} {A γ : ℝ≥0}
    (hM : 0 ≤ M) (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 M)
    (hreg : HolderOnWith A γ J (diagonalStrip w)) (hf : 0 < f)
    {n : ℕ} {row : Sample n} {F : ℝ → ℝ} (hF : ValidCDF F)
    {y Δ c a b D m U E τ budget : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (ha : 32*Δ ≤ a) (hab : a ≤ b) (hbD : b ≤ D) (hm : 0 ≤ m)
    (hbuf : 8*(3*Δ+m) ≤ b) (hy₀ : 0 < y-D) (hy₁ : y+D < 1) (hw : D+3*Δ ≤ w)
    (K H : ℕ) (hK : b ≤ FG_GWC2.dyad a K) (hH : D ≤ FG_GWC2.dyad b H)
    (hU : 0 ≤ U) (hrect : RectangleCounts (observationLaw μ id) row U)
    (hlocal : ∀ v, |v-y| ≤ b → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-D) (y+D)),
      f ≤ visitWeight J x)
    (hTilt : |radialTilt (foldedRow (fun x u => J (x,u)) F y) D a| ≤ τ) :
    let len := c-(y-Δ/8)
    let ℓ := len*(Real.sqrt C*(Real.sqrt 2*E))
    let remainder (s err : ℝ) := 2*(12*err*(3*Δ+err)*(3*M*len)/s)
    let moment := Δ*Real.log (b/a)+(E/Real.sqrt f)/Real.sqrt b
    let pop := remainder a Δ+remainder b m+
      len*((2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a)*(2*moment))
    let far := ((7*D/8)^2)⁻¹*(2*Real.sqrt (U*(n*ℓ))+5*U+n*ℓ)
    let centered (s err : ℝ) := 11*Real.sqrt (U*err*n*(10*M*Δ)/s)+18*U/s
    n*(len*τ+pop)+2*far+2*centered a Δ+2*centered b m ≤ budget →
      -budget ≤ fittedExterior row F y Δ a c := by
  intro len ℓ remainder moment pop far centered hbudget
  have hlen : 0 ≤ len := by dsimp [len]; linarith [hc.1]
  have hsub : orderedTriangle 0 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩
  have hfit := fittedExterior_lower_of_dyadic_budgets μ hJ hμ hM
    (fun p hp => (hcap p (hsub hp)).2) hF.1 (c := c) hU hrect hΔ hm
    (show 24*Δ ≤ a by linarith) hab hbD (show 8*(2*Δ+m) ≤ b by linarith)
    hlocal hcoarse K H hK hH (Pop := n*(len*τ+pop)) (Far := 2*far)
  refine (neg_le_neg hbudget).trans (hfit ?_ ?_)
  · have h := rough_preliminary_two_annuli_tilt μ hJ hμ hsym hM hcap hreg hΔ hc ha hab hbD hm
      hbuf hy₀ hy₁ hw K H hK hH hF hlocal hcoarse hE hf hfloor
    dsimp only at h ⊢
    have hτ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hTilt) hlen
    have hneg := (abs_le.mp h).1
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [len,remainder,moment,pop] at hτ ⊢
    linarith only [hneg,hτ]
  · have hrect' : EligibleCounts (observationLaw μ id) row U := fun upper X Y hX hY =>
      eligible_count_of_rectangles (observationLaw μ id) row hrect upper hX hY
    have h (upper : Bool) := preliminary_remote_lower μ hF hΔ (show 0 < D by linarith)
      hy₀ hy₁ hm (show 8*(2*Δ+m) ≤ D by linarith) hcoarse hU hrect' upper
      (rough_preliminary_remote_energy μ hJ hμ hsym hM hcap hΔ hc hy₀ hy₁
        (show 3*Δ ≤ D by linarith) hR2 hF hE upper)
    have h₀ := h false
    have h₁ := h true
    change -far ≤ _ at h₀ h₁
    dsimp only
    linarith only [h₀,h₁]

#print axioms rough_preliminary_remote_energy
#print axioms rough_fittedExterior_of_sharp_tilt

end GW.LEANFULLC
