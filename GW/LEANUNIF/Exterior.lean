import GW.LEANUNIF.Energy
import GW.LEANPEEL2.Score

/-! The compact fitting balls discharge both energy inputs of the
two-orientation signed exterior score bound. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANBRK LEANPEEL LEANPEEL2 LEANJ4A LEANFBALL FG_GWC4 LEANQR

noncomputable section

/-- The exterior score theorem specialized to the actual compact-design
fitting ball. The only fitted population term left is the signed annulus. -/
theorem exterior_prefix_of_fitting_balls
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : 0 < K) (hJ₀ : ∀ p ∈ closedTriangle, 0 ≤ J p)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K * dist p q)
    {n : ℕ} (row : Sample n) {l t u y a b d D D₀ B BLoc U T : ℝ}
    (hlt : l ≤ t) (htu : t ≤ u) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D) (hDD : D ≤ D₀)
    (hm : 0 ≤ fittingFloor BLoc n) (hbuf : 8*(a+fittingFloor BLoc n) ≤ b)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    (N H : ℕ) (hN : d ≤ FG_GWC2.dyad b N) (hH : D ≤ FG_GWC2.dyad d H)
    {F w : ℝ → ℝ} (hF : ValidCDF F) (hw : Monotone w) (hlevel : ∀ z, |w z-y| ≤ a)
    (hball : inFittingBalls (twoVisitDesign μ) y D₀ B BLoc n F)
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U)
    (hinner : ∀ upper, innerCount upper (Ioc l u) (partnerBand upper y b d) b N row ≤ T) :
    let m := fittingFloor BLoc n
    let ℓ := Real.sqrt (4*K)*(t-l)*preliminaryRadius B n
    |exteriorCorrection row F w (Ioc l t) y b -
        n * ((t-l) * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d)| ≤
      2 * ((64/49*m*T) + (11 * Real.sqrt (U*m*n*(3*K*(t-l))/d) + 18*U/d) +
        (((7*D/8)^2)⁻¹ * (2 * Real.sqrt (U*(n*ℓ)) + 5*U + n*ℓ))) +
      n * (2 * (12*m*(a+m)*(3*K*(t-l))/d) + 2 * (t-l) * ((K+K)*a*m/d)) := by
  have hsub : orderedTriangle 0 1 ⊆ closedTriangle := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  obtain ⟨hmem, hE⟩ := remote_energy_of_weighted_ball μ hJ hμ hK.le hcap hF hball.1
  have hlocal (v : ℝ) (hv : |v-y| ≤ D) : |F v-v| ≤ fittingFloor BLoc n := by
    have hh := abs_le.mp (hv.trans hDD)
    exact hball.2 v ⟨by linarith [hh.1], by linarith [hh.2]⟩
  exact exterior_prefix_of_energy_and_tilt μ hJ hμ hK.le hK.le
    (fun p hp => hJ₀ p (hsub hp))
    (fun p hp => by rw [abs_of_nonneg (hJ₀ p (hsub hp))]; exact hcap p (hsub hp))
    (fun p hp q hq => hLip p (hsub hp) q (hsub hq))
    row hlt htu hlo hhi hm hb hbd hdD hbuf hD₀ hD₁ N H hN hH hF hw hlevel hlocal hU hrect
    hinner (Real.sqrt_nonneg _) (fun upper _ hp => row_domination hJ hK hcap hLip upper hp) hmem hE

#print axioms exterior_prefix_of_fitting_balls

/-- Equation (10) and the prefix score use literally the same signed
population integral on a positive radial interval. -/
theorem folded_tilt_eq_annular (J : ℝ × ℝ → ℝ) (F : ℝ → ℝ)
    {y d D : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) :
    LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d =
      LEANTILT.radialTilt (fun s =>
        J (y,y+s) * (F (y+s)-(y+s)) + J (y-s,y) * (F (y-s)-(y-s))) D d := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hdD] at hs
  have hs₀ : 0 ≤ s := hd.trans hs.1
  have hp : y ≤ y+s := by linarith only [hs₀]
  have hm : y-s ≤ y := by linarith only [hs₀]
  simp only [LEANTILT.foldedRow, symmetricRow, min_eq_left hp, max_eq_right hp,
    min_eq_right hm, max_eq_left hm]

/-- The shared signed tilt is charged once, with the actual prefix
length. The clipped parent length occurs only in the error bound. -/
theorem scaled_prefix_of_signed_tilt {X τ E L r p : ℝ} {n : ℕ}
    (hr : 0 < r) (hL : 0 < L) (hp : 0 ≤ p)
    (hnorm : (n : ℝ)*r^3*L = 1)
    (herr : |X - n*((r*p)*τ)| ≤ E) {δ : ℝ}
    (hτ : |τ/(r*L)| ≤ δ) :
    |r*X| ≤ r*E+p*δ := by
  have heq : r*((n : ℝ)*(r*p*τ)) = p*(τ/(r*L)) := by
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hr.ne' hL.ne')]
    calc
      _ = ((n : ℝ)*r^3*L)*(p*τ) := by ring
      _ = _ := by rw [hnorm, one_mul]
  have hscaled : |r*(X-(n : ℝ)*((r*p)*τ))| ≤ r*E := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left herr hr.le
  rw [ show r*(X-(n : ℝ)*(r*p*τ)) = r*X-r*((n : ℝ)*(r*p*τ)) by ring,
    heq] at hscaled
  have ht : |p*(τ/(r*L))| ≤ p*δ := by
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hτ hp
  calc
    |r*X| = |(r*X-p*(τ/(r*L)))+p*(τ/(r*L))| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hscaled ht)

#print axioms folded_tilt_eq_annular
#print axioms scaled_prefix_of_signed_tilt

/-- Exact normalization of the four terms in the exterior error.
The displayed expression retains the true prefix length p for the
centered and population parts, and its parent length q for the inner count. -/
theorem exterior_budget_scaling
    {n r t B C A M K U₀ H p q N D : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hnorm : n*r^3*t^12 = 1) :
    let m := B*(r*t^4)
    let a := A*(r*t^4)
    let b := r*t^5
    let d := r*t^24
    let U := U₀*t^12
    let T := 2*(n*(3*M*(q*r))*N) + 3*(b^2)⁻¹*t^3
    let ℓ := H*(r*p)*(C*(r*t^6))
    r * (2 * ((64/49*m*T) + (11 * Real.sqrt (U*m*n*(3*M*(r*p))/d) + 18*U/d) +
        (((7*D/8)^2)⁻¹ * (2 * Real.sqrt (U*(n*ℓ)) + 5*U + n*ℓ))) +
      n * (2 * (12*m*(a+m)*(3*M*(r*p))/d) + 2 * (r*p) * ((K+M)*a*m/d))) =
      2 * ((64/49)*(2*B*(3*M)*q*N/t^8+3*B/t^3) +
        (11*Real.sqrt (U₀*B*(3*M)*p/t^20)+18*U₀/t^12) +
        (((7*D/8)^2)⁻¹ * (2*Real.sqrt (U₀*H*C*p*(r*t^6)) + 5*U₀*r*t^12 + H*C*p/t^6))) +
        (72*B*(A+B)*M + 2*(K+M)*A*B)*p/t^28 := by
  dsimp only
  have hnr : n*r^3 = 1/t^12 := (eq_div_iff (pow_ne_zero _ ht.ne')).mpr hnorm
  have hmid := middle_budget_scaling (A := U₀) (B := B) (C := 3*M) (p := p) hr ht hnorm
  rw [mul_comm p r] at hmid
  have hann := inner_budget_scaling (B := B) (C := 3*M) (p := q) (K := N) hr ht hnorm
  let L := H*(r*p)*(C*(r*t^6))
  have hR : r^2*((U₀*t^12)*(n*L)) = U₀*H*C*p*(r*t^6) := by
    calc
      _ = (n*r^3*t^12)*(U₀*H*C*p*(r*t^6)) := by dsimp [L]; ring
      _ = _ := by rw [hnorm, one_mul]
  have hR' : r*Real.sqrt ((U₀*t^12)*(n*L)) = Real.sqrt (U₀*H*C*p*(r*t^6)) := by
    rw [← hR, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hmean : r*(n*L) = H*C*p/t^6 := by
    calc
      _ = (n*r^3)*(H*C*p*t^6) := by dsimp [L]; ring
      _ = _ := by rw [hnr]; field_simp [ht.ne']; ring
  have hpop :
      r * (n * (2 * (12*(B*(r*t^4))*(A*(r*t^4)+B*(r*t^4))*(3*M*(r*p))/(r*t^24)) +
        2 * (r*p) * ((K+M)*(A*(r*t^4))*(B*(r*t^4))/(r*t^24)))) =
      (72*B*(A+B)*M + 2*(K+M)*A*B)*p/t^28 := by
    calc
      _ = (n*r^3)*((72*B*(A+B)*M + 2*(K+M)*A*B)*p/t^16) := by
        field_simp [hr.ne',ht.ne']; ring
      _ = _ := by rw [hnr]; field_simp [ht.ne']; ring_nf; simp
  dsimp [L] at hR' hmean
  linear_combination (2*(64/49 : ℝ))*hann + 2*hmid +
    (4*(((7*D/8)^2)⁻¹))*hR' + (2*(((7*D/8)^2)⁻¹))*hmean + hpop

#print axioms exterior_budget_scaling

/-- Exterior scores depend only on the level at the active visit in the
prefix. This lets the sampling estimate use a narrow global clipping
while the oracle and terminal bound use the wider clipping. -/
theorem exteriorCorrection_congr_on_prefix {n : ℕ} (row : Sample n)
    (F : ℝ → ℝ) {w w' : ℝ → ℝ} {S : Set ℝ} (y b : ℝ) (h : EqOn w w' S) :
    exteriorCorrection row F w S y b = exteriorCorrection row F w' S y b := by
  have hcell (o : Observation) (upper : Bool) (V : Set ℝ) :
      cellScore upper S V F w o = cellScore upper S V F w' o := by
    unfold cellScore
    by_cases ho : o ∈ eligible upper S V
    · rw [indicator_of_mem ho, indicator_of_mem ho, h ho.2.1]
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho]
  unfold exteriorCorrection
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (·+·) (hcell (row i) false _) (hcell (row i) true _)

#print axioms exteriorCorrection_congr_on_prefix

end
end GW.LEANUNIF
