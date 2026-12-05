import GW.LEANANN3.Population

open Set MeasureTheory
open GW.LEANANN2 GW.LEANG1 GW.LEANMIX GW.LEANK1B

namespace GW.LEANANN3

/-- Equation (10) on the compact sampling law, with the two normalized
chart-freeze bounds and the rectangle score bound as localized inputs.
The complementary population term is derived from the fitted bump and
weighted row energy, rather than supplied as another remainder premise. -/
theorem equation10_of_compact_localized_bounds
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJm : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y s D Δ δ E C K M j A Bpop Bchart : ℝ} {F φ ψ m : ℝ → ℝ}
    (w : AnnularWindow y s D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hF : Monotone F) (hΔ : 0 ≤ Δ) (hΔs : Δ ≤ s/2) (hδ : δ ≤ D/8)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M) (hA : 0 ≤ A) (hBpop : 0 ≤ Bpop)
    (hnear : ∀ t ∈ Icc (y-8*s) (y+8*s), |F t-t| ≤ Δ)
    (hFl : |F (y-D)-(y-D)| ≤ δ) (hFu : |F (y+D)-(y+D)| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (h₀ : ∀ u, |φ u| ≤ M) (h₁ : ∀ u, |ψ u| ≤ M/s)
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0:ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E)
    (hwm : Measurable (fun o => weakScore (LEANTILT2.score ψ) F (reduce o)))
    (hsep : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ v, |v-y| ∈ Ioc (8*s) D → F t ≠ F v) :
    let W := Icc (y-3*s) (y+3*s)
    let T := orderedTriangle 0 1
    let e := fun t => F t-t
    let k := fun p => (Real.toNNReal (J p) : ℝ)
    let kp := fun d => k (y,y+d)
    let km := fun d => k (y-d,y)
    let ep := fun d => e (y+d)
    let em := fun d => e (y-d)
    let R := Ioc (8*s) D
    let fp := ∫ t in W, ∫ d in R, k (t,y+d) * (e t-e (y+d)) *
      (φ (F t)/|F (y+d)-F t|)
    let fm := ∫ t in W, ∫ d in R, k (y-d,t) * (e t-e (y-d)) *
      (φ (F t)/|F (y-d)-F t|)
    let gp := ∫ t in W, ∫ d in R, (kp d/d)*(e t-ep d)*φ t
    let gm := ∫ t in W, ∫ d in R, (km d/d)*(e t-em d)*φ t
    (∀ p ∈ T, |k p| ≤ C) →
    (∀ p ∈ T, |k p| ≤ K * Real.sqrt (m p.1)) →
    (∀ p ∈ T, |k p| ≤ K * Real.sqrt (m p.2)) →
    IntegrableOn (fun p => k p*(e p.1*LEANTILT2.score ψ 0 (F p.1))) T →
    IntegrableOn (fun p => k p*(e p.2*LEANTILT2.score ψ (F p.2) 1)) T →
    IntegrableOn (fun p => k p*(e p.2-e p.1)*LEANTILT2.score ψ (F p.1) (F p.2)) T →
    IntegrableOn φ W → IntegrableOn (fun t => e t*φ t) W →
    ((∫ t in W, φ t) = s) → |(∫ t in W, e t*φ t)/s| ≤ Δ →
    IntervalIntegrable (fun d => kp d/d) volume (8*s) D →
    IntervalIntegrable (fun d => km d/d) volume (8*s) D →
    IntervalIntegrable (fun d => (kp d/d)*ep d) volume (8*s) D →
    IntervalIntegrable (fun d => (km d/d)*em d) volume (8*s) D →
    IntervalIntegrable (fun d => (kp d*ep d+km d*em d)/d) volume s (8*s) →
    (∀ d ∈ Icc s (8*s), |kp d*ep d+km d*em d| ≤ 2*C*Δ) →
    (∀ d ∈ Icc (8*s) D, |kp d+km d-2*j| ≤ A*d) →
    |(∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id)/s| ≤ Bpop*Δ →
    |(fp-gp)/s| ≤ Bchart*(Δ+E) → |(fm-gm)/s| ≤ Bchart*(Δ+E) →
    let B := M/(D/4)
    |2*j*Real.log (1/s)*((∫ t in W, e t*φ t)/s) -
      LEANTILT.radialTilt (fun d => kp d*ep d+km d*em d) D s| ≤
      (Bpop + 512*C*M + 24*B*C + 12*B*K + 2*Bchart + A*D +
        |2*j*Real.log (D/8)| + 2*C*Real.log 8)*(Δ+E) := by
  dsimp only
  intro hJ hJL hJR hiL hiR hiM hφi hei hnorm havg hp hm hep hem hcut hcutB hrow hpop hright hleft
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have h0 : φ 0 = 0 := hφ _ ((show 2*s < -(0-y) by linarith [w.left_nonneg,w.near_le_outer]).trans_le (neg_le_abs _))
  have h1 : φ 1 = 0 := hφ _ ((show 2*s < 1-y by linarith [w.right_le_one,w.near_le_outer]).trans_le (le_abs_self _))
  have hLl := hnear (y-3*s) ⟨by linarith, by linarith⟩
  have hLu := hnear (y+3*s) ⟨by linarith, by linarith⟩
  have hremote (v : ℝ) (hv : 8*s < |v-y|) : φ (F v) = 0 :=
    hφ _ (LEANANN.fitted_annular_support hF (by linarith) hLl hLu v (by linarith))
  have hS (a b : ℝ) : |LEANTILT2.score ψ a b| ≤ M/s :=
    (LEANL6.near_weight_envelopes (x := a) (y := b) (D := fun _ => 0) (DD := fun _ => 0)
      h₁ (fun _ => abs_zero.le) (fun _ => abs_zero.le)).1
  have hscore (o : Observation) : |weakScore (LEANTILT2.score ψ) F (reduce o)| ≤ M/s := by
    generalize reduce o = c
    rcases c with u | (⟨u,v⟩ | v) <;> exact hS _ _
  have hdec := population_score_partner_decomposition μ hJm hμ hs w.near_le_outer hy₀ hy₁
    hF hder hψc h0 h1 hwm hscore hremote hsep hiL hiR hiM
  have hres := fitted_complementary_population w hF hΔ hΔs hδ hC hK hM hnear hFl hFu hφ hψ
    hder hψc h₀ h₁ hJ hJL hJR hL2 hE
  have hpop' : |-(∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id)/s| ≤ Bpop*Δ := by
    simpa only [neg_div,abs_neg] using hpop
  have h := equation10_of_chart_bounds _ hs w.near_le_outer hφi hei hnorm havg hp hm hep hem
    hcut hcutB hrow hdec hpop' hres hright hleft
  have hE₀ : 0 ≤ E := (Real.sqrt_nonneg _).trans hE
  have hB : 0 ≤ M/(D/4) := by positivity
  have hpopE : 0 ≤ Bpop*E := mul_nonneg hBpop hE₀
  have hlog : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine h.trans ?_
  nlinarith only [hpopE, mul_nonneg hC hE₀, mul_nonneg (show 0 ≤ 512*C*M+24*(M/(D/4))*C by positivity) hE₀,
    mul_nonneg (show 0 ≤ 12*(M/(D/4))*K by positivity) hΔ,
    mul_nonneg hA (mul_nonneg (by positivity : 0 ≤ 8*s) hΔ),
    mul_nonneg (mul_nonneg hA hD.le) hE₀,
    mul_nonneg (abs_nonneg (2*j*Real.log (D/8))) hE₀,
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*C) hlog) hE₀]

#print axioms equation10_of_compact_localized_bounds

end GW.LEANANN3
