import GW.LEANANN3.Scales

open Set MeasureTheory
open GW.LEANANN2

namespace GW.LEANANN3

theorem intervalIntegrable_of_measurable_bound {a b : ℝ} {f : ℝ → ℝ} {K : ℝ}
    (hab : a ≤ b) (hf : Measurable f) (hK : ∀ x ∈ Icc a b, |f x| ≤ K) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top) :
    IntegrableOn (fun _ => K) (Icc a b) volume).mono'
    hf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      by simpa [Real.norm_eq_abs] using hK x hx)

/-- For a positive radial band, bounded measurable input already provides
all seven radial integrability premises used by the buffered comparison. -/
theorem radial_integrability {a b : ℝ} {f : ℝ → ℝ} {Δ N : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : Measurable f) (hΔ : 0 ≤ Δ) (hN : 0 ≤ N)
    (h : ∀ x ∈ Icc a b, |f x| ≤ N) :
    IntervalIntegrable (fun d => (Δ + |f d|)/d) volume a b ∧
    IntervalIntegrable (fun d => ((Δ + |f d|)/d)^2) volume a b ∧
    IntervalIntegrable (fun d => (Δ + |f d|)*(d^2)⁻¹) volume a b ∧
    IntervalIntegrable (fun d => |f d|/d) volume a b := by
  have hd (d) (hd : d ∈ Icc a b) : 0 < d := ha.trans_le hd.1
  have hn (d : ℝ) : 0 ≤ Δ+|f d| := add_nonneg hΔ (abs_nonneg _)
  have hdiv (d) (hm : d ∈ Icc a b) : (Δ+|f d|)/d ≤ (Δ+N)/a :=
    (div_le_div_of_nonneg_right (add_le_add_left (h d hm) Δ) (hd d hm).le).trans
      (div_le_div_of_nonneg_left (add_nonneg hΔ hN) ha hm.1)
  refine ⟨intervalIntegrable_of_measurable_bound (K := (Δ+N)/a) hab (by fun_prop) ?_,
    intervalIntegrable_of_measurable_bound (K := ((Δ+N)/a)^2) hab (by fun_prop) ?_,
    intervalIntegrable_of_measurable_bound (K := (Δ+N)/a^2) hab (by fun_prop) ?_,
    intervalIntegrable_of_measurable_bound (K := N/a) hab (by fun_prop) ?_⟩
  · intro d hm
    rw [abs_of_nonneg (div_nonneg (hn d) (hd d hm).le)]
    exact hdiv d hm
  · intro d hm
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (div_nonneg (hn d) (hd d hm).le) (hdiv d hm) 2
  · intro d hm
    rw [← div_eq_mul_inv, abs_of_nonneg (div_nonneg (hn d) (sq_nonneg d))]
    exact (div_le_div_of_nonneg_right (add_le_add_left (h d hm) Δ) (sq_nonneg d)).trans
      (div_le_div_of_nonneg_left (add_nonneg hΔ hN) (by positivity)
        (pow_le_pow_left₀ ha.le hm.1 2))
  · intro d hm
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (hd d hm).le)]
    exact (div_le_div_of_nonneg_right (h d hm) (hd d hm).le).trans
      (div_le_div_of_nonneg_left hN ha hm.1)

/-- Apply the manuscript scale inequalities to the buffered chart theorem.
This gives a uniform finite-scale replacement budget for either side. -/
theorem compact_buffered_chart_bound
    (y : ℝ) {b D s Δ δ E C B K A L : ℝ}
    {gFit gTrue J : ℝ × ℝ → ℝ} {e f φFit φ k : ℝ → ℝ}
    (hs : 0 < s) (hsb : 8*s ≤ b) (hbD : b ≤ D) (hD : D ≤ 1)
    (hΔ : 0 ≤ Δ) (hδ : 0 ≤ δ) (hΔδ : Δ ≤ 2*δ) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hscale : Δ*L^6 ≤ s) (hlog : Real.log (1/s) ≤ L)
    (hroot : 1 ≤ L^6*Real.sqrt b) (houter : 16*δ^2/b ≤ Δ)
    (hwide : s ≤ b*Real.sqrt b)
    (hf : Measurable f) (he : Measurable e) (hJm : Measurable J)
    (hφFitm : Measurable φFit) (hφm : Measurable φ) (hkm : Measurable k)
    (hgFm : Measurable gFit) (hgTm : Measurable gTrue)
    (hkcap : ∀ d ∈ Ioc (8*s) D, |k d| ≤ C)
    (hinner : ∀ d ∈ Icc (8*s) b, |f d| ≤ Δ)
    (houterFit : ∀ d ∈ Icc b D, |f d| ≤ 2*δ)
    (hLp : MemLp f 2 (volume.restrict (Ioc b D)))
    (hNorm : Real.sqrt (∫ d in b..D, (f d)^2) ≤ E) :
    let W := Icc (y-3*s) (y+3*s)
    let R := (volume.restrict W).prod (volume.restrict (Ioc (8*s) D))
    (∀ᵐ p ∂ R, |J p| ≤ C ∧ |e p.1| ≤ Δ ∧ |φFit p.1 - φ p.1| ≤ K * (Δ / s) ∧
      |φ p.1| ≤ B ∧ p.2/2 ≤ gFit p ∧ p.2/2 ≤ gTrue p ∧
      |gFit p-gTrue p| ≤ Δ+|f p.2| ∧
      |J p/gTrue p-k p.2/p.2| ≤ A*s*(p.2^2)⁻¹) →
    |((∫ t in W, ∫ d in Ioc (8*s) D, J (t,d)*(e t-f d)*(φFit t/gFit (t,d))) -
      (∫ t in W, ∫ d in Ioc (8*s) D, (k d/d)*(e t-f d)*φ t))/s| ≤
      6*(C*(6*K+4*B*(1/2+1))+(5/4:ℝ)*A*B)*(Δ+E) := by
  dsimp only
  intro hpoint
  let W := Icc (y-3*s) (y+3*s)
  have ha : 0 < 8*s := by positivity
  have hb := ha.trans_le hsb
  have hW : volume.real W ≤ 6*s := by
    have heq : y+3*s-(y-3*s) = 6*s := by ring
    simp [W,Measure.real,Real.volume_Icc,heq,ENNReal.toReal_ofReal (show 0 ≤ 6*s by positivity)]
  obtain ⟨hlin₁,hquad₁,hker₁,_⟩ := radial_integrability ha hsb hf hΔ hΔ hinner
  obtain ⟨hlin₂,hquad₂,hker₂,hL1⟩ := radial_integrability hb hbD hf hΔ
    (by positivity : 0 ≤ 2*δ) houterFit
  let R := (volume.restrict W).prod (volume.restrict (Ioc (8*s) D))
  have hd : ∀ᵐ p : ℝ × ℝ ∂ R, p.2 ∈ Ioc (8*s) D := by
    dsimp [R]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)).mono fun _ h => h.2
  have hterm {j g : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
      (hjm : Measurable j) (hgm : Measurable g) (hqm : Measurable q)
      (hj : ∀ᵐ p ∂ R, |j p| ≤ C)
      (hg : ∀ᵐ p ∂ R, 4*s ≤ g p)
      (hq : ∀ᵐ p ∂ R, |q p.1| ≤ B + K*(Δ/s)) :
      Integrable (fun p => j p*(e p.1-f p.2)*(q p.1/g p)) R := by
    refine (integrable_const (C*(Δ+2*δ)*((B+K*(Δ/s))/(4*s)))).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [hd, hpoint, hj, hg, hq] with p hp hP hJ hG hQ
    have hpF : |f p.2| ≤ 2*δ := by
      by_cases h : p.2 ≤ b
      · exact (hinner _ ⟨hp.1.le,h⟩).trans hΔδ
      · exact houterFit _ ⟨le_of_not_ge h,hp.2⟩
    have hgap := (show 0 < 4*s by positivity).trans_le hG
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hgap]
    exact mul_le_mul (mul_le_mul hJ ((abs_sub _ _).trans (add_le_add hP.2.1 hpF))
      (abs_nonneg _) hC) ((div_le_div_of_nonneg_right hQ hgap.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hG))
      (by positivity) (by positivity)
  have hiFit := hterm hJm hgFm hφFitm (hpoint.mono fun _ h => h.1)
    ((hd.and hpoint).mono fun _ h => by linarith only [h.1.1,h.2.2.2.2.2.1])
    (hpoint.mono fun p h => by
      calc
        _ = |(φFit p.1-φ p.1)+φ p.1| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [h.2.2.1,h.2.2.2.1]))
  have hiTrue := hterm hJm hgTm hφm (hpoint.mono fun _ h => h.1)
    ((hd.and hpoint).mono fun _ h => by linarith only [h.1.1,h.2.2.2.2.2.2.1])
    (hpoint.mono fun _ h => h.2.2.2.1.trans (le_add_of_nonneg_right (by positivity)))
  have hiFrozen : Integrable (fun p => (k p.2/p.2)*(e p.1-f p.2)*φ p.1) R := by
    have hi := hterm (hkm.comp measurable_snd) measurable_snd hφm
      (hd.mono fun _ h => hkcap _ h) (hd.mono fun _ h => by linarith only [h.1,hs])
      (hpoint.mono fun _ h => h.2.2.2.1.trans (le_add_of_nonneg_right (by positivity)))
    convert hi using 1
    ext p
    simp only [Function.comp_apply]
    ring
  have h := buffered_chart_error W hs hsb hbD hΔ hE hC hB hK hA hwide hW
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne hinner houterFit hLp hNorm
    hlin₁ hlin₂ hquad₁ hquad₂ hker₁ hker₂ hL1 hpoint hiFit hiTrue hiFrozen
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := chart_scale_checks hs hsb hbD hD hL hΔ hδ hΔδ
    hscale hlog hroot houter
  rw [integral_prod _ hiFit, integral_prod _ hiFrozen] at h
  exact h.trans (buffered_chart_rate hs hΔ hE hC hB hK hA zero_le_one h₀ h₁ h₂ h₃
    (by simpa only [one_mul] using h₄))

#print axioms intervalIntegrable_of_measurable_bound
#print axioms radial_integrability
#print axioms compact_buffered_chart_bound

end GW.LEANANN3
