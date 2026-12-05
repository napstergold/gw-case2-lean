import GW.LEANG3.JointException
import GW.LEANEMP2.BernsteinShell
import GW.LEANEMP2.Rectangles

/-! The preliminary likelihood and marked rectangle exceptions. -/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace GW.LEANG3

/-- The midpoint log score is one quarter of a pointwise upper bound on
the log likelihood ratio. The argument is the squared AM–GM inequality. -/
theorem log_ratio_le_midpoint {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log (q / p) ≤ 4 * Real.log (Real.sqrt ((q + p) / 2) / Real.sqrt p) := by
  let m := (q + p) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hratio : 0 < Real.sqrt m / Real.sqrt p := div_pos (Real.sqrt_pos.2 hm) (Real.sqrt_pos.2 hp)
  have hsquare : (Real.sqrt m / Real.sqrt p)^2 = m / p := by
    rw [div_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hp.le]
  have hle : q / p ≤ (Real.sqrt m / Real.sqrt p)^4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsquare, div_pow]
    apply (div_le_div_iff₀ hp (sq_pos_of_pos hp)).2
    dsimp [m]
    nlinarith [mul_nonneg hp.le (sq_nonneg (q - p))]
  simpa [m, Real.log_pow] using Real.log_le_log (div_pos hq hp) hle

/-- LEANEMP2's outer tail gives one measurable exception even for an
uncountable fit fiber. A likelihood-superlevel fit belongs to the
midpoint-score deviation by the preceding pointwise inequality. -/
theorem superlevel_exception {X Ω Fit : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {n : ℕ} {sample : Fin n → Ω → X} (fits : Ω → Set Fit)
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (p₀ : X → ℝ) (p : Fit → X → ℝ)
    (hsample : ∀ ω F, F ∈ fits ω →
      (∀ i, 0 < p₀ (sample i ω) ∧ 0 < p F (sample i ω)) ∧
        0 ≤ ∑ i, Real.log (p F (sample i ω) / p₀ (sample i ω)))
    (distance : Fit → ℝ) (entropy : ℝ → ℝ) (c b C A η : ℝ)
    (hc : 3 ≤ c) (hb : 0 < b) (hC : 0 ≤ C) (hA : 4*c ≤ A) (hη : 0 < η)
    (hsmall : 45*c*Real.sqrt (11*η) + 8*η ≤ 1/4)
    (hlarge : 1 ≤ η * ((n : ℝ)*b^2))
    (hbase : C/(c*b)*Real.sqrt (Real.log (A/(c*b))) ≤ η * (n*b^2))
    (hEntropy : ∀ u, 0 < u → u ≤ 2*c →
      0 ≤ entropy u ∧ entropy u ≤ C/u * Real.sqrt (Real.log (A/u)))
    (hdist : ∀ F, 0 ≤ distance F ∧ distance F ≤ 2) :
    let g F x := Real.log (Real.sqrt ((p F x + p₀ x) / 2) / Real.sqrt (p₀ x))
    (∀ F, (∫ x, g F x ∂P) ≤ -(distance F)^2/2) →
    (∀ F, Measurable (g F) ∧ Integrable (g F) P ∧
      GW.LEANPRE.bernsteinSq P (g F) ≤ ENNReal.ofReal (2*(distance F)^2)) →
    GW.LEANPRE.entropyMajorant P g entropy →
    Except Q (ENNReal.ofReal (6*Real.exp (-(η*(n*b^2)))))
      (fun ω => ∀ F ∈ fits ω, distance F ≤ b) := by
  dsimp only
  intro hmean hball hent
  apply Except.of_outer
  refine (measure_mono ?_).trans (GW.LEANEMP2.midpoint_superlevel_outer hs hind hlaw hn
    _ distance entropy c b C A η hc hb hC hA hη hsmall hlarge hbase hEntropy
    hdist hmean hball hent)
  intro ω hω
  change ¬ ∀ F ∈ fits ω, distance F ≤ b at hω
  push_neg at hω
  obtain ⟨F, hF, hbF⟩ := hω
  obtain ⟨hpos, hlik⟩ := hsample ω F hF
  refine ⟨F, hbF, ?_⟩
  have hs := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ univ) =>
    log_ratio_le_midpoint (hpos i).1 (hpos i).2
  rw [← Finset.mul_sum] at hs
  linarith

/-- Measurable version of the simultaneous marked-rectangle estimate. -/
theorem rectangle_exception {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {marks n : ℕ} {P : Measure (Fin marks × (ℝ × ℝ))} [IsProbabilityMeasure P]
    {sample : Fin n → Ω → Fin marks × (ℝ × ℝ)}
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (C : ℝ) (hC : 0 ≤ C) (hlarge : 8*C ≤ (n:ℝ)^3)
    (hx : ∀ (tag : Fin marks) (a b : ℝ), a ≤ b →
      P.real ({tag} ×ˢ (Set.Icc a b ×ˢ (Set.univ : Set ℝ))) ≤ C*(b-a))
    (hy : ∀ (tag : Fin marks) (a b : ℝ), a ≤ b →
      P.real ({tag} ×ˢ ((Set.univ : Set ℝ) ×ˢ Set.Icc a b)) ≤ C*(b-a)) :
    let u := 20*Real.log ((n:ℝ)+1)
    Except Q (ENNReal.ofReal (4*marks/((n:ℝ)+1)^4))
      (fun ω => ∀ R : GW.LEANEMP2.TaggedRectangle marks,
        |(∑ i, R.event.indicator (fun _ => (1:ℝ)) (sample i ω)) - n*P.real R.event| ≤
          2*Real.sqrt (n*P.real R.event*u) + 5*u) := by
  dsimp only
  apply Except.of_outer
  refine (measure_mono ?_).trans (GW.LEANEMP2.marked_rectangle_count
    hs hind hlaw hn C hC hlarge hx hy)
  intro ω hω
  simpa only [Set.mem_setOf_eq, not_forall, not_le] using hω

/-- At the manuscript's preliminary radius, the peeling budget vanishes
with sample size for every fixed positive shell exponent and multiplier. -/
theorem preliminary_budget_tendsto {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      let b := B * (n : ℝ) ^ (-(1/3) : ℝ) * (Real.log n) ^ (1/6 : ℝ)
      ENNReal.ofReal (6 * Real.exp (-(η * (n * b^2))))) atTop (𝓝 0) := by
  let b (n : ℕ) := B * (n : ℝ) ^ (-(1/3) : ℝ) * (Real.log n) ^ (1/6 : ℝ)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp hcast
  have harg : Tendsto (fun n : ℕ => -(η * (n * (b n)^2))) atTop atBot := by
    refine tendsto_atBot.2 fun a => ?_
    have hcut : 0 < η * B^2 := by positivity
    filter_upwards [tendsto_atTop.1 hcast (Real.exp 1),
      tendsto_atTop.1 hp (max 1 (-a) / (η * B^2))] with n hn hlarge
    have hlower : max 1 (-a) ≤ η * B^2 * (n : ℝ) ^ (1/3 : ℝ) := by
      rw [mul_comm (η * B^2)]
      exact (div_le_iff₀ hcut).1 hlarge
    have hsize := (le_max_left 1 (-a)).trans hlower
    have hscale := GW.LEANEMP2.midpoint_scale_conditions hn hB
      (c := 1) (C := 0) (A := B) (ε := η) (by norm_num) le_rfl hB hη
      (by simp) (by positivity) hsize
    have hbound : η * B^2 * (n : ℝ) ^ (1/3 : ℝ) ≤ η * (n * (b n)^2) := by
      have h := mul_le_mul_of_nonneg_left hscale.2.2.2 hη.le
      simpa only [b, mul_assoc] using h
    have h := (le_max_right 1 (-a)).trans (hlower.trans hbound)
    linarith
  have hc : Tendsto (fun _ : ℕ => (6 : ℝ)) atTop (𝓝 6) := tendsto_const_nhds
  simpa only [b, Function.comp_apply, mul_zero, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (hc.mul (Real.tendsto_exp_atBot.comp harg))

#print axioms log_ratio_le_midpoint
#print axioms superlevel_exception
#print axioms rectangle_exception
#print axioms preliminary_budget_tendsto

end GW.LEANG3
