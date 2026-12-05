import GW.LEANINT4.Main

/-! Signed means of the retained oracle scores. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANJ1

open LEANG1 LEANH2 LEANI1

noncomputable section

/-- Integrating a uniformly accurate score density gives the quadratic increment
on any fixed cell, with its original half-open endpoints. -/
theorem quadratic_of_uniform_density {s t z σ : ℝ} (hst : s ≤ t)
    {g : ℕ → ℝ → ℝ} {m : ℕ → ℝ}
    (hm : ∀ᶠ n in atTop, m n = ∫ u in s..t, g n u)
    (hi : ∀ᶠ n in atTop, IntervalIntegrable (g n) volume s t)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ u ∈ Ioc s t, |g n u - σ * (u - z)| ≤ ε) :
    Tendsto m atTop (𝓝 (σ / 2 * ((t - z) ^ 2 - (s - z) ^ 2))) := by
  have heq := LEANG4.oracle_quadratic_drift (-s) t z σ
  rw [neg_neg] at heq
  rw [← heq]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (t - s + 1)
  have hlen : 0 ≤ t - s := sub_nonneg.mpr hst
  have hδ : 0 < δ := div_pos hε (by linarith)
  apply eventually_atTop.mp
  filter_upwards [hm, hi, h δ hδ] with n hmn hin hn
  have hlin : IntervalIntegrable (fun u : ℝ => σ * (u - z)) volume s t :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => g n u - σ * (u - z)) (a := s) (b := t) (C := δ) (fun u hu => by
      rw [uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact hn u hu)
  rw [intervalIntegral.integral_sub hin hlin, Real.norm_eq_abs, abs_of_nonneg hlen] at hb
  rw [Real.dist_eq, hmn]
  exact hb.trans_lt (by dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)

/-- A continuous-at-diagonal density may be bounded by an arbitrarily small
constant plus a fixed multiple of partner distance, uniformly in the local visit. -/
theorem density_near_diagonal {J : ℝ × ℝ → ℝ} {y K : ℝ}
    (hJ : ContinuousAt J (y, y))
    (hK : ∀ p, |J p| ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ u d, |u - y| < δ → 0 ≤ d →
      |J (u, y + d) - J (y, y)| ≤ ε + C * d ∧
      |J (y - d, u) - J (y, y)| ≤ ε + C * d := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hJ ε hε
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (y,y))
  let C := (K + |J (y, y)|) / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro u d hu hd
  have aux (p : ℝ × ℝ) (hp' : dist p (y,y) < δ ∨ δ ≤ d) :
      |J p - J (y,y)| ≤ ε + C * d := by
    rcases hp' with hh | hh
    · have hnear := hcont hh
      rw [Real.dist_eq] at hnear
      linarith [mul_nonneg hC hd]
    · calc
        _ ≤ K + |J (y,y)| := (abs_sub _ _).trans (add_le_add_right (hK p) _)
        _ = C * δ := by dsimp [C]; field_simp
        _ ≤ ε + C * d := by linarith [mul_le_mul_of_nonneg_left hh hC]
  constructor <;> apply aux _
  · by_cases h : d < δ
    · left
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hd]
      exact ⟨hu, h⟩
    · exact Or.inr (le_of_not_gt h)
  · by_cases h : d < δ
    · left
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        show y - d - y = -d by ring, abs_neg, abs_of_nonneg hd]
      exact ⟨h, hu⟩
    · exact Or.inr (le_of_not_gt h)

/-- A reciprocal secant with signed offset retains a single logarithmic
coefficient. The error estimate accommodates mere continuity of the density. -/
theorem partner_log_error {c B a M j ε C : ℝ} {k : ℝ → ℝ}
    (hc : 0 < c) (hB : c ≤ B) (ha : |a| ≤ c / 2) (hM : 0 ≤ M)
    (hk : ∀ d ∈ Icc c B, |k d| ≤ M)
    (hnear : ∀ d ∈ Icc c B, |k d - j| ≤ ε + C * d)
    (hi : IntervalIntegrable (fun d => k d / (d + a)) volume c B) :
    |(∫ d in c..B, k d / (d + a)) - j * Real.log (B / c)| ≤
      C * (B - c) + (ε + 2 * M * (|a| / c)) * Real.log (B / c) := by
  apply LEANG4.log_information_error hc hB hi
  intro d hd
  have hd₀ := hc.trans_le hd.1
  have hh := abs_le.mp ha
  have hda : 0 < d + a := by linarith [hd.1, hh.1]
  have hhalf : d / 2 ≤ d + a := by linarith [hd.1, hh.1]
  have hdiff : |(d + a)⁻¹ - d⁻¹| ≤ (2 * (|a| / c)) * d⁻¹ := by
    rw [show (d + a)⁻¹ - d⁻¹ = -a / ((d + a) * d) by
      field_simp [hda.ne', hd₀.ne'], abs_div, abs_neg,
      abs_of_pos (mul_pos hda hd₀), ← div_div]
    apply div_le_div_of_nonneg_right _ hd₀.le
    rw [show 2 * (|a| / c) = |a| / (c / 2) by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith [hd.1, hh.1])
  rw [show k d / (d + a) - j * d⁻¹ =
    k d * ((d + a)⁻¹ - d⁻¹) + (k d - j) * d⁻¹ by simp only [div_eq_mul_inv]; ring]
  calc
    _ ≤ |k d * ((d + a)⁻¹ - d⁻¹)| + |(k d - j) * d⁻¹| := abs_add_le _ _
    _ ≤ M * ((2 * (|a| / c)) * d⁻¹) + (ε + C * d) * d⁻¹ := by
      simp only [abs_mul, abs_of_pos (inv_pos.mpr hd₀)]
      exact add_le_add (mul_le_mul (hk d hd) hdiff (abs_nonneg _) hM)
        (mul_le_mul_of_nonneg_right (hnear d hd) (inv_nonneg.mpr hd₀.le))
    _ = _ := by field_simp [hd₀.ne']; ring

private theorem bounded_integrable {a b M : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ x ∈ Ioc a b, |g x| ≤ M) : IntegrableOn g (Ioc a b) := by
  apply Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using h x hx

private abbrev visits := orderedTriangle 0 1

private def pairWeight (J : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  visits.indicator (fun p => (Real.toNNReal (J p) : ℝ))

private theorem weight_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) :
    Measurable (pairWeight J) :=
  hJ.real_toNNReal.coe_nnreal_real.indicator ((measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd)))

private theorem weight_bound {J : ℝ × ℝ → ℝ} {K : ℝ}
    (hK : ∀ p ∈ visits, |J p| ≤ K) (p : ℝ × ℝ) : |pairWeight J p| ≤ K := by
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (1/4, 3/4) (by
    norm_num [visits, orderedTriangle, mem_Ioo]))
  by_cases hp : p ∈ visits
  · rw [pairWeight, indicator_of_mem hp, abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
    exact max_le ((le_abs_self _).trans (hK p hp)) hK₀
  · simpa [pairWeight, indicator_of_not_mem hp] using hK₀

private def leftScore (J : ℝ × ℝ → ℝ) (y c r w u v : ℝ) :=
  pairWeight J (u,v) * lowerKernel id y c r w (u,v)

private def rightScore (J : ℝ × ℝ → ℝ) (y c r w u v : ℝ) :=
  pairWeight J (v,u) * upperKernel id y c r w (v,u)

/-- Signed score density after the partner visit is integrated out. -/
def signedDensity (J : ℝ × ℝ → ℝ) (y c r w u : ℝ) : ℝ :=
  (∫ v in Ioo (0 : ℝ) 1, leftScore J y c r w u v) +
  (∫ v in Ioo (0 : ℝ) 1, rightScore J y c r w u v)

private theorem score_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (y c r w : ℝ) :
    Measurable (fun p : ℝ × ℝ => leftScore J y c r w p.1 p.2) ∧
    Measurable (fun p : ℝ × ℝ => rightScore J y c r w p.1 p.2) := by
  constructor
  · unfold leftScore lowerKernel
    simp only [id_eq]
    exact (weight_measurable hJ).mul ((measurable_fst.mul measurable_const).add
      (((measurable_snd.sub measurable_fst).mul
        (measurable_const.div (measurable_const.sub measurable_snd))).ite
        (measurableSet_le measurable_const measurable_snd) measurable_const))
  · unfold rightScore upperKernel
    simp only [id_eq]
    exact ((weight_measurable hJ).comp measurable_swap).mul
      (((measurable_const.sub measurable_fst).mul measurable_const).add
        (((measurable_fst.sub measurable_snd).mul
          (measurable_const.div (measurable_const.sub measurable_snd))).ite
          (measurableSet_le measurable_snd measurable_const) measurable_const))

private theorem score_bound {J : ℝ × ℝ → ℝ} {K y c r w : ℝ}
    (hK : ∀ p ∈ visits, |J p| ≤ K) (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) (u v : ℝ) :
    |leftScore J y c r w u v| ≤ K * (4 * r / c) ∧
    |rightScore J y c r w u v| ≤ K * (4 * r / c) := by
  have hK₀ := (abs_nonneg _).trans (weight_bound hK (u,v))
  have hB : 0 ≤ 2 * r / c := by positivity
  have hmul {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : |x| ≤ 2 * r / c) :
      |a * x| ≤ 2 * r / c := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul ha' hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hm (x : ℝ) (hx : c ≤ |x - y|) : |r / (w - x)| ≤ 2 * r / c :=
    LEANG4.scaled_score_le hr hc hx hw
  constructor
  · by_cases hp : (u,v) ∈ visits
    · have htail := hmul hp.1.1.le hp.1.2.le (by
        simpa using hm 0 (le_abs.mpr (Or.inr (by linarith))))
      have hmid : |(if y + c ≤ v then (v - u) * (r / (w - v)) else 0)| ≤ 2 * r / c := by
        split
        · rename_i hv
          exact hmul (by linarith [hp.2.2]) (by linarith [hp.1.1, hp.2.1.2])
            (hm v (le_abs.mpr (Or.inl (by linarith))))
        · simpa using hB
      rw [leftScore, abs_mul]
      apply mul_le_mul (weight_bound hK _) _ (abs_nonneg _) hK₀
      exact (abs_add_le _ _).trans ((add_le_add htail hmid).trans_eq (by ring))
    · simp [leftScore, pairWeight, indicator_of_not_mem hp, mul_nonneg hK₀ (by positivity : 0 ≤ 4 * r / c)]
  · by_cases hp : (v,u) ∈ visits
    · have htail := hmul (sub_nonneg.mpr hp.2.1.2.le) (by linarith [hp.2.1.1])
        (hm 1 (le_abs.mpr (Or.inl h1)))
      have hmid : |(if v ≤ y - c then (u - v) * (r / (w - v)) else 0)| ≤ 2 * r / c := by
        split
        · rename_i hv
          exact hmul (by linarith [hp.2.2]) (by linarith [hp.1.1, hp.2.1.2])
            (hm v (le_abs.mpr (Or.inr (by linarith))))
        · simpa using hB
      rw [rightScore, abs_mul]
      apply mul_le_mul (weight_bound hK _) _ (abs_nonneg _) hK₀
      exact (abs_add_le _ _).trans ((add_le_add htail hmid).trans_eq (by ring))
    · simp [rightScore, pairWeight, indicator_of_not_mem hp, mul_nonneg hK₀ (by positivity : 0 ≤ 4 * r / c)]

private theorem integrated_scores {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c r w a b : ℝ} (hK : ∀ p ∈ visits, |J p| ≤ K)
    (hr : 0 ≤ r) (hc : 0 < c) (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) :
    IntegrableOn (fun u => ∫ v in Ioo (0 : ℝ) 1, leftScore J y c r w u v) (Ioc a b) ∧
    IntegrableOn (fun u => ∫ v in Ioo (0 : ℝ) 1, rightScore J y c r w u v) (Ioc a b) := by
  have hm := score_measurable hJ y c r w
  constructor
  · apply bounded_integrable (M := K * (4 * r / c)) hm.1.stronglyMeasurable.integral_prod_right'.measurable
    intro u _
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1) measure_Ioo_lt_top
      (f := leftScore J y c r w u) (C := K * (4 * r / c)) (fun v _ => by
        rw [Real.norm_eq_abs]; exact (score_bound hK hr hc hw h0 h1 u v).1)
    simpa [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo] using h
  · apply bounded_integrable (M := K * (4 * r / c)) hm.2.stronglyMeasurable.integral_prod_right'.measurable
    intro u _
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1) measure_Ioo_lt_top
      (f := rightScore J y c r w u) (C := K * (4 * r / c)) (fun v _ => by
        rw [Real.norm_eq_abs]; exact (score_bound hK hr hc hw h0 h1 u v).2)
    simpa [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo] using h

/-- The observation mean is the integral of one signed density over the visit cell. -/
theorem signed_cell_integral (μ : Measure (LEANMIX.Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y c r w a b : ℝ} (hK : ∀ p ∈ visits, |J p| ≤ K)
    (hr : 0 ≤ r) (hc : 0 < c) (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    (hb : b < y + c) (hab : a ≤ b) (hinside : Ioc a b ⊆ Ioo (0 : ℝ) 1) :
    (∫ o : Observation, retained y c r w a b (visitPair o.1) o.2 ∂observationLaw μ id) =
      ∫ u in a..b, signedDensity J y c r w u := by
  have hf := integral_retained_fubini μ hJ hμ hK hr hc hw h0 h1 hb hinside
    (H := id) measurable_id rfl (B := 2 * r / c) (fun _ h => h)
  rw [intervalIntegral.integral_of_le hab]
  unfold signedDensity
  obtain ⟨hl, hu⟩ := integrated_scores hJ hK hr hc hw h0 h1 (a := a) (b := b)
  rw [integral_add hl hu]
  simpa only [leftScore, rightScore, pairWeight, indicator_mul_left] using hf

private theorem bounded_partner {M : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ v ∈ Ioo (0 : ℝ) 1, |g v| ≤ M) : IntegrableOn g (Ioo (0 : ℝ) 1) := by
  apply Measure.integrableOn_of_bounded (M := M) measure_Ioo_lt_top.ne hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa [Real.norm_eq_abs] using h x hx

private def leftSecant (J : ℝ × ℝ → ℝ) (y c w u v : ℝ) : ℝ :=
  pairWeight J (u,v) * (1 / w + if y + c ≤ v then 1 / (v - w) else 0)

private def rightSecant (J : ℝ × ℝ → ℝ) (y c w u v : ℝ) : ℝ :=
  pairWeight J (v,u) * (1 / (1 - w) + if v ≤ y - c then 1 / (w - v) else 0)

/-- Integrated reciprocal secants of the conditional mean. -/
def information (J : ℝ × ℝ → ℝ) (y c w u : ℝ) : ℝ :=
  (∫ v in Ioo (0 : ℝ) 1, leftSecant J y c w u v) +
  (∫ v in Ioo (0 : ℝ) 1, rightSecant J y c w u v)

private theorem secants_integrable {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c w u : ℝ} (hK : ∀ p ∈ visits, |J p| ≤ K) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) :
    IntegrableOn (leftSecant J y c w u) (Ioo (0 : ℝ) 1) ∧
    IntegrableOn (rightSecant J y c w u) (Ioo (0 : ℝ) 1) := by
  have hK0 := (abs_nonneg _).trans (weight_bound hK (u,u))
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  have hb {x : ℝ} (hx : c / 2 ≤ x) : |1 / x| ≤ 2 / c := by
    have hx₀ : 0 < x := by linarith
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / x), show 2 / c = 1 / (c / 2) by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hx
  constructor
  · apply bounded_partner (M := K * (4 / c))
    · exact ((weight_measurable hJ).comp (measurable_const.prodMk measurable_id)).mul
        (measurable_const.add ((measurable_const.div (measurable_id.sub measurable_const)).ite
          (measurableSet_le measurable_const measurable_id) measurable_const))
    · intro v _
      have hm : |if y + c ≤ v then 1 / (v - w) else 0| ≤ 2 / c := by
        split
        · apply hb; linarith
        · rw [abs_zero]; positivity
      rw [leftSecant, abs_mul]
      exact mul_le_mul (weight_bound hK _) ((abs_add_le _ _).trans
        ((add_le_add (hb (x := w) (by linarith)) hm).trans_eq (by ring))) (abs_nonneg _) hK0
  · apply bounded_partner (M := K * (4 / c))
    · exact ((weight_measurable hJ).comp (measurable_id.prodMk measurable_const)).mul
        (measurable_const.add ((measurable_const.div (measurable_const.sub measurable_id)).ite
          (measurableSet_le measurable_id measurable_const) measurable_const))
    · intro v _
      have hm : |if v ≤ y - c then 1 / (w - v) else 0| ≤ 2 / c := by
        split
        · apply hb; linarith
        · rw [abs_zero]; positivity
      rw [rightSecant, abs_mul]
      exact mul_le_mul (weight_bound hK _) ((abs_add_le _ _).trans
        ((add_le_add (hb (x := 1 - w) (by linarith)) hm).trans_eq (by ring))) (abs_nonneg _) hK0

/-- The exact signed mean is the true-level cutoff bias plus the displacement
times the integrated reciprocal secants. -/
theorem signed_density_eq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c r w u : ℝ} (hK : ∀ p ∈ visits, |J p| ≤ K) (hr : 0 ≤ r)
    (hc : 0 < c) (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    (hu : |u - y| ≤ c / 2) :
    signedDensity J y c r w u =
      signedDensity J y c r u u + r * (u - w) * information J y c w u := by
  have hm := score_measurable hJ y c r u
  have il : IntegrableOn (leftScore J y c r u u) (Ioo (0 : ℝ) 1) :=
    bounded_partner (hm.1.comp (measurable_const.prodMk measurable_id))
      (fun v _ => (score_bound hK hr hc hu h0 h1 u v).1)
  have ir : IntegrableOn (rightScore J y c r u u) (Ioo (0 : ℝ) 1) :=
    bounded_partner (hm.2.comp (measurable_const.prodMk measurable_id))
      (fun v _ => (score_bound hK hr hc hu h0 h1 u v).2)
  obtain ⟨isl, isr⟩ := secants_integrable hJ hK hc hw h0 h1 (u := u)
  have el (v : ℝ) : leftScore J y c r w u v =
      leftScore J y c r u u v + r * (u - w) * leftSecant J y c w u v := by
    by_cases hp : (u,v) ∈ visits
    · have h := (retained_mean_secants (r := r) hp hc hw h0 h1).1
      unfold leftScore leftSecant
      rw [show lowerKernel id y c r w (u,v) = _ from eq_add_of_sub_eq h]
      ring
    · simp [leftScore, leftSecant, pairWeight, indicator_of_not_mem hp]
  have er (v : ℝ) : rightScore J y c r w u v =
      rightScore J y c r u u v + r * (u - w) * rightSecant J y c w u v := by
    by_cases hp : (v,u) ∈ visits
    · have h := (retained_mean_secants (r := r) hp hc hw h0 h1).2
      unfold rightScore rightSecant
      rw [show upperKernel id y c r w (v,u) = _ from eq_add_of_sub_eq h]
      ring
    · simp [rightScore, rightSecant, pairWeight, indicator_of_not_mem hp]
  unfold signedDensity information
  simp_rw [el, er, integral_add il (isl.const_mul _), integral_add ir (isr.const_mul _),
    integral_const_mul]
  ring

private theorem signed_density_bias {J : ℝ × ℝ → ℝ} {K y c r u : ℝ}
    (hK : ∀ p ∈ visits, |J p| ≤ K) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hu : u ∈ Ioo (y - c) (y + c)) :
    |signedDensity J y c r u u| ≤ 4 * K * r * c := by
  simpa only [signedDensity, leftScore, rightScore, pairWeight, indicator_mul_left] using
    true_level_density_bias hK hr hc hu

/-- Uniform convergence of the reciprocal secants discharges the exact
signed-cell premise of the fixed-window oracle. The true-level bias is
controlled by the actual sample cutoff. -/
theorem cell_mean_of_information (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ visits, |J p| ≤ K)
    {y α z R s t σ : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hα' : α < 1)
    (hs : -R ≤ s) (hst : s ≤ t) (ht : t ≤ R)
    (hinfo : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ Icc (-R) R,
      |information J y (cutoff α n) (LEANINT.testLevel y z n) (y + scale n * u) /
        Real.log n - σ| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ∂observationLaw μ id)
      atTop (𝓝 (σ / 2 * ((t - z) ^ 2 - (s - z) ^ 2))) := by
  let w := LEANINT.testLevel y z
  let g (n : ℕ) (u : ℝ) :=
    (n : ℝ) * scale n * signedDensity J y (cutoff α n) (scale n) (w n) (y + scale n * u)
  have hR : 0 ≤ R := by linarith
  have hK₀ := (abs_nonneg _).trans (weight_bound hK (y,y))
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have geom := eventually_cutoff_geometry (z := z) (R := R) hy hy' hα
  have scale_pos {n : ℕ} (hn : 1 < (n : ℝ)) : 0 < scale n :=
    inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)) _)
  have hdomains : ∀ᶠ n in atTop, 0 < scale n ∧ 0 < cutoff α n ∧ cutoff α n ≤ y ∧
      cutoff α n ≤ 1 - y ∧ |w n - y| ≤ cutoff α n / 2 ∧
      y + scale n * t < y + cutoff α n ∧
      Ioc (y + scale n * s) (y + scale n * t) ⊆ Ioo (0 : ℝ) 1 := by
    filter_upwards [geom, hn.eventually_gt_atTop 1] with n ⟨hc, h0, h1, hw, hRcut⟩ hnp
    rw [abs_of_nonneg hR] at hRcut
    have hr := scale_pos hnp
    have hl := mul_le_mul_of_nonneg_left hs hr.le
    have hu := mul_le_mul_of_nonneg_left ht hr.le
    refine ⟨hr, hc, h0, h1, hw, by linarith, ?_⟩
    intro u hu'
    exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  apply quadratic_of_uniform_density hst (g := g)
  · filter_upwards [hdomains] with n ⟨hr, hc, h0, h1, hw, hb, hinside⟩
    have hab := add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) y
    unfold cell
    rw [signed_cell_integral μ hJ hμ hK hr.le hc hw h0 h1 hb hab hinside]
    unfold g
    rw [intervalIntegral.integral_const_mul]
    have heq := intervalIntegral.integral_comp_mul_add
      (a := s) (b := t) (f := signedDensity J y (cutoff α n) (scale n) (w n)) hr.ne' y
    simp only [smul_eq_mul, add_comm y] at heq ⊢
    rw [heq]
    field_simp
    ring
  · filter_upwards [hdomains] with n ⟨hr, hc, h0, h1, hw, _, _⟩
    have ha := add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) y
    obtain ⟨hl, hu⟩ := integrated_scores hJ hK hr.le hc hw h0 h1
      (a := y + scale n * s) (b := y + scale n * t)
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (hl.add hu)
    have hh := (hi.comp_add_left y).comp_mul_left (scale n)
    have heq (u : ℝ) : (y + scale n * u - y) / scale n = u := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
    simpa only [Function.comp_def, heq] using hh.const_mul ((n : ℝ) * scale n)
  · intro ε hε
    let δ := ε / (2 * (R + |z| + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hβ := (tendsto_const_nhds (x := 4 * K)).mul (cutoff_bias_scale_vanish hα')
    rw [mul_zero] at hβ
    filter_upwards [geom, hn.eventually_gt_atTop 1, hinfo δ hδ,
      hβ.eventually_le_const (by positivity : 0 < ε / 2)] with n ⟨hc, h0, h1, hw, hRcut⟩ hnp hi hb u hu
    have hu' : u ∈ Icc (-R) R := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
    have hr := scale_pos hnp
    have hshift : |y + scale n * u - y| ≤ cutoff α n / 2 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu') hr.le).trans
        (by simpa [abs_of_nonneg hR] using hRcut.le)
    have hstrip : y + scale n * u ∈ Ioo (y - cutoff α n) (y + cutoff α n) := by
      obtain ⟨hl, hh⟩ := abs_le.mp hshift
      exact ⟨by linarith, by linarith⟩
    have hnorm := LEANG4.cube_root_normalization (zero_lt_one.trans hnp) (Real.log_pos hnp)
    change (n : ℝ) * scale n ^ 3 * Real.log n = 1 at hnorm
    have hflat : (n : ℝ) * scale n ^ 3 = 1 / Real.log n :=
      (eq_div_iff (Real.log_pos hnp).ne').mpr hnorm
    have heq : g n u = (n : ℝ) * scale n *
        signedDensity J y (cutoff α n) (scale n) (y + scale n * u) (y + scale n * u) +
        (u - z) * (information J y (cutoff α n) (w n) (y + scale n * u) / Real.log n) := by
      unfold g
      rw [signed_density_eq hJ hK hr.le hc hw h0 h1 hshift]
      have htest : w n = y + scale n * z := rfl
      rw [show y + scale n * u - w n = scale n * (u - z) by rw [htest]; ring]
      rw [show ∀ A B : ℝ, (n : ℝ) * scale n * (A + scale n * (scale n * (u - z)) * B) =
        (n : ℝ) * scale n * A + ((n : ℝ) * scale n ^ 3) * (u - z) * B by intros; ring, hflat]
      ring
    have hbias := signed_density_bias hK hr.le hc.le hstrip
    have hscaled : |(n : ℝ) * scale n *
        signedDensity J y (cutoff α n) (scale n) (y + scale n * u) (y + scale n * u)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * scale n)]
      apply (mul_le_mul_of_nonneg_left hbias (by positivity)).trans
      convert hb using 1
      ring
    have hlinear : |u - z| ≤ R + |z| := (abs_sub _ _).trans
      (add_le_add_right (abs_le.mpr hu') _)
    rw [heq, add_sub_assoc, mul_comm σ (u - z), ← mul_sub]
    calc
      _ ≤ ε / 2 + (R + |z|) * δ := by
        apply (abs_add_le _ _).trans
        simpa only [abs_mul] using
          add_le_add hscaled (mul_le_mul hlinear (hi u hu') (abs_nonneg _) (by positivity))
      _ ≤ ε := by
        have hmul : 2 * (R + |z| + 1) * δ = ε := by dsimp [δ]; field_simp
        nlinarith

private theorem split_secant {k f : ℝ → ℝ} {A : Set ℝ} [DecidablePred (· ∈ A)] {q K : ℝ}
    (hk : Measurable k) (hK : ∀ v, |k v| ≤ K) (hA : MeasurableSet A)
    (hi : IntegrableOn (fun v => k v * (q + if v ∈ A then f v else 0)) (Ioo (0 : ℝ) 1)) :
    (∫ v in Ioo (0 : ℝ) 1, k v * (q + if v ∈ A then f v else 0)) =
      q * (∫ v in Ioo (0 : ℝ) 1, k v) + ∫ v in A ∩ Ioo (0 : ℝ) 1, k v * f v := by
  have hki := (bounded_partner hk (fun v _ => hK v)).const_mul q
  have he (v : ℝ) : k v * (q + if v ∈ A then f v else 0) - q * k v =
      A.indicator (fun x => k x * f x) v := by
    rw [indicator_apply]
    split <;> ring
  have hai : IntegrableOn (A.indicator (fun v => k v * f v)) (Ioo (0 : ℝ) 1) := by
    have hf : (A.indicator (fun v => k v * f v)) =
        (fun v => k v * (q + if v ∈ A then f v else 0)) - (fun v => q * k v) :=
      funext fun v => (he v).symm
    rw [hf]
    exact hi.sub hki
  have hs (v : ℝ) : k v * (q + if v ∈ A then f v else 0) =
      q * k v + A.indicator (fun x => k x * f x) v := by linarith [he v]
  simp_rw [hs, integral_add hki hai, integral_const_mul, integral_indicator hA,
    Measure.restrict_restrict hA]

private theorem outer_bound {k : ℝ → ℝ} {K : ℝ} (hK : ∀ v, |k v| ≤ K) :
    |∫ v in Ioo (0 : ℝ) 1, k v| ≤ K := by
  simpa [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      measure_Ioo_lt_top (f := k) (C := K) (fun v _ => by rw [Real.norm_eq_abs]; exact hK v)

private theorem information_split {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c w u : ℝ} (hK : ∀ p ∈ visits, |J p| ≤ K)
    (hc : 0 < c) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    (hw : |w - y| ≤ c / 2) (hu : |u - y| ≤ c / 2) :
    information J y c w u =
      (1 / w * (∫ v in Ioo (0 : ℝ) 1, pairWeight J (u,v)) +
        1 / (1 - w) * (∫ v in Ioo (0 : ℝ) 1, pairWeight J (v,u))) +
      (∫ d in c.. 1 - y, (Real.toNNReal (J (u, y + d)) : ℝ) / (d + (y - w))) +
      (∫ d in c..y, (Real.toNNReal (J (y - d, u)) : ℝ) / (d + (w - y))) := by
  obtain ⟨il, ir⟩ := secants_integrable hJ hK hc hw h0 h1 (u := u)
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  have hu₀ : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hupper := split_secant (q := 1 / w) (A := Ici (y + c))
    (f := fun v => 1 / (v - w)) ((weight_measurable hJ).comp (measurable_const.prodMk measurable_id))
    (fun v => weight_bound hK (u,v)) measurableSet_Ici il
  have hlower := split_secant (q := 1 / (1 - w)) (A := Iic (y - c))
    (f := fun v => 1 / (w - v)) ((weight_measurable hJ).comp (measurable_id.prodMk measurable_const))
    (fun v => weight_bound hK (v,u)) measurableSet_Iic ir
  simp only [mem_Ici, mem_Iic, Function.comp_apply, id_eq] at hupper hlower
  have hA : Ici (y + c) ∩ Ioo (0 : ℝ) 1 = Ico (y + c) 1 := by
    ext v
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
  have hB : Iic (y - c) ∩ Ioo (0 : ℝ) 1 = Ioc 0 (y - c) := by
    ext v
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [h.2]⟩⟩
  rw [hA, integral_Ico_eq_integral_Ioo] at hupper
  rw [hB, integral_Ioc_eq_integral_Ioo] at hlower
  have eupper :
      (∫ v in Ioo (y + c) 1, pairWeight J (u,v) * (1 / (v - w))) =
      ∫ d in c.. 1 - y, (Real.toNNReal (J (u, y + d)) : ℝ) / (d + (y - w)) := by
    let f (v : ℝ) := (Real.toNNReal (J (u,v)) : ℝ) / (v - w)
    calc
      _ = ∫ v in Ioo (y + c) 1, f v := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro v hv
        have hp : (u,v) ∈ visits := ⟨hu₀, ⟨by linarith [hv.1], hv.2⟩, by linarith [hv.1]⟩
        simp [f, pairWeight, indicator_of_mem hp, div_eq_mul_inv]
      _ = ∫ v in y + c..1, f v := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      _ = ∫ d in c.. 1 - y, f (y + d) := by
        rw [intervalIntegral.integral_comp_add_left, add_sub_cancel]
      _ = _ := by
        simp only [f, show ∀ d : ℝ, y + d - w = d + (y - w) by intro; ring]
  have elower :
      (∫ v in Ioo 0 (y - c), pairWeight J (v,u) * (1 / (w - v))) =
      ∫ d in c..y, (Real.toNNReal (J (y - d, u)) : ℝ) / (d + (w - y)) := by
    let f (v : ℝ) := (Real.toNNReal (J (v,u)) : ℝ) / (w - v)
    calc
      _ = ∫ v in Ioo 0 (y - c), f v := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro v hv
        have hp : (v,u) ∈ visits := ⟨⟨hv.1, by linarith [hv.2]⟩, hu₀, by linarith [hv.2]⟩
        simp [f, pairWeight, indicator_of_mem hp, div_eq_mul_inv]
      _ = ∫ v in (0 : ℝ)..(y - c), f v := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      _ = ∫ d in c..y, f (y - d) := by
        rw [intervalIntegral.integral_comp_sub_left, sub_self]
      _ = _ := by
        simp only [f, show ∀ d : ℝ, w - (y - d) = d + (w - y) by intro; ring]
  unfold information leftSecant rightSecant
  rw [hupper, hlower, eupper, elower]
  ring

private theorem log_partner_ratio {B α : ℝ} (hB : 0 < B) :
    Tendsto (fun n : ℕ => Real.log (B / cutoff α n) / Real.log n) atTop (𝓝 (1/3)) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have h := (tendsto_const_nhds (x := Real.log B)).mul hL.inv_tendsto_atTop
  rw [mul_zero] at h
  have h' := h.add (tendsto_log_inv_cutoff α)
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [hN.eventually_gt_atTop 1] with n hn
  have hl := Real.log_pos hn
  have hc : 0 < cutoff α n :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn) hl) _))
      (Real.rpow_pos_of_pos hl _)
  simp only [Pi.inv_apply, Function.comp_apply, Real.log_div hB.ne' hc.ne', Real.log_inv]
  ring

private theorem partner_integrable {c B a K : ℝ} {k : ℝ → ℝ}
    (hk : Measurable k) (hb : ∀ d, |k d| ≤ K) (hc : 0 < c) (hB : c ≤ B)
    (ha : |a| ≤ c / 2) :
    IntervalIntegrable (fun d => k d / (d + a)) volume c B := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mpr
  apply bounded_integrable (M := K / (c / 2)) (hk.div (measurable_id.add measurable_const))
  intro d hd
  have hca : c / 2 ≤ d + a := by linarith [hd.1, (abs_le.mp ha).1]
  have hc' : 0 < c / 2 := by positivity
  rw [id_eq, abs_div, abs_of_pos (hc'.trans_le hca)]
  exact (div_le_div_of_nonneg_right (hb d) (hc'.trans_le hca).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hb d)) hc' hca)

/-- Both partner sides contribute one third of the diagonal density, uniformly
in the rescaled visit. Continuity at that diagonal point suffices. -/
theorem uniform_information {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y α z R : ℝ} (hK : ∀ p, |J p| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hR : 0 ≤ R) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ Icc (-R) R,
      |information J y (cutoff α n) (LEANINT.testLevel y z n) (y + scale n * u) /
        Real.log n - 2 * J (y,y) / 3| ≤ ε := by
  intro ε hε
  let j := J (y,y)
  let k (p : ℝ × ℝ) : ℝ := (Real.toNNReal (J p) : ℝ)
  have hkEq (p : ℝ × ℝ) : k p = max (J p) 0 := Real.coe_toNNReal' _
  have hkj : k (y,y) = j := (hkEq _).trans (max_eq_left hdiag)
  have hk : Measurable k := hJ.real_toNNReal.coe_nnreal_real
  have hkc : ContinuousAt k (y,y) := by
    simpa only [hkEq] using hcont.max continuousAt_const
  have hK₀ := (abs_nonneg _).trans (hK (y,y))
  have hkb (p : ℝ × ℝ) : |k p| ≤ K := by
    rw [hkEq, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hK p)) hK₀
  obtain ⟨δ, hδ, C, hC, hnear⟩ := density_near_diagonal hkc hkb (show 0 < ε / 8 by positivity)
  let D := 2 * K / y + 2 * K / (1 - y) + 2 * C
  let w := LEANINT.testLevel y z
  let B (n : ℕ) := Real.log ((1 - y) / cutoff α n) + Real.log (y / cutoff α n)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hscl : Tendsto scale atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp (hN.atTop_mul_atTop₀ hL)).inv_tendsto_atTop
  have hroom : Tendsto (fun n => scale n * (R + |z|)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscl.mul_const (R + |z|)
  have hsmall := ((tendsto_rpow_neg_atTop hα).comp hL).const_mul
    (2 * K * |z|)
  rw [mul_zero] at hsmall
  have hD : Tendsto (fun n : ℕ => D / Real.log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_apply] using
      (tendsto_const_nhds (x := D)).mul hL.inv_tendsto_atTop
  have hBlim : Tendsto (fun n => B n / Real.log n) atTop (𝓝 (2/3)) := by
    simpa only [B, add_div, show (1/3 : ℝ) + 1/3 = 2/3 by ring] using
      (log_partner_ratio (α := α) (sub_pos.mpr hy')).add (log_partner_ratio (α := α) hy)
  have hjlim : Tendsto (fun n => j * (B n / Real.log n)) atTop (𝓝 (2 * j / 3)) := by
    rw [show 2 * j / 3 = j * (2 / 3) by ring]
    exact hBlim.const_mul j
  have hjerr := Metric.tendsto_nhds.mp hjlim (ε/4) (by positivity)
  filter_upwards [eventually_cutoff_geometry (z := z) (R := R) hy hy' hα,
    hN.eventually_gt_atTop 1, hroom.eventually_lt_const hδ,
    hroom.eventually_le_const (by positivity : 0 < y / 2),
    hroom.eventually_le_const (by linarith : 0 < (1-y) / 2),
    hsmall.eventually_le_const (by positivity : 0 < ε/8),
    hD.eventually_le_const (by positivity : 0 < ε/4),
    hBlim.eventually_le_const (by norm_num : (2/3 : ℝ) < 1), hjerr]
    with n ⟨hc,hc0,hc1,hw,hrR⟩ hn hlocal hr0 hr1 hoff hD' hBl hj' u hu
  let c := cutoff α n
  let r := scale n
  let v := y + r * u
  let L := Real.log n
  have hL₀ : 0 < L := Real.log_pos hn
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn) hL₀) _)
  have hshift : w n - y = r * z := by change y + r * z - y = _; ring
  have habs : |w n - y| = r * |z| := by rw [hshift, abs_mul, abs_of_pos hr]
  have hroom0 : r * (R + |z|) ≤ y / 2 := hr0
  have hroom1 : r * (R + |z|) ≤ (1-y) / 2 := hr1
  have hspan : r * |z| ≤ r * (R + |z|) :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hshift0 : y / 2 ≤ w n := by
    have hh := neg_abs_le (w n-y)
    rw [habs] at hh
    linarith only [hh, hspan, hroom0]
  have hshift1 : (1-y) / 2 ≤ 1 - w n := by
    have hh := le_abs_self (w n-y)
    rw [habs] at hh
    linarith only [hh, hspan, hroom1]
  have hlocal' : |v - y| < δ := by
    dsimp [v]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hr.le).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith [abs_nonneg z] : R ≤ R + |z|) hr.le).trans_lt hlocal)
  have hvcut : |v - y| ≤ c / 2 := by
    dsimp [v]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hr.le).trans
      (by simpa [abs_of_nonneg hR] using hrR.le)
  have hwoff : |y - w n| ≤ c / 2 := by simpa only [abs_sub_comm y (w n)] using hw
  have eoff : 2 * K * (|w n - y| / c) = (2 * K * |z|) * L ^ (-α) := by
    rw [habs, show c = r * L ^ α from rfl, Real.rpow_neg hL₀.le]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hL₀ α).ne']
    ring
  have hrLog := partner_log_error (a := y - w n) (j := j) (M := K) hc hc1 hwoff hK₀
    (k := fun d => k (v, y+d)) (fun d _ => hkb _)
    (fun d hd => by rw [← hkj]; exact (hnear v d hlocal' (hc.le.trans hd.1)).1)
    (partner_integrable (hk.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (fun d => hkb (v,y+d)) hc hc1 hwoff)
  have hlLog := partner_log_error (a := w n - y) (j := j) (M := K) hc hc0 hw hK₀
    (k := fun d => k (y-d, v)) (fun d _ => hkb _)
    (fun d hd => by rw [← hkj]; exact (hnear v d hlocal' (hc.le.trans hd.1)).2)
    (partner_integrable (hk.comp ((measurable_const.sub measurable_id).prodMk measurable_const))
      (fun d => hkb (y-d,v)) hc hc0 hw)
  rw [abs_sub_comm y (w n)] at hrLog
  let tail := 1 / w n * (∫ x in Ioo (0 : ℝ) 1, pairWeight J (v,x)) +
    1 / (1 - w n) * (∫ x in Ioo (0 : ℝ) 1, pairWeight J (x,v))
  have htbound : |tail| ≤ 2*K/y + 2*K/(1-y) := by
    have aux (b b' : ℝ) {a : ℝ} (hb : 0 < b) (hb' : b/2 ≤ b') (ha : |a| ≤ K) :
        |1/b' * a| ≤ 2*K/b := by
      have hb₀ : 0 < b/2 := by positivity
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (hb₀.trans_le hb')),
        show 2*K/b = (1/(b/2))*K by ring]
      exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one hb₀ hb') ha
        (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add
      (aux y _ hy hshift0 (outer_bound (fun x => weight_bound (fun p _ => hK p) (v,x))))
      (aux (1-y) _ (sub_pos.mpr hy') hshift1
        (outer_bound (fun x => weight_bound (fun p _ => hK p) (x,v)))))
  have herr : |information J y c (w n) v - j * B n| ≤ D + (ε/8 + 2*K*(|w n-y|/c)) * B n := by
    rw [information_split hJ (fun p _ => hK p) hc hc0 hc1 hw hvcut]
    change |tail + _ + _ - _| ≤ _
    dsimp [B]
    have hadd (a b x x' : ℝ) : |tail + a + b - j * (x+x')| ≤
        |tail| + |a-j*x| + |b-j*x'| := by
      rw [show tail+a+b-j*(x+x') = (tail+(a-j*x))+(b-j*x') by ring]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    apply (hadd _ _ _ _).trans
    apply (add_le_add (add_le_add htbound hrLog) hlLog).trans
    dsimp [D, c]
    nlinarith only [mul_nonneg hC hc.le, hC]
  have herr' : |information J y c (w n) v / L - j * (B n / L)| ≤ ε/2 := by
    rw [show information J y c (w n) v / L - j * (B n / L) =
      (information J y c (w n) v - j * B n)/L by ring, abs_div, abs_of_pos hL₀]
    apply (div_le_div_of_nonneg_right herr hL₀.le).trans
    rw [add_div, mul_div_assoc, eoff]
    have hh : 0 ≤ ε/8 + (2*K*|z|) * L ^ (-α) := by positivity
    change B n / L ≤ 1 at hBl
    change D / L ≤ ε/4 at hD'
    change (2*K*|z|) * L ^ (-α) ≤ ε/8 at hoff
    have hx := mul_le_mul_of_nonneg_left hBl hh
    linarith only [hD', hx, hoff]
  rw [Real.dist_eq] at hj'
  change |information J y c (w n) v / L - 2 * j / 3| ≤ ε
  rw [show information J y c (w n) v / L - 2*j/3 =
    (information J y c (w n) v / L - j*(B n/L)) + (j*(B n/L) - 2*j/3) by ring]
  exact (abs_add_le _ _).trans (by linarith only [herr', hj', hε])

/-- The signed cell-mean obligation for the actual observation law. -/
theorem tendsto_cell_mean (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y α z R s t : ℝ} (hK : ∀ p, |J p| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hα' : α < 1)
    (hs : -R ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ∂observationLaw μ id)
      atTop (𝓝 ((2 * J (y,y) / 3) / 2 * ((t - z) ^ 2 - (s - z) ^ 2))) :=
  cell_mean_of_information μ hJ hμ (fun p _ => hK p) hy hy' hα hα' hs hst ht
    (uniform_information hJ hK hcont hdiag hy hy' hα (by linarith))

/-- The signed-cell premise of LEANINT4 for the manuscript's compact design.
Its coefficient is expressed in the original inspection and event densities. -/
theorem compact_signed_cell_mean
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    let α : ℝ := 5 / 12
    let σ₂ := 2 * (k (t₀,t₀) / f t₀ ^ 2) / 3
    ∀ (z : ℝ) (R : ℕ) (s t : ℝ), -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ∂observationLaw μ id)
        atTop (𝓝 (σ₂ / 2 * ((t - z) ^ 2 - (s - z) ^ 2))) := by
  intro y μ α σ₂ z R s t hs hst htR
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
  have hab := ht.1.trans ht.2
  obtain ⟨hc, ha, hb, hd⟩ := compact_event_cdf hab hf (fun x hx => (hpos x hx).le) ν hν
  have hder (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (cdf ν) (f x) x ∧ 0 < f x :=
    ⟨hd x hx, hpos x (Ioo_subset_Icc_self hx)⟩
  obtain ⟨Q, hQc, hQ, hQmono, hQinv, hQleft⟩ := compact_inverse hab hc ha hb hder
  have hy : y ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨u, hu, hqu⟩ := hQ.surjOn ht
    simpa only [y, ← hqu, hQinv u hu] using hu
  let T := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let F (p : ℝ × ℝ) := (Q (min p.1 p.2), Q (max p.1 p.2))
  have hF : Continuous F := (hQc.comp (continuous_fst.min continuous_snd)).prodMk
    (hQc.comp (continuous_fst.max continuous_snd))
  have hFU : MapsTo F U T := by
    intro p hp
    have hl : min p.1 p.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hp.1.1 hp.2.1, (min_le_left _ _).trans_lt hp.1.2⟩
    have hr : max p.1 p.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨hp.1.1.trans_le (le_max_left _ _), max_lt hp.1.2 hp.2.2⟩
    exact ⟨Ioo_subset_Icc_self (hQ.mapsTo hl), Ioo_subset_Icc_self (hQ.mapsTo hr),
      hQmono.monotoneOn hl hr ((min_le_left _ _).trans (le_max_left _ _))⟩
  let g (p : ℝ × ℝ) := k p / (f p.1 * f p.2)
  have hg : ContinuousOn g T :=
    hk.div ((hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
      (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2.1)))
      (fun p hp => mul_ne_zero (hpos p.1 hp.1).ne' (hpos p.2 hp.2.1).ne')
  have hT : IsCompact T := by
    have heq : T = (Icc a b ×ˢ Icc a b) ∩ {p | p.1 ≤ p.2} := by
      ext p
      simp only [T, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) continuous_snd)
  obtain ⟨K, hK⟩ := hT.bddAbove_image hg.abs
  classical
  let J := U.piecewise (g ∘ F) (fun _ => 0)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hyU : (y,y) ∈ U := ⟨hy,hy⟩
  have hJU : ContinuousOn (g ∘ F) U := hg.comp hF.continuousOn hFU
  have hJ : Measurable J := hJU.measurable_piecewise continuous_zero.continuousOn hU.measurableSet
  have hJc : ContinuousAt J (y,y) := by
    refine ((hJU _ hyU).continuousAt (hU.mem_nhds hyU)).congr ?_
    filter_upwards [hU.mem_nhds hyU] with p hp
    exact (piecewise_eq_of_mem U _ _ hp).symm
  have hbound : ∀ p, |J p| ≤ K := by
    have h₀ : 0 ≤ K := (abs_nonneg _).trans (hK (mem_image_of_mem (fun p => |g p|) (hFU hyU)))
    intro p
    by_cases hp : p ∈ U
    · rw [show J p = g (F p) from piecewise_eq_of_mem U _ _ hp]
      exact hK (mem_image_of_mem _ (hFU hp))
    · simpa [J, Set.piecewise, hp] using h₀
  have hdiag : J (y,y) = k (t₀,t₀) / f t₀ ^ 2 := by
    rw [show J (y,y) = g (F (y,y)) from piecewise_eq_of_mem U _ _ hyU]
    have h := hQleft t₀ ht
    change Q y = t₀ at h
    simp [g, F, h, pow_two]
  have hdesign : μ.map visitPair = originalDesign 0 1 J := by
    change (compactScheduleLaw a b k (cdf ν)).map visitPair = _
    rw [compactScheduleLaw_pair (k := k) (monotone_cdf ν).measurable hQ hQmono hQinv
      (fun _ _ => hQc.continuousAt) (fun _ hu => hder _ (hQ.mapsTo hu))]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    have hpu : p ∈ U := ⟨hp.1, hp.2.1⟩
    simp [J, g, F, quantileDensity, piecewise_eq_of_mem U _ _ hpu,
      min_eq_left hp.2.2.le, max_eq_right hp.2.2.le]
  have h := tendsto_cell_mean (z := z) μ hJ hdesign hbound hJc
    (by rw [hdiag]; exact div_nonneg hkpos.le (sq_nonneg _))
    hy.1 hy.2 (show 0 < α by norm_num [α])
    (show α < 1 by norm_num [α]) hs hst htR
  simpa only [hdiag, σ₂] using h

#print axioms quadratic_of_uniform_density
#print axioms density_near_diagonal
#print axioms partner_log_error
#print axioms signed_cell_integral
#print axioms signed_density_eq
#print axioms cell_mean_of_information
#print axioms uniform_information
#print axioms tendsto_cell_mean
#print axioms compact_signed_cell_mean

end
end GW.LEANJ1
