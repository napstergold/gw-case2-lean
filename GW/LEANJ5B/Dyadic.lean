import GW.LEANJ3.Mesh
import GW.LEANP11.Bracketing

/-! Fourth-moment dyadic events on finite sampled rows for the growing
boundary prefixes. Each parent has its own truncated one-coordinate mark. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANJ5B

open LEANG1 LEANMIX

/-- The stochastic event uses the moments of the actual row marks. It is
simultaneous over the real cuts in each parent, including tied coordinates. -/
theorem sample_dyadic_prefix_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) (T Y : ℕ → Observation → ℝ)
    (hT : ∀ j, Measurable (T j)) (hY : ∀ j, Measurable (Y j))
    (K : ℕ → ℝ) (hK₀ : ∀ j, 0 ≤ K j) (hK : ∀ j o, |Y j o| ≤ K j)
    {a κ A : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A)
    (henergy : ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y j o ^ 2 ∂observationLaw μ id)) ^ 2) ≤ A * (a * 2^j)^2) :
    let S (j : ℕ) (t : ℝ) (s : Sample n) :=
      ∑ i, if T j (s i) ≤ t then Y j (s i) else 0
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)))
      (fun s => ∀ j t, |S j t s - ∫ v, S j t v ∂sampleLaw μ id n| < κ * (a * 2^j)^2) := by
  classical
  dsimp only
  let P := sampleLaw μ id n
  let S (j : ℕ) (t : ℝ) (s : Sample n) :=
    ∑ i, if T j (s i) ≤ t then Y j (s i) else 0
  choose V hV hdom hmoment using
    fun j => LEANJ3.sample_centered_marked_prefix_fourth μ n (hT j) (hY j) (hK₀ j) (hK j)
  let d (j : ℕ) := κ * (a * (2:ℝ)^j)^2
  let B (j : ℕ) := {s : Sample n | d j ≤ V j s}
  refine ⟨⋃ j, B j, MeasurableSet.iUnion (fun j => measurableSet_le measurable_const (hV j)),
    ?_, ?_⟩
  · intro s hs j t
    have hgood : V j s < d j := lt_of_not_ge fun h => hs (mem_iUnion.2 ⟨j,h⟩)
    exact (hdom j s t).trans_lt hgood
  · let C := A / (κ^4 * a^6)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have htail (j : ℕ) : P (B j) ≤ ENNReal.ofReal (C * (1/64)^j) := by
      have hd : 0 < d j := by dsimp [d]; positivity
      have hd4 : 0 < d j ^ 4 := pow_pos hd _
      have hsub : B j ⊆ {s | ENNReal.ofReal (d j ^ 4) ≤ ENNReal.ofReal (V j s ^ 4)} :=
        fun _ hs => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hd.le hs 4)
      calc
        _ ≤ P {s | ENNReal.ofReal (d j ^ 4) ≤ ENNReal.ofReal (V j s ^ 4)} :=
          measure_mono hsub
        _ ≤ (∫⁻ s, ENNReal.ofReal (V j s ^ 4) ∂P) / ENNReal.ofReal (d j ^ 4) :=
          meas_ge_le_lintegral_div (((hV j).pow_const 4).ennreal_ofReal.aemeasurable)
            (by simp [hd4]) ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (A * (a * (2:ℝ)^j)^2) / ENNReal.ofReal (d j ^ 4) :=
          ENNReal.div_le_div_right
            ((hmoment j).trans (ENNReal.ofReal_le_ofReal (henergy j))) _
        _ = _ := by
          rw [← ENNReal.ofReal_div_of_pos hd4]
          congr 1
          dsimp [C, d]
          rw [div_pow, one_pow, show (64 : ℝ) = 2^6 by norm_num, pow_right_comm (2:ℝ) 6 j]
          field_simp
          ring
    calc
      _ ≤ ∑' j, P (B j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C * (1/64)^j) := ENNReal.tsum_le_tsum htail
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC (by positivity))
          ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64)
            (by norm_num)).mul_left C), tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)]
        congr 1
        dsimp [C]
        ring

#print axioms sample_dyadic_prefix_event

/-- A parent variance budget linear in its length is enough for the
fourth-moment dyadic event when each scaled jump is bounded. -/
theorem dyadic_mark_energy_of_second
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (Y : ℕ → Observation → ℝ) (hY : ∀ j, Measurable (Y j))
    {a K C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hbound : ∀ j o, |Y j o| ≤ K)
    (hsecond : ∀ j : ℕ,
      n * (∫ o, Y j o ^ 2 ∂observationLaw μ id) ≤ C * (a * 2^j)) :
    ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y j o ^ 2 ∂observationLaw μ id)) ^ 2) ≤
        96 * (K^2*C+C^2) * (a * 2^j)^2 := by
  intro j
  let P := observationLaw μ id
  letI := observationLaw_probability μ validCDF_id
  have hpow₀ (p : ℕ) : Integrable (fun o => Y j o ^ p) P := by
    refine ⟨((hY j).pow_const p).aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := K^p) ?_⟩
    exact ae_of_all _ fun o => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound j o) p
  have hfourth : (∫ o, Y j o ^ 4 ∂P) ≤ K^2 * ∫ o, Y j o ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono (hpow₀ 4) ((hpow₀ 2).const_mul _) (fun o => ?_)
    have h := pow_le_pow_left₀ (abs_nonneg _) (hbound j o) 2
    rw [sq_abs] at h
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (Y j o))]
  let u := a * (2:ℝ)^j
  have hu : 1 ≤ u := ha.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  have hu₀ : 0 ≤ u := by linarith
  have hV₀ : 0 ≤ n * ∫ o, Y j o ^ 2 ∂P :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hsquare := pow_le_pow_left₀ hV₀ (hsecond j) 2
  have hf := mul_le_mul_of_nonneg_left hfourth (Nat.cast_nonneg (α := ℝ) n)
  have hlinear := mul_le_mul_of_nonneg_left (hsecond j) (sq_nonneg K)
  have hu' : u ≤ u^2 := by nlinarith only [mul_nonneg hu₀ (sub_nonneg.mpr hu)]
  have hlin := mul_le_mul_of_nonneg_left hu' (mul_nonneg (sq_nonneg K) hC)
  change 96 * (n * (∫ o, Y j o ^ 4 ∂P) +
      (n * (∫ o, Y j o ^ 2 ∂P)) ^ 2) ≤ 96 * (K^2*C+C^2) * u^2
  change (n * (∫ o, Y j o ^ 2 ∂P))^2 ≤ (C*u)^2 at hsquare
  change K^2 * (n * ∫ o, Y j o ^ 2 ∂P) ≤ K^2 * (C*u) at hlinear
  nlinarith only [hf, hlinear, hsquare, hlin]

#print axioms dyadic_mark_energy_of_second

/-- Choose the informative visit from the recorded mark and the cutoff.
A retained upper partner is outside every admissible parent. -/
noncomputable def retainedVisit (y c : ℝ) (o : Observation) : ℝ :=
  if o.2 = 0 ∨ (o.2 = 1 ∧ y+c ≤ (visitPair o.1).2)
    then (visitPair o.1).1 else (visitPair o.1).2

private theorem measurable_retainedVisit (y c : ℝ) : Measurable (retainedVisit y c) := by
  have hp : Measurable (fun o : Observation => visitPair o.1) :=
    visitPair_embedding.measurable.comp measurable_fst
  exact hp.fst.ite
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      ((measurableSet_eq_fun measurable_snd measurable_const).inter
        (measurableSet_le measurable_const hp.snd))) hp.snd

/-- One parent-truncated retained mark at the level assigned to its own
informative coordinate. This allows the level to vary within the prefix. -/
noncomputable def growingMark (y c r l b : ℝ) (w : ℝ → ℝ) (o : Observation) : ℝ :=
  LEANH2.retained y c r (w (retainedVisit y c o)) l b (visitPair o.1) o.2

private theorem measurable_growingMark {w : ℝ → ℝ} (hw : Measurable w)
    (y c r l b : ℝ) : Measurable (growingMark y c r l b w) := by
  have hp : Measurable (fun o : Observation => visitPair o.1) :=
    visitPair_embedding.measurable.comp measurable_fst
  have hW := hw.comp (measurable_retainedVisit y c)
  have hmark (i : Fin 3) : MeasurableSet {o : Observation | o.2 = i} :=
    measurableSet_eq_fun measurable_snd measurable_const
  unfold growingMark LEANH2.retained
  exact Measurable.ite (hmark 0)
    ((measurable_const.div hW).ite (hp.fst measurableSet_Ioc) measurable_const)
    (Measurable.ite (hmark 1)
      ((measurable_const.div (hW.sub hp.snd)).ite
        ((hp.fst measurableSet_Ioc).inter (measurableSet_le measurable_const hp.snd))
        ((measurable_const.div (hW.sub hp.fst)).ite
          ((hp.snd measurableSet_Ioc).inter (measurableSet_le hp.fst measurable_const))
          measurable_const))
      ((measurable_const.div (hW.sub measurable_const)).ite
        (hp.snd measurableSet_Ioc) measurable_const))

/-- Truncating a retained parent at a smaller cut is exactly a single
indicator at the informative coordinate. -/
theorem growingMark_clip {y c r l b t : ℝ} {w : ℝ → ℝ}
    (hb : b < y+c) (ht : t ≤ b) (o : Observation) :
    growingMark y c r l t w o =
      if retainedVisit y c o ≤ t then growingMark y c r l b w o else 0 := by
  have hc (x : ℝ) : x ∈ Ioc l t ↔ x ∈ Ioc l b ∧ x ≤ t := by
    exact ⟨fun h => ⟨⟨h.1, h.2.trans ht⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  by_cases h₀ : o.2 = 0
  · by_cases h : (visitPair o.1).1 ≤ t <;> simp [growingMark, LEANH2.retained, retainedVisit, h₀, hc, h]
  · by_cases h₁ : o.2 = 1
    · by_cases hu : y+c ≤ (visitPair o.1).2
      · have hv : ¬ (visitPair o.1).2 ≤ b := not_le_of_gt (hb.trans_le hu)
        by_cases h : (visitPair o.1).1 ≤ t <;>
          simp [growingMark, LEANH2.retained, retainedVisit, h₀, h₁, hc, h, hu, mem_Ioc, hv]
      · by_cases h : (visitPair o.1).2 ≤ t <;>
          simp [growingMark, LEANH2.retained, retainedVisit, h₀, h₁, hc, h, hu]
    · by_cases h : (visitPair o.1).2 ≤ t <;>
        simp [growingMark, LEANH2.retained, retainedVisit, h₀, h₁, hc, h]

/-- A dyadic oracle noise event for the actual two-visit retained marks,
with a test-level function evaluated separately at each visit. -/
theorem growing_oracle_dyadic_event
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {y c r l a κ A : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (h₀ : c ≤ y) (h₁ : c ≤ 1-y) (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A)
    (w : ℝ → ℝ) (hw : Measurable w) (hlevel : ∀ t, |w t-y| ≤ c/2)
    (b : ℕ → ℝ) (hb : ∀ j, b j < y+c)
    (henergy : ∀ j : ℕ, 96 * (n * (∫ o, growingMark y c r l (b j) w o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, growingMark y c r l (b j) w o ^ 2 ∂observationLaw μ id)) ^ 2) ≤
        A * (a * 2^j)^2) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)))
      (fun s => ∀ j t, t ≤ b j →
        |(∑ i, growingMark y c r l t w (s i)) -
          ∫ v : Sample n, ∑ i, growingMark y c r l t w (v i) ∂sampleLaw μ id n| <
          κ * (a * 2^j)^2) := by
  have h := sample_dyadic_prefix_event μ n (fun _ => retainedVisit y c)
    (fun j => growingMark y c r l (b j) w)
    (fun _ => measurable_retainedVisit y c) (fun _ => measurable_growingMark hw ..)
    (fun _ => 2*r/c) (fun _ => by positivity)
    (fun _ o => LEANH2.retained_bound hr hc (hlevel (retainedVisit y c o)) h₀ h₁ _ _)
    ha hκ hA henergy
  refine h.mono le_rfl (fun s hs j t ht => ?_)
  simpa only [growingMark_clip (hb j) ht] using hs j t

#print axioms growingMark_clip
#print axioms growing_oracle_dyadic_event

open LEANP11

/-- A fit-uniform strict right boundary from dyadic moment budgets on the
actual finite-row law. The score comparison only has to hold in each
parent. The deterministic directional comparison uses the sampled buckets. -/
theorem sample_strict_right_of_dyadic_moments
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (T Y : ℕ → Observation → ℝ)
    (hT : ∀ j, Measurable (T j)) (hY : ∀ j, Measurable (Y j))
    (K : ℕ → ℝ) (hK₀ : ∀ j, 0 ≤ K j) (hK : ∀ j o, |Y j o| ≤ K j)
    {a κ A δ M l e u x r η : ℝ} (ha : 1 ≤ a) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hr : 0 < r) (hη : η ≤ 1/2)
    (henergy : ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y j o ^ 2 ∂observationLaw μ id)) ^ 2) ≤ A * (a * 2^j)^2)
    (H : ℕ → Sample n → ℝ) (penalty : Sample n → ℝ)
    (hH : ∀ j, Measurable (H j)) (hpen : Measurable penalty)
    (hHi : ∀ j, Integrable (H j) (sampleLaw μ id n))
    (hpeni : Integrable penalty (sampleLaw μ id n))
    (hH₀ : ∀ j s, 0 ≤ H j s) (hpen₀ : ∀ s, 0 ≤ penalty s)
    (hHmean : ∀ j : ℕ, let b := a * 2^j
      (∫ s, H j s ∂sampleLaw μ id n) ≤ δ * (b + Real.sqrt b))
    (hpenmean : (∫ s, penalty s ∂sampleLaw μ id n) ≤ M)
    (ball : Sample n → (ℝ → ℝ) → Prop)
    (score : Sample n → (ℝ → ℝ) → ℝ → ℝ)
    (hbuckets : ∀ s F, F ∈ fits s → ball s F →
      DirectionalBuckets (score s F) (F e) x r η a u (penalty s))
    (S : ℕ → ℝ → Sample n → ℝ)
    (hS : ∀ j t s, S j t s = ∑ i, if T j (s i) ≤ t then Y j (s i) else 0)
    (hmean : ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) u →
      4 * κ * (p * (2*a + p)) ≤ ∫ s, S j (l+r*p) s ∂sampleLaw μ id n)
    (hcompare : ∀ s F, F ∈ fits s → ball s F →
      ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) u →
      S j (l+r*p) s - H j s ≤ score s F p) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)) +
        ENNReal.ofReal (4 * δ / (κ * a)) + ENNReal.ofReal (M / (κ * a^2)))
      (fun s => ∀ F ∈ fits s, ball s F → x < F e) := by
  let P := sampleLaw μ id n
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  have ha₀ : 0 < a := by linarith
  have hnoise := sample_dyadic_prefix_event μ n T Y hT hY K hK₀ hK ha₀ hκ hA henergy
  let d (j : ℕ) := κ * (a * (2:ℝ)^j)^2
  have hext : LEANG3.Except P (ENNReal.ofReal (4 * δ / (κ * a)))
      (fun s => ∀ j, H j s < d j) := by
    refine ⟨⋃ j, {s | d j ≤ H j s},
      MeasurableSet.iUnion (fun j => measurableSet_le measurable_const (hH j)),
      fun s hs j => lt_of_not_ge fun hj => hs (mem_iUnion.2 ⟨j,hj⟩), ?_⟩
    have h := dyadic_markov P ha hκ (le_refl (0:ℝ)) hδ H hHi hH₀ (by simpa using hHmean)
    refine h.trans_eq ?_
    congr 1
    simp only [zero_div, zero_add]
    ring
  have hd : 0 < κ * a^2 := by positivity
  have hterminal : LEANG3.Except P (ENNReal.ofReal (M / (κ * a^2)))
      (fun s => penalty s < κ * a^2) := by
    refine ⟨{s | κ * a^2 ≤ penalty s}, measurableSet_le measurable_const hpen,
      fun _ hs => lt_of_not_ge hs, ?_⟩
    have hM := (integral_nonneg hpen₀).trans hpenmean
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hM hd.le),
      le_div_iff₀ hd, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpen₀) hpeni _).trans hpenmean
  refine ((hnoise.union hext).union hterminal).mono le_rfl ?_
  intro s hs F hF hball
  let b := hbuckets s F hF hball
  have hscore (j : ℕ) (p : ℝ) (hj : a * 2^j ≤ p) (hp : p ≤ min (2 * (a * 2^j)) u) :
      3 * κ * (p * (2*a + p)) - p * |(0:ℝ)| - H j s ≤ score s F p := by
    have hj₀ : 0 ≤ a * (2:ℝ)^j := by positivity
    have hp₀ := hj₀.trans hj
    have hd' : d j ≤ κ * (p * (2*a + p)) := by
      dsimp [d]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hj₀ hj 2).trans (by
          nlinarith only [mul_nonneg hp₀ ha₀.le])) hκ.le
    dsimp [d] at hd'
    have hn := hs.1.1 j (l+r*p)
    dsimp only at hn
    simp only [hS] at hmean hcompare
    have hn' := (abs_lt.mp hn).1
    simp only [abs_zero, mul_zero, sub_zero]
    linarith only [hn', hd', hmean j p hj hp, hcompare s F hF hball j p hj hp]
  have hpref (k : ℕ) (hk : b.k ≤ k) (hk' : k ≤ b.m) :
      κ * (b.length k * (2*a + b.length k)) ≤ LeanHalv.prefix b.increment k := by
    rw [← b.prefix_eq k hk hk']
    have ht : |(0:ℝ)| ≤ κ*a := by simpa only [abs_zero] using mul_nonneg hκ.le ha₀.le
    exact prefix_drift ha₀ hκ ht hs.1.2 hscore (b.length_mem k hk hk').1
      (b.length_mem k hk hk').2
  rw [← b.point_value]
  exact strict_of_drift b.k_pos b.k_le b.level_mono hr hη ha₀ hκ
    (fun k hk hk' => (b.length_mem k hk hk').1) hpref hs.2 b.direction_le b.optimality

#print axioms sample_strict_right_of_dyadic_moments

end GW.LEANJ5B
