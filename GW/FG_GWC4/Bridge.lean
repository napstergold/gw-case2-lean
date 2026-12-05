import GW.LEANJ5B.Dyadic

/-!
# The strict right boundary from an exterior *event*

`GW.LEANJ5B.sample_strict_right_of_dyadic_moments` takes the exterior
correction of each dyadic parent through an integrable, fit-free majorant
`H j` with a mean bound, and converts the means into one event by Markov's
inequality.  The centered level-set estimate of this track gives the exterior
correction directly on one event, uniformly over the fits, with no
expectation.  This file states the bridge in that form.

* The exterior hypothesis is an arbitrary event `good` with an `Except`
  budget `β`.
* On `good`, the exterior majorant `H j s F` may depend on the fit and needs
  no measurability; it only has to be below the block threshold
  `κ (a 2^j)^2`.
* A signed population tilt `tilt s F` with `|tilt s F| ≤ κ a` on `good` is
  allowed in the comparison (the term `p · 𝔄 / (r L)` of the paper).

`sample_strict_right_of_dyadic_moments'` recovers the mean form as a special
case, so the event form is a strict generalization.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC4

open GW.LEANG1 GW.LEANMIX GW.LEANP11 GW.LEANJ5B

/-- **Event form of the strict right boundary.**  The oracle prefix sums are
controlled by their fourth moments as in `LEANJ5B`; the exterior enters only
through an event `good` on which, for every maximizing fit in the ball, the
block majorants are below `κ (a 2^j)^2` and the tilt is at most `κ a`. -/
theorem sample_strict_right_of_dyadic_event
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (T Y : ℕ → Observation → ℝ)
    (hT : ∀ j, Measurable (T j)) (hY : ∀ j, Measurable (Y j))
    (K : ℕ → ℝ) (hK₀ : ∀ j, 0 ≤ K j) (hK : ∀ j o, |Y j o| ≤ K j)
    {a κ A M l e u x r η : ℝ} (ha : 1 ≤ a) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hr : 0 < r) (hη : η ≤ 1/2)
    (henergy : ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y j o ^ 2 ∂observationLaw μ id)) ^ 2) ≤ A * (a * 2^j)^2)
    (good : Sample n → Prop) {β : ℝ≥0∞}
    (hgood : LEANG3.Except (sampleLaw μ id n) β good)
    (H : ℕ → Sample n → (ℝ → ℝ) → ℝ) (tilt : Sample n → (ℝ → ℝ) → ℝ)
    (penalty : Sample n → ℝ) (hpen : Measurable penalty)
    (hpeni : Integrable penalty (sampleLaw μ id n))
    (hpen₀ : ∀ s, 0 ≤ penalty s)
    (hpenmean : (∫ s, penalty s ∂sampleLaw μ id n) ≤ M)
    (ball : Sample n → (ℝ → ℝ) → Prop)
    (score : Sample n → (ℝ → ℝ) → ℝ → ℝ)
    (hbuckets : ∀ s F, F ∈ fits s → ball s F →
      DirectionalBuckets (score s F) (F e) x r η a u (penalty s))
    (S : ℕ → ℝ → Sample n → ℝ)
    (hS : ∀ j t s, S j t s = ∑ i, if T j (s i) ≤ t then Y j (s i) else 0)
    (hmean : ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) u →
      4 * κ * (p * (2*a + p)) ≤ ∫ s, S j (l+r*p) s ∂sampleLaw μ id n)
    (hH : ∀ s, good s → ∀ F, F ∈ fits s → ball s F →
      ∀ j : ℕ, H j s F < κ * (a * 2^j)^2)
    (htilt : ∀ s, good s → ∀ F, F ∈ fits s → ball s F → |tilt s F| ≤ κ * a)
    (hcompare : ∀ s, good s → ∀ F, F ∈ fits s → ball s F →
      ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) u →
      S j (l+r*p) s - p * |tilt s F| - H j s F ≤ score s F p) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)) + β + ENNReal.ofReal (M / (κ * a^2)))
      (fun s => ∀ F ∈ fits s, ball s F → x < F e) := by
  let P := sampleLaw μ id n
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  have ha₀ : 0 < a := by linarith
  have hnoise := sample_dyadic_prefix_event μ n T Y hT hY K hK₀ hK ha₀ hκ hA henergy
  have hd : 0 < κ * a^2 := by positivity
  have hterminal : LEANG3.Except P (ENNReal.ofReal (M / (κ * a^2)))
      (fun s => penalty s < κ * a^2) := by
    refine ⟨{s | κ * a^2 ≤ penalty s}, measurableSet_le measurable_const hpen,
      fun _ hs => lt_of_not_ge hs, ?_⟩
    have hM := (integral_nonneg hpen₀).trans hpenmean
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hM hd.le),
      le_div_iff₀ hd, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpen₀) hpeni _).trans hpenmean
  refine ((hnoise.union hgood).union hterminal).mono le_rfl ?_
  intro s hs F hF hball
  have hg : good s := hs.1.2
  let b := hbuckets s F hF hball
  have hscore (j : ℕ) (p : ℝ) (hj : a * 2^j ≤ p) (hp : p ≤ min (2 * (a * 2^j)) u) :
      3 * κ * (p * (2*a + p)) - p * |tilt s F| - H j s F ≤ score s F p := by
    have hj₀ : 0 ≤ a * (2:ℝ)^j := by positivity
    have hp₀ := hj₀.trans hj
    have hd' : κ * (a * (2:ℝ)^j)^2 ≤ κ * (p * (2*a + p)) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hj₀ hj 2).trans (by
          nlinarith only [mul_nonneg hp₀ ha₀.le])) hκ.le
    have hn := hs.1.1 j (l+r*p)
    dsimp only at hn
    simp only [hS] at hmean hcompare
    have hn' := (abs_lt.mp hn).1
    linarith only [hn', hd', hmean j p hj hp, hcompare s hg F hF hball j p hj hp]
  have hpref (k : ℕ) (hk : b.k ≤ k) (hk' : k ≤ b.m) :
      κ * (b.length k * (2*a + b.length k)) ≤ LeanHalv.prefix b.increment k := by
    rw [← b.prefix_eq k hk hk']
    exact prefix_drift ha₀ hκ (htilt s hg F hF hball) (hH s hg F hF hball) hscore
      (b.length_mem k hk hk').1 (b.length_mem k hk hk').2
  rw [← b.point_value]
  exact strict_of_drift b.k_pos b.k_le b.level_mono hr hη ha₀ hκ
    (fun k hk hk' => (b.length_mem k hk hk').1) hpref hs.2 b.direction_le b.optimality

/-- The mean form of `LEANJ5B` is the special case of the event form in which
the event is produced from the means by the dyadic Markov bound. -/
theorem sample_strict_right_of_dyadic_moments'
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
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  have ha₀ : 0 < a := by linarith
  have hext : LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (4 * δ / (κ * a)))
      (fun s => ∀ j : ℕ, H j s < κ * (a * (2:ℝ)^j)^2) := by
    refine ⟨⋃ j : ℕ, {s | κ * (a * (2:ℝ)^j)^2 ≤ H j s},
      MeasurableSet.iUnion (fun j => measurableSet_le measurable_const (hH j)),
      fun s hs j => lt_of_not_ge fun hj => hs (mem_iUnion.2 ⟨j, hj⟩), ?_⟩
    have h := dyadic_markov (sampleLaw μ id n) ha hκ (le_refl (0:ℝ)) hδ H hHi hH₀
      (by simpa using hHmean)
    refine h.trans_eq ?_
    congr 1
    simp only [zero_div, zero_add]
    ring
  refine sample_strict_right_of_dyadic_event μ n T Y hT hY K hK₀ hK ha hκ hA hr hη henergy
    (fun s => ∀ j : ℕ, H j s < κ * (a * (2:ℝ)^j)^2) hext (fun j s _ => H j s) (fun _ _ => 0)
    penalty hpen hpeni hpen₀ hpenmean ball score hbuckets S hS hmean
    (fun s hs F _ _ j => hs j) (fun s _ F _ _ => ?_) (fun s _ F hF hball j p hj hp => ?_)
  · simpa only [abs_zero] using mul_nonneg hκ.le ha₀.le
  · simpa only [abs_zero, mul_zero, sub_zero] using hcompare s F hF hball j p hj hp

#print axioms sample_strict_right_of_dyadic_event
#print axioms sample_strict_right_of_dyadic_moments'

end GW.FG_GWC4
