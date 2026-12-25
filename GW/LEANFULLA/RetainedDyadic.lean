import GW.LEANFULLA.RetainedEmpirical

/-! A countable dyadic comparison event for the mixed occupied-cell scores. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX

/-- The stochastic event uses the moments of the actual row marks. It is
simultaneous over the real cuts in each parent, including tied coordinates. -/
theorem mixed_sample_dyadic_prefix_event (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) (T Y : ℕ → Cell → ℝ)
    (hT : ∀ j, Measurable (T j)) (hY : ∀ j, Measurable (Y j))
    (K : ℕ → ℝ) (hK₀ : ∀ j, 0 ≤ K j) (hK : ∀ j o, |Y j o| ≤ K j)
    {a κ A : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A)
    (henergy : ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂cellLaw μ) +
        (n * (∫ o, Y j o ^ 2 ∂cellLaw μ)) ^ 2) ≤ A * (a * 2^j)^2) :
    let S (j : ℕ) (t : ℝ) (s : CellSample n) :=
      ∑ i, if T j (s i) ≤ t then Y j (s i) else 0
    LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)))
      (fun s => ∀ j t, |S j t s - ∫ v, S j t v ∂cellSampleLaw μ n| < κ * (a * 2^j)^2) := by
  classical
  dsimp only
  let P := cellSampleLaw μ n
  let S (j : ℕ) (t : ℝ) (s : CellSample n) :=
    ∑ i, if T j (s i) ≤ t then Y j (s i) else 0
  choose V hV hdom hmoment using
    fun j => mixed_sample_centered_marked_prefix_fourth μ n (hT j) (hY j) (hK₀ j) (hK j)
  let d (j : ℕ) := κ * (a * (2:ℝ)^j)^2
  let B (j : ℕ) := {s : CellSample n | d j ≤ V j s}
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

#print axioms mixed_sample_dyadic_prefix_event

/-- A parent variance budget linear in its length is enough for the
fourth-moment dyadic event when each scaled jump is bounded. -/
theorem mixed_dyadic_mark_energy_of_second
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    (Y : ℕ → Cell → ℝ) (hY : ∀ j, Measurable (Y j))
    {a K C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hbound : ∀ j o, |Y j o| ≤ K)
    (hsecond : ∀ j : ℕ,
      n * (∫ o, Y j o ^ 2 ∂cellLaw μ) ≤ C * (a * 2^j)) :
    ∀ j : ℕ, 96 * (n * (∫ o, Y j o ^ 4 ∂cellLaw μ) +
        (n * (∫ o, Y j o ^ 2 ∂cellLaw μ)) ^ 2) ≤
        96 * (K^2*C+C^2) * (a * 2^j)^2 := by
  intro j
  let P := cellLaw μ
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

#print axioms mixed_dyadic_mark_energy_of_second

/-- The oracle bound is simultaneous over every real cut of every
clipped parent. Its failure budget decreases as the inverse sixth
power of the first dyadic length. -/
theorem mixed_retained_dyadic_event (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {y b r l a τ V : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) (ha : 1 ≤ a) (hτ : 0 < τ) (hV : 0 ≤ V)
    (w : ℝ → ℝ) (hw : Measurable w) (parent : ℕ → ℝ)
    (hparent : ∀ j, parent j < y+b)
    (hlevel : ∀ j t, t ∈ Ioc l (parent j) → |w t-y| ≤ b/2)
    (hsecond : ∀ j, (n:ℝ)*r^2*
      (∫ o, (mixedMovingOracle y b (Ioc l (parent j)) w o)^2 ∂cellLaw μ) ≤ V*(a*2^j)) :
    let F (t : ℝ) (row : CellSample n) := ∑ i, r * mixedMovingOracle y b (Ioc l t) w (row i)
    let A := 96 * ((r*(2/b))^2*V+V^2)
    LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal ((64/63)*A/(τ^4*a^6)))
      (fun row => ∀ j t, t ≤ parent j →
        |F t row - ∫ v, F t v ∂cellSampleLaw μ n| < τ*(a*2^j)^2) := by
  dsimp only
  let S (j : ℕ) := Ioc l (parent j)
  let Y (j : ℕ) (o : Cell) := r * mixedMovingOracle y b (S j) w o
  have hY (j : ℕ) : Measurable (Y j) :=
    measurable_const.mul (measurable_mixedMovingOracle measurableSet_Ioc hw y b)
  have hcap (j : ℕ) (o : Cell) : |Y j o| ≤ r*(2/b) := by
    rw [show Y j o = r * mixedMovingOracle y b (S j) w o from rfl,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_mixedMovingOracle_le hb hy₀ hy₁ (hlevel j) o) hr
  have hsecond' (j : ℕ) : (n:ℝ)*(∫ o, (Y j o)^2 ∂cellLaw μ) ≤ V*(a*2^j) := by
    simp only [Y, S, mul_pow, integral_const_mul, ← mul_assoc]
    simpa only [← mul_assoc] using hsecond j
  have henergy := mixed_dyadic_mark_energy_of_second μ n Y hY ha hV hcap hsecond'
  have hA : 0 ≤ 96 * ((r * (2/b))^2*V + V^2) := by positivity
  have hev := mixed_sample_dyadic_prefix_event μ n
    (fun j => mixedRetainedCoordinate y b (S j)) Y
    (fun _ => measurable_mixedRetainedCoordinate measurableSet_Ioc y b) hY
    (fun _ => r*(2/b)) (fun _ => by positivity) hcap
    (zero_lt_one.trans_le ha) hτ hA henergy
  refine hev.mono le_rfl fun row hrow j t ht => ?_
  have hs : S j ⊆ Iio (y+b) := fun v hv => hv.2.trans_lt (hparent j)
  have hSt : S j ∩ Iic t = Ioc l t := by
    ext v
    exact ⟨fun hv => ⟨hv.1.1,hv.2⟩, fun hv => ⟨⟨hv.1,hv.2.trans ht⟩,hv.2⟩⟩
  have heq (v : CellSample n) :
      (∑ i, if mixedRetainedCoordinate y b (S j) (v i) ≤ t then Y j (v i) else 0) =
        ∑ i, r * mixedMovingOracle y b (Ioc l t) w (v i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hSt, mixed_retained_mark_prefix hs w (v i) t, mul_ite, mul_zero]
  simpa only [heq] using hrow j t

#print axioms mixed_retained_dyadic_event

end GW.LEANFULLA
