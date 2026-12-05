import GW.LEANPEEL2.Penalty
import GW.LEANPEEL2.Exterior

/-! The finite growing-window crossing with the actual score and buckets. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANJ4C LEANJ5B LeanHalv LEANP11
open private dyadic_cover from GW.LEANP11.Bracketing

noncomputable section

/-- The oracle, both signed exterior cells, and the short count can be
combined on the same row. The terminal penalty is fit-free, so the
result is simultaneous for every maximizing fit on the specified ball. -/
theorem strict_right_of_growing_prefixes (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) {y b l e u x r a κ A ε η M : ℝ}
    (hr : 0 < r) (hb : 0 < b) (h₀ : b ≤ y) (h₁ : b ≤ 1-y)
    (hlo : y-b < l) (hhi : u < y+b) (heu : e ≤ u) (hea : a ≤ (e-l)/r)
    (ha : 1 ≤ a) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hε : 0 ≤ ε) (hsmall : 7*ε < κ) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hone : psi x r η 1 = 0)
    (w : ℝ → ℝ) (hw : Measurable w) (hlevel : ∀ t, |w t-y| ≤ b/2)
    (H : Observation → ℝ → ℝ)
    (hH : ∀ j : Fin 2, Measurable fun o : Observation => H o (o.1.val j))
    {Bound : ℝ} (hBound : 0 ≤ Bound)
    (hHbound : ∀ (o : Observation) (j : Fin 2),
      0 ≤ r^2 * H o (o.1.val j) * Real.exp (-(w (o.1.val j)-x)/r) ∧
      r^2 * H o (o.1.val j) * Real.exp (-(w (o.1.val j)-x)/r) ≤ Bound)
    (ball : Sample n → (ℝ → ℝ) → Prop)
    (hstop : ∀ s F, F ∈ fits s → ball s F → psi x r η (F u) = 0)
    (hret : ∀ s F, F ∈ fits s → ball s F →
      ∀ i t m, boundaryMark F (Ico l u) (Ioo (y-b) (y+b)) (reduce (s i)) = some (t,m) →
        psi x r η (F t) * m.score (w t) -
          r * H (s i) t * Real.exp (-(w t-x)/r) ≤ psi x r η (F t) * m.score (F t))
    (parent : ℕ → ℝ) (hp : ∀ j, parent j < y+b)
    (hcover : ∀ (j : ℕ) (p : ℝ), a*2^j ≤ p → p ≤ min (2*(a*2^j)) ((u-l)/r) →
      l+r*p ≤ parent j)
    (henergy : ∀ j, 96 * (n * (∫ o, growingMark y b r l (parent j) w o ^ 4 ∂observationLaw μ id) +
      (n * (∫ o, growingMark y b r l (parent j) w o ^ 2 ∂observationLaw μ id)) ^ 2) ≤
      A * (a*2^j)^2)
    (hmean : ∀ p : ℝ, a ≤ p → p ≤ (u-l)/r →
      4*κ*(p*(2*a+p)) ≤ ∫ s : Sample n, ∑ i, growingMark y b r l (l+r*p) w (s i)
        ∂sampleLaw μ id n)
    (hpen : (∫ s : Sample n, r * boundaryPenalty s id w (Ico l u) (Ioo (y-b) (y+b))
      (fun i => H (s i)) x r η ∂sampleLaw μ id n) ≤ M)
    {β : ℝ≥0∞}
    (hgood : LEANG3.Except (sampleLaw μ id n) β (fun s =>
      (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) ∧
      ∀ F ∈ fits s, ball s F → ∀ p : ℝ, a ≤ p → p ≤ (u-l)/r →
        |r * exteriorCorrection s F w (Ioc l (l+r*p)) y b| +
          (∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) (l+r*p) (s i)) ≤
            ε*(p+Real.sqrt p+1))) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((64/63)*A/(κ^4*a^6)) + β + ENNReal.ofReal (M/(κ*a^2)))
      (fun s => ∀ F ∈ fits s, ball s F → x < F e) := by
  let W := Ico l u
  let B := Ioo (y-b) (y+b)
  let penalty (s : Sample n) := r * boundaryPenalty s id w W B (fun i => H (s i)) x r η
  have hcut : W ⊆ Iic u := fun _ ht => ht.2.le
  have hpmeas := terminal_penalty_integrable μ (n := n) (B := B) (x := x) measurableSet_Ico measurableSet_Ioo
    w hw hr hη hBound hH hHbound hcut
  change Measurable penalty ∧ Integrable penalty (sampleLaw μ id n) ∧ ∀ s, 0 ≤ penalty s at hpmeas
  have hκa : 0 < κ*a^2 := by positivity
  letI := sampleLaw_probability μ validCDF_id n
  have hterminal := FG_GWC4.except_lt_of_integral_le (sampleLaw μ id n)
    hpmeas.1 hpmeas.2.1 hpmeas.2.2 hpen hκa
  have horacle := growing_oracle_dyadic_event μ n hr.le hb h₀ h₁
    (zero_lt_one.trans_le ha) hκ hA w hw hlevel parent hp henergy
  refine ((horacle.union hgood).union hterminal).mono le_rfl ?_
  intro s hs F hF hball
  have hWB : W ⊆ B := fun _ ht => ⟨hlo.trans_le ht.1, ht.2.trans hhi⟩
  obtain ⟨buckets⟩ := directionalBuckets_of_sample hF hr heu hea le_rfl hone
    (hstop s F hF hball) hWB w (fun i => H (s i)) (hret s F hF hball)
  rw [← buckets.point_value]
  apply strict_of_drift buckets.k_pos buckets.k_le buckets.level_mono hr hη'
    (zero_lt_one.trans_le ha) hκ (fun j h₁ h₂ => (buckets.length_mem j h₁ h₂).1)
    _ hs.2 buckets.direction_le buckets.optimality
  intro j hj hj'
  rw [← buckets.prefix_eq j hj hj']
  let p := buckets.length j
  obtain ⟨hpa,hpP⟩ := buckets.length_mem j hj hj'
  obtain ⟨k,hk,hk'⟩ := dyadic_cover (zero_lt_one.trans_le ha) hpa
  have hkp := hcover k p hk (le_min hk' hpP)
  have hnoise := (abs_lt.mp (hs.1.1 k (l+r*p) hkp)).1
  have hext := hs.1.2.2 F hF hball p hpa hpP
  have hlow := boundaryPrefix_lower_of_exterior s F w hr hlo hhi
    (show l+r*p ≤ u by
      have hu := (le_div_iff₀ hr).mp hpP
      linarith) hs.1.2.1 le_rfl le_rfl
  have henv := LEANPEEL.dyadic_prefix_envelope ha hε hsmall k (p := p) hk hk'
  have hmain := hmean p hpa hpP
  have hk₀ : 0 ≤ a * (2 : ℝ)^k := by positivity
  have hsq : (a * (2 : ℝ)^k)^2 ≤ p^2 := pow_le_pow_left₀ hk₀ hk 2
  have hκsq := mul_le_mul_of_nonneg_left hsq hκ.le
  have hp₀ : 0 ≤ p := (zero_lt_one.trans_le ha).le.trans hpa
  let drift := κ * (p*(2*a+p))
  have hdrift : 0 ≤ drift := by dsimp [drift]; positivity
  have hplus : 0 ≤ p*(2*a) := mul_nonneg hp₀ (by positivity)
  have hquad : p^2 ≤ p*(2*a+p) := by nlinarith only [hplus]
  have hcost : κ*(a*(2 : ℝ)^k)^2 ≤ drift :=
    hκsq.trans (mul_le_mul_of_nonneg_left hquad hκ.le)
  have hm : 4*drift ≤ ∫ s : Sample n, ∑ i, growingMark y b r l (l+r*p) w (s i)
      ∂sampleLaw μ id n := by simpa only [drift, mul_assoc] using hmain
  have h1 : 4*drift - κ*(a*2^k)^2 ≤ ∑ i, growingMark y b r l (l+r*p) w (s i) := by
    linarith only [hm, hnoise]
  change drift ≤ r * boundaryPrefix s F w (Ico l u) (Ioo (y-b) (y+b)) r (l+r*p)
  linarith only [h1, hcost, henv, hext, hlow, hdrift]

#print axioms strict_right_of_growing_prefixes

end
end GW.LEANPEEL2
