import GW.LEANUNIF.Terminal

/-! A lower bound on the signed exterior scores suffices for the right crossing. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANFULLD

open LEANG1 LEANMIX LEANJ4C LEANJ5B LeanHalv LEANP11 LEANPEEL2 LEANUNIF LEANTERM LEANK1
open private boundaryMark_mem from GW.LEANPEEL2.Buckets
open private rowGap_floor from GW.LEANTERM.Terminal
open private dyadic_cover from GW.LEANP11.Bracketing

noncomputable section

/-- The oracle, both signed exterior cells, and the short count can be
combined on the same row. The terminal penalty is fit-free, so the
result is simultaneous for every maximizing fit on the specified ball. -/
theorem strict_right_of_growing_prefixes_signed (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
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
        -(r * exteriorCorrection s F w (Ioc l (l+r*p)) y b) +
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
  have hlow := scaled_boundaryPrefix_split s F w hr.ne' hlo hhi
    (show l+r*p ≤ u by
      have hu := (le_div_iff₀ hr).mp hpP
      linarith) hs.1.2.1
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

#print axioms strict_right_of_growing_prefixes_signed


/-- Finite right crossing with LEANTERM's concrete row envelope and the
clipped midpoint from the oracle. The remaining stochastic inputs are
the oracle moments and the common exterior event. -/
theorem compact_growing_crossing_signed (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n mSlice N : ℕ) {y b l e u x r a κ V ε η D q M A m : ℝ}
    (hr : 0 < r) (hb : 0 < b) (h₀ : b ≤ y) (h₁ : b ≤ 1-y)
    (hlu : l ≤ u) (hlo : y-b < l) (hhi : u < y+b)
    (heu : e ≤ u) (hea : a ≤ (e-l)/r) (ha : 1 ≤ a)
    (hκ : 0 < κ) (hV : 0 ≤ V) (hε : 0 ≤ ε) (hsmall : 7*ε < κ)
    (hη : 0 < η) (hη' : η ≤ 1/2)
    (hbD : b ≤ D) (hD : D ≤ 1) (hq : 0 < q) (hM : 0 ≤ M)
    (hJM : ∀ p, J p ≤ M) (hSlice : u ≤ l+mSlice*r) (hN : 1 < b*(2:ℝ)^N)
    (hx : x < l) (hxA : |x-y| ≤ A) (hm : 0 ≤ m)
    (hbuf : 2*(A+m) ≤ b) (hq₀ : q ≤ y-A) (hq₁ : y+A ≤ 1-q)
    (hW : ∀ t ∈ Icc l u, |t-y|+m ≤ A) (hstop : x-r*Real.log η ≤ u-m)
    (hone : x-r*Real.log η ≤ 1)
    (ball : Sample n → (ℝ → ℝ) → Prop)
    (hball : ∀ s F, F ∈ fits s → ball s F → ∀ t, |t-y| ≤ D → |F t-t| ≤ m)
    {β : ℝ≥0∞} :
    let w := midpointLevel y b x
    let parent := crossingParent l r a ((u-l)/r)
    (∀ j, 96 * (n * (∫ o, growingMark y b r l (parent j) w o ^ 4 ∂observationLaw μ id) +
      (n * (∫ o, growingMark y b r l (parent j) w o ^ 2 ∂observationLaw μ id)) ^ 2) ≤
      V * (a*2^j)^2) →
    (∀ p : ℝ, a ≤ p → p ≤ (u-l)/r →
      4*κ*(p*(2*a+p)) ≤ ∫ s : Sample n, ∑ i, growingMark y b r l (l+r*p) w (s i)
        ∂sampleLaw μ id n) →
    LEANG3.Except (sampleLaw μ id n) β (fun s =>
      (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) ∧
      ∀ F ∈ fits s, ball s F → ∀ p : ℝ, a ≤ p → p ≤ (u-l)/r →
        -(r * exteriorCorrection s F w (Ioc l (l+r*p)) y b) +
          (∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) (l+r*p) (s i)) ≤
            ε*(p+Real.sqrt p+1)) →
    let pen := (4*(q^2)⁻¹ + 24*(N:ℝ)*((D/2)^2)⁻¹) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) +
        η * (4*n*M*(u-l)*b^2)
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((64/63)*V/(κ^4*a^6)) + β + ENNReal.ofReal (pen/(κ*a^2)))
      (fun s => ∀ F ∈ fits s, ball s F → x < F e) := by
  dsimp only
  intro henergy hmean hgood
  let w := midpointLevel y b x
  let H := rowEnvelope y b D q
  let Bound := r^2*(min q (D/2*b)^2)⁻¹ * Real.exp ((x-(y-b/2))/r)
  have hA : A ≤ b/2 := by linarith
  have hW' (t : ℝ) (ht : t ∈ Icc l u) : |t-y| ≤ b/2 := by linarith [hW t ht]
  have hmid (t : ℝ) (ht : t ∈ Icc l u) : w t = (x+t)/2 :=
    midpointLevel_eq (hxA.trans hA) (hW' t ht)
  have hw : Measurable w :=
    measurable_const.max (measurable_const.min ((measurable_const.add measurable_id).div_const _))
  have hlevel (t : ℝ) : |w t-y| ≤ b/2 := by
    unfold w midpointLevel
    apply abs_le.mpr
    constructor
    · linarith [le_max_left (y-b/2) (min (y+b/2) ((x+t)/2))]
    · linarith [max_le (show y-b/2 ≤ y+b/2 by linarith) (min_le_left (y+b/2) ((x+t)/2))]
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hD' : 0 < D := hb.trans_le hbD
  have hη₁ : η ≤ 1 := hη'.trans (by norm_num)
  have hgeo (j : ℕ) := crossing_parent_geometry (l := l) hr ha (div_nonneg (sub_nonneg.mpr hlu) hr.le) j
  have hparent (j : ℕ) : crossingParent l r a ((u-l)/r) j < y+b := by
    have h := (hgeo j).2.1
    rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h
    exact h.trans_lt hhi
  have hpen := clipped_terminal_mean μ hJ hμ n mSlice N hr hb hD' hq hη.le hM hJM hy
    hlu hlo hhi.le hSlice hN (hxA.trans hA) (fun _ ht => hW' _ (Ico_subset_Icc_self ht))
  refine strict_right_of_growing_prefixes_signed μ n hr hb h₀ h₁ hlo hhi heu hea ha hκ hV hε hsmall
    hη.le hη' (LeanHalv.psi_zero_of_cutoff hr hη hη₁ hone)
    w hw hlevel H (measurable_rowEnvelope y b D q) (Bound := Bound) (by positivity)
    ?_ ball ?_ ?_ (crossingParent l r a ((u-l)/r)) hparent
    (fun j p _ hp => (hgeo j).2.2.2 p hp) henergy hmean hpen hgood
  · intro o j
    have hfloor : 0 < min q (D/2*b) := lt_min hq (by positivity)
    have hg := rowGap_floor (y := y) (q := q) (b := b) hD'.le o
    have henv : H o (o.1.val j) ≤ (min q (D/2*b)^2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hfloor) (pow_le_pow_left₀ hfloor.le hg 2)
    have hExp : Real.exp (-(w (o.1.val j)-x)/r) ≤ Real.exp ((x-(y-b/2))/r) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hlevel (o.1.val j))).1]) hr.le
    exact ⟨by unfold H rowEnvelope; positivity,
      mul_le_mul (mul_le_mul_of_nonneg_left henv (sq_nonneg r)) hExp (Real.exp_pos _).le (by positivity)⟩
  · intro s F hF hf
    have hlocal := hball s F hF hf u ((hW' u ⟨hlu,le_rfl⟩).trans (by linarith))
    apply LeanHalv.psi_zero_of_cutoff hr hη hη₁
    linarith only [hstop,(abs_le.mp hlocal).1]
  · intro s F hF hf i t mark ht
    have hWb : Ico l u ⊆ Ioo (y-b) (y+b) :=
      fun _ ht' => ⟨hlo.trans_le ht'.1,ht'.2.trans hhi⟩
    have ht' := Ico_subset_Icc_self (boundaryMark_mem ht)
    have hFerror := hball s F hF hf t ((hW' t ht').trans (by linarith))
    have hwl : x < w t := by rw [hmid t ht']; linarith [ht'.1]
    have hwy : |w t-y| ≤ A := by
      rw [hmid t ht']
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hxA).1,(abs_le.mp (hW' t ht')).1,
        (abs_le.mp (show |t-y| ≤ A by linarith [hW t ht'])).1],
        by linarith [(abs_le.mp hxA).2,(abs_le.mp (show |t-y| ≤ A by linarith [hW t ht'])).2]⟩
    have hFy : |F t-y| ≤ A := by
      have hh := abs_add_le (F t-t) (t-y)
      rw [sub_add_sub_cancel] at hh
      linarith only [hh,hFerror,hW t ht']
    refine retained_direction_of_row_gap hF.1.1 hy hb hbD hD hq
      (show 2*(A+m) ≤ b from hbuf) hWb (hball s F hF hf)
      hr hη.le hwl ht ?_
    intro z hz
    change z ∈ Icc (min (w t) (F t)) (max (w t) (F t)) at hz
    have hz₀ := (le_min (by linarith [(abs_le.mp hwy).1] : y-A ≤ w t)
      (by linarith [(abs_le.mp hFy).1] : y-A ≤ F t)).trans hz.1
    have hz₁ := hz.2.trans (max_le (by linarith [(abs_le.mp hwy).2] : w t ≤ y+A)
      (by linarith [(abs_le.mp hFy).2] : F t ≤ y+A))
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, hq₀.trans hz₀, hz₁.trans hq₁⟩

#print axioms compact_growing_crossing_signed

end
end GW.LEANFULLD
