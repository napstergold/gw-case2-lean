import GW.LEANJ4C.Quadratic

/-! Count bounds for the inverse-square damping cost in the strict
window comparison. Each dyadic partner band contributes the same
amount before the exponential weights on the local coordinate. -/

open MeasureTheory Set Finset
open scoped ENNReal

namespace GW.LEANJ6

open LEANG1 LEANMIX LEANJ4B LEANJ4C

/-- Data-only inverse-square energy of the middle marks in a local slice. -/
noncomputable def partnerEnergy {n : ℕ} (K : ℕ) (l u y b : ℝ)
    (s : Sample n) : ℝ≥0∞ :=
  ∑ k ∈ range K,
    let d := b * (2 : ℝ)^k
    ENNReal.ofReal (1 / d^2) *
      (shortCount (Ioo l u) (Icc (y+d) (y+2*d)) s +
       shortCount (Ioo l u) (Icc (y-2*d) (y-d)) s)

private theorem measurable_shortCount {n : ℕ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (shortCount (n := n) A B) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator (LEANH1.measurableSet_marked
      ((hA.prod hB).union (hB.prod hA)))).comp (measurable_pi_apply i)

theorem measurable_partnerEnergy (n K : ℕ) (l u y b : ℝ) :
    Measurable (partnerEnergy (n := n) K l u y b) := by
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.mul ((measurable_shortCount measurableSet_Ioo measurableSet_Icc).add
    (measurable_shortCount measurableSet_Ioo measurableSet_Icc))

/-- An inverse-square coefficient cancels the two powers of the partner
distance in the expected marked count. The remaining loss is the number
of bands, which can be chosen logarithmic in the reciprocal cutoff. -/
theorem dyadic_partner_energy_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n K : ℕ) {l u y b M : ℝ} (hlu : l ≤ u) (hb : 0 < b) (hM : 0 ≤ M)
    (hlocal : ∀ t ∈ Ioo l u, |t-y| ≤ b) (hJM : ∀ p, J p ≤ M) :
    (∫⁻ s, partnerEnergy K l u y b s ∂sampleLaw μ id n) ≤
      ENNReal.ofReal ((K : ℝ) * (12 * (n : ℝ) * M * (u-l))) := by
  let d (k : ℕ) := b * (2 : ℝ)^k
  let A := Ioo l u
  let P (k : ℕ) := Icc (y+d k) (y+2*d k)
  let N (k : ℕ) := Icc (y-2*d k) (y-d k)
  have hpM (k : ℕ) : Measurable (shortCount (n := n) A (P k)) :=
    measurable_shortCount measurableSet_Ioo measurableSet_Icc
  have hnM (k : ℕ) : Measurable (shortCount (n := n) A (N k)) :=
    measurable_shortCount measurableSet_Ioo measurableSet_Icc
  have hwidth := sub_nonneg.mpr hlu
  have hbound (k : ℕ) :
      (∫⁻ s, ENNReal.ofReal (1 / d k^2) * (shortCount A (P k) s + shortCount A (N k) s)
        ∂sampleLaw μ id n) ≤ ENNReal.ofReal (12 * (n : ℝ) * M * (u-l)) := by
    have hd : 0 < d k := by dsimp [d]; positivity
    have hbd : b ≤ d k := le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
    have hp := partner_band_count_mean μ hJ hμ n hlu
      (a := y+d k) (b := y+2*d k) (d := d k) (M := M) hd.le hM (by linarith)
      (fun t ht => (hlocal t ht).trans hbd)
      (fun v hv => abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩) hJM
    have hn := partner_band_count_mean μ hJ hμ n hlu
      (a := y-2*d k) (b := y-d k) (d := d k) (M := M) hd.le hM (by linarith)
      (fun t ht => (hlocal t ht).trans hbd)
      (fun v hv => abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩) hJM
    rw [lintegral_const_mul _ ((hpM k).add (hnM k)), lintegral_add_left (hpM k)]
    refine (mul_le_mul_left' (add_le_add hp hn) _).trans_eq ?_
    have hmass : 0 ≤ 6 * (n : ℝ) * M * (u-l) * d k^2 := by positivity
    rw [← ENNReal.ofReal_add hmass hmass, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hd.ne']
    ring
  change (∫⁻ s, ∑ k ∈ range K, ENNReal.ofReal (1 / d k^2) *
    (shortCount A (P k) s + shortCount A (N k) s) ∂sampleLaw μ id n) ≤ _
  rw [lintegral_finset_sum _ fun k _ => measurable_const.mul ((hpM k).add (hnM k))]
  refine (sum_le_sum fun k _ => hbound k).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp

/-- Count both retained tail marks in the local slice. -/
noncomputable def tailEnergy {n : ℕ} (l u : ℝ) (s : Sample n) : ℝ≥0∞ :=
  ∑ i, ((LEANH1.marked 0 (Ioo l u ×ˢ Set.Ioo (0 : ℝ) 1)).indicator (fun _ => 1) (s i) +
    (LEANH1.marked 2 (Set.Ioo (0 : ℝ) 1 ×ˢ Ioo l u)).indicator (fun _ => 1) (s i))

theorem measurable_tailEnergy (n : ℕ) (l u : ℝ) :
    Measurable (tailEnergy (n := n) l u) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_const.indicator (LEANH1.measurableSet_marked
      (measurableSet_Ioo.prod measurableSet_Ioo))).add
      (measurable_const.indicator (LEANH1.measurableSet_marked
        (measurableSet_Ioo.prod measurableSet_Ioo)))).comp (measurable_pi_apply i)

private theorem marked_count_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) {C : Set Observation} (hC : MeasurableSet C) :
    (∫⁻ s : Sample n, ∑ i, C.indicator (fun _ => (1 : ℝ≥0∞)) (s i)
      ∂sampleLaw μ id n) = n * observationLaw μ id C := by
  have hg : Measurable (C.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hC
  rw [lintegral_finset_sum (f := fun i (s : Sample n) => C.indicator (fun _ => 1) (s i))
    univ (fun i _ => hg.comp (measurable_pi_apply i))]
  have hEach (i : Fin n) :
      (∫⁻ s : Sample n, C.indicator (fun _ => (1 : ℝ≥0∞)) (s i) ∂sampleLaw μ id n) =
        observationLaw μ id C := by
    rw [← lintegral_map hg (measurable_pi_apply i), (LEANH1.sample_iid μ n).2 i]
    simp [lintegral_indicator hC]
  simp [hEach, nsmul_eq_mul]

private theorem marked_mass_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hJM : ∀ p, J p ≤ M) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (i : Fin 3) :
    observationLaw μ id (LEANH1.marked i A) ≤ ENNReal.ofReal M * volume A := by
  rw [LEANH1.compact_marked_probability μ hJ hμ i hA]
  calc
    _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal M := by
      apply setLIntegral_mono measurable_const
      rintro p ⟨_, hp⟩
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (hJM p)) ?_).trans (mul_one _).le
      rcases hp with ⟨hu, hv, _⟩
      apply ENNReal.ofReal_le_one.mpr
      split_ifs <;> linarith [hu.1, hu.2, hv.1, hv.2]
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul_left' (measure_mono inter_subset_left) _

/-- A tail mark has probability at most the full rectangle mass. Both
opposite visits range over the unit interval. -/
theorem tail_energy_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n : ℕ) {l u M : ℝ} (hM : 0 ≤ M) (hJM : ∀ p, J p ≤ M) :
    (∫⁻ s, tailEnergy l u s ∂sampleLaw μ id n) ≤ ENNReal.ofReal (2 * (n : ℝ) * M * (u-l)) := by
  let A := Ioo l u ×ˢ Ioo (0 : ℝ) 1
  let B := Ioo (0 : ℝ) 1 ×ˢ Ioo l u
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hMA := LEANH1.measurableSet_marked (i := 0) hA
  have hMB := LEANH1.measurableSet_marked (i := 2) hB
  have hvol₁ : (volume : Measure (ℝ × ℝ)) A = ENNReal.ofReal (u-l) := by
    dsimp [A]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hvol₂ : (volume : Measure (ℝ × ℝ)) B = ENNReal.ofReal (u-l) := by
    dsimp [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  unfold tailEnergy
  simp_rw [Finset.sum_add_distrib]
  have hf : Measurable (fun s : Sample n => ∑ i,
      (LEANH1.marked 0 A).indicator (fun _ => (1 : ℝ≥0∞)) (s i)) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator hMA).comp (measurable_pi_apply i)
  rw [lintegral_add_left hf,
    marked_count_mean μ n hMA, marked_count_mean μ n hMB]
  have h := add_le_add (mul_le_mul_left' (marked_mass_le μ hJ hμ hJM hA 0) (n : ℝ≥0∞))
    (mul_le_mul_left' (marked_mass_le μ hJ hμ hJM hB 2) (n : ℝ≥0∞))
  refine h.trans_eq ?_
  rw [hvol₁, hvol₂, ← two_mul]
  simp [ENNReal.ofReal_mul, hM, mul_assoc]

/-- Sum the tail and middle costs over local slices. The exponential
coefficient at slice `j` is an upper bound whenever its active visit
is at least `l + j*r`. -/
noncomputable def dampedEnergy {n : ℕ} (m K : ℕ) (a b : ℕ → ℝ)
    (l x r y c H G : ℝ) (s : Sample n) : ℝ≥0∞ :=
  ∑ j ∈ range m, ENNReal.ofReal (r^2 * Real.exp (-(l-x)/(2*r)) *
    (Real.exp (-(1/2 : ℝ)))^j) *
    (ENNReal.ofReal H * tailEnergy (a j) (b j) s +
     ENNReal.ofReal G * partnerEnergy K (a j) (b j) y c s)

theorem measurable_dampedEnergy (n m K : ℕ) (a b : ℕ → ℝ) (l x r y c H G : ℝ) :
    Measurable (dampedEnergy (n := n) m K a b l x r y c H G) :=
  Finset.measurable_sum _ fun j _ => measurable_const.mul
    ((measurable_const.mul (measurable_tailEnergy n (a j) (b j))).add
      (measurable_const.mul (measurable_partnerEnergy n K (a j) (b j) y c)))

/-- The expected scaled damping total is independent of the number of
local slices. The factor `n * r^3` becomes `1/log n` at the Chernoff scale. -/
theorem damped_energy_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n m K : ℕ) (a b : ℕ → ℝ) {l x r y c H G M : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hH : 0 ≤ H) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hab : ∀ j ∈ range m, a j ≤ b j) (hwidth : ∀ j ∈ range m, b j - a j ≤ 2*r)
    (hlocal : ∀ j ∈ range m, ∀ t ∈ Ioo (a j) (b j), |t-y| ≤ c)
    (hJM : ∀ p, J p ≤ M) :
    (∫⁻ s, dampedEnergy m K a b l x r y c H G s ∂sampleLaw μ id n) ≤
      ENNReal.ofReal ((4*H + 24*(K : ℝ)*G) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1 - Real.exp (-(1/2 : ℝ)))) := by
  let q := Real.exp (-(1/2 : ℝ))
  let C := (4*H + 24*(K : ℝ)*G) * n * M * r^3 * Real.exp (-(l-x)/(2*r))
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr₀ := hr.le
  unfold dampedEnergy
  rw [lintegral_finset_sum _ (fun j _ => measurable_const.mul
    ((measurable_const.mul (measurable_tailEnergy n _ _)).add
      (measurable_const.mul (measurable_partnerEnergy n K _ _ y c))))]
  calc
    _ ≤ ∑ j ∈ range m, ENNReal.ofReal (C * q^j) := by
      apply sum_le_sum
      intro j hj
      have ht := tail_energy_mean μ hJ hμ n (l := a j) (u := b j) hM hJM
      have hp := dyadic_partner_energy_mean μ hJ hμ n K (hab j hj) hc hM (hlocal j hj) hJM
      have hw := hwidth j hj
      have hfour : 2 * (n : ℝ) * M * (b j - a j) ≤ 4 * n * M * r := by
        nlinarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * (n : ℝ) * M by positivity)]
      have htwenty : (K : ℝ) * (12 * (n : ℝ) * M * (b j-a j)) ≤ 24 * K * n * M * r := by
        nlinarith only [mul_le_mul_of_nonneg_left hw
          (show 0 ≤ (K : ℝ) * 12 * n * M by positivity)]
      rw [lintegral_const_mul _ ((measurable_const.mul (measurable_tailEnergy n _ _)).add
        (measurable_const.mul (measurable_partnerEnergy n K _ _ y c))),
        lintegral_add_left (measurable_const.mul (measurable_tailEnergy n _ _)),
        lintegral_const_mul _ (measurable_tailEnergy n _ _),
        lintegral_const_mul _ (measurable_partnerEnergy n K _ _ y c)]
      refine (mul_le_mul_left' (add_le_add
        (mul_le_mul_left' (ht.trans (ENNReal.ofReal_le_ofReal hfour)) _)
        (mul_le_mul_left' (hp.trans (ENNReal.ofReal_le_ofReal htwenty)) _)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_mul hG,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [C, q]
      ring
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← mul_sum]
      apply ENNReal.ofReal_le_ofReal
      change C * (∑ i ∈ range m, q^i) ≤ C / (1-q)
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hC
      rw [geom_sum_eq hq₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq₀ m]) (by linarith)

/-- The terminal cost has a common measurable exception when the
short-count companion is included. Both terms are measured on the
original finite product law. -/
theorem damping_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n m K : ℕ) (a b : ℕ → ℝ) {l x r y c H G M l₀ u₀ η T : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hH : 0 ≤ H) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hη : 0 ≤ η) (hT : 0 < T) (hlu : l₀ ≤ u₀)
    (hwindow : Ioo l₀ u₀ ⊆ Ioo (y-c) (y+c))
    (hab : ∀ j ∈ range m, a j ≤ b j) (hwidth : ∀ j ∈ range m, b j - a j ≤ 2*r)
    (hlocal : ∀ j ∈ range m, ∀ t ∈ Ioo (a j) (b j), |t-y| ≤ c)
    (hJM : ∀ p, J p ≤ M) :
    let C := (4*H + 24*(K : ℝ)*G) * n * M * r^3 * Real.exp (-(l-x)/(2*r)) /
      (1 - Real.exp (-(1/2 : ℝ)))
    let E := 8 * (n : ℝ) * M * (u₀-l₀) * c^2
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ((C + η*E)/T))
      (fun s => dampedEnergy m K a b l x r y c H G s +
        ENNReal.ofReal η * shortCount (Ioo l₀ u₀) (Ioo (y-c) (y+c)) s < ENNReal.ofReal T) := by
  dsimp only
  let A := Ioo l₀ u₀
  let B := Ioo (y-c) (y+c)
  let X (s : Sample n) := dampedEnergy m K a b l x r y c H G s +
    ENNReal.ofReal η * shortCount A B s
  have hX : Measurable X := (measurable_dampedEnergy n m K a b l x r y c H G).add
    (measurable_const.mul (measurable_shortCount measurableSet_Ioo measurableSet_Ioo))
  refine ⟨{s | ENNReal.ofReal T ≤ X s}, measurableSet_le measurable_const hX, ?_, ?_⟩
  · exact fun _ hs => lt_of_not_ge hs
  have he := damped_energy_mean μ hJ hμ n m K a b (l := l) (x := x) hr hc hH hG hM hab hwidth hlocal hJM
  have hs := short_count_mean μ hJ hμ n hlu hc.le hM hwindow (fun p _ => hJM p)
  have hq : 0 < 1 - Real.exp (-(1/2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hspan := sub_nonneg.mpr hlu
  have hE : 0 ≤ 8 * (n : ℝ) * M * (u₀-l₀) * c^2 := by positivity
  have hr₀ := hr.le
  have hC : 0 ≤ (4*H + 24*(K : ℝ)*G) * n * M * r^3 * Real.exp (-(l-x)/(2*r)) /
      (1 - Real.exp (-(1/2 : ℝ))) := by positivity
  refine (meas_ge_le_lintegral_div hX.aemeasurable (by simp [hT]) (by simp)).trans ?_
  rw [ENNReal.ofReal_div_of_pos hT]
  apply ENNReal.div_le_div_right
  unfold X
  rw [lintegral_add_left (measurable_dampedEnergy n m K a b l x r y c H G),
    lintegral_const_mul _ (measurable_shortCount measurableSet_Ioo measurableSet_Ioo),
    ENNReal.ofReal_add hC (mul_nonneg hη hE), ENNReal.ofReal_mul hη]
  exact add_le_add he (mul_le_mul_left' hs _)

/-- Under the Chernoff normalization, at most logarithmically many partner
bands give a uniformly bounded prefactor for the exponential damping. -/
theorem normalized_damping_mean {n K : ℕ} {r L H G M K₀ l x : ℝ}
    (hL : 1 ≤ L) (hH : 0 ≤ H) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hK : (K : ℝ) ≤ K₀*L) (hnorm : (n : ℝ)*r^3*L = 1) :
    (4*H+24*(K : ℝ)*G)*n*M*r^3*Real.exp (-(l-x)/(2*r)) /
        (1-Real.exp (-(1/2 : ℝ))) ≤
      (4*H+24*K₀*G)*M*Real.exp (-(l-x)/(2*r)) /
        (1-Real.exp (-(1/2 : ℝ))) := by
  have hL₀ : 0 < L := by linarith
  have hq : 0 ≤ 1-Real.exp (-(1/2 : ℝ)) :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).le
  have hscale : (n : ℝ)*r^3 = 1/L := (eq_div_iff hL₀.ne').mpr hnorm
  have hcore : (4*H+24*(K : ℝ)*G) / L ≤ 4*H+24*K₀*G := by
    apply (div_le_iff₀ hL₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hK (show 0 ≤ 24*G by positivity),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*H by positivity)]
  apply div_le_div_of_nonneg_right _ hq
  rw [show (4*H+24*(K : ℝ)*G)*n*M*r^3*Real.exp (-(l-x)/(2*r)) =
    ((4*H+24*(K : ℝ)*G) / L)*M*Real.exp (-(l-x)/(2*r)) by
    rw [div_eq_mul_one_div (4*H+24*(K : ℝ)*G) L, ← hscale]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcore hM) (Real.exp_pos _).le

#print axioms normalized_damping_mean
#print axioms measurable_partnerEnergy
#print axioms dyadic_partner_energy_mean
#print axioms measurable_tailEnergy
#print axioms tail_energy_mean
#print axioms measurable_dampedEnergy
#print axioms damped_energy_mean
#print axioms damping_exception

end GW.LEANJ6
