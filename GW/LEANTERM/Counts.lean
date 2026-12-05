import GW.LEANTERM.Growing
import GW.FG_GWC4.Bands

/-! A common rectangular event for the preliminary terminal gap sum. -/

open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace GW.LEANTERM

open LEANG1 LEANMIX LEANH1 LEANJ4A LEANJ4B LEANJ6 LEANBRK FG_GWC4

noncomputable section

/-- The original tagged rectangle event before projecting it to middle marks. -/
def RectangleCounts (P : Measure Observation) {n : ℕ} (s : Sample n) (U : ℝ) : Prop :=
  ∀ R : LEANEMP2.TaggedRectangle 3,
    |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (tagged (s i))) -
      n * (P.map tagged).real R.event| ≤
    2 * Real.sqrt (n * (P.map tagged).real R.event * U) + 5 * U

private theorem count_upper {N p U C : ℝ} (hN : 0 ≤ N) (hp : 0 ≤ p) (hU : 0 ≤ U)
    (h : |C-N*p| ≤ 2*Real.sqrt (N*p*U)+5*U) : C ≤ 2*N*p+6*U := by
  have hs := two_sqrt_le hU (mul_nonneg hN hp) zero_lt_one
  rw [mul_comm U, one_mul, div_one] at hs
  linarith only [(abs_le.mp h).2, hs]

private theorem ofReal_count {n : ℕ} (s : Sample n) (E : Set Observation) :
    ENNReal.ofReal (∑ i, E.indicator (fun _ => (1 : ℝ)) (s i)) =
      ∑ i, E.indicator (fun _ => (1 : ℝ≥0∞)) (s i) := by
  have hp (i : Fin n) : 0 ≤ E.indicator (fun _ => (1 : ℝ)) (s i) := by
    by_cases h : s i ∈ E
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_not_mem h]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
  apply sum_congr rfl
  intro i _
  change ENNReal.ofReal (E.indicator (fun _ => (1 : ℝ)) (s i)) =
    E.indicator (fun _ => (1 : ℝ≥0∞)) (s i)
  by_cases h : s i ∈ E
  · simp only [indicator_of_mem h, ENNReal.ofReal_one]
  · simp only [indicator_of_not_mem h, ENNReal.ofReal_zero]

private theorem marked_count {P : Measure Observation} {n : ℕ} {s : Sample n} {U : ℝ}
    (hU : 0 ≤ U) (hrect : RectangleCounts P s U)
    (tag : Fin 3) {X Y : Set ℝ} (hX : X.OrdConnected) (hY : Y.OrdConnected) :
    (∑ i, (marked tag (X ×ˢ Y)).indicator (fun _ => (1 : ℝ≥0∞)) (s i)) ≤
      ENNReal.ofReal (2*n*P.real (marked tag (X ×ˢ Y)) + 6*U) := by
  let E := marked tag (X ×ˢ Y)
  obtain ⟨R,hR⟩ := exists_taggedRectangle (hX.inter ordConnected_Icc)
    (hY.inter ordConnected_Icc) inter_subset_right inter_subset_right tag
  have hpre : tagged ⁻¹' R.event = E := by
    ext o
    rw [Set.mem_preimage, hR]
    have h := visitPair_mem_unit o.1
    simp only [tagged, E, marked, mem_setOf_eq, mem_prod, mem_singleton_iff, mem_inter_iff]
    tauto
  have hmeas : Measurable tagged :=
    measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  have hRm : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
  have hreal : (P.map tagged).real R.event = P.real E := by
    rw [map_measureReal_apply hmeas hRm, hpre]
  have hrow := hrect R
  have hsum : (∑ i, R.event.indicator (fun _ => (1 : ℝ)) (tagged (s i))) =
      ∑ i, E.indicator (fun _ => (1 : ℝ)) (s i) := by
    rw [← hpre]
    rfl
  rw [hreal, hsum] at hrow
  rw [← ofReal_count s E]
  exact ENNReal.ofReal_le_ofReal (count_upper (Nat.cast_nonneg n) (by unfold Measure.real; positivity) hU hrow)

private theorem eligible_count {P : Measure Observation} {n : ℕ} {s : Sample n} {U : ℝ}
    (hU : 0 ≤ U) (hrect : RectangleCounts P s U)
    (side : Bool) {X Y : Set ℝ} (hX : X.OrdConnected) (hY : Y.OrdConnected) :
    (∑ i, (eligible side X Y).indicator (fun _ => (1 : ℝ≥0∞)) (s i)) ≤
      ENNReal.ofReal (2*n*P.real (eligible side X Y) + 6*U) := by
  have hc := eligible_count_of_rectangles P s hrect side hX hY
  rw [← ofReal_count]
  exact ENNReal.ofReal_le_ofReal (count_upper (Nat.cast_nonneg n) (by unfold Measure.real; positivity) hU hc)

theorem tail_count_of_rectangles (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} {s : Sample n} {U M l u : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hlu : l ≤ u) (hrect : RectangleCounts (observationLaw μ id) s U) :
    tailEnergy l u s ≤ ENNReal.ofReal (4*n*M*(u-l)+12*U) := by
  let P := observationLaw μ id
  letI := observationLaw_probability μ validCDF_id
  let A := Ioo l u
  let V := Ioo (0:ℝ) 1
  have hmass0 : P.real (marked 0 (A ×ˢ V)) ≤ M*(u-l) := by
    refine le_trans ?_ (compact_marked_strip μ hJ hμ hM hJM 0 hlu).1
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ ho => ⟨ho.1,Ioo_subset_Icc_self ho.2.1,mem_univ _⟩)
  have hmass2 : P.real (marked 2 (V ×ˢ A)) ≤ M*(u-l) := by
    refine le_trans ?_ (compact_marked_strip μ hJ hμ hM hJM 2 hlu).2
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ ho => ⟨ho.1,mem_univ _,Ioo_subset_Icc_self ho.2.2⟩)
  have h0 := (marked_count hU hrect 0 (X := A) (Y := V) ordConnected_Ioo ordConnected_Ioo).trans
    (ENNReal.ofReal_le_ofReal (add_le_add_right
      (mul_le_mul_of_nonneg_left hmass0 (by positivity : 0 ≤ 2*(n:ℝ))) _))
  have h2 := (marked_count hU hrect 2 (X := V) (Y := A) ordConnected_Ioo ordConnected_Ioo).trans
    (ENNReal.ofReal_le_ofReal (add_le_add_right
      (mul_le_mul_of_nonneg_left hmass2 (by positivity : 0 ≤ 2*(n:ℝ))) _))
  unfold tailEnergy
  rw [sum_add_distrib]
  refine (add_le_add h0 h2).trans_eq ?_
  have hw := sub_nonneg.mpr hlu
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem partner_count (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} {s : Sample n} {U M l u y b d v₀ v₁ : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hlu : l ≤ u)
    (hb : 0 ≤ b) (hbd : b ≤ d) (h₀ : v₀ ≤ v₁) (hwidth : v₁-v₀ = d)
    (hA : Icc l u ⊆ Icc (y-b) (y+b))
    (hV : Icc v₀ v₁ ⊆ Icc (y-2*d) (y+2*d))
    (hrect : RectangleCounts (observationLaw μ id) s U) :
    LEANJ4B.shortCount (Ioo l u) (Icc v₀ v₁) s ≤
      ENNReal.ofReal (12*n*M*(u-l)*d^2 + 12*U) := by
  let P := observationLaw μ id
  let A := Ioo l u
  let V := Icc v₀ v₁
  have hd := hb.trans hbd
  have hw := sub_nonneg.mpr hlu
  have hmass (side : Bool) : P.real (eligible side A V) ≤ 3*M*(u-l)*d^2 := by
    have h := eligible_mass_le μ hJ hμ hM hJM side hlu h₀
      (D := 3*d) (by positivity) Ioo_subset_Icc_self (Subset.rfl)
      (fun t ht v hv => abs_le.mpr
        ⟨by linarith [(hA ht).2,(hV hv).1], by linarith [(hA ht).1,(hV hv).2]⟩)
    rw [hwidth] at h
    convert h using 1; ring
  have hc (side : Bool) :
      (∑ i, (eligible side A V).indicator (fun _ => (1 : ℝ≥0∞)) (s i)) ≤
        ENNReal.ofReal (6*n*M*(u-l)*d^2+6*U) := by
    refine (eligible_count hU hrect side ordConnected_Ioo ordConnected_Icc).trans ?_
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left (hmass side) (show 0 ≤ 2*(n:ℝ) by positivity)]
  unfold LEANJ4B.shortCount
  refine (sum_le_sum (g := fun i => (eligible false A V).indicator (fun _ => 1) (s i) +
    (eligible true A V).indicator (fun _ => 1) (s i)) ?_).trans ?_
  · intro i _
    change (marked 1 ((A ×ˢ V) ∪ (V ×ˢ A))).indicator (fun _ => 1) (s i) ≤
      (eligible false A V).indicator (fun _ => 1) (s i) +
        (eligible true A V).indicator (fun _ => 1) (s i)
    by_cases he : s i ∈ marked 1 ((A ×ˢ V) ∪ (V ×ˢ A))
    · rw [indicator_of_mem he]
      rcases he with ⟨htag, hpair | hpair⟩
      · have hm : s i ∈ eligible false A V := ⟨htag,hpair⟩
        rw [indicator_of_mem hm]
        exact le_self_add
      · have hm : s i ∈ eligible true A V := ⟨htag,hpair.2,hpair.1⟩
        rw [indicator_of_mem hm]
        exact le_add_self
    · rw [indicator_of_not_mem he]
      exact zero_le _
  · rw [sum_add_distrib]
    refine (add_le_add (hc false) (hc true)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- The inverse-square shell weighting leaves a logarithmic number of
mean terms and a geometric series for the entire rectangle error. -/
theorem partner_energy_of_rectangles (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} (K : ℕ) {s : Sample n} {U M l u y b : ℝ}
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hlu : l ≤ u) (hb : 0 < b) (hA : Icc l u ⊆ Icc (y-b) (y+b))
    (hrect : RectangleCounts (observationLaw μ id) s U) :
    partnerEnergy K l u y b s ≤ ENNReal.ofReal (24*K*n*M*(u-l)+48*U/b^2) := by
  let d (k : ℕ) := b*(2:ℝ)^k
  let C : ℝ := 24*n*M*(u-l)
  let E : ℝ := 24*U/b^2
  have hw := sub_nonneg.mpr hlu
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hband (k : ℕ) :
      ENNReal.ofReal (1 / d k^2) *
        (LEANJ4B.shortCount (Ioo l u) (Icc (y+d k) (y+2*d k)) s +
          LEANJ4B.shortCount (Ioo l u) (Icc (y-2*d k) (y-d k)) s) ≤
        ENNReal.ofReal (C+E*(1/2)^k) := by
    have hd : 0 < d k := by dsimp [d]; positivity
    have hbd : b ≤ d k := le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
    have hp := partner_count μ hJ hμ hU hM hJM hlu hb.le hbd
      (v₀ := y+d k) (v₁ := y+2*d k) (by linarith) (by ring) hA
      (fun _ hv => ⟨by linarith [hv.1],hv.2⟩) hrect
    have hn := partner_count μ hJ hμ hU hM hJM hlu hb.le hbd
      (v₀ := y-2*d k) (v₁ := y-d k) (by linarith) (by ring) hA
      (fun _ hv => ⟨hv.1, by linarith [hv.2]⟩) hrect
    refine (mul_le_mul_left' (add_le_add hp hn) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hexact : 1 / d k^2 *
        ((12*n*M*(u-l)*(d k)^2+12*U) + (12*n*M*(u-l)*(d k)^2+12*U)) =
          C + E*((1/2:ℝ)^k)^2 := by
      dsimp [C,E,d]
      rw [div_pow, one_pow]
      field_simp [hb.ne']
      ring
    rw [hexact]
    have ho : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : 0 ≤ (1/2:ℝ)^k := by positivity
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hn (sub_nonneg.mpr ho)]) hE) _
  unfold partnerEnergy
  refine (sum_le_sum (fun k _ => hband k)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∑ k ∈ range K, (C + E*(1/2:ℝ)^k)) = K*C + E*(∑ k ∈ range K, (1/2:ℝ)^k) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    _ ≤ K*C + E*2 := add_le_add_left (mul_le_mul_of_nonneg_left (geom_sum_half K) hE) _
    _ = _ := by dsimp [C,E]; ring

#print axioms tail_count_of_rectangles
#print axioms partner_energy_of_rectangles

end
end GW.LEANTERM
