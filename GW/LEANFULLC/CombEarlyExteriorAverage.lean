import GW.LEANFULLC.CombEarlyExteriorMoments

/-! Conditional concentration for the sum of the incoming exterior
maxima over the current stage. -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

theorem comb_early_exterior_moments {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    {b k : ℕ} (hb : b ≤ n) {H : ℕ} (hH : 0 < H) {s : ℝ} (hs : 0 < s) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let V := combEarlyExterior D label u b k hb H (s/16)
    MemLp V 2 μ ∧ (∫ w, V w ∂μ) ≤ 2*10^8/s ∧ variance V μ ≤ 3456000*(H:ℝ) := by
  intro μ V
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (combReturnRowKernel D (label i) (u i)) := inferInstance
  let X := combEarlyStretch D label u (combEarlyRanks 0 b hb true) H (s/16)
  let Y := combEarlyStretch D label u (combEarlyRanks k n le_rfl false) H (s/16)
  have ⟨hX,hXm,hX2⟩ := comb_early_stretch_moments hD label u hu
    (combEarlyRanks 0 b hb true) hH hs
  have ⟨hY,hYm,hY2⟩ := comb_early_stretch_moments hD label u hu
    (combEarlyRanks k n le_rfl false) hH hs
  have hV : MemLp V 2 μ := hX.add hY
  refine ⟨hV, ?_, ?_⟩
  · change (∫ w, X w + Y w ∂μ) ≤ _
    rw [integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)]
    exact (add_le_add hXm hYm).trans_eq (by ring)
  · refine (variance_le_expectation_sq hV.aestronglyMeasurable).trans ?_
    change (∫ w, (X w + Y w)^2 ∂μ) ≤ _
    calc
      _ ≤ ∫ w, 2*((X w)^2+(Y w)^2) ∂μ :=
        integral_mono hV.integrable_sq ((hX.integrable_sq.add hY.integrable_sq).const_mul 2)
          (fun w => by
            change (X w + Y w)^2 ≤ 2*((X w)^2+(Y w)^2)
            nlinarith only [sq_nonneg (X w - Y w)])
      _ ≤ _ := by
        rw [integral_const_mul,integral_add hX.integrable_sq hY.integrable_sq]
        linarith only [hX2,hY2]

/-- The rank gap between consecutive cells supplies a sufficient
distance in cell indices for independence inside each residue class. -/
theorem comb_early_gap_separates {K B H : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hB : (8:ℝ)*H ≤ (B:ℝ)*N) (b k : ℕ → ℕ) (horder : ∀ i < K, b i ≤ k i)
    (hstep : ∀ i, i+1 < K → (k i:ℝ)+N/4 ≤ b (i+1))
    {i l : ℕ} (hil : i < l) (hl : l < K) (hfar : i+B ≤ l) :
    k i+2*H ≤ b l := by
  have h := comb_early_rank_gap_chain (K := K) (fun j => (b j:ℝ)) (fun j => (k j:ℝ))
    (N/4) (fun j hj => by
      change (b j:ℝ) ≤ (k j:ℝ)
      exact_mod_cast horder j hj) hstep hil hl
  have hdist : (B:ℝ) ≤ ((l-i:ℕ):ℝ) := by exact_mod_cast (show B ≤ l-i by omega)
  have hw := mul_le_mul_of_nonneg_right hdist hN
  have hreal : (k i:ℝ)+2*(H:ℝ) ≤ b l := by linarith only [hB,h,hw]
  exact_mod_cast hreal

/-- Chebyshev's inequality with the exterior mean and the variance from
disjoint ranks. The threshold is written for the unnormalized sum. -/
theorem comb_early_truncated_exterior_average {D : CombDesign} (hD : D.allowed)
    {n K B H : ℕ} (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (b k : ℕ → ℕ) (hb : ∀ i, b i ≤ n) (horder : ∀ i < K, b i ≤ k i)
    {N s r : ℝ} (hN : 0 ≤ N) (hs : 0 < s) (hr : 0 < r)
    (hB : 0 < B) (hH : 0 < H) (hBW : (8:ℝ)*H ≤ (B:ℝ)*N)
    (hstep : ∀ i, i+1 < K → (k i:ℝ)+N/4 ≤ b (i+1)) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let V i := combEarlyExterior D label u (b i) (k i) (hb i) H (s/16)
    μ {w | (K:ℝ)*(2*10^8/s) + r ≤ ∑ i ∈ range K, V i w} ≤
      ENNReal.ofReal ((B:ℝ)*K*(3456000*(H:ℝ))/r^2) := by
  intro μ V
  let ν i := combReturnRowKernel D (label i) (u i)
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := by dsimp only [ν]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let T := ∑ i ∈ range K, V i
  have hM i := comb_early_exterior_moments hD label u hu (k := k i) (hb i) hH hs
  have hX i (_ : i ∈ range K) : MemLp (V i) 2 μ := (hM i).1
  have hT : MemLp T 2 μ := memLp_finset_sum' _ hX
  have hvar := comb_early_variance_by_distance (μ := μ) (range K) V hX hB (fun i hi l hl hfar => by
    have hsep := comb_early_gap_separates hN hBW b k horder hstep
      (show i < l by omega) (mem_range.1 hl) hfar
    exact comb_early_exterior_indep D label u ν (hb i) (hb l)
      (horder i (mem_range.1 hi)) (horder l (mem_range.1 hl)) hsep (s/16))
  have hV : variance T μ ≤ (B:ℝ)*K*(3456000*(H:ℝ)) := by
    refine hvar.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ _i ∈ range K, 3456000*(H:ℝ) := sum_le_sum fun i _ => (hM i).2.2
      _ = _ := by rw [sum_const, card_range,nsmul_eq_mul]
  have hmean : (∫ w, T w ∂μ) ≤ (K:ℝ)*(2*10^8/s) := by
    simp only [T, sum_apply]
    rw [integral_finset_sum _ (fun i hi => (hX i hi).integrable one_le_two)]
    calc
      _ ≤ ∑ _i ∈ range K, 2*10^8/s := sum_le_sum fun i _ => (hM i).2.1
      _ = _ := by rw [sum_const, card_range,nsmul_eq_mul]
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq hT hr).trans ?_)
  · intro w hw
    have hw' : (K:ℝ)*(2*10^8/s) + r ≤ T w := by simpa only [T,sum_apply] using hw
    change r ≤ |T w - (∫ a, T a ∂μ)|
    have hh : r + (∫ a, T a ∂μ) ≤ T w :=
      (add_le_add_left hmean r).trans (by simpa only [add_comm] using hw')
    exact (le_sub_iff_add_le.2 hh).trans (le_abs_self _)
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hV (sq_nonneg _))

/-- Removing the truncation adds the probability of a late crossing
on either exterior in any cell. -/
theorem comb_early_exterior_average {D : CombDesign} (hD : D.allowed)
    {n K B H : ℕ} (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (b k : ℕ → ℕ) (hb : ∀ i, b i ≤ n) (horder : ∀ i < K, b i ≤ k i)
    {N s r : ℝ} (hN : 0 ≤ N) (hs : 0 < s) (hr : 0 < r)
    (hB : 0 < B) (hH : 0 < H) (hBW : (8:ℝ)*H ≤ (B:ℝ)*N)
    (hstep : ∀ i, i+1 < K → (k i:ℝ)+N/4 ≤ b (i+1)) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let V i := combEarlyExterior D label u (b i) (k i) (hb i) n (s/16)
    μ {w | (K:ℝ)*(2*10^8/s) + r ≤ ∑ i ∈ range K, V i w} ≤
      ENNReal.ofReal ((B:ℝ)*K*(3456000*(H:ℝ))/r^2) +
        (K:ℝ≥0∞)*8*ENNReal.ofReal (60*Real.exp (-((H:ℝ)*(s/16/4)^2/3600))) := by
  classical
  intro μ V
  let W i := combEarlyExterior D label u (b i) (k i) (hb i) H (s/16)
  let P (i q : ℕ) :=
    combEarlyStretch D label u (combEarlyRanks 0 (b i) (hb i) true) q (s/16)
  let R (i q : ℕ) :=
    combEarlyStretch D label u (combEarlyRanks (k i) n le_rfl false) q (s/16)
  let M := ENNReal.ofReal (60*Real.exp (-((H:ℝ)*(s/16/4)^2/3600)))
  let E (i : ℕ) := {w | P i n w ≠ P i H w} ∪ {w | R i n w ≠ R i H w}
  let A := {w | (K:ℝ)*(2*10^8/s) + r ≤ ∑ i ∈ range K, W i w}
  have hE (i : ℕ) : μ (E i) ≤ 8*M := by
    have hmin {m : ℕ} (hm : m ≤ n) (e : Fin m ↪ Fin n) :
        combEarlyStretch D label u e n (s/16) = combEarlyStretch D label u e m (s/16) := by
      unfold combEarlyStretch
      simp only [min_eq_left hm,min_self]
    have hp : P i n = P i (b i-0) := hmin ((Nat.sub_le _ _).trans (hb i)) _
    have hq : R i n = R i (n-k i) := hmin (Nat.sub_le _ _) _
    refine (measure_union_le _ _).trans ?_
    change μ {w | P i n w ≠ P i H w} + μ {w | R i n w ≠ R i H w} ≤ _
    rw [hp,hq]
    have hleft := comb_early_stretch_truncation hD label u hu
      (combEarlyRanks 0 (b i) (hb i) true) hH (show 0 < s/16 by positivity)
    have hright := comb_early_stretch_truncation hD label u hu
      (combEarlyRanks (k i) n le_rfl false) hH (show 0 < s/16 by positivity)
    exact (add_le_add hleft hright).trans_eq (by dsimp only [M]; rw [← add_mul]; norm_num)
  have hsub : {w | (K:ℝ)*(2*10^8/s) + r ≤ ∑ i ∈ range K, V i w} ⊆
      A ∪ (⋃ i ∈ range K, E i) := by
    intro w hw
    by_cases hbad : w ∈ ⋃ i ∈ range K, E i
    · exact Or.inr hbad
    · apply Or.inl
      have heq : (∑ i ∈ range K, V i w) = ∑ i ∈ range K, W i w := by
        apply sum_congr rfl
        intro i hi
        have he : w ∉ E i := fun he => hbad (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,he⟩⟩)
        have hleft : P i n w = P i H w := Classical.byContradiction fun hn => he (Or.inl hn)
        have hright : R i n w = R i H w := Classical.byContradiction fun hn => he (Or.inr hn)
        exact congrArg₂ (· + ·) hleft hright
      change (K:ℝ)*(2*10^8/s) + r ≤ ∑ i ∈ range K, W i w
      rw [← heq]
      exact hw
  have hall : μ (⋃ i ∈ range K, E i) ≤ (K:ℝ≥0∞)*8*M := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range K, 8*M := sum_le_sum fun i _ => hE i
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (comb_early_truncated_exterior_average hD label u hu b k hb horder
      hN hs hr hB hH hBW hstep) hall))

#print axioms comb_early_exterior_moments
#print axioms comb_early_gap_separates
#print axioms comb_early_truncated_exterior_average
#print axioms comb_early_exterior_average

end

end GW.LEANFULLC
