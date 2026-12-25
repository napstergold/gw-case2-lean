import GW.LEANFULLA.GrowingTerminal
import GW.LEANFULLA.GrowingPrefix

/-! A mixed-design probability bound for the whole terminal penalty. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (reduce)
open LEANMIX LEANJ4C LEANPEEL2 LEANTERM
open private mixed_density_caps from GW.LEANFULLB.MixedBand

set_option maxHeartbeats 1400000 in
/-- The terminal penalty is bounded on one measurable occupied-cell
event, for every fit and every two-visit representation
whose visits avoid the two deterministic cuts. -/
theorem mixed_growing_terminal_exception {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y D q : ℝ} (hD : 0 < D) (hq : 0 < q) (hq₀ : q ≤ y) (hq₁ : q ≤ 1-y) :
    ∃ K ≥ 0, ∃ M ≥ 0, ∀ (n : ℕ) {l u b x r L η d : ℝ}, 0 < b → 0 < r → l ≤ u →
      b ≤ q → b < 1-y → 1 ≤ L → Real.log (1/b) ≤ L → (n:ℝ)*r^3*L = 1 →
      0 ≤ η → 0 < d →
      (∀ t ∈ Ico l u, |t-y| ≤ b/2) →
      (∀ t ∈ Ico l u, |(x+t)/2-y| ≤ b/2) → y-b ≤ l →
      LEANG3.Except (cellSampleLaw μ n)
        (ENNReal.ofReal ((K*Real.exp (-(l-x)/(2*r)) + η*(8*(n:ℝ)*M*(u-l)*b^2))/d))
        (fun cells => (∀ j, cells j ∈ legalCells) →
          ∀ s : LEANG1.Sample n, reduce ∘ s = cells →
            (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) →
            ∀ F : ℝ → ℝ, r * boundaryPenalty s F (fun t => (x+t)/2) (Ico l u)
              (Ioo (y-b) (y+b)) (fun i => rowEnvelope y b D q (s i)) x r η < d) := by
  classical
  obtain ⟨A,hA,hweighted⟩ := mixed_retained_sample_damping_of_design hμ hq hq₀ hq₁
  obtain ⟨M,hM,_,_,hcap⟩ := mixed_density_caps hμ
  let C := max ((1/q)^2) ((3/D)^2)
  have hC : 0 ≤ C := (sq_nonneg _).trans (le_max_left _ _)
  refine ⟨C*A,mul_nonneg hC hA,M,hM,?_⟩
  intro n l u b x r L η d hb hr hlu hbq hby hL hlog hnorm hη hd ht hw hlo
  let W := Ico l u
  let B := Ioo (y-b) (y+b)
  let w (t : ℝ) := (x+t)/2
  have hwmeas : Measurable w := by unfold w; fun_prop
  have hW : W ⊆ B := by
    intro t ht'
    obtain ⟨ha,hz⟩ := abs_le.mp (ht t ht')
    exact ⟨by linarith, by linarith⟩
  have hwunit t (ht' : t ∈ W) : w t ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨ha,hz⟩ := abs_le.mp (hw t ht')
    change 0 < (x+t)/2 ∧ (x+t)/2 < 1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨V,hV,hVmean,hVdom⟩ := mixed_short_prefix_parent hμ hM hcap n hlu hb.le hlo
  let Y := mixedMovingOracle y b W w
  let T := mixedRetainedCoordinate y b W
  let g (o : Cell) := r^2*(Y o ^ 2*Real.exp (-(T o-x)/(2*r)))
  let f (o : Cell) := ENNReal.ofReal (g o)
  have hY : Measurable Y := measurable_mixedMovingOracle measurableSet_Ico hwmeas y b
  have hT : Measurable T := measurable_mixedRetainedCoordinate measurableSet_Ico y b
  have hf : Measurable f := by unfold f g; fun_prop
  let damp (cells : CellSample n) := ∑ i, f (cells i)
  have hdamp : Measurable damp :=
    Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)
  let bound (cells : CellSample n) := ENNReal.ofReal C*damp cells +
    ENNReal.ofReal η*ENNReal.ofReal (V cells)
  have hbound : Measurable bound := (measurable_const.mul hdamp).add
    (measurable_const.mul hV.ennreal_ofReal)
  have hmean : (∫⁻ cells, bound cells ∂cellSampleLaw μ n) ≤
      ENNReal.ofReal ((C*A)*Real.exp (-(l-x)/(2*r)) + η*(8*(n:ℝ)*M*(u-l)*b^2)) := by
    unfold bound
    rw [lintegral_add_left (measurable_const.mul hdamp), lintegral_const_mul _ hdamp,
      lintegral_const_mul _ hV.ennreal_ofReal]
    have hmean := hweighted n (x := x) hb hr hlu hbq hby hL hlog hnorm ht hwmeas hw
    change (∫⁻ cells, damp cells ∂cellSampleLaw μ n) ≤ _ at hmean
    refine (add_le_add (mul_le_mul_left' hmean _) (mul_le_mul_left' hVmean _)).trans_eq ?_
    have hlen : 0 ≤ u-l := sub_nonneg.mpr hlu
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hη,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨{cells | ENNReal.ofReal d ≤ bound cells}, measurableSet_le measurable_const hbound, ?_, ?_⟩
  · intro cells hgood hlegal s hs hend F
    have hdom : ENNReal.ofReal (r * boundaryPenalty s F w W B
        (fun i => rowEnvelope y b D q (s i)) x r η) ≤ bound cells := by
      rw [boundaryPenalty_eq_oracle, scaled_terminal_penalty_eq s (rowEnvelope y b D q) w hr
        (show W ⊆ Iic u from fun _ hh => hh.2.le), Finset.sum_add_distrib, ← Finset.mul_sum]
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
      · have he t : -(w t-x)/r = -(t-x)/(2*r) := by dsimp only [w]; ring
        simp_rw [he]
        calc
          _ ≤ ENNReal.ofReal (∑ i, C*g (cells i)) := by
            apply ENNReal.ofReal_le_ofReal
            apply Finset.sum_le_sum
            intro i _
            have h := mixed_growing_terminal_retained_row (r := r) (x := x) hb hD hq hW
              (fun t hh => ⟨hw t hh,hwunit t hh⟩) (s i) id
            have hi : reduce (s i) = cells i := congrFun hs i
            simpa only [retainedPayoff, hi, g, Y, T, C] using h
          _ = _ := by
            rw [← Finset.mul_sum, ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg]
            exact fun _ _ => by unfold g; positivity
      · rw [ENNReal.ofReal_mul hη]
        have hcount : (∑ i, shortRow W B u (s i)) = mixedShortPrefix cells l u y b := by
          unfold mixedShortPrefix
          apply Finset.sum_congr rfl
          intro i _
          have hrow : reduce (s i) = cells i := congrFun hs i
          simpa only [hrow, W, B] using mixed_growing_short_row_eq
            (y := y) (b := b) le_rfl (s i) (hend i)
        rw [hcount]
        exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hVdom cells u hlegal le_rfl)) _
    exact (ENNReal.ofReal_lt_ofReal_iff hd).mp (hdom.trans_lt (lt_of_not_ge hgood))
  · refine ((meas_ge_le_lintegral_div hbound.aemeasurable (by simp [hd.not_le])
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hmean _)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos hd]

#print axioms mixed_growing_terminal_exception

end GW.LEANFULLA
