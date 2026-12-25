import GW.LEANFULLB.MixedOccurrence
import GW.LEANFULLB.FirstWindow

/-! The prefix from the remaining marks at the first successful window. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLB

open LEANMIX
open GW.KMONL_5B (intensityPoisson)
open private measurable_retainedCellEndpoint measurable_retainedLogTilt
  abs_retainedCellWeight_le abs_retainedLogTilt_le from GW.LEANFULLB.MixedTrial

noncomputable section

private def trialSupport (a h b D : ℝ) : Set Cell :=
  (fun p : ℝ × ℝ => Sum.inr (Sum.inl p)) '' retainedWindow a h b D

private theorem retainedCellWeight_zero_off_trial {a h b D : ℝ} {x : Cell}
    (hx : x ∉ trialSupport a h b D) : retainedCellWeight a h b D x = 0 := by
  rcases x with t | p | t
  · rfl
  · have hp : p ∉ retainedWindow a h b D := fun hm => hx ⟨p, hm, rfl⟩
    simp [retainedCellWeight, retainedWeight, hp]
  · rfl

/-- Tail weights are evaluated only on the half-open window. A middle
mark contributes only above the upper gap cutoff, at the same designated
endpoint as the tilted trial. -/
def remainingCellWeight (a h D : ℝ) : Cell → ℝ := by
  classical
  let I := Ioc (a-2*h) (a+2*h)
  exact Sum.elim (I.indicator fun t => 1/t) (Sum.elim
    ({p : ℝ × ℝ | D < p.2-p.1}.indicator (retainedWeight a h D 1))
    (I.indicator fun t => -(1/(1-t))))

theorem measurable_remainingCellWeight (a h D : ℝ) : Measurable (remainingCellWeight a h D) := by
  unfold remainingCellWeight
  have hleft : Measurable (fun t : ℝ => 1/t) := measurable_const.div measurable_id
  have hright : Measurable (fun t : ℝ => -(1/(1-t))) :=
    (measurable_const.div (measurable_const.sub measurable_id)).neg
  exact (hleft.indicator measurableSet_Ioc).sumElim
    (((measurable_retainedWeight a h D 1).indicator
      (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst))).sumElim
      (hright.indicator measurableSet_Ioc))

theorem remainingCellWeight_zero_on_trial {a a' h b D : ℝ} {x : Cell}
    (hx : x ∈ trialSupport a' h b D) : remainingCellWeight a h D x = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hd : ¬ D < p.2-p.1 := not_lt_of_ge hp.1.2
  simp [remainingCellWeight, indicator_of_not_mem, hd]

theorem abs_remainingCellWeight_le {a h D d : ℝ} (hD : 0 < D) (hd : 0 < d)
    (hlo : d ≤ a-2*h) (hhi : a+2*h ≤ 1-d) (x : Cell) :
    |remainingCellWeight a h D x| ≤ max (1/d) (1/D) := by
  classical
  rcases x with t | p | t
  · by_cases ht : t ∈ Ioc (a-2*h) (a+2*h)
    · have hdt := hlo.trans ht.1.le
      simpa only [remainingCellWeight, Sum.elim_inl, indicator_of_mem ht,
        abs_of_nonneg (one_div_pos.mpr (hd.trans_le hdt)).le] using
          (one_div_le_one_div_of_le hd hdt).trans (le_max_left (1/d) (1/D))
    · simpa only [remainingCellWeight, Sum.elim_inl, indicator_of_not_mem ht, abs_zero] using
        (one_div_pos.mpr hd).le.trans (le_max_left (1/d) (1/D))
  · by_cases hp : p ∈ {p : ℝ × ℝ | D < p.2-p.1}
    · simpa only [remainingCellWeight, Sum.elim_inr, Sum.elim_inl, indicator_of_mem hp] using
        (abs_retainedWeight_le hD p (a := a) (h := h) (D := 1)).trans (le_max_right (1/d) (1/D))
    · simpa only [remainingCellWeight, Sum.elim_inr, Sum.elim_inl, indicator_of_not_mem hp, abs_zero] using
        (one_div_pos.mpr hd).le.trans (le_max_left (1/d) (1/D))
  · by_cases ht : t ∈ Ioc (a-2*h) (a+2*h)
    · have hdt : d ≤ 1-t := by linarith [hhi, ht.2]
      simpa only [remainingCellWeight, Sum.elim_inr, indicator_of_mem ht, abs_neg,
        abs_of_nonneg (one_div_pos.mpr (hd.trans_le hdt)).le] using
          (one_div_le_one_div_of_le hd hdt).trans (le_max_left (1/d) (1/D))
    · simpa only [remainingCellWeight, Sum.elim_inr, indicator_of_not_mem ht, abs_zero] using
        (one_div_pos.mpr hd).le.trans (le_max_left (1/d) (1/D))

/-- A common variance budget for the remaining retained weights also
controls their prefix at the first successful window. -/
theorem mixed_first_success_remaining_prefix (ρ : Measure Cell) [IsFiniteMeasure ρ]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι → ℝ) {h b D d cut : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hhb : 2*h ≤ b) (hD : 0 < D) (hd : 0 < d)
    (hl : ∀ i, d ≤ a i-2*h) (hu : ∀ i, a i+2*h ≤ 1-d)
    (hsep : Pairwise fun i j => D+4*h < |a i-a j|)
    {r : ℝ≥0} (hr : r ≠ 0) (V : ℝ)
    (hV : ∀ i, (∫ x in retainedCellEndpoint (a i) h ⁻¹' Icc (a i-2*h) (a i+2*h),
      remainingCellWeight (a i) h D x ^ 2 ∂ρ) ≤ V) :
    let failed := fun i => mixedWindowFailure ρ (a i) h b D cut
    let other := fun i => {w | ∃ t ∈ Icc (a i-2*h) (a i+2*h),
      (r : ℝ) < |weightedPrefix ρ (retainedCellEndpoint (a i) h)
        (remainingCellWeight (a i) h D) (a i-2*h) t w|}
    intensityPoisson ρ {w | ∃ j, w ∉ failed j ∧ (∀ i < j, w ∈ failed i) ∧ w ∈ other j} ≤
      ENNReal.ofReal V / (r : ℝ≥0∞)^2 := by
  classical
  dsimp only
  let e := fun i => retainedCellEndpoint (a i) h
  let l := fun i => a i-2*h
  let u := fun i => a i+2*h
  let W := fun i => trialSupport (a i) h b D
  let G := fun i => remainingCellWeight (a i) h D
  let M := max (1/d) (1/D)
  let ν := fun i => ρ.withDensity (fun x => ENNReal.ofReal (Real.exp (retainedLogTilt (a i) h b D x)))
  let failed := fun i => mixedWindowFailure ρ (a i) h b D cut
  let other := fun i => {w | ∃ t ∈ Icc (l i) (u i), (r : ℝ) < |weightedPrefix ρ (e i) (G i) (l i) t w|}
  have hab (i : ι) : l i ≤ u i := by dsimp [l, u]; linarith
  have he (i : ι) := measurable_retainedCellEndpoint (a i) h
  have hG (i : ι) := measurable_remainingCellWeight (a i) h D
  have hM : 0 ≤ M := (one_div_pos.mpr hd).le.trans (le_max_left _ _)
  have hbounded (i : ι) := abs_remainingCellWeight_le hD hd (hl i) (hu i)
  have hm : ∀ i, MeasurableSet (failed i) := (mixed_window_failures_independent ρ a hh hb hhb hsep cut).1
  have hν (i : ι) : IsFiniteMeasure (ν i) := by
    have hdom : ν i ≤ ENNReal.ofReal (Real.exp (1/4)) • ρ := by
      change ρ.withDensity _ ≤ _
      rw [← withDensity_const]
      exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_retainedLogTilt_le hh hb hhb x))))
    letI : IsFiniteMeasure (ENNReal.ofReal (Real.exp (1/4)) • ρ) :=
      ρ.smul_finite ENNReal.ofReal_ne_top
    exact isFiniteMeasure_of_le _ hdom
  refine first_success_complementary_failure (intensityPoisson ρ) failed other hm
    (fun i => measurableSet_weightedPrefix_failure ρ (he i) (hG i) hM (hbounded i) (hab i) r)
    _ (fun i => (weightedPrefix_maximal ρ (he i) (hG i) hM (hbounded i) (hab i) hr).trans
      (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hV i)) _)) ?_
  intro j
  let R := (⋃ i, W i)ᶜ
  let W' := Option.elim' R W
  let n' := Option.elim' ρ ν
  let e' := Option.elim' (e j) e
  let g' := Option.elim' (G j) (fun i => retainedCellWeight (a i) h b D)
  let M' := Option.elim' M (fun _ : ι => 1/b)
  let l' := Option.elim' (l j) l
  let u' := Option.elim' (u j) u
  let q' := Option.elim' (r : ℝ) (fun _ : ι => cut)
  have hW : Pairwise (Disjoint on W) := fun i k hik =>
    disjoint_image_of_injective (Sum.inr_injective.comp Sum.inl_injective)
      (retainedWindow_disjoint hb.le (hsep hik))
  have hWR (i : ι) : Disjoint R (W i) :=
    disjoint_left.mpr fun _ hx hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
  have hW' : Pairwise (Disjoint on W') := by
    intro i k hik
    rcases i with _ | i <;> rcases k with _ | k
    · exact (hik rfl).elim
    · exact hWR k
    · exact (hWR i).symm
    · exact hW (fun h => hik (congrArg some h))
  letI (i : Option ι) : IsFiniteMeasure (n' i) := by
    cases i with
    | none =>
      change IsFiniteMeasure ρ
      infer_instance
    | some i => exact hν i
  have hne : ∀ i, Measurable (e' i) := fun i => Option.recOn i (he j) he
  have hng : ∀ i, Measurable (g' i) := fun i => Option.recOn i (hG j)
    (fun k => measurable_retainedCellWeight (a k) h b D)
  have hnM : ∀ i, 0 ≤ M' i := fun i => Option.recOn i hM (fun _ => (one_div_pos.mpr hb).le)
  have hnB : ∀ i x, |g' i x| ≤ M' i := fun i => Option.recOn i (hbounded j)
    (fun _ => abs_retainedCellWeight_le hb)
  have hnI : ∀ i, l' i ≤ u' i := fun i => Option.recOn i (hab j) hab
  have hnS : ∀ i x, x ∉ W' i → g' i x = 0 := by
    intro i x hx
    rcases i with _ | i
    · have hmem : x ∈ ⋃ i, W i := not_not.mp hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      exact remainingCellWeight_zero_on_trial hk
    · exact retainedCellWeight_zero_off_trial hx
  have heq : (fun i => {w | ∃ t ∈ Icc (l' i) (u' i),
      q' i < |weightedPrefix (n' i) (e' i) (g' i) (l' i) t w|}) = Option.elim' (other j) failed := by
    funext i
    cases i <;> rfl
  rw [← heq]
  exact iIndepSet_weightedPrefix_failure ρ n' e' g' hne hng hnM hnB l' u' q' hnI hW' hnS

#print axioms measurable_remainingCellWeight
#print axioms remainingCellWeight_zero_on_trial
#print axioms abs_remainingCellWeight_le
#print axioms mixed_first_success_remaining_prefix

end
end GW.LEANFULLB
