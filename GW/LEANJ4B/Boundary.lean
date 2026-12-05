import GW.LEANI2.SwitchException
import GW.LEANH4.Reflection

/-! Reflect actual maximizing fibers and pull the two strict boundary
exceptions back to the original padded sampling law. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANJ4B

open LEANMIX LEANG1 LEANINT2 LEANI2 LEANH4

private theorem measurable_reflect_sample (n : ℕ) :
    Measurable (@reflectSample n) := by
  apply measurable_pi_lambda
  intro i
  apply Measurable.prodMk
  · apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro j
    exact measurable_const.sub ((measurable_pi_apply j.rev).comp
      (measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply i))))
  · exact (measurable_of_countable (fun j : Fin 3 => j.rev)).comp
      (measurable_snd.comp (measurable_pi_apply i))

/-- A measurable exceptional set pulls back with the same budget. -/
theorem except_map_pullback {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {f : Ω → S} (hf : Measurable f) {b : ℝ≥0∞} {g : S → Prop}
    (h : LEANG3.Except (P.map f) b g) :
    LEANG3.Except P b (fun ω => g (f ω)) := by
  obtain ⟨bad, hm, hgood, hprob⟩ := h
  exact ⟨f ⁻¹' bad, hf hm, fun ω hω => hgood _ hω, (Measure.map_apply hf hm).symm.trans_le hprob⟩

/-- A right-sided estimate on the original and reflected rows yields
both strict inequalities in the exact form required by AnalyticBudgets.
The hypotheses may restrict to any original and reflected fitting balls
that correspond on the fits to which the comparison is applied. -/
theorem strict_boundaries_of_oriented_events
    {n : ℕ} (P : Measure Outcomes) (y z R : ℝ) (onBalls : Outcomes → Prop)
    (rightBalls leftBalls : Sample n → (ℝ → ℝ) → Prop) (eRight eLeft : ℝ)
    (hballs : ∀ ω F, F ∈ fits (samplePrefix n ω) → onBalls ω →
      rightBalls (samplePrefix n ω) F ∧
      leftBalls (reflectSample (samplePrefix n ω)) (reflectFit F))
    (hright : LEANG3.Except (P.map (samplePrefix n)) (ENNReal.ofReal eRight)
      (fun w => ∀ F ∈ fits w, rightBalls w F →
        LEANINT.testLevel y z n < F (y + radius n * R)))
    (hleft : LEANG3.Except (P.map (reflectSample ∘ samplePrefix n)) (ENNReal.ofReal eLeft)
      (fun w => ∀ F ∈ fits w, leftBalls w F →
        LEANINT.testLevel (1 - y) (-z) n < F (1 - y + radius n * R))) :
    LEANG3.Except P (ENNReal.ofReal eRight)
      (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
        LEANINT.testLevel y z n < F (y + radius n * R)) ∧
    LEANG3.Except P (ENNReal.ofReal eLeft)
      (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
        1 - LEANINT.testLevel y z n < 1 - F (y - radius n * R)) := by
  constructor
  · exact (except_map_pullback (measurable_prefix n) hright).mono le_rfl
      (fun ω h F hF => h F hF.1 (hballs ω F hF.1 hF.2).1)
  · refine (except_map_pullback ((measurable_reflect_sample n).comp (measurable_prefix n))
      hleft).mono le_rfl ?_
    intro ω h F hF
    have hreflect := h (reflectFit F) (reflect_mem_fits hF.1) (hballs ω F hF.1 hF.2).2
    have hx : LEANINT.testLevel (1 - y) (-z) n = 1 - LEANINT.testLevel y z n := by
      unfold LEANINT.testLevel
      ring
    have ht : 1 - (1 - y + radius n * R) = y - radius n * R := by ring
    simpa only [reflectFit, hx, ht] using hreflect

/-- The short-mark count is a sum over subjects, counting a subject once
when either endpoint lies in the parent and the other lies in the cutoff. -/
noncomputable def shortCount {n : ℕ} (W B : Set ℝ) (w : Sample n) : ℝ≥0∞ :=
  ∑ i, (LEANH1.marked 1 ((W ×ˢ B) ∪ (B ×ˢ W))).indicator (fun _ => 1) (w i)

/-- The actual finite row has a short-count expectation of order
`n * (u-l) * b²`. The middle likelihood contributes one power of `b`. -/
theorem short_count_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n : ℕ) {l u y b M : ℝ} (hlu : l ≤ u) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hWB : Ioo l u ⊆ Ioo (y-b) (y+b))
    (hupper : ∀ p ∈ Ioo (y-b) (y+b) ×ˢ Ioo (y-b) (y+b), j p ≤ M) :
    (∫⁻ w, shortCount (Ioo l u) (Ioo (y-b) (y+b)) w ∂sampleLaw μ id n) ≤
      ENNReal.ofReal (8 * (n : ℝ) * M * (u-l) * b^2) := by
  let W := Ioo l u
  let B := Ioo (y-b) (y+b)
  let A := (W ×ˢ B) ∪ (B ×ˢ W)
  let C := LEANH1.marked 1 A
  have hW : MeasurableSet W := measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo
  have hA : MeasurableSet A := (hW.prod hB).union (hB.prod hW)
  have hC : MeasurableSet C := LEANH1.measurableSet_marked hA
  have htri : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsubset : A ⊆ B ×ˢ B := union_subset (prod_mono hWB Subset.rfl) (prod_mono Subset.rfl hWB)
  have hvolB : volume B = ENNReal.ofReal (2*b) := by
    rw [show B = Ioo (y-b) (y+b) from rfl, Real.volume_Ioo]
    congr 1
    ring
  have hvolA : volume A ≤ 2 * (ENNReal.ofReal (u-l) * ENNReal.ofReal (2*b)) := by
    apply (measure_union_le _ _).trans_eq
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, hvolB]
    rw [show volume W = ENNReal.ofReal (u-l) from Real.volume_Ioo]
    rw [mul_comm (ENNReal.ofReal (2*b)) (ENNReal.ofReal (u-l)),
      two_mul (ENNReal.ofReal (u-l) * ENNReal.ofReal (2*b))]
  have hmass : observationLaw μ id C ≤
      (ENNReal.ofReal M * ENNReal.ofReal (2*b)) *
        (2 * (ENNReal.ofReal (u-l) * ENNReal.ofReal (2*b))) := by
    change observationLaw μ id (LEANH1.marked 1 A) ≤ _
    rw [LEANH1.compact_marked_probability μ hj hμ 1 hA]
    simp only [one_ne_zero, if_false, if_true]
    calc
      _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal M * ENNReal.ofReal (2*b) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hA.inter htri)] with p hp
        obtain ⟨hu, hv⟩ := hsubset hp.1
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hupper p ⟨hu, hv⟩))
          (ENNReal.ofReal_le_ofReal (by linarith [hu.1, hv.2]))
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_left' ((measure_mono inter_subset_left).trans hvolA) _
  let g : LEANG1.Observation → ℝ≥0∞ := C.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hC
  have he (i : Fin n) : Measurable (fun w : Sample n => w i) := measurable_pi_apply i
  change (∫⁻ w, ∑ i, g (w i) ∂sampleLaw μ id n) ≤ _
  rw [lintegral_finset_sum (f := fun i (w : Sample n) => g (w i))
    Finset.univ (fun i _ => hg.comp (he i))]
  have hEach (i : Fin n) :
      (∫⁻ w, g (w i) ∂sampleLaw μ id n) = observationLaw μ id C := by
    calc
      _ = ∫⁻ o, g o ∂(sampleLaw μ id n).map (fun w => w i) :=
        (lintegral_map hg (he i)).symm
      _ = _ := by
        rw [(LEANH1.sample_iid μ n).2 i]
        simp [g, lintegral_indicator hC]
  simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_left' hmass _).trans_eq ?_
  have hmul : 8 * (n : ℝ) * M * (u-l) * b^2 =
      (n : ℝ) * ((M * (2*b)) * (2 * ((u-l) * (2*b)))) := by ring
  simp only [hmul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_mul (by positivity : 0 ≤ M * (2*b)),
    ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (sub_nonneg.mpr hlu), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast]

#print axioms except_map_pullback
#print axioms strict_boundaries_of_oriented_events
#print axioms short_count_mean

end GW.LEANJ4B
