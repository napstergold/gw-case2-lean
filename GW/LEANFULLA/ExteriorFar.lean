import GW.LEANFULLA.ExteriorCombine
import GW.LEANFULLB.MarkedPartner

/-! At a fixed far radius the mixed partner fitting energy controls the
whole sample error, on the common rectangle event. -/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 LEANPEEL2 FG_GWC4 LEANBRK
open private countingSample from GW.LEANANN.Localized
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering

private theorem far_score_le_partner {F : ℝ → ℝ} (hF : ValidCDF F)
    {y Δ c D m : ℝ} (hΔ : 0 < Δ) (hD : 0 < D)
    (hbuf : 8*(2*Δ+m) ≤ D)
    (hball : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (upper : Bool) (o : LEANG1.Observation) :
    let W := Ioc (y-2*(2*Δ)) (y+2*(2*Δ))
    let R := {(1:Fin 3)} ×ˢ ((fun p => (orient upper p).1) ⁻¹' W ∩
      (fun p => (orient upper p).2) ⁻¹' Ioc 0 1)
    |cellScore upper (preliminaryPrefix y Δ c) (exterior upper y D) F (comparisonLevel y Δ) o| ≤
      ((7*D/8)^2)⁻¹ * R.indicator
        (fun p => |F (orient upper p.2).2-(orient upper p.2).2|) (taggedCell (reduce o)) := by
  classical
  intro W R
  let S := preliminaryPrefix y Δ c
  let V := exterior upper y D
  have hm : 0 ≤ m := (abs_nonneg _).trans (hball y (by simpa using hD.le))
  have hg : 0 < 7*D/8 := by positivity
  have hplus := hball (y+D) (by rw [add_sub_cancel_left, abs_of_pos hD])
  have hminus := hball (y-D) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hD])
  by_cases ho : o ∈ eligible upper S V
  · let t := (visits upper o).1
    let v := (visits upper o).2
    let w := comparisonLevel y Δ t
    have hS : t ∈ S := ho.2.1
    have ht : y-Δ/8 ≤ t ∧ t < y+3*Δ := hS.1
    have hw : y-2*Δ ≤ w ∧ w ≤ y+2*Δ := by
      dsimp [w, comparisonLevel]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hv : v ∈ V := ho.2.2
    have hvunit : v ∈ Ioo 0 1 := by
      cases upper
      · exact (visitPair_mem_Ioo o.1).2
      · exact (visitPair_mem_Ioo o.1).1
    have hwv : 7*D/8 ≤ |w-v| ∧ 7*D/8 ≤ |w-F v| := by
      cases upper
      · change v ∈ Ico (y+D) 1 at hv
        have hf := (remote_hull_above hF hplus hv hvunit.1).2.1
        rw [abs_sub_comm w v, abs_sub_comm w (F v)]
        exact ⟨(show 7*D/8 ≤ v-w by linarith [hv.1, hw.2]).trans (le_abs_self _),
          (show 7*D/8 ≤ F v-w by linarith [hf, hw.2]).trans (le_abs_self _)⟩
      · change v ∈ Ioc 0 (y-D) at hv
        have hf := (remote_hull_below hF hminus hv hvunit.2).2.2
        exact ⟨(show 7*D/8 ≤ w-v by linarith [hv.2, hw.1]).trans (le_abs_self _),
          (show 7*D/8 ≤ w-F v by linarith [hf, hw.1]).trans (le_abs_self _)⟩
    let A := ((fun p : ℝ × ℝ => (orient upper p).1) ⁻¹' W ∩
      (fun p : ℝ × ℝ => (orient upper p).2) ⁻¹' Ioc 0 1)
    have htW : t ∈ W := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem : LEANJ4A.tagged o ∈ {(1:Fin 3)} ×ˢ A :=
      ⟨ho.1, htW, hvunit.1, hvunit.2.le⟩
    have hr : taggedCell (reduce o) ∈ R := (middle_rectangle_iff A o).mp hmem
    have hpair : (taggedCell (reduce o)).2 = visitPair o.1 := by
      obtain ⟨q,j⟩ := o
      have hj : j = 1 := ho.1
      subst j
      rw [reduce, show occupied q (1 : Fin 3) = Sum.inr (Sum.inl (visitPair q))
        from occupied_middle q 0]
      rfl
    rw [cellScore, indicator_of_mem ho, indicator_of_mem hr, hpair]
    simpa only [w, t, v, visits, div_eq_mul_inv, mul_comm] using
      abs_jump_le_of_gap hg hwv.1 hwv.2 (le_refl |F v-v|)
  · rw [cellScore, indicator_of_not_mem ho, abs_zero]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => abs_nonneg _) _)

/-- A bound for each orientation of the far score. The wide window used
for counting contains the whole comparison prefix. -/
theorem mixed_far_exterior_bound {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hs₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hs₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    ∃ C > 0, ∀ {n : ℕ} {cells : CellSample n}, RectangleCounts μ cells →
      ∀ {row : LEANG1.Sample n}, reduce ∘ row = cells →
      ∀ {F : ℝ → ℝ}, LEANFULLB.IsCDF F →
      ∀ {y Δ c D m : ℝ}, 0 < Δ → 0 < D → 0 < y-D → y+D < 1 →
      8*(2*Δ+m) ≤ D → (∀ v, |v-y| ≤ D → |F v-v| ≤ m) →
      ∀ upper : Bool,
        let U := 20 * Real.log ((n:ℝ)+1)
        let E := weightedError μ F
        |∑ i, cellScore upper (preliminaryPrefix y Δ c) (exterior upper y D) F
          (comparisonLevel y Δ) (row i)| ≤
          ((7*D/8)^2)⁻¹ * (n*(C*(2*Δ)*E) +
            8*(2*Real.sqrt (n*((3*M)*((y+2*(2*Δ))-(y-2*(2*Δ))))*U) + 5*U)) := by
  obtain ⟨C,hC,henergy⟩ := LEANFULLB.mixed_empirical_partner_energy hμ hbase hM hs₀ hs₁ hJ
  refine ⟨C,hC,?_⟩
  intro n cells hrect row hrow F hF y Δ c D m hΔ hD hy₀ hy₁ hbuf hball upper U E
  have hm : 0 ≤ m := (abs_nonneg _).trans (hball y (by simpa using hD.le))
  have hlo : 0 ≤ y-2*(2*Δ) := by linarith
  have hhi : y+2*(2*Δ) ≤ 1 := by linarith
  have hC' := henergy (a := y) (h := 2*Δ) (by positivity) hlo hhi hrect hF
  let W := Ioc (y-2*(2*Δ)) (y+2*(2*Δ))
  let anchor := fun p : ℝ × ℝ => (orient upper p).1
  let partner := fun p : ℝ × ℝ => (orient upper p).2
  let R := {(1:Fin 3)} ×ˢ (anchor ⁻¹' W ∩ partner ⁻¹' Ioc 0 1)
  let f (p : Fin 3 × (ℝ × ℝ)) := |F (partner p.2)-partner p.2|
  let z := taggedCell ∘ cells
  have haf : Measurable anchor := by cases upper <;> first | exact measurable_fst | exact measurable_snd
  have hpf : Measurable partner := by cases upper <;> first | exact measurable_snd | exact measurable_fst
  have hf : Measurable (fun v => |F v-v|) :=
    ((validCDF_of_isCDF hF).1.measurable.sub measurable_id).abs
  have hs := LEANFULLB.empirical_window_partner_integral z haf hpf
    (y-2*(2*Δ)) (y+2*(2*Δ)) hf
  change _ = ∑ i, R.indicator f (z i) at hs
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => far_score_le_partner
    (c := c) (validCDF_of_isCDF hF) hΔ hD hbuf hball upper (row i))
  change (∑ i, |cellScore upper _ _ F _ (row i)|) ≤
    ∑ i, ((7*D/8)^2)⁻¹ * R.indicator f (taggedCell (reduce (row i))) at hsum
  have hz (i : Fin n) : taggedCell (reduce (row i)) = z i := congrArg taggedCell (congrFun hrow i)
  simp_rw [hz, ← Finset.mul_sum, ← hs] at hsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  cases upper
  · exact hC'.1
  · exact hC'.2

#print axioms mixed_far_exterior_bound

end GW.LEANFULLA
