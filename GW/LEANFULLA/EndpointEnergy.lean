import GW.LEANFULLA.Brackets
import GW.LEANFBALL.FittingBalls
import GW.LEANK1B.WeakScore

/-! Each visit supplies two endpoints to the occupied-cell base measure.
The endpoint error therefore integrates against twice the visit measure. -/

open MeasureTheory Set
open scoped ENNReal Classical

namespace GW.LEANFULLA

open LEANMIX LEANK1B

/-- Sum a nonnegative function over a cell's actual visit endpoints. -/
noncomputable def endpointSum (g : ℝ → ℝ≥0∞) : Cell → ℝ≥0∞ :=
  Sum.elim g (Sum.elim (fun p => g p.1 + g p.2) g)

theorem measurable_endpointSum {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (endpointSum g) :=
  hg.sumElim (((hg.comp measurable_fst).add (hg.comp measurable_snd)).sumElim hg)

theorem lintegral_endpointSum (μ : Design) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ c, endpointSum g c ∂cellBase μ) = ∫⁻ x, g x ∂rowMeasure μ := by
  have hmid : Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) :=
    measurable_inr.comp measurable_inl
  have hlast : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
    measurable_inr.comp measurable_inr
  rw [cellBase_split, lintegral_add_measure, lintegral_add_measure,
    lintegral_map (measurable_endpointSum hg) measurable_inl,
    lintegral_map (measurable_endpointSum hg) hmid,
    lintegral_map (measurable_endpointSum hg) hlast]
  change (∫⁻ x, g x ∂firstMeasure μ) +
    (∫⁻ p : ℝ × ℝ, g p.1 + g p.2 ∂adjacentMeasure μ) +
    (∫⁻ x, g x ∂lastMeasure μ) = _
  rw [lintegral_add_left (f := fun p : ℝ × ℝ => g p.1)
      (hg.comp measurable_fst) (fun p => g p.2), rowMeasure,
    lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
    lintegral_map hg measurable_snd, lintegral_map hg measurable_fst]
  ac_rfl

theorem lintegral_endpointSum_eq_twice_visits (μ : Design)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ c, endpointSum g c ∂cellBase μ) = 2 * ∫⁻ x, g x ∂visitMeasure μ := by
  rw [lintegral_endpointSum μ hg, rowMeasure_eq, lintegral_smul_measure, smul_eq_mul]

theorem mixed_endpoint_error (μ : Design) {F : ℝ → ℝ} (hF : Measurable F) :
    (∫⁻ c, endpointSum (sqError F id) c ∂cellBase μ) = LEANFBALL.weightedErrorSq μ F :=
  lintegral_endpointSum μ (((hF.sub measurable_id).pow_const 2).ennreal_ofReal)

/-- Squared errors at a cell's actual endpoints, in the real integral
used to bound the weak-score remainder. -/
def endpointEnergy (F : ℝ → ℝ) : Cell → ℝ :=
  let e (x : ℝ) := (F x - x) ^ 2
  Sum.elim e (Sum.elim (fun p => e p.1 + e p.2) e)

theorem endpointEnergy_nonneg (F : ℝ → ℝ) (c : Cell) : 0 ≤ endpointEnergy F c := by
  rcases c with x | (⟨x,y⟩ | y) <;> simp only [endpointEnergy, Sum.elim_inl, Sum.elim_inr] <;> positivity

theorem endpointEnergy_integrable (μ : Design) [IsFiniteMeasure (cellBase μ)]
    {F : ℝ → ℝ} (hF : ValidCDF F) : Integrable (endpointEnergy F) (cellBase μ) := by
  have hm := (hF.1.measurable.sub measurable_id).pow_const 2
  have he : Measurable (endpointEnergy F) :=
    hm.sumElim (((hm.comp measurable_fst).add (hm.comp measurable_snd)).sumElim hm)
  refine (integrable_const (2 : ℝ)).mono' he.aestronglyMeasurable ?_
  filter_upwards [ae_legalCells μ] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (endpointEnergy_nonneg F c)]
  have hs (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : (F x - x)^2 ≤ 1 := by
    have hh : |F x - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, (hF.2 x hx).1],
      by linarith [hx.1, (hF.2 x hx).2]⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  rcases c with x | (⟨x,y⟩ | y)
  · exact (hs x hc).trans (by norm_num)
  · have hxy : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hc
    change (F x - x)^2 + (F y - y)^2 ≤ 2
    linarith [hs x hxy.1, hs y hxy.2.1]
  · exact (hs y hc).trans (by norm_num)

theorem integral_endpointEnergy (μ : Design) [IsFiniteMeasure (cellBase μ)]
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    (∫ c, endpointEnergy F c ∂cellBase μ) = (LEANFBALL.weightedErrorSq μ F).toReal := by
  have hi := ofReal_integral_eq_lintegral_ofReal (endpointEnergy_integrable μ hF)
    (ae_of_all _ (endpointEnergy_nonneg F))
  have h (c : Cell) : ENNReal.ofReal (endpointEnergy F c) = endpointSum (sqError F id) c := by
    rcases c with x | (⟨x,y⟩ | y)
    · rfl
    · exact ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
    · rfl
  simp_rw [h, mixed_endpoint_error μ hF.1.measurable] at hi
  have hn : 0 ≤ ∫ c, endpointEnergy F c ∂cellBase μ := integral_nonneg (endpointEnergy_nonneg F)
  simpa only [ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal hi

theorem cell_weak_score_remainder {F : ℝ → ℝ} (hF : ValidCDF F)
    {D : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
        |D u v - D u' v'| ≤ M * (|u-u'| + |v-v'|))
    {c : Cell} (hc : c ∈ legalCells) :
    |(density F c - density id c) * (weakScore D F c - weakScore D id c)| ≤
      2 * M * endpointEnergy F c := by
  let z₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let z₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hprod {p q a b : ℝ} (hp : |p| ≤ |a| + |b|)
      (hq : |q| ≤ M * (|a| + |b|)) :
      |p * q| ≤ 2 * M * (a^2 + b^2) := by
    rw [abs_mul]
    calc
      _ ≤ (|a| + |b|) * (M * (|a| + |b|)) :=
        mul_le_mul hp hq (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        nlinarith [mul_nonneg hM (sq_nonneg (|a| - |b|)), sq_abs a, sq_abs b]
  simp only [density, piecewise_eq_of_mem _ _ _ hc]
  rcases c with x | (⟨x,y⟩ | y)
  · have hx : x ∈ Ioo (0 : ℝ) 1 := hc
    have hl := hLip 0 z₀ (F x) (hF.2 x hx) 0 z₀ x (Ioo_subset_Icc_self hx)
    simpa [cellMass, weakScore, endpointEnergy] using
      (hprod (a := F x - x) (b := 0) (p := F x - x)
        (by simp) (by simpa using hl))
  · have hxy : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hc
    have hl := hLip (F x) (hF.2 x hxy.1) (F y) (hF.2 y hxy.2.1)
      x (Ioo_subset_Icc_self hxy.1) y (Ioo_subset_Icc_self hxy.2.1)
    simp only [cellMass, weakScore, endpointEnergy, Sum.elim_inr, Sum.elim_inl, id_eq]
    refine hprod ?_ hl
    rw [show F y - F x - (y - x) = (F y - y) - (F x - x) by ring]
    simpa only [sub_eq_add_neg, abs_neg, add_comm] using abs_add_le (F y - y) (-(F x - x))
  · have hy : y ∈ Ioo (0 : ℝ) 1 := hc
    have hl := hLip (F y) (hF.2 y hy) 1 z₁ y (Ioo_subset_Icc_self hy) 1 z₁
    simp only [cellMass, weakScore, endpointEnergy, Sum.elim_inr, id_eq]
    rw [show 1 - F y - (1 - y) = -(F y - y) by ring]
    simpa using (hprod (a := F y - y) (b := 0) (p := -(F y - y))
      (by simpa only [abs_neg, abs_zero, add_zero] using (le_rfl : |F y - y| ≤ |F y - y|))
      (by simpa using hl))

#print axioms lintegral_endpointSum
#print axioms lintegral_endpointSum_eq_twice_visits
#print axioms mixed_endpoint_error
#print axioms integral_endpointEnergy
#print axioms cell_weak_score_remainder

end GW.LEANFULLA
