import GW.LEANFULLB.StripePrefixGrid

/-! Positive and negative prefix sums can be rounded on the same probability grid. -/

open Classical MeasureTheory Set

namespace GW.LEANFULLB

noncomputable section

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]

/-- A prefix includes the weight of a row exactly when its local visit has arrived. -/
def stripePrefixWeight (e w : α → ℝ) (t : ℝ) (o : α) : ℝ :=
  if e o ≤ t then w o else 0

theorem measurable_stripePrefixWeight {e w : α → ℝ}
    (he : Measurable e) (hw : Measurable w) (t : ℝ) :
    Measurable (stripePrefixWeight e w t) :=
  hw.ite (measurableSet_le he measurable_const) measurable_const

/-- At most the expected weight in a grid interval is lost in rounding
a centered nonnegative prefix to its two grid endpoints. -/
theorem stripe_prefix_rounding {e w : α → ℝ} (he : Measurable e) (hw : Measurable w)
    {B : ℝ} (hB : 0 ≤ B) (hcap : ∀ᵐ o ∂P, w o ∈ Icc 0 B)
    {n : ℕ} (row : Fin n → α) (hrow : ∀ i, 0 ≤ w (row i))
    {a t b R : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : |(∑ i, stripePrefixWeight e w a (row i)) -
      n * (∫ o, stripePrefixWeight e w a o ∂P)| ≤ R)
    (hb : |(∑ i, stripePrefixWeight e w b (row i)) -
      n * (∫ o, stripePrefixWeight e w b o ∂P)| ≤ R) :
    |(∑ i, stripePrefixWeight e w t (row i)) -
      n * (∫ o, stripePrefixWeight e w t o ∂P)| ≤
        R + n * (B * (P.map e).real (Ioc a b)) := by
  let F := stripePrefixWeight e w
  let S (u : ℝ) := ∑ i, F u (row i)
  let E (u : ℝ) := ∫ o, F u o ∂P
  have hmono {s u : ℝ} (hsu : s ≤ u) {o : α} (ho : 0 ≤ w o) : F s o ≤ F u o := by
    by_cases hs : e o ≤ s
    · simp [F, stripePrefixWeight, hs, hs.trans hsu]
    · by_cases hu : e o ≤ u <;> simp [F, stripePrefixWeight, hs, hu, ho]
  have hS : Monotone S := fun _ _ hs =>
    Finset.sum_le_sum fun i _ => hmono hs (hrow i)
  have hInt (u : ℝ) : Integrable (F u) P := by
    apply Integrable.of_mem_Icc 0 B (measurable_stripePrefixWeight he hw u).aemeasurable
    filter_upwards [hcap] with o ho
    by_cases h : e o ≤ u <;> simp [F, stripePrefixWeight, h, ho, hB]
  have hE : Monotone E := fun s u hs => integral_mono_ae (hInt s) (hInt u)
    (hcap.mono fun _ ho => hmono hs ho.1)
  let D := e ⁻¹' Ioc a b
  have hD : MeasurableSet D := he measurableSet_Ioc
  have hgap : E b - E a ≤ B * (P.map e).real (Ioc a b) := by
    change (∫ o, F b o ∂P) - (∫ o, F a o ∂P) ≤ _
    rw [← integral_sub (hInt b) (hInt a)]
    calc
      _ ≤ ∫ o, D.indicator (fun _ => B) o ∂P := by
        apply integral_mono_ae ((hInt b).sub (hInt a)) ((integrable_const _).indicator hD)
        filter_upwards [hcap] with o ho
        by_cases ha' : e o ≤ a
        · simp [D, F, stripePrefixWeight, ha', ha'.trans (hat.trans htb), not_lt_of_ge ha']
        · by_cases hb' : e o ≤ b <;>
            simp [D, F, stripePrefixWeight, ha', hb', lt_of_not_ge ha', ho.2]
      _ = _ := by
        rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_comm,
          Measure.real, Measure.real, Measure.map_apply he measurableSet_Ioc]
  have hNt : (n : ℝ) * (E t - E a) ≤ n * (B * (P.map e).real (Ioc a b)) :=
    mul_le_mul_of_nonneg_left ((sub_le_sub_right (hE htb) _).trans hgap) (Nat.cast_nonneg _)
  have hNb : (n : ℝ) * (E b - E t) ≤ n * (B * (P.map e).real (Ioc a b)) :=
    mul_le_mul_of_nonneg_left ((sub_le_sub_left (hE hat) _).trans hgap) (Nat.cast_nonneg _)
  change |S a - n * E a| ≤ R at ha
  change |S b - n * E b| ≤ R at hb
  change |S t - n * E t| ≤ _
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [hS hat, hS htb]

#print axioms measurable_stripePrefixWeight
#print axioms stripe_prefix_rounding

end
end GW.LEANFULLB
