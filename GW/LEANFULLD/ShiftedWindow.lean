import GW.LEANINT2.Main

/-! A deterministic linear tilt preserves the fixed-window convergence.
For the Brownian quadratic drift it translates the test level. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG5 LEANINT2 LEANFCLT3

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

noncomputable local instance (R : ℕ) : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) := borel _
local instance (R : ℕ) : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩

set_option maxHeartbeats 550000 in
/-- The finite traces and oscillation bound survive addition of a
fixed slope pinned at the left endpoint. -/
theorem windowLimit_add_linear {P : ℕ → ProbabilityMeasure Ω} {Q : ProbabilityMeasure Θ}
    {R : ℕ} {score : Θ → ℝ → ℝ} {oracle : ℕ → Ω → ℝ → ℝ}
    (h : WindowLimit P Q R score oracle) (m : ℝ) :
    WindowLimit P Q R (fun ω s => score ω s+m*(s+R))
      (fun n ω s => oracle n ω s+m*(s+R)) := by
  refine ⟨fun n s => (h.eval_measurable n s).add_const _, ?_, ?_, ?_⟩
  · intro n ω
    obtain ⟨l,hl⟩ := h.bounded n ω
    refine ⟨l - |m| * (2*R),?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have hlow := hl (mem_image_of_mem (oracle n ω) hs)
    have hs₀ : 0 ≤ s+R := by linarith [hs.1]
    have hs₁ : s+R ≤ 2*R := by linarith [hs.2]
    have hmul := mul_le_mul (le_abs_self (-m)) hs₁ hs₀ (abs_nonneg (-m))
    rw [abs_neg] at hmul
    change l ≤ oracle n ω s at hlow
    change l - |m| * (2*R) ≤ oracle n ω s + m*(s+R)
    linarith only [hlow,hmul]
  · obtain ⟨X,hX,hmatch,htrace⟩ := h.traces
    let U : C(LEANG4.Window (R : ℝ), ℝ) :=
      ⟨fun s => m*((s : ℝ)+R), continuous_const.mul (continuous_subtype_val.add continuous_const)⟩
    let X' := fun ω => X ω+U
    have hX' : Measurable X' := hX.add_const U
    refine ⟨X',hX',?_,?_⟩
    · filter_upwards [hmatch] with ω hω
      intro t
      change X ω t + m*((t : ℝ)+R) = _
      rw [hω t]
      ring
    · intro I inst v
      let sh (x : I → ℝ) (i : I) := x i+m*((v i : ℝ)+R)
      have hsh : Continuous sh := continuous_pi fun i => (continuous_apply i).add continuous_const
      have hm (n : ℕ) : Measurable (fun ω i => oracle n ω (v i)) :=
        measurable_pi_lambda _ (fun i => h.eval_measurable n (v i))
      have hm₀ : Measurable (fun ω i => X ω (v i)) :=
        measurable_pi_lambda _ (fun i => (continuous_windowEval (v i)).measurable.comp hX)
      convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (htrace v) hsh using 2 <;>
        apply Subtype.ext <;>
        simp [ProbabilityMeasure.toMeasure_map, Measure.map_map, hsh.measurable, hm, hm₀,
          Function.comp_def, sh, X', U]

  · intro a ha e he
    obtain ⟨d,hd,hosc⟩ := h.oscillation (a/2) (half_pos ha) e he
    let k := max 1 |m|
    have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
    let d' := min d ((a/2)/k)
    refine ⟨d',lt_min hd (div_pos (half_pos ha) hk),?_⟩
    filter_upwards [hosc] with n hn
    refine (measure_mono ?_).trans hn
    intro ω hω
    simp only [oscFailure, mem_setOf_eq] at hω ⊢
    intro hbound
    apply hω
    intro s t hst
    have hst₀ : dist s t < d := hst.trans_le (min_le_left _ _)
    have hst₁ : dist s t ≤ (a/2)/k := hst.le.trans (min_le_right _ _)
    have hcoef : |m| * dist s t ≤ a/2 := by
      calc
        _ ≤ k*dist s t := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
        _ ≤ k*((a/2)/k) := mul_le_mul_of_nonneg_left hst₁ hk.le
        _ = _ := by field_simp; ring
    have hlinear : |m*((s : ℝ)+R)-m*((t : ℝ)+R)| ≤ a/2 := by
      rw [show m*((s : ℝ)+R)-m*((t : ℝ)+R) = m*((s : ℝ)-(t : ℝ)) by ring,abs_mul]
      exact hcoef
    have ht := hbound s t hst₀
    rw [Real.dist_eq] at ht ⊢
    have htri := abs_add_le (oracle n ω s-oracle n ω t) (m*((s : ℝ)+R)-m*((t : ℝ)+R))
    rw [show oracle n ω s+m*((s : ℝ)+R)-(oracle n ω t+m*((t : ℝ)+R)) =
      (oracle n ω s-oracle n ω t)+(m*((s : ℝ)+R)-m*((t : ℝ)+R)) by ring]
    exact htri.trans ((add_le_add ht hlinear).trans_eq (by ring))

/-- After subtracting the value at the left endpoint, subtracting a
linear slope is exactly a change in the Brownian test level. -/
theorem windowLimit_shift_test {Ξ : Type*} [MeasurableSpace Ξ] {B : ℝ≥0 → Ξ → ℝ}
    {P : ℕ → ProbabilityMeasure Ω} {Q : ProbabilityMeasure (Ξ × Ξ)}
    {R : ℕ} {σ z : ℝ} (hσ : 0 < σ) {oracle : ℕ → Ω → ℝ → ℝ}
    (h : WindowLimit P Q R (oracleScore (B := B) σ z) oracle) (d : ℝ) :
    WindowLimit P Q R (oracleScore (B := B) σ (z+d/σ^2))
      (fun n ω s => oracle n ω s-d*(s+R)) := by
  obtain ⟨he,hb,ht,ho⟩ := windowLimit_add_linear h (-d)
  refine ⟨fun n s => by simpa only [neg_mul,sub_eq_add_neg] using he n s,
    by simpa only [neg_mul,sub_eq_add_neg] using hb, ?_, by simpa only [neg_mul,sub_eq_add_neg] using ho⟩
  obtain ⟨X,hX,hmatch,htrace⟩ := ht
  refine ⟨X,hX,?_,?_⟩
  · filter_upwards [hmatch] with ω hω
    intro s
    rw [hω s, oracleScore, oracleScore, oracleScore, oracleScore]
    field_simp [hσ.ne']
    ring
  · simpa only [neg_mul,sub_eq_add_neg] using @htrace

#print axioms windowLimit_add_linear
#print axioms windowLimit_shift_test

end GW.LEANFULLD
