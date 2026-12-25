import GW.LEANP13.PrefixExterior

/-! Variation of the remote partner weight in ESM S15.3. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

/-- On a remote shell of width at most `D`, the partner score envelope
has supremum at most `2/D` and variation at most `10/D`. The distance
is to the facing edge of the block, in either orientation. -/
theorem fixed_truth_remote_weight_variation {F : ℝ → ℝ} (hF : Monotone F)
    {l r c D E : ℝ} (hlr : l ≤ r) (hD : 0 < D) (hED : E ≤ D) (hwidth : r-l ≤ D)
    (upper : Bool)
    (hsep : ∀ x ∈ Icc l r, D ≤ if upper then c-x else x-c)
    (herr : ∀ x ∈ Icc l r, |F x-x| ≤ E) :
    let w := fun x => 2*|F x-x|/(if upper then c-x else x-c)^2
    (∀ x ∈ Icc l r, w x ∈ Icc 0 (2/D)) ∧ eVariationOn w (Icc l r) ≤ ENNReal.ofReal (10/D) := by
  let f := fun x : ℝ => (F x-x)/|x-c|^2
  let w := fun x : ℝ => 2*|F x-x|/(if upper then c-x else x-c)^2
  change (∀ x ∈ Icc l r, w x ∈ Icc 0 (2/D)) ∧ eVariationOn w (Icc l r) ≤ _
  have hgap (x : ℝ) (hx : x ∈ Icc l r) : D ≤ |x-c| := by
    have h := hsep x hx
    cases upper
    · exact h.trans (le_abs_self _)
    · exact h.trans (by simpa only [neg_sub] using neg_le_abs (x-c))
  have hside : c ≤ l ∨ r ≤ c := by
    cases upper
    · have h := hsep l (left_mem_Icc.mpr hlr)
      simp only [Bool.false_eq_true, if_false] at h
      left
      linarith
    · have h := hsep r (right_mem_Icc.mpr hlr)
      simp only [if_true] at h
      right
      linarith
  have hform (x : ℝ) : w x = 2*|f x| := by
    simp only [w, f, abs_div, abs_pow, abs_abs, sq_abs, mul_div_assoc]
    cases upper
    · rfl
    · rw [if_pos rfl, show c-x = -(x-c) by ring, neg_sq]
  have hvar : eVariationOn f (Icc l r) ≤ ENNReal.ofReal (5*D/D^2) :=
    (GW.LEANP13.reciprocal_cell_variation hlr (hF.monotoneOn _) (fun x hx => (herr x hx).trans hED)
      hwidth hD.le hD hgap hside).1
  have hL : LipschitzWith 2 (fun t : ℝ => 2*|t|) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub s t) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hform]
    refine ⟨by positivity, ?_⟩
    have hp : 0 < |x-c| := hD.trans_le (hgap x hx)
    have hbound : |f x| ≤ D/D^2 := by
      simp only [f, abs_div, abs_pow, abs_abs]
      exact div_le_div₀ hD.le ((herr x hx).trans hED) (pow_pos hD 2) (pow_le_pow_left₀ hD.le (hgap x hx) 2)
    calc
      _ ≤ 2*(D/D^2) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by field_simp [hD.ne']; ring
  · rw [eVariationOn.eq_of_eqOn (f' := (fun t : ℝ => 2*|t|) ∘ f) (fun x _ => hform x)]
    calc
      _ ≤ (2 : ℝ≥0∞)*eVariationOn f (Icc l r) :=
        hL.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
      _ ≤ (2 : ℝ≥0∞)*ENNReal.ofReal (5*D/D^2) := mul_le_mul_left' hvar _
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        field_simp [hD.ne']; ring

#print axioms fixed_truth_remote_weight_variation

private theorem upper_set_on_interval {S : Set ℝ} {l r : ℝ}
    (hS : ∀ u ∈ Icc l r, ∀ v ∈ Icc l r, u ≤ v → u ∈ S → v ∈ S) :
    (S ∩ Icc l r = ∅) ∨ ∃ t ∈ Icc l r,
      (S ∩ Icc l r = Ici t ∩ Icc l r) ∨ (S ∩ Icc l r = Ioi t ∩ Icc l r) := by
  let T := S ∩ Icc l r
  change T = ∅ ∨ _
  by_cases hne : T.Nonempty
  · let t := sInf T
    have hbounded : BddBelow T := ⟨l, fun _ h => h.2.1⟩
    have ht : t ∈ Icc l r := ⟨le_csInf hne (fun _ h => h.2.1),
      hne.elim fun x hx => (csInf_le hbounded hx).trans hx.2.2⟩
    have habove {x : ℝ} (hx : x ∈ Icc l r) (htx : t < x) : x ∈ T := by
      obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt hne htx
      exact ⟨hS z hz.2 x hx hzx.le hz.1, hx⟩
    right
    refine ⟨t, ht, ?_⟩
    by_cases htin : t ∈ T
    · left
      ext x
      exact ⟨fun hx => ⟨csInf_le hbounded hx, hx.2⟩,
        fun hx => ⟨hS t ht x hx.2 hx.1 htin.1, hx.2⟩⟩
    · right
      ext x
      exact ⟨fun hx => ⟨(csInf_le hbounded hx).lt_of_ne (fun he => htin (by
          change sInf T ∈ T
          rwa [he])), hx.2⟩,
        fun hx => habove hx.2 hx.1⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

/-- Tails with either endpoint convention control the signed integral
of the remote weight. This includes shell endpoints with empirical atoms. -/
theorem fixed_truth_remote_weight_integral_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : ℝ → ℝ} (hF : Monotone F)
    {l r c D E A : ℝ} (hlr : l ≤ r) (hD : 0 < D) (hED : E ≤ D) (hwidth : r-l ≤ D)
    (upper : Bool)
    (hsep : ∀ v ∈ Icc l r, D ≤ if upper then c-v else v-c)
    (herr : ∀ v ∈ Icc l r, |F v-v| ≤ E)
    {x : Ω → ℝ} (hx : Measurable x) (hrange : ∀ ω, x ω ∈ Icc l r)
    (hA : 0 ≤ A)
    (hdisc : ∀ t ∈ Icc l r,
      |μ.real (x ⁻¹' Ici t) - ν.real (x ⁻¹' Ici t)| ≤ A ∧
      |μ.real (x ⁻¹' Ioi t) - ν.real (x ⁻¹' Ioi t)| ≤ A) :
    let w := fun v => 2*|F v-v|/(if upper then c-v else v-c)^2
    |(∫ ω, w (x ω) ∂μ) - ∫ ω, w (x ω) ∂ν| ≤ (12/D)*A := by
  dsimp only
  let w := fun v => 2*|F v-v|/(if upper then c-v else v-c)^2
  change |(∫ ω, w (x ω) ∂μ) - ∫ ω, w (x ω) ∂ν| ≤ _
  obtain ⟨hw, hvar⟩ := fixed_truth_remote_weight_variation hF hlr hD hED hwidth upper hsep herr
  have hfin : BoundedVariationOn w (Icc l r) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar
  have hvarReal : (eVariationOn w (Icc l r)).toReal ≤ 10/D := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hwl := hw l (left_mem_Icc.mpr hlr)
  refine (GW.LEANP13.bounded_variation_integral_discrepancy μ ν (D := A) hlr hx hrange hfin ?_).trans ?_
  · intro S hS
    rcases upper_set_on_interval hS with hempty | ⟨t, ht, hclosed | hopen⟩
    · have heq : x ⁻¹' S = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro ω hω
        have hm : x ω ∈ S ∩ Icc l r := ⟨hω, hrange ω⟩
        rw [hempty] at hm
        exact hm
      simp [heq, hA]
    · have heq : x ⁻¹' S = x ⁻¹' Ici t := by
        ext ω
        exact ⟨fun h => (show x ω ∈ Ici t ∩ Icc l r from hclosed ▸ ⟨h, hrange ω⟩).1,
          fun h => (show x ω ∈ S ∩ Icc l r from hclosed.symm ▸ ⟨h, hrange ω⟩).1⟩
      rw [heq]
      exact (hdisc t ht).1
    · have heq : x ⁻¹' S = x ⁻¹' Ioi t := by
        ext ω
        exact ⟨fun h => (show x ω ∈ Ioi t ∩ Icc l r from hopen ▸ ⟨h, hrange ω⟩).1,
          fun h => (show x ω ∈ S ∩ Icc l r from hopen.symm ▸ ⟨h, hrange ω⟩).1⟩
      rw [heq]
      exact (hdisc t ht).2
  · apply mul_le_mul_of_nonneg_right _ hA
    rw [abs_of_nonneg hwl.1]
    calc
      _ ≤ 2/D+10/D := add_le_add hwl.2 hvarReal
      _ = _ := by ring

#print axioms fixed_truth_remote_weight_integral_discrepancy

end GW.LEANFULLB
