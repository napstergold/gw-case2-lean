import GW.LEANFULLC.DistantRows

/-! The local (R2) premise of the preliminary prefix bound survives
reflection of the visits. -/

open MeasureTheory Set

namespace GW.LEANFULLC

private abbrev I := Icc (0 : ℝ) 1
private noncomputable abbrev V := (volume : Measure ℝ).restrict I

private def prefixReflection : ℝ ≃ᵐ ℝ where
  toFun x := 1-x
  invFun x := 1-x
  left_inv x := by ring
  right_inv x := by ring
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private theorem prefixReflection_preimage : prefixReflection ⁻¹' I = I := by
  ext x
  change 0 ≤ 1-x ∧ 1-x ≤ 1 ↔ 0 ≤ x ∧ x ≤ 1
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

private theorem prefixReflection_map_restrict {S : Set ℝ} (hS : MeasurableSet S) :
    Measure.map prefixReflection (volume.restrict (prefixReflection ⁻¹' S)) = volume.restrict S := by
  have hvol : MeasurePreserving prefixReflection volume volume := Measure.measurePreserving_sub_left volume 1
  rw [← Measure.restrict_map prefixReflection.measurable hS, hvol.map_eq]

/-- The normalization of the pooled visit mass is invariant under the
change of partner coordinate. -/
theorem pooledRowMass_reflect {J : ℝ × ℝ → ℝ} (hsym : ∀ x u, J (x,u) = J (u,x)) (x : ℝ) :
    pooledRowMass (fun p => J (1-p.2,1-p.1)) x = pooledRowMass J (1-x) := by
  have hmap : V.map prefixReflection = V := by
    have hm := prefixReflection_map_restrict (S := I) measurableSet_Icc
    rwa [prefixReflection_preimage] at hm
  unfold pooledRowMass
  congr 1
  change (∫ t, J (1-x,1-t) ∂V) = ∫ t, J (t,1-x) ∂V
  calc
    _ = ∫ t, J (prefixReflection t,1-x) ∂V :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => hsym (1-x) (1-t))
    _ = _ := by
      have hi := prefixReflection.measurableEmbedding.integral_map (μ := V) (fun t => J (t,1-x))
      rw [hmap] at hi
      exact hi.symm

set_option maxHeartbeats 500000 in
/-- Both the finiteness and the bound in (R2) survive reflection,
even where the partner row mass vanishes. -/
theorem rowIntegralBound_reflect {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x u, J (x,u) = J (u,x)) (x C : ℝ) :
    RowIntegralBound (fun p => J (1-p.2,1-p.1)) x C ↔ RowIntegralBound J (1-x) C := by
  let S := I ∩ {u | 0 < pooledRowMass J u}
  let q (u : ℝ) := J (1-x,u)^2 / pooledRowMass J u
  have hm : Measurable (pooledRowMass J) :=
    measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left').measurable
  have hS : MeasurableSet S := measurableSet_Icc.inter (measurableSet_lt measurable_const hm)
  have hpre : (I ∩ {u | 0 < pooledRowMass (fun p => J (1-p.2,1-p.1)) u}) =
      prefixReflection ⁻¹' S := by
    dsimp only [S]
    rw [preimage_inter, prefixReflection_preimage]
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, pooledRowMass_reflect hsym]
    rfl
  have hq : (fun u => J (1-u,1-x)^2 / pooledRowMass (fun p => J (1-p.2,1-p.1)) u) =
      q ∘ prefixReflection := by
    funext u
    dsimp only [q, Function.comp_apply]
    change _ = J (1-x,1-u)^2 / pooledRowMass J (1-u)
    rw [pooledRowMass_reflect hsym, hsym (1-u) (1-x)]
  unfold RowIntegralBound
  dsimp only
  rw [hpre,hq]
  change (Integrable (q ∘ prefixReflection) (volume.restrict (prefixReflection ⁻¹' S)) ∧
    (∫ u, q (prefixReflection u) ∂volume.restrict (prefixReflection ⁻¹' S)) ≤ C) ↔
      Integrable q (volume.restrict S) ∧ (∫ u in S, q u) ≤ C
  have hi := prefixReflection.measurableEmbedding.integral_map
    (μ := volume.restrict (prefixReflection ⁻¹' S)) q
  have hj := prefixReflection.measurableEmbedding.integrable_map_iff
    (μ := volume.restrict (prefixReflection ⁻¹' S)) (g := q)
  rw [prefixReflection_map_restrict hS] at hi hj
  rw [← hi, hj]

/-- A null set of exceptional local rows stays null under reflection.
This uses the original (R2) event and the same constant in both directions. -/
theorem ae_rowIntegralBound_reflect {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x u, J (x,u) = J (u,x)) {l u C : ℝ}
    (h : ∀ᵐ x ∂V, x ∈ Icc l u → RowIntegralBound J x C) :
    ∀ᵐ x ∂V, x ∈ Icc (1-u) (1-l) → RowIntegralBound (fun p => J (1-p.2,1-p.1)) x C := by
  have hmap : V.map prefixReflection = V := by
    have hm := prefixReflection_map_restrict (S := I) measurableSet_Icc
    rwa [prefixReflection_preimage] at hm
  have h' : ∀ᵐ x ∂V, prefixReflection x ∈ Icc l u → RowIntegralBound J (prefixReflection x) C := by
    apply (prefixReflection.measurableEmbedding.ae_map_iff
      (p := fun x => x ∈ Icc l u → RowIntegralBound J x C)).mp
    rwa [hmap]
  filter_upwards [h'] with x hx hxu
  apply (rowIntegralBound_reflect hJ hsym x C).2
  exact hx ⟨by change l ≤ 1-x; linarith [hxu.2],by change 1-x ≤ u; linarith [hxu.1]⟩

#print axioms pooledRowMass_reflect
#print axioms rowIntegralBound_reflect
#print axioms ae_rowIntegralBound_reflect

end GW.LEANFULLC
