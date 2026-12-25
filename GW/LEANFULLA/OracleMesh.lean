import GW.LEANFULLA.OracleVariance

/-! One mixed-design exception for the mesh oracle and the fitted rectangles. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2
open LEANG1 (orderedTriangle originalDesign)
open LEANG3 (Except)
open private preliminary_geometry measurable_preliminaryPrefix measurable_comparisonLevel
  from GW.LEANFBALL2.Drift

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1

private theorem cellBase_of_smooth {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) :
    cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun t => Sum.inr (Sum.inr t)) := by
  obtain ⟨_, _, _, _, _, _, _, hf, hl, ha, _⟩ := hμ
  rw [cellBase_split, hf, hl, ha]
  rfl

/-- The variance and drift bounds give a simultaneous sample lower
bound for the finite mixed mesh and the common rectangle counts. -/
theorem mixed_oracle_and_rectangles {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {M κ q D rate Λ : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ T, J p ≤ M)
    (hs₀ : ∀ t ∈ U, s₀ t ≤ M) (hs₁ : ∀ t ∈ U, s₁ t ≤ M)
    (hq : 0 < q) (hκ : 0 < κ) (hrate : 0 < rate) (hΛ : 0 ≤ Λ)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*(3*M) ≤ (n : ℝ)^3)
    {ι : Type*} [Fintype ι] (embed : ι ↪ HalvingMeshIndex n)
    (y Δ b c : ι → ℝ)
    (hy₀ : ∀ j, q ≤ y j) (hy₁ : ∀ j, q ≤ 1-y j)
    (hΔ : ∀ j, 0 < Δ j) (hb : ∀ j, 10*Δ j ≤ b j) (hbq : ∀ j, b j ≤ q)
    (hD : ∀ j, b j ≤ D) (hD₁ : ∀ j, D < 1-y j) (hc : ∀ j, y j ≤ c j)
    (hL : 1 ≤ Real.log ((n : ℝ)+1))
    (hlog₁ : ∀ j, rate*Real.log ((n : ℝ)+1) ≤ Real.log (D/b j))
    (hlog₂ : ∀ j, Real.log (1/b j) ≤ Λ*Real.log ((n : ℝ)+1))
    (hpositive : ∀ j, ∀ t ∈ preliminaryPrefix (y j) (Δ j) (c j),
      ∀ v ∈ Icc (b j) D, κ ≤ J (t,y j+v))
    (hbias : ∀ j, 4*M*b j ≤ κ*rate*Δ j*Real.log ((n : ℝ)+1)/48) :
    let L := Real.log ((n : ℝ)+1)
    let V j := 10*(4*M/q+4*M*Λ)*Δ j*L
    Except (cellSampleLaw μ n)
      (ENNReal.ofReal (4 / ((n : ℝ)+1)^11) + ENNReal.ofReal (12 / ((n : ℝ)+1)^4))
      (fun row => RectangleCounts μ row ∧ ∀ j, n*(κ*rate*Δ j^2*L/384) -
        (2*Real.sqrt (n*V j*(20*L))+(8/b j)*(20*L)) ≤
          ∑ i, mixedMovingOracle (y j) (b j) (preliminaryPrefix (y j) (Δ j) (c j))
            (comparisonLevel (y j) (Δ j)) (row i)) := by
  intro L V
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let g (j : ι) := mixedMovingOracle (y j) (b j) (preliminaryPrefix (y j) (Δ j) (c j))
    (comparisonLevel (y j) (Δ j))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb₀ (j : ι) : 0 < b j := by linarith [hb j, hΔ j]
  have hg (j : ι) : Measurable (g j) := measurable_mixedMovingOracle
    (measurable_preliminaryPrefix ..) (measurable_comparisonLevel ..) _ _
  have hbound (j : ι) : ∀ᵐ o ∂cellLaw μ, |g j o| ≤ 2/b j :=
    ae_of_all _ (abs_mixedMovingOracle_le (hb₀ j) ((hbq j).trans (hy₀ j))
      ((hbq j).trans (hy₁ j)) (fun t ht => (preliminary_geometry (hΔ j) (hb j) ht).2.1))
  have hmom (j : ι) : (∫ o, g j o ^ 2 ∂cellLaw μ) ≤ V j :=
    mixed_retained_prefix_second hμ hM hJM hs₀ hs₁ hq (hy₀ j) (hy₁ j)
      (hΔ j) (hb j) (hbq j) ((hD j).trans_lt (hD₁ j)) hL hΛ (hlog₂ j)
  have hmesh := mixed_oracle_mesh μ n g hg (fun j => 2/b j) V
    (fun j => div_pos (by norm_num) (hb₀ j))
    (fun j => by dsimp [V]; have hj := hΔ j; positivity)
    hbound hmom (u := 20*L) (by positivity)
  have hcard : (Fintype.card ι : ℝ) ≤ Fintype.card (HalvingMeshIndex n) := by
    exact_mod_cast Fintype.card_le_of_injective embed embed.injective
  have hfail : (Fintype.card ι : ℝ)*(2*Real.exp (-(20*L))) ≤ 4/((n : ℝ)+1)^11 :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (halvingMesh_bernstein_budget n)
  have hmesh' := hmesh.mono (ENNReal.ofReal_le_ofReal hfail) (fun _ h => h)
  have hrect := mixed_rectangle_exception μ (cellBase_of_smooth hμ) hM hs₀ hs₁ hJM hn hlarge
  refine (hmesh'.union hrect).mono le_rfl ?_
  rintro row ⟨hrow, hrect⟩
  refine ⟨hrect, fun j => ?_⟩
  have hm := mixed_retained_prefix_drift hμ hJM hs₀ hs₁ hq (hy₀ j) (hy₁ j)
    (hΔ j) (hb j) (hbq j) (hD j) (hD₁ j) hκ hL₀ hrate (hlog₁ j)
    (hpositive j) (hc j) (hbias j)
  have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
  have hd := (abs_le.mp (hrow j)).1
  change _ ≤ ∑ i, g j (row i)
  change _ ≤ (∑ i, g j (row i)) - (n : ℝ)*(∫ o, g j o ∂cellLaw μ) at hd
  change (n : ℝ)*(κ*rate*Δ j^2*L/384) ≤ (n : ℝ)*(∫ o, g j o ∂cellLaw μ) at hm'
  have he : 4 * (fun j => 2/b j) j = 8/b j := by
    change 4 * (2/b j) = 8/b j
    ring
  rw [he] at hd
  linarith only [hm', hd]

#print axioms mixed_oracle_and_rectangles

end GW.LEANFULLA
