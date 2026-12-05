import GW.LEANFBALL2.Drift
import GW.FG_GWC4.Bands

/-! A single Bernstein and rectangle event for deterministic preliminary tests. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANG3 LEANFBALL FG_GWC4

noncomputable section

/-- Use the same sample rows for the fit-free oracle and every fitted
rectangle. The finite test family can be any subset of the halving mesh. -/
theorem preliminary_oracle_and_rectangles (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M κ q D rate Λ : ℝ} (hJ₀ : ∀ p, 0 ≤ J p) (hM : ∀ p, |J p| ≤ M)
    (hq : 0 < q) (hκ : 0 < κ) (hrate : 0 < rate) (hΛ : 0 ≤ Λ)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*M ≤ (n : ℝ)^3)
    {ι : Type*} [Fintype ι] (embed : ι ↪ HalvingMeshIndex n)
    (y Δ b c : ι → ℝ)
    (hy₀ : ∀ j, q ≤ y j) (hy₁ : ∀ j, q ≤ 1-y j)
    (hΔ : ∀ j, 0 < Δ j) (hb : ∀ j, 10*Δ j ≤ b j) (hbq : ∀ j, b j ≤ q)
    (hD : ∀ j, b j ≤ D) (hD₁ : ∀ j, D ≤ 1-y j) (hc : ∀ j, y j ≤ c j)
    (hL : 1 ≤ Real.log ((n : ℝ)+1))
    (hlog₁ : ∀ j, rate*Real.log ((n : ℝ)+1) ≤ Real.log (D/b j))
    (hlog₂ : ∀ j, Real.log (1/b j) ≤ Λ*Real.log ((n : ℝ)+1))
    (hpositive : ∀ j, ∀ t ∈ preliminaryPrefix (y j) (Δ j) (c j),
      ∀ v ∈ Icc (b j) D, κ ≤ J (t,y j+v))
    (hbias : ∀ j, 4*M*b j ≤ κ*rate*Δ j*Real.log ((n : ℝ)+1)/48) :
    let L := Real.log ((n : ℝ)+1)
    let V j := 26*(4*M/q+4*M*Λ)*Δ j*L
    Except (sampleLaw μ id n)
      (ENNReal.ofReal (4 / ((n : ℝ)+1)^11) + ENNReal.ofReal (12 / ((n : ℝ)+1)^4))
      (fun row => (∀ j, n*(κ*rate*Δ j^2*L/384) -
        (2*Real.sqrt (n*V j*(20*L))+(8/b j)*(20*L)) ≤
          retainedPrefixScore row id (y j) (Δ j) (b j) (c j)) ∧
        EligibleCounts (observationLaw μ id) row (20*L)) := by
  intro L V
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (0,0))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb₀ (j : ι) : 0 < b j := by linarith [hb j,hΔ j]
  have hgeometry (j : ι) (t : ℝ) (ht : t ∈ preliminaryPrefix (y j) (Δ j) (c j)) :
      |comparisonLevel (y j) (Δ j) t-y j| ≤ b j/2 := by
    have h := ht.1
    unfold comparisonWindow at h
    unfold comparisonLevel
    exact abs_le.mpr ⟨by linarith [h.1,hb j,hΔ j],by linarith [h.2,hb j,hΔ j]⟩
  have hmesh := moving_oracle_mesh μ n y b
    (fun j => preliminaryPrefix (y j) (Δ j) (c j)) (fun j => comparisonLevel (y j) (Δ j)) V
    hb₀ (fun j => (hbq j).trans (hy₀ j)) (fun j => (hbq j).trans (hy₁ j))
    (fun _ => measurableSet_Ico.inter measurableSet_Iic)
    (fun _ => (measurable_id.add measurable_const).div_const _) hgeometry
    (fun j => by have hj := hΔ j; dsimp [V]; positivity)
    (fun j => preliminary_oracle_second_moment μ hJ hμ hM hq (hy₀ j) (hy₁ j) (hΔ j) (hb j)
      (hbq j) (hD j) (hD₁ j) hJ₀ hL (hlog₂ j))
    (u := 20*L) (by positivity)
  have hcard : (Fintype.card ι : ℝ) ≤ Fintype.card (HalvingMeshIndex n) := by
    exact_mod_cast Fintype.card_le_of_injective embed embed.injective
  have hfail : (Fintype.card ι : ℝ)*(2*Real.exp (-(20*L))) ≤ 4/((n : ℝ)+1)^11 :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (halvingMesh_bernstein_budget n)
  have hrect := eligibleCounts_exception μ hJ hμ hM₀
    (fun p _ => (le_abs_self _).trans (hM p)) hn hlarge
  refine ((hmesh.mono (ENNReal.ofReal_le_ofReal hfail) ?_).union hrect)
  intro row hrow j
  have hm := preliminary_oracle_mean_lower μ hJ hμ hM hq (hy₀ j) (hy₁ j)
    (hΔ j) (hb j) (hbq j) (hD j) (hD₁ j) hκ hL₀ hrate (hlog₁ j)
    (hpositive j) (hc j) (hbias j)
  have hm' := mul_le_mul_of_nonneg_left hm ((show (0 : ℝ) ≤ n from Nat.cast_nonneg n))
  have hd := (abs_le.mp (hrow j)).1
  rw [retainedPrefixScore_id row (hΔ j) (hb j)]
  linarith only [hd,hm']

#print axioms preliminary_oracle_and_rectangles

end
end GW.LEANFBALL2
