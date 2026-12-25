import GW.FG_GWC2.Scale
import GW.FG_GWC2.Link

/-! The single centered estimate on the Chernoff scale.

`tube_exterior_small`: under the compact sampling law with a bounded density,
for every `ε, δ > 0`, eventually in `n` there is one data event of probability
at most `ε` outside which

  `r |Σ_i ψ(o_i) - n ∫ ψ| ≤ δ`

simultaneously for every monotone `[0,1]`-valued `F` in the cube-root tube
`|F - id| ≤ B n^(-1/3)` on `[y - d₁, y + d₁]`, every slab `(s,t]` of the parent
`(y - A n^(-1/3), y + A n^(-1/3)]`, where `ψ = extRow` is the signed
fitted-minus-oracle exterior score with partners beyond the cut-off
`b = r (log n)^α`, read at any measurable level of the local visit that stays
within `A n^(-1/3)` of the target.  No optimality of `F` is used.

`growing_prefix_small` is the instance with the moving level `(x + τ)/2`,
`x = y + r z`, which is the level of the growing right-hand prefixes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANG3 LEANMIX

noncomputable section

/-- The exterior row function of the single exterior region: partners in
`[y+b, 1)` above and in `(0, y-b]` below the target. -/
def extRow (y b a₀ ℓ : ℝ) (ξf : ℝ → ℝ) (F : ℝ → ℝ) (s t : ℝ) (o : Observation) : ℝ :=
  rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o + rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o

/-- A confidence level `zc > 0` with `c exp(-zc) ≤ ε`. -/
theorem confidence_choice {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    0 < |Real.log (c / ε)| + 1 ∧ c * Real.exp (-(|Real.log (c / ε)| + 1)) ≤ ε := by
  refine ⟨by positivity, ?_⟩
  have h1 : Real.log (c / ε) ≤ |Real.log (c / ε)| + 1 := by
    linarith [le_abs_self (Real.log (c / ε))]
  have h2 : Real.exp (-(|Real.log (c / ε)| + 1)) ≤ Real.exp (-Real.log (c / ε)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-Real.log (c / ε)) = ε / c := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [h3] at h2
  calc c * Real.exp (-(|Real.log (c / ε)| + 1)) ≤ c * (ε / c) :=
        mul_le_mul_of_nonneg_left h2 hc.le
    _ = ε := by field_simp

theorem exists_dyad_ge {b : ℝ} (hb : 0 < b) (d : ℝ) : ∃ N : ℕ, d ≤ dyad b N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (d / b) (one_lt_two (α := ℝ))
  refine ⟨N, ?_⟩
  unfold dyad
  have := (div_lt_iff₀ hb).mp hN
  linarith

/-- Fits of the deterministic tube class together with a slab. -/
abbrev TubeIndex (y d₁ m lo hi : ℝ) : Type :=
  {p : (ℝ → ℝ) × ℝ × ℝ // Monotone p.1 ∧ (∀ v ∈ Ioo (0:ℝ) 1, p.1 v ∈ Icc (0:ℝ) 1) ∧
    GW.LeanHalv.fitsOn p.1 y d₁ m ∧ lo ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ hi}

/-- **The single centered estimate.** -/
theorem tube_exterior_small (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {Jbar : ℝ} (hJbar : 0 < Jbar) (hJle : ∀ p ∈ orderedTriangle 0 1, J p ≤ Jbar)
    {y d₁ α A B : ℝ} (hd₁ : 0 < d₁) (hy₀ : d₁ < y) (hy₁ : y + d₁ < 1)
    (hα₀ : 1/3 < α) (hα₁ : α < 1) (hA : 0 < A) (hB : 0 < B)
    (ξf : ℕ → ℝ → ℝ) (hξm : ∀ n, Measurable (ξf n))
    (hξ : ∀ᶠ n : ℕ in atTop, ∀ τ ∈ Ioc (y - A * cubeScale n) (y + A * cubeScale n),
      ξf n τ ∈ Icc (y - A * cubeScale n) (y + A * cubeScale n))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
      ∀ F : ℝ → ℝ, Monotone F → (∀ v ∈ Ioo (0:ℝ) 1, F v ∈ Icc (0:ℝ) 1) →
        GW.LeanHalv.fitsOn F y d₁ (B * cubeScale n) →
        ∀ s t : ℝ, y - A * cubeScale n ≤ s → s ≤ t → t ≤ y + A * cubeScale n →
          LEANI1.scale n * |centeredCount (observationLaw μ id) (fun k => w k)
            (extRow y (LEANI1.cutoff α n) (y - A * cubeScale n) (2 * (A * cubeScale n))
              (ξf n) F s t)| ≤ δ) := by
  obtain ⟨hzc0, hzcε⟩ := confidence_choice (c := 36) (by norm_num) hε
  filter_upwards [eventually_tube_geometry A B hα₀ hd₁ (by linarith),
    scaled_small (A := 2 * A) (zc := |Real.log (36 / ε)| + 1) (d₁ := d₁) hJbar hB hzc0.le hd₁
      hα₀ hα₁ hδ,
    hξ, eventually_gt_atTop 0] with n hgeo hsmall hξn hnpos
  obtain ⟨-, -, hr0, hh0, -, ham, hbd, hb0⟩ := hgeo
  have hm : 0 < B * cubeScale n := mul_pos hB hh0
  have hAh : 0 < A * cubeScale n := mul_pos hA hh0
  obtain ⟨N, hN⟩ := exists_dyad_ge hb0 d₁
  obtain ⟨bad, hbad, hprob, hgood⟩ := exterior_dyadic μ hJ hμ hJbar hJle
    (y := y) (a := A * cubeScale n) (b := LEANI1.cutoff α n) (d₁ := d₁) (m := B * cubeScale n)
    (a₀ := y - A * cubeScale n) (ℓ := 2 * (A * cubeScale n)) hm ham hbd hy₀ hy₁
    (by positivity) le_rfl (by linarith) (hξm n)
    (fun τ hτ => hξn τ ⟨hτ.1, by linarith [hτ.2]⟩)
    (N := N) (fun k : Fin N => (|Real.log (36 / ε)| + 1) + ((k:ℕ):ℝ))
    (fun k => add_pos_of_pos_of_nonneg hzc0 (Nat.cast_nonneg _)) hzc0 hnpos
    (fun i : TubeIndex y d₁ (B * cubeScale n) (y - A * cubeScale n) (y + A * cubeScale n) =>
      i.1.1)
    (fun i => i.2.1) (fun i => i.2.2.1)
    (fun i v _ hv => i.2.2.2.1 v
      ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩)
    (fun i : TubeIndex y d₁ (B * cubeScale n) (y - A * cubeScale n) (y + A * cubeScale n) =>
      i.1.2.1)
    (fun i : TubeIndex y d₁ (B * cubeScale n) (y - A * cubeScale n) (y + A * cubeScale n) =>
      i.1.2.2)
    (fun i => ⟨i.2.2.2.2.1, i.2.2.2.2.2.1, by linarith [i.2.2.2.2.2.2]⟩)
  refine ⟨bad, hbad, ?_, hprob.trans ((closed_prob _ N).trans (ENNReal.ofReal_le_ofReal hzcε))⟩
  intro w hw F hFm hF01 hfit s t hs hst ht
  have hraw : |centeredCount (observationLaw μ id) (fun k => w k)
      (exteriorRow y (LEANI1.cutoff α n) d₁ (y - A * cubeScale n) (2 * (A * cubeScale n))
        (ξf n) N F s t)| ≤ _ := hgood w hw ⟨(F, s, t), hFm, hF01, hfit, hs, hst, ht⟩
  have hfun : exteriorRow y (LEANI1.cutoff α n) d₁ (y - A * cubeScale n)
      (2 * (A * cubeScale n)) (ξf n) N F s t =
      extRow y (LEANI1.cutoff α n) (y - A * cubeScale n) (2 * (A * cubeScale n)) (ξf n) F s t :=
    funext fun o => exteriorRow_eq hb0 hbd hy₀ hy₁ hN (ξf n) F s t o
  rw [hfun] at hraw
  have hcb := closed_bound (Jbar := Jbar) (ℓ := 2 * (A * cubeScale n))
    (b := LEANI1.cutoff α n) (m := B * cubeScale n) (zc := |Real.log (36 / ε)| + 1) (d₁ := d₁)
    (Λ₁ := 1 - y - d₁) (Λ₂ := y - d₁) n hJbar.le (by positivity) hb0 hm hzc0.le
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) N
  exact (mul_le_mul_of_nonneg_left (hraw.trans hcb) hr0.le).trans
    (hsmall _ (le_of_eq (by ring)))

/-- **Growing prefixes.**  The instance of the single centered estimate with
the moving level `w(τ) = (x + τ)/2`, `x = y + r z`: uniformly over all slabs
of the `A n^(-1/3)`-neighbourhood, in particular over all right-hand prefixes
`(y + rR/2, y + rR/2 + p r]` up to length `p = O((log n)^(1/3))`. -/
theorem growing_prefix_small (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {Jbar : ℝ} (hJbar : 0 < Jbar) (hJle : ∀ p ∈ orderedTriangle 0 1, J p ≤ Jbar)
    {y d₁ α A B : ℝ} (hd₁ : 0 < d₁) (hy₀ : d₁ < y) (hy₁ : y + d₁ < 1)
    (hα₀ : 1/3 < α) (hα₁ : α < 1) (hA : 0 < A) (hB : 0 < B) (z : ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
      ∀ F : ℝ → ℝ, Monotone F → (∀ v ∈ Ioo (0:ℝ) 1, F v ∈ Icc (0:ℝ) 1) →
        GW.LeanHalv.fitsOn F y d₁ (B * cubeScale n) →
        ∀ s t : ℝ, y - A * cubeScale n ≤ s → s ≤ t → t ≤ y + A * cubeScale n →
          LEANI1.scale n * |centeredCount (observationLaw μ id) (fun k => w k)
            (extRow y (LEANI1.cutoff α n) (y - A * cubeScale n) (2 * (A * cubeScale n))
              (fun τ => (LEANINT.testLevel y z n + τ) / 2) F s t)| ≤ δ) := by
  refine tube_exterior_small μ hJ hμ hJbar hJle hd₁ hy₀ hy₁ hα₀ hα₁ hA hB
    (fun n τ => (LEANINT.testLevel y z n + τ) / 2)
    (fun n => (measurable_const.add measurable_id).div_const 2) ?_ hε hδ
  filter_upwards [eventually_level_close hA y z] with n hn τ hτ
  have h := abs_le.mp hn
  exact ⟨by linarith [hτ.1, h.1], by linarith [hτ.2, h.2]⟩

#print axioms tube_exterior_small
#print axioms growing_prefix_small

end
end GW.FG_GWC2
