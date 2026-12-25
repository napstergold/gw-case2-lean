import GW.LEANFULLA.RectangleSigns
import GW.LEANFULLA.Rectangles

/-! Expected centered counts on a parent in the occupied-cell experiment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ3
open Classical
open private integrable_bounded maskSign from GW.LEANJ3.Mesh

/-- Centering against a ghost row costs at most the expected paired-row
supremum. This form applies to any countable trace of measurable statistics. -/
private theorem integral_centered_trace_abs_le_ghost
    {Ω I : Type*} [MeasurableSpace Ω] [Countable I] [Nonempty I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : I → Ω → ℝ) (hF : ∀ i, Measurable (F i))
    {B : ℝ} (hB : ∀ i x, |F i x| ≤ B) :
    (∫ x, ⨆ i, |F i x - ∫ y, F i y ∂P| ∂P) ≤
      ∫ p : Ω × Ω, ⨆ i, |F i p.1 - F i p.2| ∂P.prod P := by
  let G (p : Ω × Ω) := ⨆ i, |F i p.1 - F i p.2|
  let V (x : Ω) := ⨆ i, |F i x - ∫ y, F i y ∂P|
  have hFint i := integrable_bounded P (hF i) (hB i)
  have hmean i : |∫ y, F i y ∂P| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := P) (f := F i) (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB i x)
  have hdiff i x y : |F i x - F i y| ≤ 2 * B :=
    by
      have h := abs_sub_le (F i x) (0 : ℝ) (F i y)
      simp only [sub_zero, zero_sub, abs_neg] at h
      exact h.trans (by linarith [hB i x, hB i y])
  have hctr i x : |F i x - ∫ y, F i y ∂P| ≤ 2 * B := by
    have h := abs_sub_le (F i x) (0 : ℝ) (∫ y, F i y ∂P)
    simp only [sub_zero, zero_sub, abs_neg] at h
    exact h.trans (by linarith [hB i x, hmean i])
  have hG : Measurable G := Measurable.iSup fun i =>
    (((hF i).comp measurable_fst).sub ((hF i).comp measurable_snd)).abs
  have hV : Measurable V := Measurable.iSup fun i => ((hF i).sub measurable_const).abs
  have hGh (p : Ω × Ω) i : |F i p.1 - F i p.2| ≤ G p :=
    le_ciSup ⟨2 * B, by rintro _ ⟨j, rfl⟩; exact hdiff j p.1 p.2⟩ i
  inhabit I
  have hGb p : |G p| ≤ 2 * B := by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hGh p default))]
    exact ciSup_le fun i => hdiff i p.1 p.2
  have hVb x : |V x| ≤ 2 * B := by
    have h : |F default x - ∫ y, F default y ∂P| ≤ V x :=
      le_ciSup ⟨2 * B, by rintro _ ⟨j, rfl⟩; exact hctr j x⟩ default
    rw [abs_of_nonneg ((abs_nonneg _).trans h)]
    exact ciSup_le fun i => hctr i x
  have hGint := integrable_bounded (P.prod P) hG hGb
  change (∫ x, V x ∂P) ≤ ∫ p, G p ∂P.prod P
  rw [integral_prod G hGint]
  apply integral_mono (integrable_bounded P hV hVb) hGint.integral_prod_left
  intro x
  apply ciSup_le
  intro i
  have hD : Integrable (fun y => F i x - F i y) P :=
    (integrable_const _).sub (hFint i)
  have hZ : Integrable (fun y => G (x,y)) P :=
    integrable_bounded P (hG.comp measurable_prodMk_left) fun y => hGb (x,y)
  calc
    _ = |∫ y, F i x - F i y ∂P| := by rw [integral_sub (integrable_const _) (hFint i)]; simp
    _ ≤ ∫ y, |F i x - F i y| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P)
        (f := fun y => F i x - F i y)
    _ ≤ _ := integral_mono hD.abs hZ fun y => hGh (x,y) i

#print axioms integral_centered_trace_abs_le_ghost

set_option maxHeartbeats 1200000 in
/-- A countable trace of lower orthants, restricted to any measurable parent
of occupied cells. The bound scales with the true probability of that parent. -/
theorem mixed_orthant_trace_expectation (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {I : Type*} [Nonempty I] [Countable I]
    {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (A B : I → Set ℝ) (hA : ∀ i, IsLowerSet (A i)) (hB : ∀ i, IsLowerSet (B i))
    (hmA : ∀ i, MeasurableSet (A i)) (hmB : ∀ i, MeasurableSet (B i)) :
    let F (i : I) (s : CellSample n) :=
      ∑ j, if s j ∈ P₀ ∧ X (s j) ∈ A i ∧ Y (s j) ∈ B i then (1 : ℝ) else 0
    (∫ s, ⨆ i, |F i s - ∫ t, F i t ∂cellSampleLaw μ n| ∂cellSampleLaw μ n) ≤
      8 * Real.sqrt (n * (cellLaw μ).real P₀) := by
  classical
  let P := cellSampleLaw μ n
  let Q := cellLaw μ
  let M := Measure.pi fun _ : Fin n => Q.prod Q
  let E := MeasurableEquiv.arrowProdEquivProdArrow Cell Cell (Fin n)
  have hE : MeasurePreserving E M (P.prod P) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => Q) (fun _ => Q)
  let W := P₀.indicator (fun _ => (1 : ℝ))
  have hW : Measurable W := measurable_const.indicator hP₀
  have hW₀ c : 0 ≤ W c := by by_cases hc : c ∈ P₀ <;> simp [W, hc]
  have hW₁ c : W c ≤ 1 := by by_cases hc : c ∈ P₀ <;> simp [W, hc]
  let F (i : I) (s : CellSample n) := ∑ j,
    if X (s j) ∈ A i ∧ Y (s j) ∈ B i then W (s j) else 0
  have hF (i : I) : Measurable (F i) :=
    Finset.measurable_sum _ fun j _ => (hW.comp (measurable_pi_apply j)).ite
      (((hX.comp (measurable_pi_apply j)) (hmA i)).inter
       ((hY.comp (measurable_pi_apply j)) (hmB i))) measurable_const
  have hF₀ (i : I) s : 0 ≤ F i s :=
    Finset.sum_nonneg fun j _ => by split; exact hW₀ _; exact le_rfl
  have hF₁ (i : I) s : F i s ≤ n := by
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        split
        · exact hW₁ _
        · norm_num
      _ = _ := by simp
  have hBF i s : |F i s| ≤ n := by simpa only [abs_of_nonneg (hF₀ i s)] using hF₁ i s
  let G (p : CellSample n × CellSample n) := ⨆ i, |F i p.1 - F i p.2|
  have hG : Measurable G := Measurable.iSup fun i =>
    (((hF i).comp measurable_fst).sub ((hF i).comp measurable_snd)).abs
  have hdiff i (p : CellSample n × CellSample n) : |F i p.1 - F i p.2| ≤ n := by
    rw [abs_le]
    constructor <;> linarith [hF₀ i p.1, hF₀ i p.2, hF₁ i p.1, hF₁ i p.2]
  have hGdom (p : CellSample n × CellSample n) (i : I) : |F i p.1 - F i p.2| ≤ G p :=
    le_ciSup ⟨(n : ℝ), by rintro _ ⟨j,rfl⟩; exact hdiff j p⟩ i
  inhabit I
  have hG₀ p : 0 ≤ G p := (abs_nonneg _).trans (hGdom p default)
  have hGb p : G p ≤ n := ciSup_le fun i => hdiff i p
  have hIG := integrable_bounded (P.prod P) hG fun p => by simpa [abs_of_nonneg (hG₀ p)] using hGb p
  have hIG₂ : Integrable (fun p => G p ^ 2) (P.prod P) :=
    integrable_bounded (P.prod P) (hG.pow_const 2) fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hG₀ p) (hGb p) 2
  let Z (s : CellSample n) := ∑ j, W (s j)
  have hZ : Measurable Z := Finset.measurable_sum _ fun j _ => hW.comp (measurable_pi_apply j)
  have hZb s : |Z s| ≤ n := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        simpa only [abs_of_nonneg (hW₀ _)] using hW₁ (s j)
      _ = _ := by simp
  let H (p : CellSample n × CellSample n) := 32 * (Z p.1 + Z p.2)
  have hIfst : Integrable (fun p : CellSample n × CellSample n => Z p.1) (P.prod P) :=
    integrable_bounded _ (hZ.comp measurable_fst) fun p => hZb p.1
  have hIsnd : Integrable (fun p : CellSample n × CellSample n => Z p.2) (P.prod P) :=
    integrable_bounded _ (hZ.comp measurable_snd) fun p => hZb p.2
  have hIH : Integrable H (P.prod P) := (hIfst.add hIsnd).const_mul _
  have hIC : Integrable (fun p => G (E p) ^ 2) M :=
    (hE.integrable_comp hIG₂.aestronglyMeasurable).2 hIG₂
  have hBudget : (∫ p, G p ^ 2 ∂P.prod P) ≤ ∫ p, H p ∂P.prod P := by
    rw [← hE.integral_comp' (fun p => G p ^ 2), ← hE.integral_comp' H]
    change (∫ x, G (E x) ^ 2 ∂M) ≤ _
    rw [← integral_pair_swap_average Q hIC]
    simp only [div_eq_mul_inv]
    apply integral_mono
    · apply Integrable.mul_const
      exact integrable_finset_sum _ fun e _ =>
        ((measurePreserving_swap_pairs Q e).integrable_comp hIC.aestronglyMeasurable).2 hIC
    · exact (hE.integrable_comp hIH.aestronglyMeasurable).2 hIH
    · intro p
      obtain ⟨u, hu, hu₂⟩ := signed_orthant_maximal_sq
        (X ∘ Prod.fst ∘ p) (Y ∘ Prod.fst ∘ p) (W ∘ Prod.fst ∘ p)
      obtain ⟨v, hv, hv₂⟩ := signed_orthant_maximal_sq
        (X ∘ Prod.snd ∘ p) (Y ∘ Prod.snd ∘ p) (W ∘ Prod.snd ∘ p)
      let c := (Fintype.card (Fin n → Bool) : ℝ)
      have hc : 0 < c := by positivity
      change ((∑ e : Fin n → Bool,
        G (E (fun j => if e j then Prod.swap (p j) else p j)) ^ 2) * c⁻¹) ≤ H (E p)
      apply (mul_inv_le_iff₀ hc).mpr
      have hrow (e : Fin n → Bool) :
          G (E (fun j => if e j then Prod.swap (p j) else p j)) ≤ u e + v e := by
        apply ciSup_le
        intro i
        let U := ∑ j, if X (p j).1 ∈ A i ∧ Y (p j).1 ∈ B i then maskSign (e j) * W (p j).1 else 0
        let V := ∑ j, if X (p j).2 ∈ A i ∧ Y (p j).2 ∈ B i then maskSign (e j) * W (p j).2 else 0
        have heq :
            F i (E (fun j => if e j then Prod.swap (p j) else p j)).1 -
              F i (E (fun j => if e j then Prod.swap (p j) else p j)).2 = U - V := by
          simp only [F, U, V, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [E, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
          cases he : e j
          · simp [he, maskSign]
          · by_cases hl : X (p j).1 ∈ A i ∧ Y (p j).1 ∈ B i <;>
              by_cases hr : X (p j).2 ∈ A i ∧ Y (p j).2 ∈ B i <;>
              simp [he, maskSign, hl, hr, sub_eq_add_neg, add_comm]
        rw [heq]
        have h := abs_sub_le U (0 : ℝ) V
        simp only [sub_zero, zero_sub, abs_neg] at h
        exact h.trans (add_le_add (hu e (A i) (B i) (hA i) (hB i))
          (hv e (A i) (B i) (hA i) (hB i)))
      have hsq (c' : Cell) : W c' ^ 2 = W c' := by
        by_cases h : c' ∈ P₀ <;> simp [W, h]
      calc
        _ ≤ ∑ e : Fin n → Bool, 2 * (u e ^ 2 + v e ^ 2) := by
          apply Finset.sum_le_sum
          intro e _
          exact (pow_le_pow_left₀ (hG₀ _) (hrow e) 2).trans (by nlinarith [sq_nonneg (u e - v e)])
        _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Function.comp_apply, hsq] at hu₂ hv₂
          change _ ≤ (32 * ((∑ i, W (p i).1) + ∑ i, W (p i).2)) * c
          linarith
  have hZmean : (∫ s, Z s ∂P) = n * Q.real P₀ := by
    have he j : (∫ s : CellSample n, W (s j) ∂P) = Q.real P₀ := by
      have hm : P.map (fun s : CellSample n => s j) = Q := (cell_sample_iid μ n).2 j
      calc
        _ = ∫ c, W c ∂P.map (fun s : CellSample n => s j) :=
          (integral_map (μ := P) (φ := fun s : CellSample n => s j)
            (measurable_pi_apply j).aemeasurable (f := W) hW.aestronglyMeasurable).symm
        _ = _ := by
          rw [hm]
          dsimp only [W]
          rw [integral_indicator hP₀]
          simp
    dsimp only [Z]
    rw [integral_finset_sum (f := fun j (s : CellSample n) => W (s j)) _ fun j _ =>
      integrable_bounded P (hW.comp (measurable_pi_apply j))
        fun s => by simpa [abs_of_nonneg (hW₀ _)] using hW₁ (s j)]
    simp [he]
  have hHmean : (∫ p, H p ∂P.prod P) = 64 * (n * Q.real P₀) := by
    dsimp only [H]
    rw [integral_const_mul, integral_add hIfst hIsnd,
      integral_fun_fst, integral_fun_snd]
    simp only [measureReal_univ_eq_one, one_smul, hZmean]
    ring
  have hj := (show Even (2 : ℕ) by decide).convexOn_pow (𝕜 := ℝ)
  have hsq := hj.map_integral_le ((continuous_id.pow 2).continuousOn)
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hIG hIG₂
  have hnonneg : 0 ≤ n * Q.real P₀ := by positivity
  have hsqrt : (∫ p, G p ∂P.prod P) ≤ 8 * Real.sqrt (n * Q.real P₀) := by
    have hbound := hBudget.trans_eq hHmean
    have hsqrt₂ := Real.sq_sqrt hnonneg
    have hpos := Real.sqrt_nonneg (n * Q.real P₀)
    nlinarith
  have h := (integral_centered_trace_abs_le_ghost P F hF hBF).trans hsqrt
  have heq i (s : CellSample n) : F i s =
      ∑ j, if s j ∈ P₀ ∧ X (s j) ∈ A i ∧ Y (s j) ∈ B i then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hmem : s j ∈ P₀ <;> simp [W, hmem]
  simpa only [heq] using h

#print axioms mixed_orthant_trace_expectation

end GW.LEANFULLA
