import GW.LEANFULLA.ProfilePrefix
import GW.LEANHALV2.Budgets

/-! Apply the mixed rectangle and terminal bounds at the true pin. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANJ4C LEANFBALL LEANFBALL2 LEANHALV2
open LeanHalv (psi_zero_of_cutoff)
open private short_cutoff_eq from GW.LEANFULLA.ProfileDirection

/-- The same budgets give the strict comparison for a pinned fit. The
shorter clipping level is used only when the center is left of the pin. -/
theorem mixed_pinned_preliminary_lower_on_rectangles
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {n : ℕ} {cells : CellSample n} {row : LEANG1.Sample n} (hrow : reduce ∘ row = cells) {F : ℝ → ℝ} {pin : ℝ} (hF : PinnedRowFit row pin F)
    {y Δ b d D coarse q M Λ ε m : ℝ}
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1)
    (hq : 0 < q) (hy : y ∈ Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hly : 5*Δ ≤ y) (hry : 5*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ coarse)
    (hbuf : 2*(4*Δ+coarse) ≤ d) (hε : 0 < ε) (hL : 1 ≤ Real.log ((n:ℝ)+1))
    (hlog : Real.log (1/b) ≤ Λ*Real.log ((n:ℝ)+1)) (hcubic : 1 ≤ (n:ℝ)*Δ^3)
    (hM : 0 ≤ M) (hs₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M) (hs₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hrect : RectangleCounts μ cells)
    (hm : 0 < m) (hη : Real.exp (-1/(4*ε)) ≤ 1/2)
    (hterminal : (Real.exp (25/16) * ((q^2)⁻¹*(39*M+240) +
        ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960))) *
        (ε*Real.exp (-1/(16*ε))) ≤ m/16)
    : let L := Real.log ((n:ℝ)+1)
    discardedBudget n Δ b M L/(ε*Δ) ≤ m/8*((n:ℝ)*Δ^2*L) →
    (∀ c ∈ Icc y (y+3*Δ), 3*m/4*((n:ℝ)*Δ^2*L) ≤ retainedPrefixScore row id y Δ b c) →
    (∀ c ∈ Icc y (y+3*Δ), -(m/8*((n:ℝ)*Δ^2*L)) ≤ fittedExterior row F y Δ b c) →
    y-Δ/4 < F y := by
  intro L hshort horacle hexterior
  let T := (n:ℝ)*Δ^2*L
  let S := discardedBudget n Δ b M L
  let ρ := ε*Δ
  let η := if y < pin then Real.exp (-1/(4*ε)) else Real.exp (-1/ε)
  have hηpos : 0 < η := by
    dsimp [η]
    split_ifs <;> exact Real.exp_pos _
  have hηhalf : η ≤ 1/2 := by
    dsimp [η]
    split_ifs
    · exact hη
    · refine (Real.exp_le_exp.mpr ?_).trans hη
      rw [show -1/(4*ε) = (-1/4)/ε by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hε.le
  have hρ : 0 < ρ := mul_pos hε hΔ
  have hn : 0 < (n:ℝ) := by
    by_contra! hh
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh (pow_nonneg hΔ.le 3), hcubic]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 0 ≤ S := by dsimp [S,discardedBudget]; positivity
  have hη₁ : η ≤ 1 := hηhalf.trans (by norm_num)
  have hcut : (y-Δ/4) - ρ*Real.log η ≤ y+3*Δ/4 := by
    dsimp only [η]
    split_ifs with hy
    · rw [short_cutoff_eq y Δ ε hε]
      linarith
    · rw [Real.log_exp]
      dsimp [ρ]
      have h : (ε*Δ)*(-1/ε) = -Δ := by field_simp; ring
      rw [h]
      linarith
  have hlocal (t : ℝ) (ht : t ∈ Icc (y-b) (y+b)) : |F t-t| ≤ Δ :=
    hball t ((abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans hbd)
  have hend := (abs_le.mp (hlocal (y+3*Δ) ⟨by linarith,by linarith⟩)).1
  have hs := mixed_shortCount_le_on_rectangles hJ hbase hM hJM hrow (y := y) hrect hΔ hb
  have hp := mixed_preliminary_terminal_lattice hJ hbase hrow hF.1.1 hΔ hb hbd hdD hD hq
    hy hqy hqy' hball hcoarse hbuf hε hηpos.le hL hlog hcubic hM hs₀ hs₁ hJM hrect
  have hf : Ico (y-Δ/8) (y+3*Δ) ⊆ comparisonBand y b :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine strict_right_of_pinned_sample_prefix hF (D := 3*m/4*T-m/8*T-S/ρ)
    (show y ≤ y+3*Δ by linarith) hρ hη₁
    (psi_zero_of_cutoff hρ hηpos hη₁ (hcut.trans (by linarith)))
    (psi_zero_of_cutoff hρ hηpos hη₁ (hcut.trans (by linarith))) hf
    (comparisonLevel y Δ) (fun i t => (comparisonGap row F y Δ b i t ^ 2)⁻¹) ?_
    (fun c hc => prefix_lower_of_signed_budgets hρ (horacle c hc) (hexterior c hc) hs) ?_ ?_
  · intro i t mark ht
    have horder (a c : ℝ) (h : reduce (row i) = .inr (.inl (a,c))) : a ≤ c := by
      have hm := hF.mass_pos i
      rw [h] at hm
      exact le_of_not_gt (fun hca => (not_lt_of_ge (hF.1.1 hca.le)) (sub_pos.mp hm))
    obtain ⟨hx,hgap⟩ := comparison_retained_gap hF.1.1 hΔ hb hly hry hlocal horder ht
    have heq : comparisonGap row F y Δ b i t =
        min (mark.gap (comparisonLevel y Δ t)) (mark.gap (F t)) := by
      unfold comparisonGap
      change boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
        (reduce (row i)) = some (t,mark) at ht
      rw [ht]
      rfl
    exact retained_score_of_gap mark hρ hηpos.le hx
      (heq.symm ▸ hΔ.trans_le hgap) (fun z hz => heq.symm ▸ segment_gap_min mark _ _ hz)
  · have h₁ := mul_le_mul_of_nonneg_right hterminal hT.le
    have h₂ := mul_le_mul_of_nonneg_left hshort hηpos.le
    have h₃ := mul_le_mul_of_nonneg_right hηhalf (show 0 ≤ m/8*T by positivity)
    have hSterm : (η/ρ)*S ≤ m/16*T := by
      change η*(S/ρ) ≤ η*(m/8*T) at h₂
      calc
        _ = η*(S/ρ) := by ring
        _ ≤ η*(m/8*T) := h₂
        _ ≤ m/16*T := by nlinarith only [h₃]
    have hp' := hp.trans (add_le_add h₁ hSterm)
    have hrem : m/2*T ≤ 3*m/4*T-m/8*T-S/ρ := by
      change S/ρ ≤ m/8*T at hshort
      linarith only [hshort, show 3*m/4*T-m/8*T-m/8*T = m/2*T by ring]
    have hremain' : m/4*T ≤ (1-η)*(3*m/4*T-m/8*T-S/ρ) := by
      have H := mul_le_mul (show (1/2:ℝ) ≤ 1-η by linarith) hrem
        (show 0 ≤ m/2*T by positivity) (show 0 ≤ 1-η by linarith)
      nlinarith only [H]
    exact hp'.trans_lt ((show m/16*T+m/16*T < m/4*T by
      nlinarith only [mul_pos hm hT]).trans_le hremain')

  · exact pinned_raising_direction_zero hF.1.1 hF.2.1 hΔ hε

#print axioms mixed_pinned_preliminary_lower_on_rectangles

end GW.LEANFULLA
