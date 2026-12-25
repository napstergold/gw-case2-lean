import GW.LEANFULLC.CombMass

/-! Bounds on the normalization and density of the comb design. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

theorem comb_bump_integral_pos {D : CombDesign} (h : D.allowed) :
    0 < ∫ x, D.bump x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hSmooth,hSupport,hBounds,hFlat,_⟩ := h
  have hcompact : HasCompactSupport D.bump :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hSupport.trans Ioo_subset_Icc_self)
  have hf : Integrable D.bump := hSmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hl := setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne
    (fun x hx => (hFlat x hx).ge) (hf.integrableOn (s := Icc (1/40:ℝ) (3/40)))
  rw [Real.volume_real_Icc_of_le (by norm_num : (1/40:ℝ) ≤ 3/40),one_mul] at hl
  exact (by norm_num : (0:ℝ) < 3/40-1/40).trans_le
    (hl.trans (setIntegral_le_integral hf (Filter.Eventually.of_forall (fun x => (hBounds x).1))))

/-- The normalizing constant for the three smooth cores is strictly
positive for every allowed choice of parameters. -/
theorem comb_kappa_pos {D : CombDesign} (h : D.allowed) : 0 < D.kappa := by
  have hInt := comb_bump_integral_pos h
  have hmass := (comb_mass_summable h).2
  have hmass₀ : 0 ≤ ∑' j, D.a j := tsum_nonneg fun j => (comb_stage_positive h j).1.le
  obtain ⟨_,_,hθ,_,_,_,_,_,hf,hf₁,_⟩ := h
  have hmall : 0 ≤ D.theta*(∑' j, D.a j)/8 := by positivity
  have hfill : D.filler*(12/100-D.theta*(∑' j, D.a j)/8) ≤ (1/100)*(12/100) := by
    calc
      _ ≤ D.filler*(12/100) := mul_le_mul_of_nonneg_left (by linarith only [hmall]) hf.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hf₁ (by norm_num)
  unfold CombDesign.kappa
  exact div_pos (by linarith only [hfill,hmass]) (by positivity)

/-- An explicit global bound covers all cells of every stage, with
widths and cell counts allowed to vary without bound. -/
theorem comb_density_bounds {D : CombDesign} (h : D.allowed) :
    ∃ K > (0 : ℝ), ∀ p : ℝ × ℝ, D.density p ∈ Icc 0 K := by
  classical
  have hκ := comb_kappa_pos h
  obtain ⟨_,_,hθ,_,_,hν,_,_,hf,_,_,_,_,_,hb,_,_,_,hp,_⟩ := h
  let K := 3*D.kappa+3+2*((8/D.theta)*(2/D.peakWidth))+
    D.filler*(2/D.peakWidth)+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,fun p => ?_⟩
  unfold CombDesign.density
  rw [indicator_apply]
  split_ifs with hp'
  · have hbb (i : Fin 3) : D.bumpAt i p.1*D.bumpAt i p.2 ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hb _).1 (hb _).1,by
        exact mul_le_mul (hb _).2 (hb _).2 (hb _).1 zero_le_one |>.trans_eq (one_mul 1)⟩
    have hsum₀ : 0 ≤ ∑ i : Fin 3, D.bumpAt i p.1*D.bumpAt i p.2 :=
      Finset.sum_nonneg fun i _ => (hbb i).1
    have hsum₁ : (∑ i : Fin 3, D.bumpAt i p.1*D.bumpAt i p.2) ≤ 3 := by
      calc
        _ ≤ ∑ _ : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => (hbb i).2
        _ = 3 := by norm_num
    have hrect (i : Fin 3) :
        (core i ×ˢ returnBand i).indicator (fun _ => (1:ℝ)) p ∈ Icc 0 1 := by
      rw [indicator_apply]
      split_ifs <;> norm_num
    have hrect₀ : 0 ≤ ∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1:ℝ)) p :=
      Finset.sum_nonneg fun i _ => (hrect i).1
    have hrect₁ : (∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1:ℝ)) p) ≤ 3 := by
      calc
        _ ≤ ∑ _ : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => (hrect i).2
        _ = 3 := by norm_num
    have hreturn (S : Set ℝ) (i : Fin 3) {q : ℝ} (hq : 0 ≤ q) :
        S.indicator (fun _ => q*D.peakAt i p.1) p.2 ∈ Icc 0 (q*(2/D.peakWidth)) := by
      rw [indicator_apply]
      split_ifs
      · exact ⟨mul_nonneg hq (hp _).1,mul_le_mul_of_nonneg_left (hp _).2 hq⟩
      · exact ⟨le_rfl,by positivity⟩
    have hE := hreturn D.earlyReturns 1 (show 0 ≤ 8/D.theta by positivity)
    have hL := hreturn D.lateReturns 2 (show 0 ≤ 8/D.theta by positivity)
    have hF := hreturn (Icc (75/100:ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)) 0 hf.le
    have hout (S : Set (ℝ × ℝ)) : S.indicator (fun _ => (1:ℝ)) p ∈ Icc 0 1 := by
      rw [indicator_apply]
      split_ifs <;> norm_num
    have hnum := mul_le_mul_of_nonneg_left hsum₁ hκ.le
    constructor
    · exact add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (mul_nonneg hκ.le hsum₀) hrect₀) hE.1) hL.1) hF.1) (hout _).1
    · exact (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add hnum hrect₁) hE.2) hL.2) hF.2) (hout _).2).trans_eq (by
          dsimp [K]; ring)
  · exact ⟨le_rfl,hK.le⟩

#print axioms comb_bump_integral_pos
#print axioms comb_kappa_pos
#print axioms comb_density_bounds

end GW.LEANFULLC
