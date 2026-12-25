import GW.LEANFULLA.FixedOracleBudget
import GW.LEANFULLA.FixedOracleTrace
import GW.LEANFULLA.RetainedEmpirical

/-! Oscillation of the centered retained oracle on a fixed mixed window. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open private scale_pos from GW.LEANJ2.SecondMoment
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

theorem abs_mixedOracleIncrement_le {y α z : ℝ} {n : ℕ} (hr : 0 ≤ LEANI1.scale n)
    (hb : 0 < cutoff α n) (hy₀ : cutoff α n ≤ y) (hy₁ : cutoff α n ≤ 1-y)
    (hz : |y+LEANI1.scale n*z-y| ≤ cutoff α n/2) (a b : ℝ) (c : Cell) :
    |mixedOracleIncrement y α z a b n c| ≤ 2*LEANI1.scale n/cutoff α n := by
  rw [mixedOracleIncrement,abs_mul,abs_of_nonneg hr, show ∀ r B : ℝ, 2*r/B = r*(2/B) by intros; ring]
  exact mul_le_mul_of_nonneg_left
    (abs_mixedMovingOracle_le hb hy₀ hy₁ (fun _ _ => hz) c) hr

/-- The oscillation on a mesh is bounded by the sum of its prefix
fourth moments. The final cell may be shorter than the mesh width. -/
theorem mixed_oracle_centered_mesh {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y α R : ℝ} (hy : y ∈ Ioo 0 1)
    (hα : 1/3 < α) (hR : 0 < R) (z : ℝ) :
    let M n t := ∫ w, mixedOracleWindow y α z R n w t ∂cellSampleLaw μ n
    ∀ a > 0, ∃ C ≥ (0 : ℝ), ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      cellSampleLaw μ n (LEANFCLT3.oscFailure
        (fun w (t : LEANG4.Window R) => mixedOracleWindow y α z R n w t - M n t) δ a) ≤
      ENNReal.ofReal (C*(δ+(2*LEANI1.scale n/cutoff α n)^2)) := by
  intro M a ha
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let K := |2*J (y,y)/3|+1
  let C := 96*(K^2+K)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*(2*R)/(a/3)^4, by positivity, fun δ hδ => ?_⟩
  obtain ⟨m,grid,hgrid,hleft,hright,hcover,hstep,hwidth⟩ := LEANJ3.exists_window_mesh hR hδ
  have hα₀ : 0 < α := by linarith
  filter_upwards [eventually_cutoff_geometry (z := z) (R := R) hy.1 hy.2 hα₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    eventually_mixed_oracle_subinterval_moments hμ hy hα hR.le z]
    with n ⟨hb,hy₀,hy₁,hz,hRc⟩ hn hmom
  let r := LEANI1.scale n
  let b := cutoff α n
  let x := y+r*z
  let ζ := 2*r/b
  let P := cellSampleLaw μ n
  let F (w : CellSample n) (t : ℝ) := mixedOracleWindow y α z R n w t - M n t
  let S (i : Fin m) := Ioc (y+r*grid i) (y+r*grid (i.val+1))
  let Y (i : Fin m) := mixedOracleIncrement y α z (grid i) (grid (i.val+1)) n
  let H (i : Fin m) (t : ℝ) (w : CellSample n) :=
    ∑ j, r * mixedMovingOracle y b (S i ∩ Iic (y+r*t)) (fun _ => x) (w j)
  let d (i : Fin m) := grid (i.val+1)-grid i
  have hr := (scale_pos hn).le
  have hlo (i : Fin m) : -R ≤ grid i := hleft.ge.trans (hgrid (Nat.zero_le _))
  have hhi (i : Fin m) : grid (i.val+1) ≤ R := (hgrid (Nat.succ_le_of_lt i.isLt)).trans hright.le
  have hparent (i : Fin m) : S i ⊆ Iio (y+b) := by
    intro u hu
    exact (hu.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      ((hhi i).trans (le_abs_self R)) hr) _)).trans_lt (by linarith only [hRc,hb])
  have henvelope (i : Fin m) : ∃ V : CellSample n → ℝ, Measurable V ∧
      (∀ w t, |H i t w - ∫ u, H i t u ∂P| ≤ V w) ∧
      (∫⁻ w, ENNReal.ofReal (V w ^ 4) ∂P) ≤ ENNReal.ofReal
        (96*((n:ℝ)*(∫ c, Y i c ^ 4 ∂cellLaw μ) + ((n:ℝ)*(∫ c, Y i c ^ 2 ∂cellLaw μ))^2)) := by
    obtain ⟨V,hV,hpre,hbudget⟩ := mixed_retained_prefix_fourth μ n hb hr hy₀ hy₁
      measurableSet_Ioc (hparent i) (w := fun _ => x) measurable_const (fun _ _ => hz)
    exact ⟨V,hV,fun w t => hpre w (y+r*t),hbudget⟩
  choose V hV hpre hbudget using henvelope
  have hInt (t : ℝ) : Integrable (fun w => mixedOracleWindow y α z R n w t) P := by
    apply integrable_of_abs_le (measurable_mixedOracleWindow y α z R n t) (M := n*ζ)
    refine ae_of_all _ fun w => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, ζ := Finset.sum_le_sum fun i _ => abs_mixedOracleIncrement_le hr hb hy₀ hy₁ hz _ _ (w i)
      _ = _ := by simp
  have hprefix (i : Fin m) (w : CellSample n) (t : ℝ)
      (ht : t ∈ Icc (grid i) (grid (i.val+1))) : |F w t - F w (grid i)| ≤ V i w := by
    have hbound : y+r*t ≤ y+r*grid (i.val+1) :=
      add_le_add_left (mul_le_mul_of_nonneg_left ht.2 hr) _
    have hclip : S i ∩ Iic (y+r*t) = Ioc (y+r*grid i) (y+r*t) := by
      ext u
      exact ⟨fun hu => ⟨hu.1.1,hu.2⟩, fun hu => ⟨⟨hu.1,hu.2.trans hbound⟩,hu.2⟩⟩
    have heq (u : CellSample n) : mixedOracleWindow y α z R n u t -
        mixedOracleWindow y α z R n u (grid i) = H i t u := by
      unfold mixedOracleWindow H
      rw [hclip,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact (eq_sub_of_add_eq' (mixed_oracle_increment_split (y := y) (z := z) hn hb hRc
        (hlo i) ht.1 (ht.2.trans (hhi i)) (u j))).symm
    have hre : F w t - F w (grid i) = H i t w - ∫ u, H i t u ∂P := by
      unfold F M
      simp_rw [← heq]
      rw [integral_sub (hInt _) (hInt _)]
      ring
    rw [hre]
    exact hpre i w t
  have hm (i : Fin m) : (∫⁻ w, ENNReal.ofReal (V i w ^ 4) ∂P) ≤
      ENNReal.ofReal (C*(d i^2+ζ^2*d i)) := by
    refine (hbudget i).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨h₂,h₄⟩ := hmom _ _ (hlo i) (hgrid (Nat.le_succ _)) (hhi i)
    have h₂₀ : 0 ≤ (n:ℝ)*(∫ c, Y i c ^ 2 ∂cellLaw μ) :=
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    have h₂' : (n:ℝ)*(∫ c, Y i c ^ 2 ∂cellLaw μ) ≤ K*d i := h₂
    have h₄' : (n:ℝ)*(∫ c, Y i c ^ 4 ∂cellLaw μ) ≤ ζ^2*(K*d i) := h₄
    have hs := pow_le_pow_left₀ h₂₀ h₂' 2
    have hpos := mul_nonneg hK (sq_nonneg (d i))
    have hzpos : 0 ≤ K^2*(ζ^2*d i) := mul_nonneg (sq_nonneg K) (mul_nonneg (sq_nonneg ζ) (hwidth i).1.le)
    dsimp only [C]
    nlinarith only [hs,h₄',hpos,hzpos]
  have h := LEANJ3.measure_oscFailure_le_of_linear_cell_budgets P hgrid hcover hstep
    (fun i => (hwidth i).2) hV hprefix hC hm ha
  rw [hleft,hright,show R - -R = 2*R by ring] at h
  exact h

#print axioms mixed_oracle_centered_mesh

end GW.LEANFULLA
