import GW.LEANFULLA.RetainedDyadic
import GW.LEANFULLA.RetainedGrowing

/-! The growing midpoint oracle stays above a quadratic lower bound
on one event for all the cuts used at the strict boundary. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANUNIF (crossingParent crossing_parent_geometry)
open private dyadic_cover from GW.LEANP11.Bracketing
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

/-- Every coordinate of the mixed sampling row has the same bounded
score mean. -/
private theorem mixed_score_sum_mean {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {Y : Cell → ℝ} (hY : Measurable Y) {K : ℝ} (hK : ∀ o, |Y o| ≤ K) :
    (∫ row : CellSample n, ∑ i, Y (row i) ∂cellSampleLaw μ n) =
      (n:ℝ) * ∫ o, Y o ∂cellLaw μ := by
  have hint (i : Fin n) :
      Integrable (fun row : CellSample n => Y (row i)) (cellSampleLaw μ n) :=
    integrable_of_abs_le (M := K) (hY.comp (measurable_pi_apply i))
      (ae_of_all _ fun row => hK (row i))
  have hproj (i : Fin n) :
      (∫ row : CellSample n, Y (row i) ∂cellSampleLaw μ n) = ∫ o, Y o ∂cellLaw μ := by
    rw [← (cell_sample_iid μ n).2 i,
      integral_map (measurable_pi_apply i).aemeasurable hY.aestronglyMeasurable]
  rw [integral_finset_sum _ (fun i _ => hint i)]
  simp_rw [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- At the logarithmic cutoff the growing oracle exceeds a fixed
fraction of its mean on every comparison prefix, apart from one
exception observed from the occupied cells. -/
theorem eventual_mixed_retained_oracle_lower
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y C : ℝ}
    (hy : y ∈ Ioo 0 1) (hpos : 0 < J (y,y)) :
    ∃ c > 0, ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∀ a z P : ℝ, 1 ≤ a → z ≤ a/2 → 0 ≤ P →
        LEANI1.scale n * |z| ≤ C * LEANI1.cutoff (1/3) n →
        LEANI1.scale n * |a+P| ≤ C * LEANI1.cutoff (1/3) n →
        let r := LEANI1.scale n
        let b := LEANI1.cutoff (5/12) n
        let x := y+r*z
        let l := y+r*a
        let w (t : ℝ) := (x+t)/2
        LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal (K/a^6))
          (fun row => ∀ p ∈ Icc a P, c*(p*(a+p)) <
            ∑ i, r * mixedMovingOracle y b (Ioc l (l+r*p)) w (row i)) := by
  obtain ⟨c,hc,V,hV,hgrowing⟩ := eventual_mixed_retained_growing_moments (C := C) hμ hy hpos
  let τ := c/2
  let A := 96 * (4*V+V^2)
  let K := (64/63)*A/τ^4
  have hτ : 0 < τ := half_pos hc
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨τ,hτ,K,hK,?_⟩
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hgrowing, hL.eventually_ge_atTop 1, eventually_gt_atTop (1:ℕ),
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := 0) (R := 0) hy.1 hy.2 (by norm_num)]
      with n hg hL₁ hn ⟨hb,hy₀,hy₁,_,_⟩
  intro a z P ha hz hP hx hstrip
  dsimp only
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let l := y+r*a
  let x := y+r*z
  let w (t : ℝ) := (x+t)/2
  let parent := crossingParent l r a P
  have hw : Measurable w := by unfold w; fun_prop
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans (show (1:ℝ) < n by exact_mod_cast hn))
      (Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn))) _)
  have hcap : r*(2/b) ≤ 2 := by
    have hlog : (1:ℝ) ≤ Real.log (n:ℝ) ^ (5/12:ℝ) :=
      Real.one_le_rpow hL₁ (by norm_num)
    have hrb : r ≤ b := by
      change r ≤ r * Real.log (n:ℝ) ^ (5/12:ℝ)
      exact le_mul_of_one_le_right hr.le hlog
    calc
      _ = 2*(r/b) := by ring
      _ ≤ 2*1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr (by simpa using hrb)) (by norm_num)
      _ = 2 := by ring
  obtain ⟨hparent,hmean⟩ := hg a z P ha hz hP hx hstrip
  have hnoise := mixed_retained_dyadic_event μ n hb hr.le hy₀ hy₁ ha hτ hV w hw parent
    (fun j => (hparent j).1) (fun j => (hparent j).2.1) (fun j => (hparent j).2.2)
  refine hnoise.mono (ENNReal.ofReal_le_ofReal ?_) ?_
  · have hcap2 := pow_le_pow_left₀ (show 0 ≤ r*(2/b) by positivity) hcap 2
    have hA' : 96 * ((r*(2/b))^2*V+V^2) ≤ A := by
      dsimp [A]
      nlinarith only [mul_le_mul_of_nonneg_right hcap2 hV]
    calc
      _ ≤ (64/63)*A/(τ^4*a^6) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (by norm_num)) (by positivity)
      _ = K/a^6 := by unfold K; ring
  · intro row hrow p hp
    have ha₀ : 0 < a := zero_lt_one.trans_le ha
    have hp₀ : 0 ≤ p := ha₀.le.trans hp.1
    obtain ⟨j,hj,hj'⟩ := dyadic_cover ha₀ hp.1
    have hcut : l+r*p ≤ parent j :=
      (crossing_parent_geometry (l := l) hr ha hP j).2.2.2 p (le_min hj' hp.2)
    have herr := (abs_lt.mp (hrow j (l+r*p) hcut)).1
    have hsub : Ioc l (l+r*p) ⊆ Ioc l (parent j) := Ioc_subset_Ioc_right hcut
    let Y (o : Cell) := r * mixedMovingOracle y b (Ioc l (l+r*p)) w o
    have hY : Measurable Y :=
      measurable_const.mul (measurable_mixedMovingOracle measurableSet_Ioc hw y b)
    have hYcap (o : Cell) : |Y o| ≤ r*(2/b) := by
      rw [show Y o = r * mixedMovingOracle y b (Ioc l (l+r*p)) w o from rfl,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left
        (abs_mixedMovingOracle_le hb hy₀ hy₁ (fun t ht => (hparent j).2.1 t (hsub ht)) o) hr.le
    have hpop : c*(p*(a+p)) ≤ ∫ v : CellSample n, ∑ i, Y (v i) ∂cellSampleLaw μ n := by
      rw [mixed_score_sum_mean n hY hYcap]
      simpa only [Y, integral_const_mul, ← mul_assoc] using hmean p ⟨hp₀,hp.2⟩
    have hscale : τ*(a*2^j)^2 ≤ τ*(p*(a+p)) := by
      apply mul_le_mul_of_nonneg_left _ hτ.le
      have hsq := pow_le_pow_left₀ (show 0 ≤ a*(2:ℝ)^j by positivity) hj 2
      nlinarith only [hsq,mul_nonneg hp₀ ha₀.le]
    change τ*(p*(a+p)) < ∑ i, Y (row i)
    change -(τ*(a*2^j)^2) < (∑ i, Y (row i)) - ∫ v, ∑ i, Y (v i) ∂cellSampleLaw μ n at herr
    dsimp [τ] at hscale herr ⊢
    linarith only [hpop,hscale,herr]

#print axioms eventual_mixed_retained_oracle_lower

end GW.LEANFULLA
