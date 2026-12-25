import GW.LEANFULLC.WindowUniform
import GW.LEANFULLC.RoughWindowTilt
import GW.LEANUNIF.Slab

/-! The fixed-window comparison for the probability clock of Theorem 9. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators Interval

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANPEEL2 LEANPEEL LEANQR LEANFBALL LEANUNIF LEANINT8 LEANG3 LEANI1 LEANTILT
open private clock_tendsto from GW.LEANUNIF.Scales

private abbrev I := Icc (0 : ℝ) 1

/-- On one event all fits satisfy both fitting bounds and an arbitrarily
small signed tilt at the retained cutoff. -/
def WindowFittingAndTilt (μ : Measure (Schedule 1)) (J : ℝ × ℝ → ℝ) (y D : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ θ > (0 : ℝ), ∃ B > (0 : ℝ), ∃ Q > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
      ∀ F ∈ fits row, inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B Q n F ∧
        |radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n) /
          (scale n*Real.log n)| ≤ θ)

set_option maxHeartbeats 900000 in
/-- The rough uniform prefix event gives the fixed-window slab comparison
for the actual likelihood scores. -/
theorem rough_slab_of_fitting_and_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {K y D width C : ℝ} {A γ : ℝ≥0} (hK : 0 < K) (hD : 0 < D)
    (hwidth : D < width) (hγ : 0 < γ) (hcont : ContinuousAt J (y,y))
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    (hfit : WindowFittingAndTilt μ J y D) :
    LEANINT8.SlabBudget μ y := by
  apply slabBudget_of_peeling_cells μ hJ hμ hcont
  intro z ε hε
  apply Eventually.of_forall
  intro R η hη
  let P : ℝ := 2*(R : ℝ)
  let W := (R : ℝ)+|z|+1
  let l (n : ℕ) := y-LEANI1.scale n*R
  let w (n : ℕ) (_ : ℝ) := LEANINT.testLevel y z n
  have hP₀ : 0 ≤ P := by dsimp [P]; positivity
  let τ := η/(2*(P+1))
  have hτ : 0 < τ := div_pos hη (by positivity)
  obtain ⟨B,hB,BLoc,hBloc,hfin⟩ := hfit (ε/2) (half_pos hε) τ hτ
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hP : ∀ᶠ n in atTop, P ≤ P*clock n^4 := by
    filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
    exact le_mul_of_one_le_right hP₀ (one_le_pow₀ hn)
  have hgeom : ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let a := W*(r*clock n^4)
      0 ≤ P ∧ y-a ≤ l n ∧ l n+r*P ≤ y+a ∧
      Monotone (w n) ∧ (∀ t, |w n t-y| ≤ a) := by
    filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
    dsimp only
    let r := LEANI1.scale n
    have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
    have hW₄ : W*r ≤ W*(r*clock n^4) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hW hr) (one_le_pow₀ hn)
    have hR : r*(R : ℝ) ≤ W*r :=
      by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right (by dsimp [W]; linarith [abs_nonneg z]) hr
    refine ⟨hP₀,?_,?_,fun _ _ _ => le_rfl,?_⟩
    · dsimp [l]; linarith only [hR,hW₄]
    · dsimp [l,P]; linarith only [hR,hW₄]
    · intro t
      change |y+(r*z)-y| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
      calc
        _ ≤ W*r := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right (by dsimp [W]; linarith [show (0:ℝ) ≤ R from Nat.cast_nonneg R]) hr
        _ ≤ _ := hW₄
  obtain ⟨δ,hδ,hext⟩ := eventual_rough_uniform_exterior μ hJ hμ hsym
    hK hD hwidth hγ hcap hreg hR2 hD₀ hD₁ hW hB.le hBloc.le l (fun _ => P) w hgeom
    (fun _ => τ) hfin
  let S := P+Real.sqrt P+1
  let C := max 1 (2*P)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).congr fun x => (Real.sqrt_eq_rpow x).symm
  have hξ := (tendsto_inv_atTop_zero.comp (hsqrt.comp clock_tendsto))
  have herror := (hδ.abs.mul_const S).add (hξ.mul_const C)
  simp only [abs_zero, zero_mul, add_zero] at herror
  filter_upwards [hext, eventual_sampling_budget hK.le (half_pos hε) hP,
    herror.eventually_le_const (half_pos hη)]
    with n hn hprob hrate
  dsimp only [Function.comp_apply] at hn hprob hrate ⊢
  refine hn.mono ?_ ?_
  · exact (add_le_add_right hprob _).trans_eq (by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
  intro row hrow F hF s hs
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let p := (R : ℝ)+s
  have hp : 0 ≤ p := by dsimp [p]; linarith [hs.1]
  have hpP : p ≤ P := by dsimp [p,P]; linarith [hs.2]
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
  have hend : l n+r*p = y+r*s := by dsimp [l,p]; ring
  have hcut : prefixSlab y r R s = Ioc (l n) (l n+r*p) := by
    rw [fixed_prefixSlab_eq, hend, min_eq_right (add_le_add_left (mul_le_mul_of_nonneg_left hs.2 hr) y)]
  have he := hrow.2 F hF p hp hpP
  have hshort : 0 ≤ ∑ i, shortRow (Ico (l n) (l n+r*P))
      (Ioo (y-b) (y+b)) (l n+r*p) (row i) := by
    simp_rw [shortRow_eq_indicator]
    exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  change r * |∑ i, (FG_GWC4.cellScore false (prefixSlab y r R s) (Ico (y+b) 1) F (w n) (row i) +
    FG_GWC4.cellScore true (prefixSlab y r R s) (Ioc 0 (y-b)) F (w n) (row i))| ≤ η
  have hrmul (Z : ℝ) : r * |Z| = |r*Z| := by rw [abs_mul,abs_of_nonneg hr]
  rw [hcut, hrmul]
  change |r*exteriorCorrection row F (w n) (Ioc (l n) (l n+r*p)) y b| ≤ η
  have hS : p+Real.sqrt p+1 ≤ S := add_le_add_right (add_le_add hpP (Real.sqrt_le_sqrt hpP)) _
  have hC : max 1 (2*p) ≤ C := max_le_max le_rfl (mul_le_mul_of_nonneg_left hpP (by norm_num))
  have hτP : τ*P ≤ η/2 := by
    have hn : 0 < 2*(P+1) := by positivity
    dsimp [τ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).2
    linarith only [hη]
  calc
    _ ≤ δ n*(p+Real.sqrt p+1)+τ*p+(Real.sqrt (clock n))⁻¹*max 1 (2*p) := by
      linarith only [he,hshort]
    _ ≤ (|δ n| * S + (Real.sqrt (clock n))⁻¹*C)+τ*P := by
      rw [add_right_comm]
      exact add_le_add (add_le_add
        (mul_le_mul (le_abs_self _) hS (by positivity) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hC (by positivity)))
        (mul_le_mul_of_nonneg_left hpP hτ.le)
    _ ≤ η := by linarith only [hrate,hτP]

#print axioms rough_slab_of_fitting_and_tilt


set_option maxHeartbeats 900000 in
/-- Choose one fixed radius inside both the local fitting ball and the
regular strip. The fit and tilt then use the same radius. -/
theorem rough_window_fitting_of_probability_design
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y width v K C M : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hj : 0 < J (y,y))
    (hwidth : 0 < width) (hv : 0 < v)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-v) (y+v) → RowIntegralBound J x C) :
    ∃ D > 0, D < width ∧ 0 < y-D ∧ y+D < 1 ∧ D ≤ v ∧ WindowFittingAndTilt μ J y D := by
  have hK : 0 ≤ K := hj.le.trans (hcap (y,y) ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy⟩).2
  have hJ₀ p hp := (hcap p hp).1
  obtain ⟨d,hd,D,hD,hDd,hlo,hhi,hDw,hDv,_,Q,hQ,hfit⟩ :=
    eventual_rough_window_tilt μ obs hJ hμ hJ₀ hsym hy hj hwidth hv hK
      (fun p hp => (hcap p hp).2) hreg hγ₀ hγ₁ hshift hR2
      (α := 5/12) (by norm_num) (by norm_num)
  refine ⟨D,hD,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro ε hε θ hθ
  obtain ⟨B,hB,hfit⟩ := hfit ε hε θ hθ
  refine ⟨B,hB,Q,hQ,?_⟩
  have hgeom := eventually_cutoff_geometry (y := D) (α := 5/12) (R := 0) (z := 0)
    hD (by linarith [hy.1]) (by norm_num)
  filter_upwards [hfit,hgeom,eventually_gt_atTop (1 : ℕ)] with n hn hgeom hn'
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn'
  have hL := Real.log_pos hn₁
  have hr : 0 < scale n :=
    inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn₁) hL) _)
  refine hn.mono le_rfl fun row hrow F hF => ?_
  obtain ⟨hball,htilt⟩ := hrow F hF
  refine ⟨⟨hball.1,?_⟩,?_⟩
  · intro x hx
    exact hball.2 x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have heq : radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n) =
      radialTilt (foldedRow (fun x u => nonnegativeVisits J (x,u)) F y) D (cutoff (5/12) n) := by
    unfold radialTilt
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hgeom.2.1] at hs
    have hs₀ := hgeom.1.le.trans hs.1
    have hps : y+s ∈ I := ⟨by linarith [hy.1],by linarith [hs.2]⟩
    have hms : y-s ∈ I := ⟨by linarith [hs.2],by linarith [hy.2]⟩
    have hplus := hJ₀ (y,y+s) ⟨Ioo_subset_Icc_self hy,hps⟩
    have hminus := hJ₀ (y,y-s) ⟨Ioo_subset_Icc_self hy,hms⟩
    simp only [foldedRow, nonnegativeVisits, max_eq_right hplus, max_eq_right hminus]
  rw [heq,abs_div,abs_of_pos (mul_pos hr hL)]
  exact (div_le_iff₀ (mul_pos hr hL)).2 htilt

#print axioms rough_window_fitting_of_probability_design

set_option maxHeartbeats 900000 in
/-- The fixed-window comparison follows from the probability-clock
hypotheses used in the rough proof. Its event is common to every
ordinary maximizing interpolation. -/
theorem rough_slab_of_probability_design
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y width v K C M : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hj : 0 < J (y,y))
    (hwidth : 0 < width) (hv : 0 < v)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-v) (y+v) → RowIntegralBound J x C) :
    LEANINT8.SlabBudget μ y := by
  have hK : 0 < K := hj.trans_le (hcap (y,y) ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy⟩).2
  obtain ⟨D,hD,hDw,hlo,hhi,hDv,hfit⟩ := rough_window_fitting_of_probability_design
    μ obs hJ hμ hsym hy hj hwidth hv hcap hreg hγ₀ hγ₁ hshift hR2
  have hR2' := hR2.mono fun x hx (h : x ∈ Icc (y-D) (y+D)) =>
    hx ⟨by linarith [h.1],by linarith [h.2]⟩
  exact rough_slab_of_fitting_and_tilt μ hJ hμ hsym hK hD hDw hγ₀
    (continuousAt_holder_diagonal hy hwidth hγ₀ hreg) hcap hreg hR2' hlo hhi hfit

#print axioms rough_slab_of_probability_design

end GW.LEANFULLC
