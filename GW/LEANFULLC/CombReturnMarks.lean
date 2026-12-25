import GW.LEANFULLC.CombPairing

/-! The one-row probabilities and score bounds used in S10.3. -/

open MeasureTheory Set

namespace GW.LEANFULLC

noncomputable section

def combNonLeftMass (D : CombDesign) (i : Fin 3) : ℝ :=
  ∫ x, D.peakAt i x * (1-x) ∂combCoreLaw i

/-- The return profile is confined to the middle of each core.
In particular its first coordinate is at most .555. -/
theorem comb_peak_range {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {x : ℝ} (hx : D.peakAt i x ≠ 0) :
    x ∈ Icc (145/1000:ℝ) (555/1000) := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hs,_,_⟩ := h
  have hxs : x-coreStart i ∈ tsupport D.peak := subset_closure (by exact hx)
  have hshift := hs hxs
  have hi₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have hi₂ : ((i:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show (i:ℕ) ≤ 2 by omega)
  unfold coreStart at hshift
  exact ⟨by linarith only [hshift.1,hw,hi₀],by linarith only [hshift.2,hw,hi₂]⟩

theorem comb_non_left_mass {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    (44/100:ℝ) ≤ combNonLeftMass D i ∧ combNonLeftMass D i ≤ 1 := by
  have hallowed := h
  have hpeak := (comb_link_profiles_normalized h i).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,hq,_⟩ := h
  have hqC : Continuous (D.peakAt i) := hc.continuous.comp (continuous_id.sub continuous_const)
  have hqI : Integrable (D.peakAt i) (combCoreLaw i) := hqC.continuousOn.integrableOn_Icc
  have hI : Integrable (fun x => D.peakAt i x * (1-x)) (combCoreLaw i) :=
    (hqC.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc
  constructor
  · rw [show (44/100:ℝ) = ∫ x, (44/100)*D.peakAt i x ∂combCoreLaw i by
      rw [integral_const_mul,hpeak,mul_one]]
    unfold combNonLeftMass
    apply integral_mono_ae (hqI.const_mul _) hI
    exact ae_of_all _ fun x => by
      by_cases hx : D.peakAt i x = 0
      · simp [hx]
      · change (44/100:ℝ)*D.peakAt i x ≤ D.peakAt i x*(1-x)
        rw [mul_comm (44/100:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith only [(comb_peak_range hallowed i hx).2])
          (hq (x-coreStart i)).1
  · rw [← hpeak]
    unfold combNonLeftMass
    apply integral_mono_ae hI hqI
    filter_upwards [comb_core_ae i] with x hx
    exact mul_le_of_le_one_right (hq (x-coreStart i)).1 (by linarith only [(comb_core_range hx).1])

def combMiddleGivenNonLeft (x u : ℝ) : ℝ := (u-x)/(1-x)

def combReturnScore (middle : Bool) (y z : ℝ) : ℝ :=
  if middle then 1/(y-z) else -(1/(1-y))

/-- The two conditional mark probabilities add to one, and their
unnormalized weights are the original two cell probabilities. -/
theorem comb_non_left_weights {x u : ℝ} (hxu : x ≤ u) (hu : u < 1) :
    let p := combMiddleGivenNonLeft x u
    p ∈ Icc (0:ℝ) 1 ∧ (1-x)*p = u-x ∧ (1-x)*(1-p) = 1-u := by
  have hx : 0 < 1-x := by linarith
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hxu) hx.le,
    (div_le_one hx).2 (by linarith)⟩, ?_, ?_⟩
  · dsimp [combMiddleGivenNonLeft]
    field_simp
  · dsimp [combMiddleGivenNonLeft]
    field_simp

/-- Given the two visits and a non-left mark, the oracle score has
mean zero and the variance and envelope used in (S10.10). -/
theorem comb_return_score_moments {x u : ℝ}
    (hx : x ∈ Icc (145/1000:ℝ) (555/1000))
    (hu : u ∈ Icc (78/100:ℝ) (869/1000)) :
    let p := combMiddleGivenNonLeft x u
    let d := fun m => combReturnScore m u x
    p*d true+(1-p)*d false = 0 ∧
    p*(d true)^2+(1-p)*(d false)^2 = 1/((u-x)*(1-u)) ∧
    3 ≤ 1/((u-x)*(1-u)) ∧ ∀ m, |d m| ≤ 14 := by
  have hgap : 0 < u-x := by linarith only [hx.2,hu.1]
  have hupper : 0 < 1-u := by linarith only [hu.2]
  have hfirst : 0 < 1-x := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [combMiddleGivenNonLeft,combReturnScore, if_true, Bool.false_eq_true, if_false]
    field_simp [hgap.ne',hupper.ne',hfirst.ne']
    ring
  · simp only [combMiddleGivenNonLeft,combReturnScore, if_true, Bool.false_eq_true, if_false]
    field_simp [hgap.ne',hupper.ne',hfirst.ne']
    ring
  · apply (le_div_iff₀ (mul_pos hgap hupper)).2
    have H := mul_le_mul (show u-x ≤ 1 by linarith only [hx.1,hu.2])
      (show 1-u ≤ 22/100 by linarith only [hu.1]) hupper.le zero_le_one
    linarith only [H]
  · intro m
    cases m
    · change |-(1/(1-u))| ≤ 14
      rw [abs_neg,abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ hupper).2
      linarith only [hu.2]
    · change |1/(u-x)| ≤ 14
      rw [abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ hgap).2
      linarith only [hx.2,hu.1]

/-- The true score decreases in the test level across the whole
range of levels used at the checkpoints. -/
theorem comb_return_score_slope {x y : ℝ}
    (hx : x ∈ Icc (145/1000:ℝ) (555/1000))
    (hy : y ∈ Icc (79/100:ℝ) (87/100)) (m : Bool) :
    ∃ d ∈ Icc (-205:ℝ) (-1), HasDerivAt (fun t => combReturnScore m t x) d y := by
  have hrec {v : ℝ} (hv₁ : 1/10 ≤ v) (hv₂ : v ≤ 1) :
      -(1/v^2) ∈ Icc (-205:ℝ) (-1) := by
    have hv : 0 < v := by linarith
    have hs₁ : (1/100:ℝ) ≤ v^2 := by
      nlinarith only [hv₁,sq_nonneg (v-1/10)]
    have hs₂ : v^2 ≤ 1 := by nlinarith only [mul_nonneg hv.le (sub_nonneg.2 hv₂),hv₂]
    exact ⟨by
      have := (div_le_iff₀ (pow_pos hv 2)).2 (show 1 ≤ 205*v^2 by linarith only [hs₁])
      linarith,
      by
        have := (le_div_iff₀ (pow_pos hv 2)).2 (show 1*v^2 ≤ 1 by simpa using hs₂)
        linarith⟩
  cases m
  · have hg : (1/10:ℝ) ≤ 1-y := by linarith only [hy.2]
    refine ⟨-(1/(1-y)^2),hrec hg (by linarith only [hy.1]),?_⟩
    have hd := ((hasDerivAt_const y (1:ℝ)).div ((hasDerivAt_id y).const_sub 1)
      (by linarith only [hg] : 1-y ≠ 0)).neg
    convert hd using 1
    simp only [id_eq]
    ring
  · have hg : (1/10:ℝ) ≤ y-x := by linarith only [hx.2,hy.1]
    refine ⟨-(1/(y-x)^2),hrec hg (by linarith only [hx.1,hy.2]),?_⟩
    have hd := (hasDerivAt_const y (1:ℝ)).div ((hasDerivAt_id y).sub_const x)
      (by linarith only [hg] : y-x ≠ 0)
    convert hd using 1
    simp only [id_eq]
    ring

/-- The reciprocal expansion in (S10.9), with the quadratic
remainder bounded uniformly for sufficiently small first-level error. -/
theorem comb_return_reciprocal_remainder {x y z : ℝ}
    (hx : x ∈ Icc (145/1000:ℝ) (555/1000))
    (hy : y ∈ Icc (79/100:ℝ) (87/100))
    (hz : |z-x| ≤ 1/1000) :
    |1/(y-z)-1/(y-x)-(z-x)/(y-x)^2| ≤ 80*(z-x)^2 := by
  have hgap : (235/1000:ℝ) ≤ y-x := by linarith only [hx.2,hy.1]
  have hfit : (234/1000:ℝ) ≤ y-z := by linarith only [hgap,(abs_le.1 hz).2]
  have hp : 0 < y-x := by linarith only [hgap]
  have hq : 0 < y-z := by linarith only [hfit]
  have heq : 1/(y-z)-1/(y-x)-(z-x)/(y-x)^2 =
      (z-x)^2/((y-z)*(y-x)^2) := by
    field_simp [hp.ne',hq.ne']
    ring
  rw [heq,abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg hq.le (sq_nonneg _)))]
  have hsq : (235/1000:ℝ)^2 ≤ (y-x)^2 :=
    pow_le_pow_left₀ (by norm_num) hgap 2
  have hd := mul_le_mul hfit hsq (by positivity) hq.le
  apply (div_le_iff₀ (mul_pos hq (pow_pos hp _))).2
  calc
    (z-x)^2 = (z-x)^2*1 := (mul_one _).symm
    _ ≤ (z-x)^2*(80*((y-z)*(y-x)^2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd]) (sq_nonneg _)
    _ = _ := by ring

#print axioms comb_return_score_slope
#print axioms comb_return_reciprocal_remainder

#print axioms comb_peak_range
#print axioms comb_non_left_mass
#print axioms comb_non_left_weights
#print axioms comb_return_score_moments

end

end GW.LEANFULLC
