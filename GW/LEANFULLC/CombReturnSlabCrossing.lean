import GW.LEANFULLC.CombReturnSlabTail
import GW.LEANFULLC.CombReturnStretch

/-! Convert a signed fitted score on a slab prefix into a crossing. -/

open MeasureTheory Set Finset

namespace GW.LEANFULLC

noncomputable section

/-- Oracle scores decrease by at least the change in test level on the
interval from the first checkpoint to the largest allowed test. -/
theorem comb_return_oracle_score_decrease {z v w : ℝ} (middle : Bool)
    (hz : z ∈ Icc (145/1000 : ℝ) (555/1000))
    (hv : v ∈ Icc (78/100 : ℝ) (87/100))
    (hw : w ∈ Icc (78/100 : ℝ) (87/100)) (hvw : v ≤ w) :
    combReturnScore middle w z + (w-v) ≤ combReturnScore middle v z := by
  have hquot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) :
      -(w-v)/(a*b) ≤ -(w-v) := by
    apply (div_le_iff₀ (mul_pos ha hb)).2
    have hab : a*b ≤ 1 := by
      simpa using mul_le_mul ha₁ hb₁ hb.le (by norm_num : (0 : ℝ) ≤ 1)
    have hmul := mul_nonneg (sub_nonneg.2 hvw) (sub_nonneg.2 hab)
    nlinarith only [hmul]
  have hv₀ := hv.1
  have hv₁ := hv.2
  have hw₀ := hw.1
  have hw₁ := hw.2
  have hz₀ := hz.1
  have hz₁ := hz.2
  cases middle
  · have ha : 0 < 1-v := by linarith
    have hb : 0 < 1-w := by linarith
    have heq : -(1/(1-w)) - -(1/(1-v)) = -(w-v)/((1-v)*(1-w)) := by
      field_simp [ha.ne', hb.ne']; ring_nf; simp
    change -(1/(1-w)) + (w-v) ≤ -(1/(1-v))
    linarith [hquot ha hb (by linarith) (by linarith)]
  · have ha : 0 < v-z := by linarith
    have hb : 0 < w-z := by linarith
    have heq : 1/(w-z)-1/(v-z) = -(w-v)/((v-z)*(w-z)) := by
      field_simp [ha.ne', hb.ne']; ring_nf; simp
    change 1/(w-z) + (w-v) ≤ 1/(v-z)
    linarith [hquot ha hb (by linarith) (by linarith)]

/-- On any stretch containing the slab and starting from its deterministic
end, the signed fit score forces a crossing at length times radius over
twelve. Both directions use the same likelihood comparison. -/
theorem comb_return_slab_fit_crossing {D : CombDesign} (h : D.allowed)
    {ι : Type*} (J : Finset ι) (label : ι → Fin 3)
    (T U : ι → ℝ) (middle : ι → Bool) (F : ℝ → ℝ) (hF : Monotone F)
    (upper : Bool) {u x e₀ B : ℝ} (hx : 0 < x)
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (herr : ∀ i z, z ∈ combPeakInterval D i → |F z-z| ≤ e₀)
    (hT : ∀ j ∈ J, T j ∈ combPeakInterval D (label j))
    (hU : ∀ j ∈ J, U j ∈ combCheckpointBand)
    (hB : 0 ≤ B) (hρ : 80*e₀^2 ≤ x/12)
    (hc : 500*D.peakWidth ≤ 1) :
    let σ : ℝ := if upper then 1 else -1
    let y := u + σ*(3*B+x)
    y ∈ Icc (79/100 : ℝ) (87/100) →
    (∀ j ∈ J, σ*(U j-u) ≤ x/2) →
    (∀ j ∈ J,
      |∫ z, (F z-z)*combReturnForcing D (label j) (U j) y z ∂combCoreLaw (label j)| ≤ B) →
    0 ≤ σ * ∑ j ∈ J, combReturnScore (middle j) y (F (T j)) →
    (J.card : ℝ)*x/12 ≤ |∑ j ∈ J, combReturnScore (middle j) (U j) (T j)| ∨
      ∃ i : Fin 3, (J.card : ℝ)*x/12 ≤
        combReturnDiscrepancy D i (J.filter (fun j => label j = i)) T U middle := by
  intro σ y hy hslab hforce hfit
  let o (j : ι) := combReturnScore (middle j) y (T j)
  let f (j : ι) := combReturnScore (middle j) y (F (T j))
  let ξ (j : ι) := combReturnScore (middle j) (U j) (T j)
  let R (i : Fin 3) := combReturnDiscrepancy D i (J.filter (fun j => label j = i)) T U middle
  have htest : y ∈ Icc (78/100 : ℝ) (87/100) :=
    ⟨by linarith only [hy.1], hy.2⟩
  have hd (j : ι) (hj : j ∈ J) : σ * o j ≤ σ * ξ j - (3*B+x/2) := by
    have hz := comb_peak_interval_range h (label j) (hT j hj)
    have hu : U j ∈ Icc (78/100 : ℝ) (87/100) :=
      ⟨(hU j hj).1, by linarith only [(hU j hj).2]⟩
    have hj' := hslab j hj
    cases upper
    · have hs : σ = -1 := rfl
      rw [hs, neg_one_mul] at hj' ⊢
      have hy' : y = u - (3*B+x) := by dsimp [y]; rw [hs]; ring
      have hle : y ≤ U j := by linarith only [hj', hy', hB, hx]
      have hh := comb_return_oracle_score_decrease (middle j) hz htest hu hle
      dsimp [o, ξ] at *
      linarith only [hh, hj', hy']
    · have hs : σ = 1 := rfl
      rw [hs, one_mul] at hj' ⊢
      have hy' : y = u + (3*B+x) := by dsimp [y]; rw [hs]; ring
      have hle : U j ≤ y := by linarith only [hj', hy', hB, hx]
      have hh := comb_return_oracle_score_decrease (middle j) hz hu htest hle
      dsimp [o, ξ] at *
      linarith only [hh, hj', hy']
  have hs := Finset.sum_le_sum (s := J) hd
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hs
  have he := comb_return_score_comparison h J label T U middle F hF
    hy he₀ he₁ he₂ herr hT hU hB hforce
  change |∑ j ∈ J, (f j - o j)| ≤
    (J.card : ℝ)*(3*B+80*e₀^2)+500*D.peakWidth*(∑ i, R i) at he
  rw [Finset.sum_sub_distrib] at he
  have hσ : |σ| = 1 := by cases upper <;> norm_num [σ]
  have hprod : σ * ((∑ j ∈ J, f j)-(∑ j ∈ J, o j)) ≤
      (J.card : ℝ)*(3*B+80*e₀^2)+500*D.peakWidth*(∑ i, R i) := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hσ, one_mul]
  have hr (i : Fin 3) : 0 ≤ R i := Real.iSup_nonneg fun _ => abs_nonneg _
  have hf : 0 ≤ σ * ∑ j ∈ J, f j := hfit
  have hcross := comb_return_slab_forces_crossing (Nat.cast_nonneg J.card) hx.le hρ hc hr
    (show (J.card : ℝ)*(x/2-80*e₀^2) ≤ σ*(∑ j ∈ J, ξ j) + 500*D.peakWidth*(∑ i, R i) by
      linarith [hs, hprod])
  simpa only [abs_mul, hσ, one_mul] using hcross

#print axioms comb_return_oracle_score_decrease
#print axioms comb_return_slab_fit_crossing

end

end GW.LEANFULLC
