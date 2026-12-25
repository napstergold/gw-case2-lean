import GW.LEANFULLC.CombReturnSlabFitted
import GW.LEANFULLC.CombReturnSlabJointMean

/-! The integrated bound gives (S10.11) on measurable exceptions
for the same ordinary-sample likelihood and all its maximizers. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX

private theorem eventually_comb_retained_mass_small {D : CombDesign} (hD : D.allowed)
    {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j → D.a j ≤ s := by
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hmono : StrictMono D.n := strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1
  have ha : Tendsto D.a atTop (𝓝 0) := (comb_mass_summable hD).1.tendsto_atTop_zero
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (ha.eventually_le_const hs)
  have hsize := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 6/1000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hsize.eventually_ge_atTop (D.n J:ℝ)] with n hn j hj
  have hNj : (D.n J:ℝ) < D.n j := hn.trans_lt hj
  have hNat : D.n J < D.n j := by exact_mod_cast hNj
  exact hJ j (hmono.lt_iff_lt.mp hNat).le

set_option maxHeartbeats 700000 in
/-- For each exception budget, the ordinary sample controls the total
absolute retained error by a constant times the retained stage mass times
the cube-root scale. The smaller forcing bound gives the rate of (D_*). -/
theorem eventual_comb_return_slab_rate {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j →
        (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let h := (n:ℝ)^(-1/3:ℝ)
        let V := Icc (D.start j) (combReturnEnd D)
        let γ := fun i => (D.profileLink i).restrict V
        LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
          ∀ F ∈ fits w,
            let e := fun u => F u-u
            (∑ i : Fin 3, ∫ u, |e u| ∂γ i) ≤ K*D.a j*h ∧
            ∀ i v y, v ∈ combCheckpointBand → y ∈ Icc (79/100:ℝ) (87/100) →
              |∫ u, e u*combReturnForcing D i v y u ∂combCoreLaw i| ≤
                K*(D.a j+(n:ℝ)^(-6/1000:ℝ))*h) := by
  obtain ⟨C,hC,hFitted⟩ := eventual_comb_return_slab_fitted hD μ hμ d (half_pos hε)
  obtain ⟨M,hM,hTail⟩ := comb_return_slab_sum_exception hD μ hμ (half_pos hε)
  let L := 3*max D.filler (8/D.theta)
  have hmax : 0 ≤ max D.filler (8/D.theta) :=
    hD.2.2.2.2.2.2.2.2.1.le.trans (le_max_left _ _)
  have hL : 0 ≤ L := mul_nonneg (by norm_num) hmax
  let K₀ := 2*(L*(3*C+1)+M)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  let K := K₀+C*(K₀+1)+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hBudget : ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have hs : 0 < 1/(2*(L*(3*C)+1)) := by positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hFitted,eventually_comb_retained_mass_small hD hs] with n hFitted hsmall
  intro j hj hj' h V γ
  obtain ⟨hn,hh,hscale,hR,hfit⟩ := hFitted
  change 0 < h at hh
  obtain ⟨hband,hfit⟩ := hfit j hj'
  let R := (n:ℝ)^(-1/7:ℝ)
  have ha := (comb_stage_positive hD j).1
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  let δ := (n:ℝ)^(-6/1000:ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hsmall' : L*D.a j*(3*C) ≤ 1/2 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 2*(L*(3*C)+1))).1 (hsmall j hj)
    nlinarith only [hm,ha.le]
  have ht := hTail hn j hh hR hscale hband
  refine (hfit.union ht).mono hBudget.le fun w hw F hF => ?_
  intro e
  let A := ∑ i : Fin 3, ∫ u, |e u| ∂γ i
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  obtain ⟨b,hb,hbA,hforce,hlayer⟩ := hw.1 F hF
  change b ≤ C*(A+h*δ) at hbA
  have htW : combReturnSlabSum D j h R w ≤ ENNReal.ofReal (M*D.a j*h) := hw.2
  have hsum : ENNReal.ofReal A ≤
      ENNReal.ofReal ((3*b+h)*(L*D.a j)) + combReturnSlabSum D j h R w := by
    rw [show ENNReal.ofReal A = ∑ i : Fin 3, ENNReal.ofReal (∫ u, |e u| ∂γ i) from
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => abs_nonneg _)]
    refine (Finset.sum_le_sum fun i _ => hlayer i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add_right ?_ _
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*b+h)]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_left' (comb_return_retained_mass hD j i) _).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_left'
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hmax ha.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Fin.sum_univ_three]
    dsimp [L]
    ring_nf
    exact le_rfl
  have hsum' : A ≤ L*D.a j*(3*b+h)+M*D.a j*h := by
    have H := hsum.trans (add_le_add_left htW _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at H
    have H' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 H
    convert H' using 1
    ring
  have habs := (comb_return_slab_absorb (B := 3*b) (K := 3*C) (δ := δ)
    hA ha.le hL (by positivity) hsmall' hsum'
    (by
      have H := mul_le_mul_of_nonneg_left hbA (by norm_num : (0:ℝ) ≤ 3)
      convert H using 1
      ring)).1
  have hA' : A ≤ K₀*D.a j*h := by
    refine habs.trans ?_
    have hδ' : 3*C*δ*h ≤ 3*C*1*h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ 3*C by positivity)) hh.le
    have H := mul_le_mul_of_nonneg_left (add_le_add_right hδ' h) (mul_nonneg hL ha.le)
    calc
      _ ≤ 2*(L*D.a j*(3*C*1*h+h)+M*D.a j*h) :=
        mul_le_mul_of_nonneg_left (add_le_add_right H _) (by norm_num)
      _ = K₀*D.a j*h := by dsimp [K₀]; ring
  have hK₁ : K₀ ≤ K := by
    dsimp [K]
    linarith only [mul_nonneg hC (by positivity : 0 ≤ K₀+1)]
  have hK₂ : C*(K₀+1) ≤ K := by dsimp [K]; linarith
  refine ⟨hA'.trans (by gcongr),fun i v y hv hy => (hforce i v y hv hy).trans (hbA.trans ?_)⟩
  have hmul : K₀*D.a j+δ ≤ (K₀+1)*(D.a j+δ) := by
    nlinarith only [mul_nonneg hK₀ hδ,ha.le]
  calc
    C*(A+h*δ) ≤ C*(K₀*D.a j*h+h*δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hA' _) hC
    _ = C*((K₀*D.a j+δ)*h) := by ring
    _ ≤ C*(((K₀+1)*(D.a j+δ))*h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hh.le) hC
    _ = C*(K₀+1)*(D.a j+δ)*h := by ring
    _ ≤ K*(D.a j+δ)*h := by gcongr

#print axioms eventual_comb_return_slab_rate

end GW.LEANFULLC
