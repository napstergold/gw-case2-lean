import GW.LEANFULLC.CombEarlyGeometry
import GW.LEANFULLC.CombReturnSlabGeometry
import GW.LEANFULLC.CombElimination

/-! The common fitting and forcing errors are negligible on the
construction-size scale used in (S10.13) and (S10.14). -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

open LEANJ4A

noncomputable section

theorem comb_early_sqrt_count_mul_scale {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    let n := (D.n j : ℝ)
    let N := n*D.a j/D.cells j
    Real.sqrt N*n^(-1/3:ℝ) ≤ Real.sqrt (4/3*(4*D.lambda)^(2/3:ℝ)) := by
  intro n N
  let m := (4*D.lambda)^(2/3:ℝ)
  let K := (D.cells j : ℝ)
  let a := D.a j
  have hn : 0 < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have ha : 0 < a := (comb_stage_positive hD j).1
  have hlam : 0 < D.lambda := by have := hD.1; linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hK : 0 < K := Nat.cast_pos.2 (by have := (comb_cells_rounded hD j).1; omega)
  have hK' : 3*(a*n^(1/3:ℝ)/m)/4 ≤ K := (comb_cells_rounded hD j).2.1
  have hN : 0 ≤ N := div_nonneg (mul_nonneg hn.le ha.le) hK.le
  have hcut : a*n^(1/3:ℝ) ≤ K*(4/3*m) := by
    have h := mul_le_mul_of_nonneg_right hK' (show 0 ≤ 4/3*m by positivity)
    rwa [show 3*(a*n^(1/3:ℝ)/m)/4*(4/3*m) = a*n^(1/3:ℝ) by
      field_simp [hm.ne']; ring] at h
  have hprod : n^(2/3:ℝ)*n^(1/3:ℝ) = n := by
    rw [← Real.rpow_add hn,show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one]
  have hupper : N ≤ 4/3*m*n^(2/3:ℝ) := by
    apply (div_le_iff₀ hK).2
    calc
      n*a = (n^(2/3:ℝ)*n^(1/3:ℝ))*a := congrArg (·*a) hprod.symm
      _ = n^(2/3:ℝ)*(a*n^(1/3:ℝ)) := by ring
      _ ≤ n^(2/3:ℝ)*(K*(4/3*m)) := mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = _ := by ring
  have heq : n^(2/3:ℝ)*(n^(-1/3:ℝ))^2 = 1 := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
    norm_num
  change Real.sqrt N*n^(-1/3:ℝ) ≤ Real.sqrt (4/3*m)
  rw [← sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt N*n^(-1/3:ℝ)) (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hN,Real.sq_sqrt (by positivity : 0 ≤ 4/3*m)]
  calc
    _ ≤ (4/3*m*n^(2/3:ℝ))*(n^(-1/3:ℝ))^2 := mul_le_mul_of_nonneg_right hupper (sq_nonneg _)
    _ = _ := by rw [mul_assoc,heq,mul_one]

/-- The normalized additive error tends to zero for each fixed
constant chosen for the initial fitting exception. -/
theorem tendsto_comb_early_normalized_error {D : CombDesign} (hD : D.allowed) {C : ℝ}
    (hC : 0 ≤ C) :
    Tendsto (fun j =>
      let n := (D.n j : ℝ)
      let h := n^(-1/3:ℝ)
      let N := n*D.a j/D.cells j
      Real.sqrt N*(3*(C*(D.a j+n^(-6/1000:ℝ))*h)+80*coarseRadius (D.n j)^2))
      atTop (𝓝 0) := by
  let M := Real.sqrt (4/3*(4*D.lambda)^(2/3:ℝ))
  let f j := 3*C*(D.a j+(D.n j:ℝ)^(-6/1000:ℝ))+80*(D.n j:ℝ)^(-(1/15):ℝ)
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ((strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop)
  have ha := (comb_mass_summable hD).1.tendsto_atTop_zero
  have hδ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 6/1000)).comp hn
  have hρ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/15)).comp hn
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f, Function.comp_def,neg_div] using ((ha.add hδ).const_mul (3*C)).add (hρ.const_mul 80)
  have hlim : Tendsto (fun j => M*f j) atTop (𝓝 0) := by simpa only [mul_zero] using hf.const_mul M
  have ha₀ (j : ℕ) : 0 ≤ D.a j := (comb_stage_positive hD j).1.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => by
    have hj := ha₀ j
    dsimp only
    positivity) ?_
  intro j
  let n := (D.n j : ℝ)
  let h := n^(-1/3:ℝ)
  let N := n*D.a j/D.cells j
  have hn₀ : 0 < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have hρeq : coarseRadius (D.n j)^2 = h*n^(-(1/15):ℝ) := by
    dsimp only [coarseRadius,h,n]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
    congr 1
    norm_num
  change Real.sqrt N*(3*(C*(D.a j+n^(-6/1000:ℝ))*h)+80*coarseRadius (D.n j)^2) ≤ M*f j
  rw [hρeq,show 3*(C*(D.a j+n^(-6/1000:ℝ))*h)+80*(h*n^(-(1/15):ℝ)) = h*f j by
    dsimp only [f,n]; ring, ← mul_assoc]
  have hj := ha₀ j
  exact mul_le_mul_of_nonneg_right (comb_early_sqrt_count_mul_scale hD j)
    (by dsimp only [f]; positivity)

/-- The normalized error is eventually below the smaller spacing used
in the incoming comparison. -/
theorem eventual_comb_early_incoming_error {D : CombDesign} (hD : D.allowed) {C : ℝ}
    (hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
      let n := (D.n j : ℝ)
      let B := C*(D.a j+n^(-6/1000:ℝ))*n^(-1/3:ℝ)
      3*B+80*coarseRadius (D.n j)^2 ≤ D.spacing j/16 := by
  have hlam : 0 < D.lambda/16 := by have := hD.1; linarith
  filter_upwards [(tendsto_comb_early_normalized_error hD hC).eventually_le_const hlam] with j hj
  intro n B
  let N := n*D.a j/D.cells j
  have ⟨hN,hscale,_,_⟩ := comb_early_cell_scale hD j
  have hscale' := div_le_div_of_nonneg_right hscale (show (0:ℝ) ≤ 16 by norm_num)
  have hb : Real.sqrt N*(3*B+80*coarseRadius (D.n j)^2) ≤ D.lambda/16 := hj
  have hle : Real.sqrt N*(3*B+80*coarseRadius (D.n j)^2) ≤
      Real.sqrt N*(D.spacing j/16) := by
    convert hb.trans hscale' using 1
    ring
  exact le_of_mul_le_mul_left hle (Real.sqrt_pos.2 hN)

#print axioms comb_early_sqrt_count_mul_scale
#print axioms tendsto_comb_early_normalized_error
#print axioms eventual_comb_early_incoming_error

end

end GW.LEANFULLC
