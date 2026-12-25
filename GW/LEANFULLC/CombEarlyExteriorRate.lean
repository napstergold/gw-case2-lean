import GW.LEANFULLC.CombEarlyExteriorScale

/-! The two error terms in the conditional exterior estimate vanish
along the construction sizes. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GW.LEANFULLC

noncomputable section

def combEarlyExteriorError (D : CombDesign) (η : ℝ) (j : ℕ) : ℝ≥0∞ :=
  let K := D.cells j
  let N := (D.n j:ℝ)*D.a j/K
  let s := D.spacing j
  let H := combEarlyHorizon D j
  let B := combEarlyCellDistance D j
  let δ := η*K*Real.sqrt N
  ENNReal.ofReal ((B:ℝ)*K*(3456000*(H:ℝ))/δ^2) +
    (K:ℝ≥0∞)*8*ENNReal.ofReal (60*Real.exp (-((H:ℝ)*(s/16/4)^2/3600)))

theorem tendsto_comb_early_exterior_error {D : CombDesign} (hD : D.allowed)
    {η : ℝ} (hη : 0 < η) : Tendsto (combEarlyExteriorError D η) atTop (𝓝 0) := by
  let c := (3/4 / (4*D.lambda)^(2/3:ℝ))
  let p (j : ℕ) := (D.n j:ℝ)^(-(3/20:ℝ))
  let x (j : ℕ) := (D.n j:ℝ)^(1/20:ℝ)
  let A := 442368000/(η^2*c)
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam : 0 < D.lambda := by linarith only [hD.1]
  have hc : 0 < c := by dsimp [c]; positivity
  have hnmono : StrictMono D.n := strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hnmono.tendsto_atTop
  have hx : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp hn
  have hp : Tendsto p atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/20)).comp hn
  have htail : Tendsto (fun j => x j ^ (20:ℝ) * Real.exp (-(1/230400:ℝ)*x j)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 20 (1/230400) (by norm_num)).comp hx
  have hsum : Tendsto
      (fun j => A*p j+480*(x j ^ (20:ℝ)*Real.exp (-(1/230400:ℝ)*x j))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hp.const_mul A).add (htail.const_mul 480)
  have hu : Tendsto (fun j => ENNReal.ofReal
      (A*p j+480*(x j ^ (20:ℝ)*Real.exp (-(1/230400:ℝ)*x j)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le _) ?_
  intro j
  let n := (D.n j:ℝ)
  let K := (D.cells j:ℝ)
  let N := n*D.a j/K
  let s := D.spacing j
  let H := (combEarlyHorizon D j : ℝ)
  let B := (combEarlyCellDistance D j : ℝ)
  let M := (combEarlyRankMultiplier D j : ℝ)
  have hn₀ : 0 < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have hK : 0 < K := Nat.cast_pos.2 (by have := (comb_cells_rounded hD j).1; omega)
  obtain ⟨_,_,hH,hKn,hKl,hM,hE⟩ := comb_early_exterior_scale hD j
  change 8*H ≤ B*N at hH
  change M ≤ 2*x j at hM
  change c*n^(1/4:ℝ) ≤ K at hKl
  have hB : B = 16*M := by simp [B,M,combEarlyCellDistance]
  have hH' : H ≤ 2*M*N := by rw [hB] at hH; linarith only [hH]
  have hnum : B*K*(3456000*H) ≤ B*K*(3456000*(2*M*N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH' (by norm_num)) (by dsimp [B,K]; positivity)
  have hpoly : (x j)^2 = n^(1/10:ℝ) := by
    change (n^(1/20:ℝ))^2 = _
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hratio : (x j)^2 ≤ p j*n^(1/4:ℝ) := by
    rw [hpoly]
    change _ ≤ n^(-(3/20:ℝ))*n^(1/4:ℝ)
    rw [← Real.rpow_add hn₀]
    norm_num
  have hvar : B*K*(3456000*H)/(η*K*Real.sqrt N)^2 ≤ A*p j := by
    calc
      _ ≤ B*K*(3456000*(2*M*N))/(η*K*Real.sqrt N)^2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (110592000/η^2)*(M^2/K) := by
        rw [hB,mul_pow,mul_pow,Real.sq_sqrt hN.le]
        field_simp [hK.ne',hη.ne',hN.ne']
        ring
      _ ≤ (110592000/η^2)*(4*(p j)/c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ hK).2
        calc
          M^2 ≤ (2*x j)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
          _ = 4*(x j)^2 := by ring
          _ ≤ 4*(p j*n^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = (4*p j/c)*(c*n^(1/4:ℝ)) := by field_simp [hc.ne']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hKl (by dsimp [p]; positivity)
      _ = A*p j := by dsimp only [A]; ring
  have hxn : (x j)^(20:ℝ) = n := by
    change (n^(1/20:ℝ))^(20:ℝ) = _
    rw [← Real.rpow_mul hn₀.le]
    norm_num
  have hexp : Real.exp (-(H*(s/16/4)^2/3600)) ≤ Real.exp (-(1/230400:ℝ)*x j) :=
    Real.exp_le_exp.2 (by change x j/230400 ≤ H*(s/16/4)^2/3600 at hE; linarith only [hE])
  have hlate : K*8*(60*Real.exp (-(H*(s/16/4)^2/3600))) ≤
      480*(x j^(20:ℝ)*Real.exp (-(1/230400:ℝ)*x j)) := by
    rw [hxn]
    have h := mul_le_mul hKn hexp (Real.exp_nonneg _) hn₀.le
    linarith only [h]
  change ENNReal.ofReal (B*K*(3456000*H)/(η*K*Real.sqrt N)^2) +
    (D.cells j:ℝ≥0∞)*8*ENNReal.ofReal (60*Real.exp (-(H*(s/16/4)^2/3600))) ≤ _
  rw [← ENNReal.ofReal_natCast (D.cells j),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add hvar hlate)

#print axioms tendsto_comb_early_exterior_error

end

end GW.LEANFULLC
