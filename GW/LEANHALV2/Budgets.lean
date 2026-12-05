import GW.LEANTERM.PreliminaryScale

/-! Pay the three stochastic costs before adding the signed exterior error. -/

open Filter Set
open scoped Topology

namespace GW.LEANHALV2

open LEANJ4A LEANFBALL2

noncomputable section

/-- The upper bound for the discarded count used by both the terminal and
prefix comparisons. -/
def discardedBudget (n Δ b M L : ℝ) : ℝ :=
  13*n*M*Δ*b^2 + 2*Real.sqrt (13*n*M*Δ*b^2*(20*L)) + 5*(20*L)

/-- Choose damping first and then the cubic floor. The discarded-count term
can use Young's inequality since both its mean and its additive logarithmic
error already vanish after normalization at this floor. -/
theorem eventual_comparison_budgets {m C V M : ℝ} (hm : 0 < m)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hM : 0 ≤ M) :
    ∃ ε > 0, ∃ K ≥ (1:ℝ),
      Real.exp (-1/ε) ≤ 1/2 ∧ C*(ε*Real.exp (-1/(16*ε))) ≤ m/16 ∧
      ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
        let L := Real.log ((n:ℝ)+1)
        let b := Δ*Real.log n^(2/5:ℝ)
        let T := (n:ℝ)*Δ^2*L
        2*Real.sqrt (n*(V*Δ*L)*(20*L))+(8/b)*(20*L) ≤ m/8*T ∧
        (2/b)*(12*n*M*halvingMesh n+36*(20*L)) ≤ m/8*T ∧
        discardedBudget n Δ b M L / (ε*Δ) ≤ m/8*T := by
  let ε := min (1/2:ℝ) (m/(16*(C+1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₂ : ε ≤ 1/2 := min_le_left _ _
  have hεC : ε ≤ m/(16*(C+1)) := min_le_right _ _
  have hη : Real.exp (-1/ε) ≤ 1/2 := by
    rw [show -1/ε = -(1/ε) by ring, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have h := (le_div_iff₀ hε).2 (show 1*ε ≤ 1 by linarith)
    linarith only [Real.add_one_le_exp (1/ε), h]
  have hterminal : C*(ε*Real.exp (-1/(16*ε))) ≤ m/16 := by
    have he := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (show (-1:ℝ) ≤ 0 by norm_num) (by positivity : 0 ≤ 16*ε))
    have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ C*ε by positivity)
    have h₂ := (le_div_iff₀ (show 0 < 16*(C+1) by positivity)).mp hεC
    linarith only [show C*(ε*Real.exp (-1/(16*ε))) = (C*ε)*Real.exp (-1/(16*ε)) by ring,
      h₁, h₂, hε]
  obtain ⟨K₀,hK₀,hBern⟩ := preliminary_bernstein_absorbed hV (show 0 < m/8 by positivity)
  let K := max K₀ (max (8*(24*M+1440)/m) (1920/(ε*m)))
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hK₁ : 8*(24*M+1440)/m ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : 1920/(ε*m) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKK : K ≤ K^3 := by
    have hk₀ : 0 ≤ K := by linarith
    nlinarith only [mul_nonneg hk₀ (sub_nonneg.mpr hK),
      mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  refine ⟨ε,hε,K,hK,hη,hterminal,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hsmall := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/5 by norm_num)).comp hLog)
  filter_upwards [eventually_ge_atTop (2:ℕ), hLog.eventually_ge_atTop 1,
    hsmall.eventually_le_const (show 0 < ε*m/(416*(M+1)) by positivity)] with n hn hlog hsm Δ hΔ
  dsimp only
  let L := Real.log ((n:ℝ)+1)
  let L₀ := Real.log (n:ℝ)
  let b := Δ*L₀^(2/5:ℝ)
  let T := (n:ℝ)*Δ^2*L
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL₀ : 1 ≤ L₀ := hlog
  have hlogle : L₀ ≤ L := Real.log_le_log hn₀ (by linarith)
  have hL : 1 ≤ L := hL₀.trans hlogle
  have hLpos : 0 < L := by linarith
  have hΔ₀ : 0 < Δ := (mul_pos (by linarith : 0 < K) (Real.rpow_pos_of_pos hn₀ _)).trans_le hΔ.1
  have hΔb : Δ ≤ b := by
    refine le_mul_of_one_le_right hΔ₀.le ?_
    exact Real.one_le_rpow hL₀ (by norm_num)
  have hb₀ := hΔ₀.trans_le hΔb
  have hT : 0 < T := by dsimp [T]; positivity
  have hcube := cubic_floor_of_fittingFloor (Nat.cast_pos.mp hn₀) (show 0 ≤ K by linarith) hΔ.1
  have hk₀cube : K₀^3 ≤ (n:ℝ)*Δ^3 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ K₀) (le_max_left _ _) _).trans hcube
  change _ ≤ m/8*T ∧ (2/b)*(12*n*M*halvingMesh n+36*(20*L)) ≤ m/8*T ∧
    discardedBudget n Δ b M L / (ε*Δ) ≤ m/8*T
  refine ⟨hBern hn₀ hΔ₀ hLpos hΔb hk₀cube, ?_, ?_⟩
  · have hmesh : (n:ℝ)*halvingMesh n ≤ 1 := by
      calc
        _ = (n:ℝ)^((1:ℝ)+(-4:ℝ)) := by rw [Real.rpow_add hn₀, Real.rpow_one, halvingMesh]
        _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
    have hpart : 12*(n:ℝ)*M*halvingMesh n+36*(20*L) ≤ (12*M+720)*L := by
      have h := mul_le_mul_of_nonneg_left hmesh (show 0 ≤ 12*M by positivity)
      have h' := mul_le_mul_of_nonneg_left hL (show 0 ≤ 12*M by positivity)
      linarith only [h,h',show 12*(n:ℝ)*M*halvingMesh n = (12*M)*((n:ℝ)*halvingMesh n) by ring]
    have hbound : 24*M+1440 ≤ (m/8)*((n:ℝ)*Δ^2*b) := by
      have hk := (div_le_iff₀ hm).mp hK₁
      have hc := mul_le_mul_of_nonneg_left (hKK.trans hcube) hm.le
      have hd := mul_le_mul_of_nonneg_left hΔb (show 0 ≤ m*(n:ℝ)*Δ^2 by positivity)
      nlinarith only [hk,hc,hd]
    calc
      _ ≤ (2/b)*((12*M+720)*L) := mul_le_mul_of_nonneg_left hpart (by positivity)
      _ = (2*((12*M+720)*L))/b := by ring
      _ ≤ _ := (div_le_iff₀ hb₀).mpr (by
        have h := mul_le_mul_of_nonneg_right hbound hLpos.le
        dsimp [T]
        linarith only [h, show 2*((12*M+720)*L) = (24*M+1440)*L by ring,
          show (m/8)*((n:ℝ)*Δ^2*L)*b = (m/8*((n:ℝ)*Δ^2*b))*L by ring])
  · have hs : discardedBudget n Δ b M L ≤ 26*n*M*Δ*b^2 + 120*L := by
      unfold discardedBudget
      have h := FG_GWC4.two_sqrt_le (show 0 ≤ 20*L by positivity)
        (show 0 ≤ 13*(n:ℝ)*M*Δ*b^2 by positivity) (show (0:ℝ) < 1 by norm_num)
      rw [mul_comm (20*L),one_mul,div_one] at h
      linarith only [h]
    have hbpower : b^2 = Δ^2*(L₀*L₀^(-(1/5):ℝ)) := by
      dsimp [b]
      rw [mul_pow, ← Real.rpow_natCast (L₀^(2/5:ℝ)) 2, ← Real.rpow_mul (by linarith : 0 ≤ L₀)]
      congr 1
      nth_rw 2 [← Real.rpow_one L₀]
      rw [← Real.rpow_add (by linarith : 0 < L₀)]
      norm_num
    have hlittle : 26*M*L₀^(-(1/5):ℝ) ≤ ε*m/16 := by
      have hh : L₀^(-(1/5):ℝ) ≤ ε*m/(416*(M+1)) := hsm
      have hw := (le_div_iff₀ (show 0 < 416*(M+1) by positivity)).mp hh
      nlinarith only [hw, Real.rpow_nonneg (show 0 ≤ L₀ by linarith) (-(1/5):ℝ)]
    have hmean : 26*(n:ℝ)*M*Δ*b^2 ≤ (ε*m/16)*((n:ℝ)*Δ^3*L) := by
      rw [hbpower]
      have hh := mul_le_mul_of_nonneg_right hlittle (show 0 ≤ (n:ℝ)*Δ^3*L₀ by positivity)
      have hhh := mul_le_mul_of_nonneg_left hlogle (show 0 ≤ (ε*m/16)*((n:ℝ)*Δ^3) by positivity)
      nlinarith only [hh, hhh]
    have hlogcost : 120*L ≤ (ε*m/16)*((n:ℝ)*Δ^3*L) := by
      have h := (div_le_iff₀ (mul_pos hε hm)).mp hK₂
      have h' := mul_le_mul_of_nonneg_right (hKK.trans hcube) (show 0 ≤ ε*m by positivity)
      have hh : 120 ≤ (ε*m/16)*((n:ℝ)*Δ^3) := by nlinarith only [h,h']
      nlinarith only [mul_le_mul_of_nonneg_right hh hLpos.le]
    apply (div_le_iff₀ (mul_pos hε hΔ₀)).2
    dsimp [T]
    linarith only [hs,hmean,hlogcost, show m/8*((n:ℝ)*Δ^2*L)*(ε*Δ) =
      2*((ε*m/16)*((n:ℝ)*Δ^3*L)) by ring]

#print axioms eventual_comparison_budgets

end
end GW.LEANHALV2
