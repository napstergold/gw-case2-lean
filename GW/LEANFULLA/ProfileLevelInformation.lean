import GW.LEANFULLA.ProfileUniformExterior

/-! The observed information for the level shift of the retained oracle. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open LEANG3 (Except)
open private scale_pos from GW.LEANJ2.SecondMoment
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

/-- With the retained mark attached to the visit in the parent window,
restricting the prefix only changes its indicator. -/
private theorem mixed_oracle_level_information_eq_prefix {y α R : ℝ} {n : ℕ}
    (hr : 0 ≤ LEANI1.scale n) (hb : 0 < cutoff α n)
    (hR : LEANI1.scale n*|R| < cutoff α n/2) (cells : CellSample n) {p : ℝ} (hp : p ≤ R) :
    let W := Ioc (y+LEANI1.scale n*(-R)) (y+LEANI1.scale n*R)
    mixedOracleLevelInformation y α R n cells p =
      ∑ i, if mixedRetainedCoordinate y (cutoff α n) W (cells i) ≤ y+LEANI1.scale n*p
        then (mixedOracleIncrement y α 0 (-R) R n (cells i))^2 else 0 := by
  classical
  dsimp only
  let W := Ioc (y+LEANI1.scale n*(-R)) (y+LEANI1.scale n*R)
  let S := Ioc (y+LEANI1.scale n*(-R)) (y+LEANI1.scale n*p)
  have hW : W ⊆ Iio (y+cutoff α n) := fun t ht => ht.2.trans_lt (by
    have hu := mul_le_mul_of_nonneg_left (le_abs_self R) hr
    linarith only [hu,hR,hb])
  have hS : S ⊆ W := fun t ht =>
    ⟨ht.1,ht.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hp hr) _)⟩
  unfold mixedOracleLevelInformation
  apply Finset.sum_congr rfl
  intro i _
  let u := mixedRetainedCoordinate y (cutoff α n) W (cells i)
  let g := mixedMovingOracle y (cutoff α n) W (fun _ => y+LEANI1.scale n*0) (cells i)
  change (LEANI1.scale n*mixedMovingOracle y (cutoff α n) S (fun _ => y+LEANI1.scale n*0) (cells i))^2 =
    if u ≤ y+LEANI1.scale n*p then (LEANI1.scale n*g)^2 else 0
  rw [mixed_retained_subinterval_restrict hW hS]
  change (LEANI1.scale n*S.indicator (fun _ => g) u)^2 = _
  by_cases h : u ≤ y+LEANI1.scale n*p
  · rw [if_pos h]
    by_cases hl : y+LEANI1.scale n*(-R) < u
    · rw [indicator_of_mem (show u ∈ S from ⟨hl,h⟩)]
    · have hg : g = 0 := by
        change mixedMovingOracle y (cutoff α n) W _ _ = 0
        rw [mixed_retained_subinterval_restrict hW (Subset.rfl : W ⊆ W),
          indicator_of_not_mem (show u ∉ W from fun hu => hl hu.1)]
      rw [indicator_of_not_mem (show u ∉ S from fun hu => hl hu.1),hg]
  · rw [if_neg h,indicator_of_not_mem (show u ∉ S from fun hu => h hu.2),mul_zero,zero_pow (by decide)]

private theorem mixed_oracle_level_information_mono {y α R : ℝ} {n : ℕ}
    (hr : 0 ≤ LEANI1.scale n) (hb : 0 < cutoff α n) (hR : LEANI1.scale n*|R| < cutoff α n/2)
    (cells : CellSample n) :
    MonotoneOn (mixedOracleLevelInformation y α R n cells) (Icc (-R) R) := by
  classical
  intro p hp q hq hpq
  rw [mixed_oracle_level_information_eq_prefix hr hb hR cells hp.2,
    mixed_oracle_level_information_eq_prefix hr hb hR cells hq.2]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ (h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left hpq hr) _)))
  · exact sq_nonneg _
  · rfl

private theorem mixed_oracle_level_information_mean {μ : Design}
    [IsProbabilityMeasure (cellLaw μ)] {y α R p : ℝ} {n : ℕ}
    (hr : 0 ≤ LEANI1.scale n) (hb : 0 < cutoff α n)
    (hy₀ : cutoff α n ≤ y) (hy₁ : cutoff α n ≤ 1-y) :
    (∫ cells, mixedOracleLevelInformation y α R n cells p ∂cellSampleLaw μ n) =
      (n:ℝ)*(∫ c, mixedOracleIncrement y α 0 (-R) p n c ^ 2 ∂cellLaw μ) := by
  let Y := mixedOracleIncrement y α 0 (-R) p n
  have hY := measurable_mixedOracleIncrement y α 0 (-R) p n
  have hB c : |Y c| ≤ 2*LEANI1.scale n/cutoff α n :=
    abs_mixedOracleIncrement_le hr hb hy₀ hy₁ (by simpa only [mul_zero,add_zero,sub_self,abs_zero] using (half_pos hb).le) _ _ c
  unfold mixedOracleLevelInformation
  change (∫ cells, ∑ i : Fin n, Y (cells i)^2 ∂cellSampleLaw μ n) = _
  have hInt (i : Fin n) : Integrable (fun cells : CellSample n => Y (cells i)^2) (cellSampleLaw μ n) :=
    integrable_of_abs_le ((hY.comp (measurable_pi_apply i)).pow_const 2)
      (ae_of_all _ (fun cells => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB (cells i)) 2))
  rw [integral_finset_sum _ (fun i _ => hInt i)]
  have hi (i : Fin n) :
      (∫ cells : CellSample n, Y (cells i)^2 ∂cellSampleLaw μ n) = ∫ c, Y c^2 ∂cellLaw μ := by
    rw [← (cell_sample_iid μ n).2 i,
      integral_map (measurable_pi_apply i).aemeasurable (hY.pow_const 2).aestronglyMeasurable]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,Y]

/-- The squared prefix weights give a uniform bound on the fluctuations
of the observed information about its expectation. -/
theorem eventual_mixed_oracle_level_information_centered {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y α R ξ ε : ℝ} (hy : y ∈ Ioo 0 1) (hα : 1/3 < α) (hR : 0 ≤ R)
    (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
      ∀ p ∈ Icc (-R) R,
        |mixedOracleLevelInformation y α R n cells p -
          ∫ ws, mixedOracleLevelInformation y α R n ws p ∂cellSampleLaw μ n| ≤ ξ) := by
  classical
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let K := |2*J (y,y)/3|+1
  let B (n : ℕ) := 2*LEANI1.scale n/cutoff α n
  let C := K*(2*R)
  have hα₀ : 0 < α := by linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have heq := ((tendsto_rpow_neg_atTop hα₀).comp hlog).const_mul 2
    rw [mul_zero] at heq
    refine heq.congr' ?_
    filter_upwards [hN] with n hn
    have hr := scale_pos hn
    have hL := Real.log_pos hn
    dsimp only [B, Function.comp_apply, cutoff]
    rw [Real.rpow_neg hL.le]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hL α).ne']
    ring
  have hlim : Tendsto (fun n => 96*(B n^6*C+(B n^2*C)^2)) atTop (𝓝 0) := by
    simpa using (((hBlim.pow 6).mul_const C).add (((hBlim.pow 2).mul_const C).pow 2)).const_mul 96
  filter_upwards [hN, eventually_cutoff_geometry (z := 0) (R := R) hy.1 hy.2 hα₀,
    eventually_mixed_oracle_subinterval_moments hμ hy hα hR 0,
    hlim.eventually_le_const (show 0 < ε*ξ^4 by positivity)]
    with n hn ⟨hb,hy₀,hy₁,_,hRg⟩ hmom hlim
  let W := Ioc (y+LEANI1.scale n*(-R)) (y+LEANI1.scale n*R)
  let T := mixedRetainedCoordinate y (cutoff α n) W
  let A := mixedOracleIncrement y α 0 (-R) R n
  let Y (c : Cell) := A c^2
  have hr := (scale_pos hn).le
  have hB₀ : 0 ≤ B n := by dsimp only [B]; positivity
  have hA c : |A c| ≤ B n :=
    abs_mixedOracleIncrement_le hr hb hy₀ hy₁ (by simpa only [mul_zero,add_zero,sub_self,abs_zero] using (half_pos hb).le) _ _ c
  have hY c : |Y c| ≤ B n^2 := by
    rw [abs_of_nonneg (sq_nonneg (A c))]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA c) 2
  obtain ⟨V,hV,hdom,hmean⟩ := mixed_sample_centered_marked_prefix_fourth μ n
    (measurable_mixedRetainedCoordinate measurableSet_Ioc y (cutoff α n))
    ((measurable_mixedOracleIncrement y α 0 (-R) R n).pow_const 2)
    (sq_nonneg (B n)) hY
  have hcoord cells (p : ℝ) (hp : p ≤ R) :
      |mixedOracleLevelInformation y α R n cells p -
        ∫ ws, mixedOracleLevelInformation y α R n ws p ∂cellSampleLaw μ n| ≤ V cells := by
    simp_rw [mixed_oracle_level_information_eq_prefix hr hb hRg _ hp]
    exact hdom cells (y+LEANI1.scale n*p)
  have hM₂ : (n:ℝ)*(∫ c, A c^2 ∂cellLaw μ) ≤ C := by
    have h := (hmom (-R) R le_rfl (by linarith) le_rfl).1
    simpa only [A,C,K,sub_neg_eq_add,two_mul] using h
  have hmoment (k : ℕ) :
      (n:ℝ)*(∫ c, A c^(k+2) ∂cellLaw μ) ≤ B n^k*C := by
    have hAmeas := measurable_mixedOracleIncrement y α 0 (-R) R n
    have hI (j : ℕ) : Integrable (fun c => A c^j) (cellLaw μ) :=
      integrable_of_abs_le (hAmeas.pow_const j) (ae_of_all _ fun c => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA c) j)
    have hbound : (∫ c, A c^(k+2) ∂cellLaw μ) ≤
        B n^k*(∫ c, A c^2 ∂cellLaw μ) := by
      rw [← integral_const_mul]
      refine integral_mono (hI _) ((hI 2).const_mul _) (fun c => ?_)
      rw [pow_add]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hA c) k
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by rwa [abs_pow])) (sq_nonneg _)
    calc
      _ ≤ (n:ℝ)*(B n^k*(∫ c, A c^2 ∂cellLaw μ)) :=
        mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)
      _ = B n^k*((n:ℝ)*(∫ c, A c^2 ∂cellLaw μ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM₂ (pow_nonneg hB₀ _)
  have h₂ : (n:ℝ)*(∫ c, Y c^2 ∂cellLaw μ) ≤ B n^2*C := by
    simpa only [Y,← pow_mul,Nat.reduceMul] using hmoment 2
  have h₄ : (n:ℝ)*(∫ c, Y c^4 ∂cellLaw μ) ≤ B n^6*C := by
    simpa only [Y,← pow_mul,Nat.reduceMul] using hmoment 6
  have h₂₀ : 0 ≤ (n:ℝ)*(∫ c, Y c^2 ∂cellLaw μ) :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hmean' : (∫⁻ c, ENNReal.ofReal (V c^4) ∂cellSampleLaw μ n) ≤ ENNReal.ofReal (ε*ξ^4) :=
    hmean.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (add_le_add h₄ (pow_le_pow_left₀ h₂₀ h₂ 2)) (by norm_num)).trans hlim))
  have hbad := exterior_envelope_small (hV.pow_const 4) hmean' (pow_pos hξ 4)
  refine hbad.mono ?_ (fun cells hc p hp => ?_)
  · rw [← ENNReal.ofReal_div_of_pos (pow_pos hξ 4), mul_div_cancel_right₀ _ (pow_pos hξ 4).ne']
  · exact (hcoord cells p hp.2).trans
      (le_of_not_gt (fun hh => (not_lt_of_ge hc)
        (pow_lt_pow_left₀ hh hξ.le (by decide))))

#print axioms eventual_mixed_oracle_level_information_centered

end GW.LEANFULLA
