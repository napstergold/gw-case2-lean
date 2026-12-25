import GW.LEANFULLA.ProfileLevelInformation
import GW.LEANFULLA.FixedPrefix

/-! The oracle's linear level term works uniformly for both exteriors. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANI1 (cutoff eventually_cutoff_geometry)
open LEANG3 (Except)
open LEANG2 (observations sampleScore)
open private scale_pos from GW.LEANJ2.SecondMoment
open private mixed_oracle_level_information_mean mixed_oracle_level_information_mono
  from GW.LEANFULLA.ProfileLevelInformation

/-- Finite subdivision and monotonicity extend the information estimate
from individual prefix endpoints to all cuts in the window. -/
theorem eventual_mixed_oracle_level_information {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y α R ξ ε : ℝ} (hy : y ∈ Ioo 0 1) (hα : 1/3 < α) (hR : 0 < R)
    (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
      ∀ p ∈ Icc (-R) R,
        |mixedOracleLevelInformation y α R n cells p - (2*J (y,y)/3)*(p+R)| ≤ ξ) := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let k := 2*J (y,y)/3
  have hk : 0 ≤ k := by
    have hy' := Ioo_subset_Icc_self hy
    exact div_nonneg (mul_nonneg (by norm_num) (hμ.2.2.2.2.2.2.1 _ ⟨hy',hy',le_rfl⟩))
      (by norm_num)
  have hα₀ : 0 < α := by linarith
  let δ := (ξ/3)/(k+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδk : k*δ ≤ ξ/3 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < k+1)]
    nlinarith only [hξ]
  obtain ⟨m,grid,hm,hlo,hhi,hcover,_,hstep⟩ := LEANJ3.exists_window_mesh hR hδ
  have hg (i : Fin (m+1)) : grid i ∈ Icc (-R) R := by
    constructor
    · rw [← hlo]
      exact hm (Nat.zero_le _)
    · rw [← hhi]
      exact hm (Nat.le_of_lt_succ i.isLt)
  have hmean (i : Fin (m+1)) :
      Tendsto (fun n : ℕ => (n:ℝ)*(∫ c, mixedOracleIncrement y α 0 (-R) (grid i) n c ^ 2 ∂cellLaw μ))
        atTop (𝓝 (k*(grid i+R))) := by
    simpa only [mixedOracleIncrement,mul_pow,integral_const_mul,k,sub_neg_eq_add] using
      tendsto_mixed_retained_oracle_second hμ hy hα (hg i).1 0
  have hf : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (m+1),
      |(n:ℝ)*(∫ c, mixedOracleIncrement y α 0 (-R) (grid i) n c ^ 2 ∂cellLaw μ) -
        k*(grid i+R)| ≤ ξ/3 := by
    simpa only [Finset.mem_univ, true_implies] using
      (Finset.univ : Finset (Fin (m+1))).eventually_all.mpr (fun i _ =>
        ((Metric.tendsto_nhds.mp (hmean i)) (ξ/3) (by positivity)).mono
          (fun n hn => (by simpa only [Real.dist_eq] using hn.le)))
  filter_upwards [hf, eventually_cutoff_geometry (z := 0) (R := R) hy.1 hy.2 hα₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    eventual_mixed_oracle_level_information_centered hμ hy hα hR.le
      (show 0 < ξ/3 by positivity) hε]
    with n hmean' ⟨hb,hy₀,hy₁,_,hRb⟩ hn hcenter
  refine hcenter.mono le_rfl (fun cells hc p hp => ?_)
  have hr := (scale_pos hn).le
  have hends (i : Fin (m+1)) :
      |mixedOracleLevelInformation y α R n cells (grid i) - k*(grid i+R)| ≤ 2*(ξ/3) := by
    have h := hc (grid i) (hg i)
    rw [mixed_oracle_level_information_mean hr hb hy₀ hy₁] at h
    calc
      _ ≤ _ := abs_sub_le _ ((n:ℝ)*(∫ c, mixedOracleIncrement y α 0 (-R) (grid i) n c ^ 2
        ∂cellLaw μ)) _
      _ ≤ _ := by linarith only [h,hmean' i]
  obtain ⟨i,hi⟩ := hcover p hp
  have hm' := mixed_oracle_level_information_mono (y := y) hr hb hRb cells
  have hl := hm' (hg i.castSucc) hp hi.1
  have hu := hm' hp (hg i.succ) hi.2
  have hwidth := (hstep i).2
  have hwl : k*(p-grid i) ≤ k*δ := mul_le_mul_of_nonneg_left (by linarith [hi.2]) hk
  have hwu : k*(grid (i.val+1)-p) ≤ k*δ := mul_le_mul_of_nonneg_left (by linarith [hi.1]) hk
  have hlow := (abs_le.mp (hends i.castSucc)).1
  have hhigh := (abs_le.mp (hends i.succ)).2
  change mixedOracleLevelInformation y α R n cells (grid i) ≤ _ at hl
  change _ ≤ mixedOracleLevelInformation y α R n cells (grid (i.val+1)) at hu
  change -(2*(ξ/3)) ≤ mixedOracleLevelInformation y α R n cells (grid i) - k*(grid i+R) at hlow
  change mixedOracleLevelInformation y α R n cells (grid (i.val+1)) - k*(grid (i.val+1)+R)
    ≤ 2*(ξ/3) at hhigh
  exact abs_le.mpr ⟨by dsimp only [k] at *; linarith only [hl,hlow,hwl,hδk],
    by dsimp only [k] at *; linarith only [hu,hhigh,hwu,hδk]⟩

/-- The reciprocal expansion and the information estimate give the
linear level shift relative to the same zero-level oracle on the full band. -/
theorem eventual_mixed_oracle_uniform_level_shift {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y α R K ξ ε : ℝ} (hy : y ∈ Ioo 0 1) (hα : 1/3 < α) (hR : 0 < R)
    (hK : 0 ≤ K) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
      ∀ p ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ K →
        |mixedOracleWindow y α z R n cells p -
          (mixedOracleWindow y α 0 R n cells p - z*(2*J (y,y)/3)*(p+R))| ≤ ξ) := by
  let k := 2*J (y,y)/3
  let δ := (ξ/2)/(K+1)
  let C := |k| * (2*R)+δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδK : K*δ ≤ ξ/2 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < K+1)]
    nlinarith only [hξ]
  have hα₀ : 0 < α := by linarith
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcoef : Tendsto (fun n : ℕ => (2*LEANI1.scale n*K^2/cutoff α n)*C) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hα₀).comp hlog).const_mul (2*K^2*C)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hN] with n hn
    dsimp only [Function.comp_apply,cutoff]
    rw [Real.rpow_neg (Real.log_pos hn).le]
    field_simp [(scale_pos hn).ne', (Real.rpow_pos_of_pos (Real.log_pos hn) α).ne']
    ring
  filter_upwards [hN, eventually_cutoff_geometry (z := K) (R := R) hy.1 hy.2 hα₀,
    hcoef.eventually_le_const (half_pos hξ),
    eventual_mixed_oracle_level_information hμ hy hα hR hδ hε]
    with n hn ⟨hb,hy₀,hy₁,hKb,_⟩ hcoef' hinfo
  have hr := (scale_pos hn).le
  have hsmall : LEANI1.scale n*K ≤ cutoff α n/2 := by
    change |y+LEANI1.scale n*K-y| ≤ cutoff α n/2 at hKb
    simpa only [add_sub_cancel_left,abs_mul,abs_of_nonneg hr,abs_of_nonneg hK] using hKb
  refine hinfo.mono le_rfl (fun cells hc p hp z hz => ?_)
  let A := mixedOracleLevelInformation y α R n cells p
  let U := mixedOracleWindow y α z R n cells p
  let V := mixedOracleWindow y α 0 R n cells p
  have hp₀ : 0 ≤ p+R := by linarith only [hp.1]
  have hp₁ : p+R ≤ 2*R := by linarith only [hp.2]
  have hA : A ≤ C := by
    calc
      _ ≤ |A-k*(p+R)| + |k*(p+R)| := by
        have h := abs_add_le (A-k*(p+R)) (k*(p+R))
        rw [sub_add_cancel] at h
        exact (le_abs_self A).trans h
      _ ≤ C := by
        rw [abs_mul,abs_of_nonneg hp₀]
        dsimp only [C]
        exact (add_le_add (hc p hp) (mul_le_mul_of_nonneg_left hp₁ (abs_nonneg k))).trans_eq (add_comm _ _)
  have hu : |U-V+z*A| ≤ ξ/2 :=
    (mixed_oracle_window_level_error hr hb hy₀ hy₁ hz hsmall cells).trans
      ((mul_le_mul_of_nonneg_left hA (by positivity)).trans hcoef')
  have hv : |z*(k*(p+R)-A)| ≤ ξ/2 := by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul hz (hc p hp) (abs_nonneg _) hK).trans hδK
  change |U-(V-z*k*(p+R))| ≤ ξ
  rw [show U-(V-z*k*(p+R)) = (U-V+z*A) + z*(k*(p+R)-A) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (add_halves ξ))

#print axioms eventual_mixed_oracle_level_information
#print axioms eventual_mixed_oracle_uniform_level_shift

end GW.LEANFULLA
