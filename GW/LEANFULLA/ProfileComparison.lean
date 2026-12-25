import GW.LEANFULLA.ProfileExterior
import GW.LEANFULLA.ProfileMargin
import GW.LEANFULLA.OracleMargin

/-! The mixed preliminary lower comparison for every true-pinned fit. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 LEANJ4A LEANJ4C LEANHALV2
open LEANANCH (fitScale)
open LEANG3 (Except)
open private mixed_density_caps from GW.LEANFULLB.MixedBand

set_option maxHeartbeats 900000 in
/-- On the common rectangle and oracle event, each true-pinned CDF maximum
on the weighted and pointwise fitting balls has the strict lower comparison
in Lemma S7, uniformly over the preliminary halving lattice. -/
theorem mixed_pinned_preliminary_lower_comparison {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1)
    (hpos : 0 < J (y₀,y₀)) {R : ℝ} (hR : 0 < R) :
    let μ := transformDesign η hH hI
    ∃ D > 0, D ≤ R ∧ 0 < y₀-4*D ∧ y₀+4*D < 1 ∧ ∀ r > 0, ∀ B ≥ (0:ℝ), ∃ K ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop,
      Except (cellSampleLaw μ n)
        (ENNReal.ofReal (4/((n:ℝ)+1)^11) + ENNReal.ofReal (12/((n:ℝ)+1)^4))
        (fun cells =>
          (∀ i, cells i ∈ legalCells) →
          ∀ F, IsCDF F → F y₀ = y₀ →
          (∀ G, IsCDF G → G y₀ = y₀ → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
          weightedError μ F ≤ preliminaryRadius B n →
          ∀ row : LEANG1.Sample n, reduce ∘ row = cells →
          ∀ y, |y-y₀| ≤ D → y ∈ halvingGrid n →
            (∀ t, |t-y| ≤ D → |F t-t| ≤ coarseRadius n) →
          ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2^k →
            (∀ t, |t-y| ≤ halvingBuffer r n → |F t-t| ≤ coarseRadius n / 2^k) →
              y-(coarseRadius n / 2^k)/4 < F y) := by
  let μ := transformDesign η hH hI
  obtain ⟨G,hdG,hG,heq,_,_,_⟩ := mixed_smooth_extension hd
  have hposG : 0 < G (y₀,y₀) := by
    rw [heq (show (y₀,y₀) ∈ closedTriangle 0 1 from
      ⟨Ioo_subset_Icc_self hy₀,Ioo_subset_Icc_self hy₀,le_rfl⟩)]
    exact hpos
  have hbase := occupied_base_of_mixed_design hm hH hI hdG
  have hμ := mixed_smooth_for_halving hm hH hI hdG
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hdG
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨D₀,hD₀,κ,hκ,hlo,hhi,hsquare⟩ :=
    mixed_positive_square hdG.2.2.1.continuousOn hy₀ hposG (by norm_num : (0:ℝ) < 8)
  obtain ⟨D₁,hD₁,m,hm₀,K₀,hK₀,horacle⟩ := mixed_oracle_margin_eventually hμ hy₀ hposG
  let D := min (min D₀ D₁) R
  have hD : 0 < D := lt_min (lt_min hD₀ hD₁) hR
  have hDle₀ : D ≤ D₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hDle₁ : D ≤ D₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hDsmall : D ≤ 1 := by linarith
  have hreg x v (hx : |x-y₀| ≤ 4*D) (hv : |v-y₀| ≤ 4*D) :
      κ ≤ LEANQR.symmetricRow G x v := hsquare x v (by linarith) (by linarith)
  obtain ⟨M,hM,hs₀,hs₁,hJM⟩ := mixed_density_caps hμ
  let Λ : ℝ := 1/3
  let C := Real.exp (25/16)*((D^2)⁻¹*(39*M+240)+((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960))
  have hC : 0 ≤ C := by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    dsimp [C,Λ]
    positivity
  obtain ⟨ε₀,hε₀,K₁,hK₁,hη₀,hεC₀,hnum⟩ :=
    eventual_comparison_budgets (show 0 < m/4 by positivity) hC (show (0:ℝ) ≤ 0 by norm_num) hM
  let ε := ε₀/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hη : Real.exp (-1/(4*ε)) ≤ 1/2 := by
    simpa only [show 4*ε = ε₀ by dsimp [ε]; ring] using hη₀
  have hεC : C*(ε*Real.exp (-1/(16*ε))) ≤ m/16 := by
    have hεle : ε ≤ ε₀ := by dsimp [ε]; linarith
    have he : Real.exp (-1/(16*ε)) ≤ Real.exp (-1/(16*ε₀)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hεle he (Real.exp_pos _).le hε₀.le) hC).trans
      (hεC₀.trans (by linarith))
  let K := max K₀ K₁
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hkfloor (n : ℕ) {k : ℝ} (hk : k ≤ K) : fittingFloor k n ≤ fittingFloor K n :=
    mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨D,hD,min_le_right _ _,by linarith,by linarith,fun r hr B hB => ⟨K,hK,?_⟩⟩
  have hext := mixed_pinned_fitted_exterior_eventually hm hH hI hdG hD hκ hr hB
    (show 0 < m/8 by positivity) (by linarith) (by linarith) hreg
  have hcut := eventual_preliminary_cutoff (q := D) (D := D) (M := M) (K := K)
    (α := 2/5) (by norm_num) (by norm_num) hD hD hM (show (0:ℝ) < 1 by norm_num) hK
  have hcsmall := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [horacle,hnum,hext,hcut,LEANHALV2.eventual_preliminary_band_geometry hr hD hDsmall,
    eventually_gt_atTop (0:ℕ), hcsmall.eventually_le_const (show 0 < D/4 by positivity)] with
    n horacle hnum hext hcut hgeom hn hsmall
  refine horacle.mono le_rfl ?_
  rintro cells ⟨hrect,horacle⟩ hlegal F hF hpin hmax henergy row hrow y hy hygrid hcoarse k hk hlocal
  let Δ := coarseRadius n / 2^k
  let b := Δ*Real.log n^(2/5:ℝ)
  let d := halvingBuffer r n
  have hΔmax : Δ ≤ coarseRadius n :=
    div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))
  have hΔall : Δ ∈ Icc (fittingFloor K n) (coarseRadius n) := ⟨hk,hΔmax⟩
  obtain ⟨hΔ,_,_,_,_,hlog,_⟩ := hcut.2 Δ hΔall
  obtain ⟨hb,hbd,hdD,hbuf,_,_⟩ := hgeom Δ ⟨hΔ,hΔmax⟩
  have hfloor : fitScale n ≤ Δ := by
    have h := (hkfloor n hK).trans hk
    convert h using 1; simp [fittingFloor,fitScale,neg_div]
  have hcubic : 1 ≤ (n:ℝ)*Δ^3 :=
    (one_le_pow₀ hK).trans (cubic_floor_of_fittingFloor hn (by linarith) hk)
  have hy' := abs_le.mp hy
  have hyOracle : y ∈ Icc (y₀-D₁) (y₀+D₁) := ⟨by linarith,by linarith⟩
  have hqΔ : 4*Δ ≤ D := by linarith [hΔmax.trans hsmall]
  have hF' : PinnedRowFit row y₀ F := by
    refine pinnedRowFit_of_cdf hy₀ hF hpin ?_
    simpa only [hrow] using hmax
  have hshort₀ := (hnum Δ ⟨(hkfloor n (le_max_right _ _)).trans hk,hΔmax⟩).2.2
  have hshort :
      discardedBudget n Δ b M (Real.log ((n:ℝ)+1))/(ε*Δ) ≤
        m/8*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)) := by
    change discardedBudget n Δ b M (Real.log ((n:ℝ)+1))/(ε₀*Δ) ≤
      (m/4)/8*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)) at hshort₀
    calc
      _ = 4 * (discardedBudget n Δ b M (Real.log ((n:ℝ)+1))/(ε₀*Δ)) := by
        rw [show ε*Δ = (ε₀*Δ)/4 by dsimp [ε]; ring, div_div_eq_mul_div]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := by linarith only [hshort₀]
  have hor := horacle row hrow y hyOracle hygrid k ((hkfloor n (le_max_left _ _)).trans hk)
  have hfit := hext y hy cells hlegal hrect F hF hpin hmax henergy row hrow Δ ⟨hfloor,hΔmax⟩ hlocal hcoarse
  have hb' : 32*Δ ≤ b := hb
  refine mixed_pinned_preliminary_lower_on_rectangles hG hbase hrow hF' hΔ
    (show 10*Δ ≤ b by linarith only [hb',hΔ])
    (d := d) hbd hdD hDsmall hD ⟨by linarith,by linarith⟩ (by linarith) (by linarith)
    (by linarith) (by linarith) hlocal hcoarse (by linarith) hε hcut.1 hlog hcubic
    hM hs₀ hs₁ hJM hrect hm₀ hη hεC hshort ?_ hfit
  intro c hc
  exact (mul_le_mul_of_nonneg_right (show 3*m/4 ≤ m by linarith)
    (mul_nonneg (by positivity) (zero_le_one.trans hcut.1))).trans (hor c hc)

#print axioms mixed_pinned_preliminary_lower_comparison

end GW.LEANFULLA
