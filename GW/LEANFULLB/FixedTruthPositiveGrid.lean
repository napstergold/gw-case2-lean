import GW.LEANFULLB.FixedTruthDriftScales
import GW.LEANFULLB.FixedTruthFittedAssembly
import GW.LEANFULLB.FixedTruthLocalTail
import GW.LEANFULLB.FixedTruthTrueRate

/-! The penalized-cut comparison rules out large positive errors on the occupied grid. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Design Cell cellMass visitMeasure)
open LEANFULLA (RectangleCounts legalCells cellLaw)
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre
open private fixed_truth_comparison_units from GW.LEANFULLB.FixedTruthFittedScales

private theorem fixed_truth_choose_positive_cut {c K V : ℝ}
    (hc : 0 < c) (hV : 0 ≤ V) :
    ∃ B > (0 : ℝ),
      (V*(Real.sqrt ((1/4)*B)+1/B)+1) - (c/2)*(1/4)*(1-1/4)*B^2 +
        2*(480*(1/4)/B+1) + 2*(144*Real.sqrt (960*K)*Real.sqrt ((1/4)*B)+1) < 0 := by
  let D := 2*V+288*Real.sqrt (960*K)+245
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let B := 1+(32*D)/(3*c)
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  have hdB : D < ((3*c)/32)*B := by
    dsimp only [B]
    rw [mul_add, mul_one, show (3*c/32)*(32*D/(3*c)) = D by field_simp; ring]
    exact lt_add_of_pos_left _ (by positivity)
  have hterm : D*B < (3*c/32)*B^2 :=
    (mul_lt_mul_of_pos_right hdB hB).trans_eq (by ring)
  have hrec : 1/B ≤ B := ((div_le_iff₀ hB).mpr (by simpa using hB₁)).trans hB₁
  have hroot : Real.sqrt ((1/4)*B) ≤ B := calc
    _ ≤ Real.sqrt (B^2) := Real.sqrt_le_sqrt (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((show (1/4 : ℝ) ≤ 1 by norm_num).trans hB₁) hB.le)
    _ = B := Real.sqrt_sq hB.le
  have hr := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 288*Real.sqrt (960*K) by positivity)
  have hv := mul_le_mul_of_nonneg_left (add_le_add hroot hrec) hV
  have hb := mul_le_mul_of_nonneg_left hrec (show (0 : ℝ) ≤ 240 by norm_num)
  have hconstant := mul_le_mul_of_nonneg_left hB₁ (show (0 : ℝ) ≤ 5 by norm_num)
  refine ⟨B,hB,?_⟩
  calc
    _ = V*(Real.sqrt ((1/4)*B)+1/B) + 288*Real.sqrt (960*K)*Real.sqrt ((1/4)*B) +
        240*(1/B)+5*1 - (3*c/32)*B^2 := by ring
    _ ≤ V*(B+B) + 288*Real.sqrt (960*K)*B + 240*B+5*B - (3*c/32)*B^2 :=
      sub_le_sub_right (add_le_add (add_le_add (add_le_add hv hr) hb) hconstant) _
    _ = D*B - (3*c/32)*B^2 := by dsimp only [D]; ring
    _ < 0 := sub_neg.mpr hterm

/-- The actual mixed sample law gives a uniform positive-error bound for
all ordinary CDF maximizers on the inner occupied grid. The cut constant
is selected before the probability tolerance. -/
theorem eventual_fixed_truth_grid_positive_error {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧
        ∀ F ∈ maximizingCDFs row, ∀ x ∈ fixedTruthGrid row, |x-y| ≤ ρ/2 →
          F x-x ≤ B*slowerRate n) := by
  classical
  let m := min y (1-y)/2
  have hm : 0 < m := div_pos (lt_min hy.1 (by linarith only [hy.2])) (by norm_num)
  have hm₀ : m ≤ y/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hm₁ : m ≤ (1-y)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨right,r,hr,c,hc,_,_,hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  obtain ⟨K,hK,hdensity⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 (Ioo_subset_Icc_self hy) hzero
  obtain ⟨V,hV,htrue⟩ := eventual_fixed_truth_true_block_score hμ (Ioo_subset_Icc_self hy) hzero hm
  obtain ⟨B,hB,hnegative⟩ := fixed_truth_choose_positive_cut (K := K) hc hV
  refine ⟨B,hB,?_⟩
  intro ε hε
  obtain ⟨C,hC,hcut⟩ := eventual_fixed_truth_local_cut_score hμ hvisit hy hzero htail hB ε hε
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied, LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]
  have hn₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2
  have hρlim := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/5 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcut,hcounts,hn₂,hρlim.eventually_le_const (lt_min hr hm),
    eventual_fixed_truth_remote_cut_widths B (1/4) C,
    eventual_fixed_truth_half_block_mesh hB (show (0 : ℝ) < 1/4 by norm_num),
    eventual_fixed_truth_near_envelope_scale hK hB (show (0 : ℝ) ≤ 1/4 by norm_num) hC zero_lt_one,
    eventual_fixed_truth_remote_envelope_scale (C := C) hK hB.le (show (0 : ℝ) ≤ 1/4 by norm_num)
      zero_lt_one,
    htrue hB (show (1/4 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_lt_one]
    with n hcut hcounts hn hρlim hwidth hmesh hnear hremote htrue
  change (2 : ℝ) ≤ n at hn
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let h := slowerRate n
  let U := (n : ℝ)*h^2
  let δ := B*h
  let ℓ := (1/4)*δ
  let E := C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
  obtain ⟨hh,_,_⟩ := fixed_truth_comparison_units hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn]
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  have hρlim : ρ ≤ min r m := hρlim
  have hδ : 0 < δ := mul_pos hB hh
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓρ : ℓ ≤ ρ/20 := by simpa only [ℓ,δ, mul_assoc] using hwidth.1
  have hδρ : δ ≤ ρ := by dsimp only [ℓ] at hℓρ; linarith only [hℓρ,hρ]
  have hE : 4*E ≤ ρ/5 := hwidth.2
  have hq : 4*E/ρ ∈ Icc 0 (1/2) :=
    ⟨by dsimp only [E]; positivity, (div_le_iff₀ hρ).mpr (by linarith only [hE,hρ])⟩
  have hwin {x : ℝ} (hx : x ∈ Icc (y-ρ) (y+ρ)) : x ∈ Icc m (1-m) := by
    have hρm := hρlim.trans (min_le_right r m)
    exact ⟨by linarith only [hx.1,hρm,hm₀], by linarith only [hx.2,hρm,hm₁]⟩
  have hwin_r : Icc (y-ρ) (y+ρ) ⊆ Icc (y-r) (y+r) := by
    intro x hx
    have hρr := hρlim.trans (min_le_left r m)
    exact ⟨by linarith only [hx.1,hρr], by linarith only [hx.2,hρr]⟩
  have hunit {x : ℝ} (hx : x ∈ Icc (y-ρ) (y+ρ)) : x ∈ Ioo 0 1 :=
    ⟨hm.trans_le (hwin hx).1, (hwin hx).2.trans_lt (by linarith only [hm])⟩
  have hlegal : ∀ᵐ row ∂mixedSamples μ n, ∀ i, row i ∈ legalCells := by
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    intro i
    have hi := hrow i
    generalize row i = cell at hi ⊢
    rcases cell with t | p | u <;> exact hi
  have hae : LEANG3.Except (mixedSamples μ n) 0
      (fun row => (∀ i, row i ∈ legalCells) ∧
        (∀ F ∈ maximizingCDFs row, ∀ i, 0 < cellMass F (row i))) :=
    LEANG3.Except.of_outer (ae_iff.mp (hlegal.and (mixed_ae_maximizers_positive μ n hμ.1))).le
  refine (hcut.union hae).mono (by rw [add_zero]) ?_
  rintro row ⟨⟨hrect,hshort,hfit⟩,hrow,hpos⟩
  refine ⟨hrect,?_⟩
  intro F hF x hx hxy
  by_contra! hxerr
  obtain ⟨herr,hint,hcut⟩ := hfit F hF
  obtain ⟨a,_,hay,haerr,hscore,hfit,hpartner⟩ := hcut ℓ ⟨x,hx,hxy,hxerr⟩
  change |a-y| < 3*ρ/4 at hay
  change δ < F a-a at haerr
  have ha : a ∈ Icc (y-ρ) (y+ρ) :=
    ⟨by linarith only [(abs_lt.mp hay).1,hρ], by linarith only [(abs_lt.mp hay).2,hρ]⟩
  have hbcut : |a+ℓ-y| ≤ 4*ρ/5 :=
    abs_le.mpr ⟨by linarith only [(abs_lt.mp hay).1,hℓ,hρ],
      by linarith only [(abs_lt.mp hay).2,hℓρ]⟩
  have hb : a+ℓ ∈ Icc (y-ρ) (y+ρ) :=
     ⟨by linarith only [(abs_le.mp hbcut).1,hρ], by linarith only [(abs_le.mp hbcut).2,hρ]⟩
  have hAw : Ico a (a+ℓ) ⊆ Icc (y-ρ) (y+ρ) :=
    fun _ hx => ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩
  have hmid : a+ℓ/2 ∈ Icc (y-ρ) (y+ρ) :=
    ⟨ha.1.trans (by linarith only [hℓ]), (show a+ℓ/2 ≤ a+ℓ by linarith only [hℓ]).trans hb.2⟩
  have hcount := (hcounts row hrow hrect a (a+ℓ/2) (hwin_r ha) (hwin_r hmid)
    (by linarith only [hℓ]) (by rwa [add_sub_cancel_left])).1
  have hd : 0 ≤ δ-ℓ := by dsimp only [ℓ]; linarith only [hδ]
  have hlocal x (hx : x ∈ Ico a (a+ℓ)) : δ-ℓ ≤ F x-x :=
    (sub_le_sub_right haerr.le ℓ).trans (hfit x hx)
  have hcell := hpos F hF
  obtain ⟨ν, _, rfl⟩ := hF.1
  have hν x : (cdf ν) x ∈ Icc 0 1 := ⟨cdf_nonneg ν x,cdf_le_one ν x⟩
  have ht := fixed_truth_local_tail_drift right hℓ hd hν
    (fun _ hx => hunit (hAw hx)) hlocal hcell hcount
  change (∑ i, fixedTruthTailRowChange (cdf ν) (Ico a (a+ℓ)) (row i)) ≤
    -(c/2)*((n : ℝ)*ℓ)*(δ-ℓ) at ht
  have ht' : -(c/2)*((n : ℝ)*ℓ)*(δ-ℓ) = (-(c/2)*(1/4)*(1-1/4)*B^2)*U := by
    dsimp only [ℓ,δ,U]
    ring
  rw [ht'] at ht
  have hVbound := (le_abs_self _).trans
    (htrue hrect hrow hshort (hwin ha).1 (hwin hb).2 hAw)
  obtain ⟨k,hk,hNbound⟩ := fixed_truth_near_middle_score hμ hrect hrow (monotone_cdf ν) hcell
    hK hδ hδρ hℓ.le (by dsimp only [ℓ]; linarith only [hδ]) hq
    (Ioo_subset_Icc_self (hunit ⟨le_rfl,by linarith only [hρ]⟩))
    (Ioo_subset_Icc_self (hunit ⟨by linarith only [hρ],le_rfl⟩)) ha hb
    hshort hfit hpartner hdensity
  have hRbound (upper : Bool) :=
    fixed_truth_remote_cut_score hμ hrect hrow (monotone_cdf ν) (fun x _ => hν x)
      hK hρ (Ioo_subset_Icc_self (hunit ha)) (Ioo_subset_Icc_self (hunit hb))
      (by linarith only [hℓ]) hay.le hbcut (by rw [add_sub_cancel_left]; linarith only [hℓρ,hρ])
      hE herr (fun x hx => hd.trans (hlocal x hx)) hdensity upper
  have hR (upper : Bool) :
      (∑ i, fixedTruthRemoteRowScore (cdf ν) a (a+ℓ) y ρ upper (row i)) ≤
        (144*Real.sqrt (960*K)*Real.sqrt ((1/4)*B)+1)*U := by
    have h := hRbound upper
    dsimp only at h
    rw [add_sub_cancel_left] at h
    exact h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hint (by positivity)) hn₀.le) _).trans hremote)
  have hcomparison := fixed_truth_cut_score_nonneg_bound hscore hVbound ht
    (fun upper => (hNbound upper).trans (hnear k hk)) hR
  change 0 ≤ (V*(Real.sqrt ((1/4)*B)+1/B)+1)*U +
    (-(c/2)*(1/4)*(1-1/4)*B^2)*U +
    2*((480*(1/4)/B+1)*U)+2*((144*Real.sqrt (960*K)*Real.sqrt ((1/4)*B)+1)*U) at hcomparison
  have hU : 0 < U := by dsimp only [U]; positivity
  have hneg := mul_neg_of_neg_of_pos hnegative hU
  linarith only [hcomparison,hneg]

#print axioms eventual_fixed_truth_grid_positive_error

end GW.LEANFULLB
