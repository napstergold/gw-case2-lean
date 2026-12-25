import GW.LEANFULLA.RetainedGrowing

/-! The mixed oracle has the same leading information as its pair term. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (orderedTriangle)
open LEANI1 (cutoff eventually_cutoff_geometry)
open private information_split pairWeight outer_bound weight_bound from GW.LEANJ1.Drift
open private isCompact_closedTriangle from GW.LEANFULLA.Marginals
open private mixed_density_caps from GW.LEANFULLB.MixedBand

/-- With the same adjacent-pair density, the two information expressions
differ by bounded tail terms on a strip about the interior target. -/
private theorem mixed_information_sub_pair_bound {J K : ℝ × ℝ → ℝ} {s₀ s₁ : ℝ → ℝ}
    {M B y b w t : ℝ} (hK : Measurable K) (hKM : ∀ p, |K p| ≤ M)
    (hK₀ : ∀ p, 0 ≤ K p) (hKJ : EqOn K J (closedTriangle 0 1))
    (h₀ : |s₀ t| ≤ B) (h₁ : |s₁ t| ≤ B) (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    (hw : |w-y| ≤ b/2) (ht : |t-y| ≤ b/2) :
    |mixedOracleInformation s₀ s₁ J y b w t - LEANJ1.information K y b w t| ≤
      2*(B+M)/y + 2*(B+M)/(1-y) := by
  have ht' := abs_le.mp ht
  have hw' := abs_le.mp hw
  have hR : ∀ d ∈ uIcc b (1-y), (t,y+d) ∈ closedTriangle 0 1 := by
    rw [uIcc_of_le hy₁]
    intro d hd
    change t ∈ Icc 0 1 ∧ y+d ∈ Icc 0 1 ∧ t ≤ y+d
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hd.1],by linarith [hd.2]⟩,by linarith [hd.1]⟩
  have hL : ∀ d ∈ uIcc b y, (y-d,t) ∈ closedTriangle 0 1 := by
    rw [uIcc_of_le hy₀]
    intro d hd
    change y-d ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧ y-d ≤ t
    exact ⟨⟨by linarith [hd.2],by linarith [hd.1]⟩,⟨by linarith,by linarith⟩,by linarith [hd.1]⟩
  have hpairR : (∫ d in b..1-y, (Real.toNNReal (K (t,y+d)) : ℝ)/(d+(y-w))) =
      ∫ d in b..1-y, J (t,y+d)/(d+(y-w)) := by
    apply intervalIntegral.integral_congr
    intro d hd
    simp only []
    rw [Real.coe_toNNReal _ (hK₀ _), hKJ (hR d hd)]
  have hpairL : (∫ d in b..y, (Real.toNNReal (K (y-d,t)) : ℝ)/(d+(w-y))) =
      ∫ d in b..y, J (y-d,t)/(d+(w-y)) := by
    apply intervalIntegral.integral_congr
    intro d hd
    simp only []
    rw [Real.coe_toNNReal _ (hK₀ _), hKJ (hL d hd)]
  rw [mixed_oracle_information_charts hb hy₀ hy₁ ht,
    information_split hK (fun p _ => hKM p) hb hy₀ hy₁ hw ht, hpairR, hpairL]
  let m₀ := ∫ v in Ioo (0:ℝ) 1, pairWeight K (t,v)
  let m₁ := ∫ v in Ioo (0:ℝ) 1, pairWeight K (v,t)
  have hm₀ : |m₀| ≤ M := outer_bound (fun v => weight_bound (fun p _ => hKM p) (t,v))
  have hm₁ : |m₁| ≤ M := outer_bound (fun v => weight_bound (fun p _ => hKM p) (v,t))
  have bound {d x v A : ℝ} (hd : 0 < d) (hx : d/2 ≤ x) (hv : |v| ≤ A) :
      |v/x| ≤ 2*A/d := by
    have hx' : 0 < x := (half_pos hd).trans_le hx
    rw [abs_div, abs_of_pos hx', show 2*A/d = A/(d/2) by ring]
    exact (div_le_div_of_nonneg_right hv hx'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hv) (half_pos hd) hx)
  have hw₀ : y/2 ≤ w := by linarith only [hw'.1,hy₀]
  have hw₁ : (1-y)/2 ≤ 1-w := by linarith only [hw'.2,hy₁]
  have hy : 0 < y := hb.trans_le hy₀
  have hy' : 0 < 1-y := hb.trans_le hy₁
  rw [show ∀ a c d e f g : ℝ, a+c+f+g-(d+e+f+g) = (a+c)-(d+e) by intros; ring]
  change |(s₀ t/w+s₁ t/(1-w))-(1/w*m₀+1/(1-w)*m₁)| ≤ _
  rw [show 1/w*m₀ = m₀/w by ring, show 1/(1-w)*m₁ = m₁/(1-w) by ring]
  calc
    _ ≤ |s₀ t/w+s₁ t/(1-w)| + |m₀/w+m₁/(1-w)| := abs_sub _ _
    _ ≤ (2*B/y+2*B/(1-y))+(2*M/y+2*M/(1-y)) := add_le_add
      ((abs_add_le _ _).trans (add_le_add (bound hy hw₀ h₀) (bound hy' hw₁ h₁)))
      ((abs_add_le _ _).trans (add_le_add (bound hy hw₀ hm₀) (bound hy' hw₁ hm₁)))
    _ = _ := by ring

/-- The information in the mixed oracle, divided by the log sample size,
converges uniformly to its diagonal coefficient on the indicated strip. -/
theorem uniform_mixed_oracle_information_on_strip {μ : LEANMIX.Design}
    {J : ℝ × ℝ → ℝ} {s₀ s₁ : ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y α : ℝ} (hy : y ∈ Ioo 0 1) (hα : 0 < α)
    (width : ℕ → ℝ) (hwidth : Tendsto width atTop (𝓝 0))
    (hratio : Tendsto (fun n => width n / cutoff α n) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ w t : ℝ,
      |w-y| ≤ width n → |t-y| ≤ width n →
      |mixedOracleInformation s₀ s₁ J y (cutoff α n) w t / Real.log n - 2*J (y,y)/3| ≤ ε := by
  have hJ := hμ.2.2.2.2.2.1
  have hJ₀ := hμ.2.2.2.2.2.2.1
  obtain ⟨G,hG,hGJ⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  obtain ⟨M,hM⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hJ.continuousOn
  have hyT : (y,y) ∈ closedTriangle 0 1 := ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy,le_rfl⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ hyT)
  let K (p : ℝ × ℝ) := min (max (G p) 0) M
  have hK₀ (p : ℝ × ℝ) : 0 ≤ K p := le_min (le_max_right _ _) hM₀
  have hKM (p : ℝ × ℝ) : |K p| ≤ M := by rw [abs_of_nonneg (hK₀ p)]; exact min_le_right _ _
  have hKJ : EqOn K J (closedTriangle 0 1) := by
    intro p hp
    dsimp [K]
    rw [hGJ hp,max_eq_left (hJ₀ p hp)]
    exact min_eq_left ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM p hp))
  have hKc : Continuous K := (hG.continuous.max continuous_const).min continuous_const
  obtain ⟨B,_,hB₀,hB₁,_⟩ := mixed_density_caps hμ
  let C := 2*(B+M)/y + 2*(B+M)/(1-y)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : Tendsto (fun n : ℕ => C/Real.log n) atTop (𝓝 0) := hlog.const_div_atTop C
  intro ε hε
  have hε₂ : 0 < ε/2 := half_pos hε
  filter_upwards [LEANK1.uniform_information_on_strip hKc.measurable hKM hKc.continuousAt
    (hK₀ (y,y)) hy.1 hy.2 hα width hwidth hratio (ε/2) hε₂,
    eventually_cutoff_geometry (z := 0) (R := 0) hy.1 hy.2 hα,
    hratio.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    hlog.eventually_gt_atTop 0, hsmall.eventually_le_const hε₂]
    with n hinfo ⟨hb,hy₀,hy₁,_,_⟩ hstrip hlog hsmall w t hw ht
  have hw' : |w-y| ≤ cutoff α n/2 := hw.trans (by
    have hh := (div_le_iff₀ hb).mp hstrip
    linarith)
  have ht' : |t-y| ≤ cutoff α n/2 := ht.trans (by
    have hh := (div_le_iff₀ hb).mp hstrip
    linarith)
  have htU : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [(abs_le.mp ht').1],by linarith [(abs_le.mp ht').2]⟩
  have hB₀' : |s₀ t| ≤ B := by
    rw [abs_of_nonneg (hμ.2.2.2.1 t (Ioo_subset_Icc_self htU))]
    exact hB₀ t htU
  have hB₁' : |s₁ t| ≤ B := by
    rw [abs_of_nonneg (hμ.2.2.2.2.1 t (Ioo_subset_Icc_self htU))]
    exact hB₁ t htU
  have hdiff := mixed_information_sub_pair_bound hKc.measurable hKM hK₀ hKJ hB₀' hB₁'
    hb hy₀ hy₁ hw' ht'
  have hL : 0 < Real.log n := hlog
  have hdiff' := (div_le_div_of_nonneg_right hdiff hL.le).trans hsmall
  rw [← abs_of_pos hL, ← abs_div, sub_div] at hdiff'
  have hi := hinfo w t hw ht
  rw [hKJ hyT] at hi
  have hadd := (abs_add_le
    (mixedOracleInformation s₀ s₁ J y (cutoff α n) w t / Real.log n -
      LEANJ1.information K y (cutoff α n) w t / Real.log n)
    (LEANJ1.information K y (cutoff α n) w t / Real.log n - 2*J (y,y)/3)).trans
    (add_le_add hdiff' hi)
  rwa [sub_add_sub_cancel, add_halves] at hadd

#print axioms uniform_mixed_oracle_information_on_strip

end GW.LEANFULLA
