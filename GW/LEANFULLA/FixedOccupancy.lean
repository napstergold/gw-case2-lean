import GW.LEANFULLA.FixedExteriorGeometry
import GW.LEANFULLB.MarkedLaw

/-! A local retained middle mark can be witnessed in a rectangle
whose partner interval stays a fixed positive distance away. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANG3 (Except)

/-- Under the occupied-cell law, an empty measurable set has the usual
product probability across subjects. -/
private theorem mixed_cell_occupancy {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {S : Set Cell} (hS : MeasurableSet S) {p : ℝ} (hp : p ≤ (cellLaw μ).real S) :
    Except (cellSampleLaw μ n) (ENNReal.ofReal (Real.exp (-(n:ℝ)*p)))
      (fun cells => ∃ i, cells i ∈ S) := by
  let a := cellLaw μ S
  have ha : a ≤ 1 := prob_le_one
  apply Except.of_outer
  have he : {row : CellSample n | ¬ ∃ i, row i ∈ S} = Set.pi univ (fun _ => Sᶜ) := by
    ext row
    simp
  rw [he,cellSampleLaw,Measure.pi_pi]
  simp only [measure_compl hS (measure_ne_top _ _),measure_univ,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  change (1-a)^n ≤ _
  have ha' : 1-a ≤ 1 := tsub_le_self
  have hc : 1-a ≤ ENNReal.ofReal (Real.exp (-p)) := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha'),
      ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,ENNReal.toReal_one]
    exact ENNReal.ofReal_le_ofReal (by change p ≤ a.toReal at hp; linarith [Real.add_one_le_exp (-p)])
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-p))^n := pow_le_pow_left' hc n
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring

/-- A rectangle inside the ordered triangle gives an exponential bound
on the chance that no observed middle cell falls in it. -/
theorem mixed_middle_rectangle_occupancy {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {a u c d m : ℝ} (hau : a ≤ u) (hcd : c ≤ d) (hm : 0 ≤ m)
    (horder : Ioo a u ×ˢ Ioo c d ⊆ orderedTriangle 0 1)
    (hdensity : ∀ p ∈ Ioo a u ×ˢ Ioo c d, m ≤ J p*(p.2-p.1)) (n : ℕ) :
    Except (cellSampleLaw μ n) (ENNReal.ofReal (Real.exp (-(n:ℝ)*(m*(u-a)*(d-c)))))
      (fun cells => ∃ i v w, cells i = .inr (.inl (v,w)) ∧ v ∈ Ioo a u ∧ w ∈ Ioo c d) := by
  classical
  let A := Ioo a u ×ˢ Ioo c d
  let T := orderedTriangle (0:ℝ) 1
  let tag (p : ℝ × ℝ) : Cell := .inr (.inl p)
  let S := tag '' A
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have htag : Measurable tag := measurable_inr.comp measurable_inl
  have htag' : Function.Injective tag := Sum.inr_injective.comp Sum.inl_injective
  have hS : MeasurableSet S := by
    have he : (Sum.inr '' (Sum.inl '' A) : Set Cell) = S := image_image _ _ _
    rw [← he]
    exact hA.inl_image.inr_image
  let P := (volume.restrict T).withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (J p*(p.2-p.1)))
  have hmiddle : P A ≤ cellLaw μ S := by
    rw [cellLaw,withDensity_eq_occupied,LEANFULLB.mixed_marked_law hμ]
    have hP : P.map tag S = P A := by
      rw [Measure.map_apply htag hS,htag'.preimage_image]
    rw [← hP]
    exact (le_add_self).trans (le_self_add (a := _))
  have hright : ENNReal.ofReal (m*(u-a)*(d-c)) ≤ P A := by
    have hvol : (volume : Measure (ℝ × ℝ)) A = ENNReal.ofReal (u-a)*ENNReal.ofReal (d-c) := by
      dsimp only [A]
      rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    calc
      _ = ENNReal.ofReal m * (volume : Measure (ℝ × ℝ)) A := by
        rw [hvol, ENNReal.ofReal_mul (mul_nonneg hm (sub_nonneg.mpr hau)), ENNReal.ofReal_mul hm,mul_assoc]
      _ ≤ P A := by
        change _ ≤ ((volume.restrict T).withDensity _) A
        rw [withDensity_apply _ hA,Measure.restrict_restrict hA,inter_eq_left.mpr horder,
          ← Measure.restrict_apply_univ,← lintegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) hA] with p hp
        exact ENNReal.ofReal_le_ofReal (hdensity p hp)
  have hmass : m*(u-a)*(d-c) ≤ (cellLaw μ).real S := by
    have hh := ENNReal.toReal_mono (measure_ne_top (cellLaw μ) S) (hright.trans hmiddle)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hau)) (sub_nonneg.mpr hcd))] at hh
  refine (mixed_cell_occupancy n hS hmass).mono le_rfl ?_
  rintro cells ⟨i, ⟨⟨v,w⟩,hp,he⟩⟩
  exact ⟨i,v,w,he.symm,hp.1,hp.2⟩

#print axioms mixed_middle_rectangle_occupancy

private theorem mixed_scaled_count_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)*LEANI1.scale n) atTop atTop := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hn)
  filter_upwards [hn.eventually_gt_atTop 1] with n hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hroot : ((n:ℝ)*Real.log n)^(1/3:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := calc
    _ ≤ ((n:ℝ)*n)^(1/3:ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (Real.log_le_self hn₀.le) hn₀.le) (by norm_num)
    _ = _ := by rw [Real.mul_rpow hn₀.le hn₀.le, ← Real.rpow_add hn₀]; norm_num
  change (n:ℝ)^(1/3:ℝ) ≤ (n:ℝ)*(((n:ℝ)*Real.log n)^(1/3:ℝ))⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hn₀ hlog) _)).mpr
  calc
    _ ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

set_option maxHeartbeats 1000000 in
/-- Both intervals next to the evaluation point contain a retained
informative coordinate with probability tending to one. The same fixed
partner interval works for both sides. -/
theorem eventual_mixed_fixed_occupancy {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y δ ε : ℝ} (hy : y ∈ Ioo 0 1) (hdiag : 0 < J (y,y)) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
        (∃ i v w, cells i = .inr (.inl (v,w)) ∧ v ∈ Ioo (y-r*δ) y ∧ y+b ≤ w) ∧
        (∃ i v w, cells i = .inr (.inl (v,w)) ∧ v ∈ Ioo y (y+r*δ) ∧ y+b ≤ w)) := by
  obtain ⟨D,hD,κ,hκ,hyl,hyu,hsq⟩ :=
    mixed_positive_square hμ.2.2.2.2.2.1.continuousOn hy hdiag zero_lt_one
  simp only [one_mul] at hyl hyu hsq
  let c := y+D/2
  let d := y+D
  let m := κ*(D/4)
  have hcd : c ≤ d := by dsimp [c,d]; linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hD' : D/4 < 1 := by linarith only [hy.1,hyu,hD]
  have hcoef : 0 < m*δ*(d-c) := mul_pos (mul_pos hm hδ) (by dsimp [c,d]; linarith)
  have ht := tendsto_neg_atTop_atBot.comp (mixed_scaled_count_tendsto.const_mul_atTop hcoef)
  have he := Real.tendsto_exp_atBot.comp ht
  filter_upwards [LEANI1.eventually_cutoff_geometry (y := D/4) (z := 0) (R := δ)
    (by positivity) hD' (by norm_num : (0:ℝ) < 5/12),
    he.eventually_le_const (half_pos hε)] with n ⟨hb,hbD,_,_,hrδ⟩ he
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  have hr₀ : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)) _)
  have hspan : r*δ < D/4 := by rw [abs_of_pos hδ] at hrδ; linarith
  have hsub : Ioo (y-r*δ) (y+r*δ) ×ˢ Ioo c d ⊆ orderedTriangle 0 1 := by
    rintro ⟨v,w⟩ ⟨hv,hw⟩
    change y-r*δ < v ∧ v < y+r*δ at hv
    change y+D/2 < w ∧ w < y+D at hw
    exact ⟨⟨by linarith [hv.1],by linarith [hv.2]⟩,
      ⟨by linarith [hw.1],by linarith [hw.2]⟩,by linarith [hv.2,hw.1]⟩
  have hdens (p : ℝ × ℝ) (hp : p ∈ Ioo (y-r*δ) (y+r*δ) ×ˢ Ioo c d) :
      m ≤ J p*(p.2-p.1) := by
    have hv : p.1 ∈ Ioo (y-r*δ) (y+r*δ) := hp.1
    have hw : p.2 ∈ Ioo (y+D/2) (y+D) := hp.2
    have hvw := (hsub hp).2.2.le
    have hJ : κ ≤ J p := by
      simpa only [LEANQR.symmetricRow,min_eq_left hvw,max_eq_right hvw,Prod.eta] using
        hsq p.1 p.2 (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)
          (abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩)
    exact mul_le_mul hJ (by linarith [hv.2,hw.1]) (by positivity) (hκ.le.trans hJ)
  have hl : y-r*δ ≤ y := sub_le_self _ (mul_nonneg hr₀ hδ.le)
  have hu : y ≤ y+r*δ := le_add_of_nonneg_right (mul_nonneg hr₀ hδ.le)
  have hleft := mixed_middle_rectangle_occupancy hμ hl hcd hm.le
    (fun p hp => hsub ⟨Ioo_subset_Ioo_right hu hp.1,hp.2⟩)
    (fun p hp => hdens p ⟨Ioo_subset_Ioo_right hu hp.1,hp.2⟩) n
  have hright := mixed_middle_rectangle_occupancy hμ hu hcd hm.le
    (fun p hp => hsub ⟨Ioo_subset_Ioo_left hl hp.1,hp.2⟩)
    (fun p hp => hdens p ⟨Ioo_subset_Ioo_left hl hp.1,hp.2⟩) n
  change Real.exp (-((m*δ*(d-c))*((n:ℝ)*r))) ≤ ε/2 at he
  have hbadL : Real.exp (-(n:ℝ)*(m*(y-(y-r*δ))*(d-c))) ≤ ε/2 := by
    convert he using 2
    ring
  have hbadR : Real.exp (-(n:ℝ)*(m*(y+r*δ-y)*(d-c))) ≤ ε/2 := by
    convert he using 2
    ring
  refine (hleft.union hright).mono ?_ ?_
  · refine (add_le_add (ENNReal.ofReal_le_ofReal hbadL) (ENNReal.ofReal_le_ofReal hbadR)).trans_eq ?_
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]
  · rintro cells ⟨⟨i,v,w,hi,hv,hw⟩,⟨j,v',w',hj,hv',hw'⟩⟩
    change y+D/2 < w ∧ w < y+D at hw
    change y+D/2 < w' ∧ w' < y+D at hw'
    exact ⟨⟨i,v,w,hi,hv,by linarith [hw.1]⟩,⟨j,v',w',hj,hv',by linarith [hw'.1]⟩⟩

#print axioms eventual_mixed_fixed_occupancy

end GW.LEANFULLA
