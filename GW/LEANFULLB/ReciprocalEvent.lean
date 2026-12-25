import GW.LEANFULLB.MarkedPartner
import GW.LEANFULLB.RowReciprocal
import GW.LEANFULLB.WindowVisitCounts
import GW.LEANFULLB.LowerBudgetScales

/-! Use the marked rectangle event to bound the full reciprocal budget. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (originalDesign orderedTriangle)
open LEANFULLA (legalCells RectangleCounts cellLaw tailDensity taggedCell)
open LEANFBALL (weightedError)
open LEANJ4A (preliminaryRadius)
open private countingSample from GW.LEANANN.Localized
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering
open private mixed_density_caps from GW.LEANFULLB.MixedBand

/-- The fixed tolerance pays a constant times the score scale. The
remaining reciprocal cost can take any fixed fraction of that scale. -/
theorem eventual_mixed_reciprocal_budget {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {ε d C : ℝ} (hε : 0 < ε) (hd : 0 < d) (hC : 0 < C) :
    ∃ A > 0, ∀ (B : ℝ) {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let h := ε*cubeRate n
      let L := Real.log n
      let b := h*L^(1/4 : ℝ)
      let H := (n : ℝ)*h^3*L
      ∀ {row : Rows Cell n}, (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ {a l r η : ℝ}, 0 ≤ l → l ≤ r → r ≤ 1 → 0 ≤ η → η ≤ 1 → 4*(η*h) ≤ b →
        Ioc (a-2*h) (a+2*h) ⊆ Icc (l+2*d) (r-2*d) →
        (∑ i, retainedCellWeight a h b 1 (row i)^2) ≤ C*n*h*L →
      ∀ {F : ℝ → ℝ}, IsCDF F → weightedError μ F ≤ preliminaryRadius B n →
        (∀ t ∈ Icc l r, |F t-t| ≤ η*h) →
        (∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0) →
        (∑ i, retainedReciprocalError a h b F (row i)) ≤ (A*η+δ)*H := by
  let K := (1/2)/(d/2)^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    obtain ⟨_, _, _, _, _, _, _, hfirst, hlast, hmiddle, _⟩ := hμ
    rw [cellBase_split, hfirst, hmiddle, hlast]
    rfl
  obtain ⟨M, hM, hm₀, hm₁, hmJ⟩ := mixed_density_caps hμ
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  obtain ⟨D, hD, hpartner⟩ := mixed_empirical_partner_energy hμ hbase hM hm₀ hm₁ hmJ
  refine ⟨2*C+K*(72*M), by positivity, fun B δ hδ => ?_⟩
  have hnTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hscale := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp hnTop).const_mul ε
  rw [mul_zero] at hscale
  have hremote := (tendsto_window_weighted_error_ratio hε B).const_mul (2*K*D)
  have hdisc := (tendsto_window_rectangle_error_ratio hε (show 0 ≤ 480*M by positivity) 100).const_mul (44*K)
  simp only [mul_zero] at hremote hdisc
  filter_upwards [eventually_ge_atTop (2 : ℕ), hscale.eventually_le_const (show 0 < min 1 (d/4) by positivity),
    (Real.tendsto_log_atTop.comp hnTop).eventually_ge_atTop 1,
    hremote.eventually_le_const (half_pos hδ), hdisc.eventually_le_const (half_pos hδ)]
    with n hn hhsmall hL hrem hdis
  let h := ε*cubeRate n
  let L := Real.log n
  let b := h*L^(1/4 : ℝ)
  let H := (n : ℝ)*h^3*L
  let u := 20*Real.log ((n : ℝ)+1)
  let R := 2*Real.sqrt (n*((3*M)*(4*h))*u) + 5*u
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hH : 0 < H := by dsimp only [H]; positivity
  have hh₁ : h ≤ 1 := hhsmall.trans (min_le_left _ _)
  have hrem' : (2*K*D)*((n : ℝ)*h^2*preliminaryRadius B n) ≤ (δ/2)*H := by
    change (2*K*D)*(((n : ℝ)*h^2*preliminaryRadius B n)/H) ≤ δ/2 at hrem
    rw [← mul_div_assoc, div_le_iff₀ hH] at hrem
    exact hrem
  have hdis' : 22*K*h*R ≤ (δ/2)*H := by
    change (44*K)*(h*(Real.sqrt ((480*M)*((n : ℝ)*h*L))+100*L)/H) ≤ δ/2 at hdis
    rw [← mul_div_assoc, div_le_iff₀ hH] at hdis
    refine (mul_le_mul_of_nonneg_left (window_rectangle_radius_le hn hh.le hM)
      (by positivity : 0 ≤ 22*K*h)).trans ?_
    linarith only [hdis]
  dsimp only
  intro row hrow hrect a l r η hl hlr hr hη hη₁ hcut hwindow hinv F hF hweighted hfit hoff
  let W := Ioc (a-2*h) (a+2*h)
  let z := taggedCell ∘ row
  let V := ∑ i, (W.indicator (fun _ => (1 : ℝ)) (z i).2.1 + W.indicator (fun _ => 1) (z i).2.2)
  let P (anchor partner : ℝ × ℝ → ℝ) := ∫ v in Ioc (0 : ℝ) 1, |F v-v|
      ∂windowPartnerMeasure (countingSample z) anchor partner (a-2*h) (a+2*h)
  let E := η*h
  have hE : 0 ≤ E := mul_nonneg hη hh.le
  have hE₁ : E ≤ 1 := (mul_le_of_le_one_left hh.le hη₁).trans hh₁
  have hEd : 4*E ≤ d := by
    change 4*(η*h) ≤ d
    have hsmall : h ≤ d/4 := hhsmall.trans (min_le_right _ _)
    linarith only [mul_le_of_le_one_left hh.le hη₁, hsmall]
  have hab : a-2*h ≤ a+2*h := by linarith
  have htime (t : ℝ) (ht : t ∈ W) : t ∈ Icc (0 : ℝ) 1 := by
    have Ht := hwindow ht
    exact ⟨by linarith [Ht.1], by linarith [Ht.2]⟩
  have hhi : a+2*h ≤ 1 := (htime _ ⟨by linarith, le_rfl⟩).2
  have hlo : 0 ≤ a-2*h := by
    by_contra! hbad
    have hsep : 0 ≤ a := (htime a ⟨by linarith, by linarith⟩).1
    have hmid : (a-2*h)/2 ∈ W := ⟨by linarith, by linarith⟩
    linarith [(htime _ hmid).1]
  have hV := mixed_window_visit_counts hbase hM hm₀ hm₁ hmJ hrow hrect
    ⟨hlo, hab.trans hhi⟩ ⟨hlo.trans hab, hhi⟩ hab
  dsimp only at hV
  rw [show a+2*h-(a-2*h) = 4*h by ring] at hV
  have hV' : V ≤ (72*M)*n*h + 6*R := by dsimp only [V, R, z, u, W]; linarith only [hV]
  have hP := hpartner hh hlo hhi hrect hF
  dsimp only at hP
  rw [show a+2*h-(a-2*h) = 4*h by ring] at hP
  have hP' : P Prod.fst Prod.snd + P Prod.snd Prod.fst ≤ 2*(n*(D*h*weightedError μ F))+16*R := by
    dsimp only [P, R, z, u]
    linarith only [hP.1, hP.2]
  have hR : 0 ≤ R := by
    have hu : 0 ≤ u := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    dsimp only [R]; positivity
  have hVR : E*V + P Prod.fst Prod.snd + P Prod.snd Prod.fst ≤
      E*((72*M)*n*h) + 2*(n*(D*h*preliminaryRadius B n)) + 22*R := by
    have hV₁ := mul_le_mul_of_nonneg_left hV' hE
    have hV₂ := mul_le_mul_of_nonneg_right hE₁ (show 0 ≤ 6*R by positivity)
    have hP₁ := mul_le_mul_of_nonneg_left hweighted (show 0 ≤ (n : ℝ)*(D*h) by positivity)
    nlinarith only [hV₁, hV₂, hP₁, hP']
  have hc := row_reciprocal_cost hh.le hE hd hEd hcut hl hr hlr (validCDF_of_isCDF hF).1
    hfit hwindow hoff hrow
  dsimp only at hc
  rw [show (h/2)/(d/2)^2 = K*h by dsimp only [K]; ring] at hc
  change _ ≤ (2*h*E)*(∑ i, retainedCellWeight a h b 1 (row i)^2) +
    (K*h)*(E*V + P Prod.fst Prod.snd + P Prod.snd Prod.fst) at hc
  have hlocal : (2*h*E)*(C*n*h*L) = (2*C*η)*H := by dsimp only [E, H]; ring
  have hfirst : (K*h)*(E*((72*M)*n*h)) ≤ (K*(72*M)*η)*H := by
    have hs : (K*h)*(E*((72*M)*n*h)) = (K*(72*M)*η)*((n : ℝ)*h^3) := by dsimp only [E]; ring
    rw [hs]
    have hnonneg : 0 ≤ (K*(72*M)*η)*((n : ℝ)*h^3) := by positivity
    simpa only [H, mul_assoc] using le_mul_of_one_le_right hnonneg hL
  refine hc.trans ((add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity))
    (mul_le_mul_of_nonneg_left hVR (by positivity))).trans ?_)
  rw [hlocal]
  change _ ≤ ((2*C + K*(72*M))*η+δ)*H
  calc
    _ = (2*C*η)*H + ((K*h)*(E*((72*M)*n*h)) +
          ((2*K*D)*((n : ℝ)*h^2*preliminaryRadius B n) + 22*K*h*R)) := by ring
    _ ≤ (2*C*η)*H + ((K*(72*M)*η)*H + ((δ/2)*H + (δ/2)*H)) :=
      add_le_add_left (add_le_add hfirst (add_le_add hrem' hdis')) _
    _ = _ := by ring

#print axioms eventual_mixed_reciprocal_budget

end GW.LEANFULLB
