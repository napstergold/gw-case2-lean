import GW.LEANFULLA.ExteriorGrowingEvent
import GW.LEANFULLA.ExteriorGrowingShort
import GW.LEANFULLA.ExteriorWindowGeometry
import GW.LEANFULLA.RetainedFitting
import GW.LEANUNIF.Scales

/-! The exterior and discarded terms are small together on the actual
growing window, under the mixed design assumptions of the paper. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A
open LEANG3 (Except)
open LEANG1 (orderedTriangle)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private ordered_subset_closed from GW.LEANFULLA.Marginals
open private clock_tendsto from GW.LEANUNIF.Scales

private theorem short_growing_rate {M τ a : ℝ} :
    Tendsto (fun n : ℕ => 32*(n:ℝ)*M*LEANI1.scale n*(LEANI1.cutoff (5/12) n)^2/(τ*a))
      atTop (𝓝 0) := by
  have hclock := clock_tendsto
  have hlim := ((tendsto_inv_atTop_zero.comp hclock).pow 2).const_mul (32*M/(τ*a))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  let t := LEANUNIF.clock n
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  have hn₀ : (1:ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hn₀
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  obtain ⟨hlog,hb,_,_⟩ := LEANUNIF.fitting_radii_on_clock hn 0 0
  change t^12 = Real.log n at hlog
  change b = r*t^5 at hb
  have hnorm : (n:ℝ)*r^3*Real.log n = 1 := LEANG4.cube_root_normalization (by linarith) hL
  rw [← hlog] at hnorm
  have hscale : (n:ℝ)*r*(b^2) = t⁻¹^2 := by
    calc
      _ = ((n:ℝ)*r^3*t^12)/t^2 := by rw [hb]; field_simp; ring
      _ = _ := by rw [hnorm,inv_pow,one_div]
  change (32*M/(τ*a))*t⁻¹^2 = 32*(n:ℝ)*M*r*b^2/(τ*a)
  rw [← hscale]
  ring

set_option maxHeartbeats 1200000 in
/-- At the actual comparison endpoints, the two prefix errors use an
arbitrarily small quadratic allowance, simultaneously for all ordinary
maximizing CDFs. The same event retains both fitting bounds. -/
theorem eventual_mixed_exterior_and_short {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) :
    let μ := transformDesign η hH hI
    ∃ D > 0, 0 < y-D ∧ y+D < 1 ∧
      ∀ ε > 0, ∃ B ≥ (0:ℝ), ∃ BLoc ≥ (1:ℝ), ∀ {a z τ : ℝ}, 1 ≤ a → 0 < τ →
        ∀ᶠ n : ℕ in atTop,
          let r := LEANI1.scale n
          let h := LEANFULLB.cubeRate n
          let b := LEANI1.cutoff (5/12) n
          let C := 2*BLoc+2
          let l := y+r*a
          let u := y+C*h
          let P := (u-l)/r
          let w (t : ℝ) := (y+r*z+t)/2
          Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun s =>
            (∀ i, s i ∈ legalCells) ∧
              ∀ F ∈ maximizingFits reducedLikelihood s,
                weightedError μ F ≤ preliminaryRadius B n ∧
                LeanHalv.fitsOn F y D (BLoc*h) ∧
                ∀ p ∈ Icc a P, |r*retainedExteriorCorrection s y b l (l+r*p) F w| +
                  mixedShortPrefix s l (l+r*p) y b < τ*p^2) := by
  let μ := transformDesign η hH hI
  obtain ⟨G,hdG,hG,heq,K,hK,hreg⟩ := mixed_smooth_extension hd
  have hyJ : (y,y) ∈ closedTriangle 0 1 :=
    ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy,le_rfl⟩
  have hdiagG : 0 < G (y,y) := (heq hyJ).symm ▸ hdiag
  have hμ := mixed_smooth_for_halving hm hH hI hdG
  have hbase := occupied_base_of_mixed_design hm hH hI hdG
  obtain ⟨_, hprob⟩ := mixed_cellLaw_instances hm hH hI hdG
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨M,hM,_,_,hcap⟩ := mixed_density_caps hμ
  have hG₀ p (hp : p ∈ orderedTriangle 0 1) : 0 ≤ G p :=
    hdG.2.2.2.2.2.1 p (ordered_subset_closed hp)
  have hGM p (hp : p ∈ orderedTriangle 0 1) : |G p| ≤ M := by
    rw [abs_of_nonneg (hG₀ p hp)]
    exact hcap p hp
  obtain ⟨hmass₀,hmassTop⟩ := mixed_adjacent_pair_mass hdG.2.2.1.continuousOn hy hdiagG
  obtain ⟨D,hD,hD₀,hD₁,hfit⟩ := eventual_mixed_retained_fitting hm hH hI hdG hy hdiagG
  have hL : 0 < y-D := by linarith only [hD₀,hD]
  have hR : y+D < 1 := by linarith only [hD₁,hD]
  refine ⟨D,hD,hL,hR,?_⟩
  intro ε hε
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨B,hB,BLoc,hBLoc,θ,hθ,hfit⟩ := hfit (ε/3) hε₃
  refine ⟨B,hB,BLoc,hBLoc,?_⟩
  intro a z τ ha hτ
  let C := 2*BLoc+2
  let A := C+|z|+BLoc
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hτ₄ : 0 < τ/4 := by positivity
  obtain ⟨δ,hδ,hExterior⟩ := mixed_retained_exterior_growing hμ hG hbase hmass₀ hmassTop
    hD hL hR hK hM hB (zero_lt_one.trans_le hBLoc) hA hC hG₀ hGM hreg
  have hδ' := hδ.const_mul (4/((τ/4)*a))
  simp only [mul_zero] at hδ'
  have hs := short_growing_rate (M := M) (τ := τ/4) (a := a)
  filter_upwards [eventual_mixed_exterior_window_geometry (z := z) hD hL hR ha hBLoc, hfit,
    hθ.eventually_le_const hτ₄, hδ'.eventually_le_const hε₃, hs.eventually_le_const hε₃]
    with n hgeom hfit hθ' hδ'' hs'
  let r := LEANI1.scale n
  let L := Real.log n
  let h := r*L^(1/3 : ℝ)
  let b := LEANI1.cutoff (5/12) n
  let l := y+r*a
  let u := y+C*h
  let P := C*L^(1/3 : ℝ)-a
  let w (t : ℝ) := (y+r*z+t)/2
  obtain ⟨hn,hP,hu,hl,hu',hr,hh,hb,hbD,hbuf,hmb,hmD,hCb,hlb,_,hw⟩ := hgeom
  have hEnd : (u-l)/r = P := by
    apply (div_eq_iff hr.ne').mpr
    linarith only [show l+r*P=u from hu, mul_comm r P]
  have hL₀ : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hW : preliminaryRadius B n = B*r*L^(1/2 : ℝ) := by
    change B*LEANFULLB.cubeRate n*L^(1/6 : ℝ) = _
    rw [← hh, ← mul_assoc B r, mul_assoc (B*r), ← Real.rpow_add hL₀]
    norm_num
  have hlocal (t : ℝ) (ht : t ∈ Icc l (l+r*P)) :=
    hw t (show t ∈ Icc l u by rwa [hu] at ht)
  have hE := hExterior hn ha hP hτ₄ (θ := τ/4) hl
    (show l+r*P ≤ 1 by rw [hu]; exact hu') hbD hbuf hmb hmD hCb (fun t ht => (hlocal t ht).1)
  have hS := mixed_short_prefix_growing hμ hM hcap n ha
    ((zero_le_one.trans ha).trans hP) hr hb.le hlb.le hτ₄
  have hE' : 4*δ n/((τ/4)*a) ≤ ε/3 := by
    calc
      _ = (4/((τ/4)*a))*δ n := by ring
      _ ≤ _ := hδ''
  have hbudget :
      ENNReal.ofReal (ε/3) + ENNReal.ofReal (4*δ n/((τ/4)*a)) +
        ENNReal.ofReal (32*(n:ℝ)*M*r*b^2/((τ/4)*a)) ≤ ENNReal.ofReal ε := by
    refine (add_le_add (add_le_add_left (ENNReal.ofReal_le_ofReal hE') _)
      (ENNReal.ofReal_le_ofReal hs')).trans_eq ?_
    rw [← ENNReal.ofReal_add hε₃.le hε₃.le,
      ← ENNReal.ofReal_add (add_nonneg hε₃.le hε₃.le) hε₃.le]
    congr 1
    ring
  refine ((hfit.union hE).union hS).mono hbudget ?_
  rintro s ⟨⟨⟨hs,_,hf⟩,he⟩,hshort⟩
  refine ⟨hs,fun F hF => ?_⟩
  obtain ⟨hEfit,hloc,hTilt⟩ := hf F hF
  refine ⟨hEfit,hloc,?_⟩
  intro p hp
  have hp' : p ∈ Icc a P := by
    change p ∈ Icc a ((y+C*LEANFULLB.cubeRate n-l)/r) at hp
    rwa [← hh, show y+C*h = u from rfl, hEnd] at hp
  have hExt := he F w hs (mixed_isCDF_iff.mp hF.1)
    (fun v hv => by
      have hh' := abs_le.mp hv
      have hv' : v ∈ Icc (y-D) (y+D) := ⟨by linarith only [hh'.1],by linarith only [hh'.2]⟩
      simpa only [hh] using hloc v hv')
    (fun t ht => (hlocal t ht).2) (hEfit.trans_eq hW) (hTilt.trans hθ') p hp'
  have hShort := hshort hs p hp'
  have hp₁ : 1 ≤ p := ha.trans hp'.1
  have hsq : p ≤ p^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hp₁) (sub_nonneg.mpr hp₁)]
  have htsq := mul_le_mul_of_nonneg_left hsq hτ₄.le
  have htsq' : 0 ≤ τ*p^2 := by positivity
  change |r*retainedExteriorCorrection s y b l (l+r*p) F w| +
    mixedShortPrefix s l (l+r*p) y b < τ*p^2
  linarith only [hExt,hShort,htsq,htsq']

#print axioms eventual_mixed_exterior_and_short

end GW.LEANFULLA
