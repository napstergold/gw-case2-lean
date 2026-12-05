import GW.LEANUNIF.Exterior
import GW.LEANUNIF.Scales

/-! Uniform exterior and short-count estimate on the concrete clipped
prefixes of the compact marked sample. -/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANPEEL2 LEANFBALL FG_GWC4 LEANQR

noncomputable section

private theorem eligibleCounts_enlarge {Q : Measure Observation} {n : ℕ} {s : Sample n}
    {U V : ℝ} (hUV : U ≤ V) (h : EligibleCounts Q s U) :
    EligibleCounts Q s V := by
  intro upper X Y hX hY
  exact (h upper X Y hX hY).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hUV (by positivity))) (by norm_num))
    (mul_le_mul_of_nonneg_left hUV (by norm_num)))

/-- Uniform score and short-count bound at all real cuts on the same row.
The fitting event supplies the two balls and the centered signed annulus.
The compact i.i.d. law supplies every finite parent event. -/
theorem eventual_uniform_exterior
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D A B BLoc : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hJ₀ : ∀ p ∈ closedTriangle, 0 ≤ J p) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hBloc : 0 ≤ BLoc)
    (l P : ℕ → ℝ) (w : ℕ → ℝ → ℝ)
    (hgeom : ∀ᶠ n in atTop,
      let r := LEANI1.scale n
      let a := A*(r*clock n^4)
      0 ≤ P n ∧ y-a ≤ l n ∧ l n+r*P n ≤ y+a ∧
      Monotone (w n) ∧ (∀ z, |w n z-y| ≤ a))
    (τ : ℕ → ℝ) {β : ℕ → ℝ≥0∞}
    (hfit : ∀ᶠ n in atTop,
      let r := LEANI1.scale n
      let d := r*clock n^24
      LEANG3.Except (sampleLaw μ id n) (β n) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B BLoc n F ∧
          |LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d /
              (r*Real.log n)| ≤ τ n)) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        let t := clock n
        let r := LEANI1.scale n
        let b := LEANI1.cutoff (5/12) n
        let Q := Nat.clog 2 ⌈max (P n) 1⌉₊ + 1
        let ξ := (Real.sqrt t)⁻¹
        LEANG3.Except (sampleLaw μ id n)
          ((ENNReal.ofReal (12 / ((n : ℝ)+1)^4) +
            (2*Q : ℕ) * ENNReal.ofReal (Real.exp (-t^3)) +
            ENNReal.ofReal ((Q : ℝ)*(4*n*K*r*b^2)/ξ)) + β n)
          (fun row =>
            (∀ i j, (row i).1.val j ≠ l n ∧ (row i).1.val j ≠ l n+r*P n) ∧
            ∀ F ∈ fits row, ∀ p : ℝ, 0 ≤ p → p ≤ P n →
              |r*exteriorCorrection row F (w n) (Ioc (l n) (l n+r*p)) y b| +
                (∑ i, shortRow (Ico (l n) (l n+r*P n)) (Ioo (y-b) (y+b))
                  (l n+r*p) (row i)) ≤
                δ n*(p+Real.sqrt p+1)+τ n*p+ξ*max 1 (2*p)) := by
  obtain ⟨δ, hδ, hbudget⟩ := normalized_exterior_budgets_vanish
    (B := BLoc) (C := B) (A := A) (M := K) (K := K) (U₀ := 40)
    (H := Real.sqrt (4*K)) (N₀ := 3) (D := D) hBloc hB hA hK.le hK.le
    (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨δ,hδ,?_⟩
  have hsub : orderedTriangle 0 1 ⊆ closedTriangle := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 8*K ≤ (n : ℝ)^3 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max 1 (8*K))]
      with n hn
    exact ((le_max_right _ _).trans hn).trans (by
      have ho := (le_max_left (1 : ℝ) (8*K)).trans hn
      nlinarith only [ho,mul_nonneg (sub_nonneg.mpr ho) (sq_nonneg (n : ℝ)),
        mul_nonneg (sub_nonneg.mpr ho) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hclock := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hbudget, eventual_exterior_band_depths hD, hgeom, hfit, hlarge,
    hclock.eventually_ge_atTop (max 1 (8*(A+BLoc))), eventually_gt_atTop (1 : ℕ)]
    with n hbud hdepth ⟨hP₀,hlo,hhi,hw,hlevel⟩ hfin hnlarge hcn hn
  dsimp only at hbud hdepth hfin ⊢
  let r := LEANI1.scale n
  let t := clock n
  let a := A*(r*t^4)
  let b := LEANI1.cutoff (5/12) n
  let d := r*t^24
  let U := 40*t^12
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn') hL) _)
  have ht : 1 ≤ t := (le_max_left _ _).trans hcn
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hT,hb,hm,hE⟩ := fitting_radii_on_clock hn B BLoc
  change b = r*t^5 at hb
  have hb₀ : 0 < b := by rw [hb]; positivity
  obtain ⟨N,H,hbd,hdD,hdepthN,hdepthH,hdepthC⟩ := hdepth
  rw [← hb] at hbd hdepthN
  have hnorm : (n : ℝ)*r^3*t^12 = 1 := by
    rw [show t^12 = Real.log n from hT]
    exact LEANG4.cube_root_normalization (zero_lt_one.trans hn') hL
  have hbuf : 8*(a+LEANJ4A.fittingFloor BLoc n) ≤ b := by
    rw [hm,hb]
    have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hcn)
      (show 0 ≤ r*t^4 by positivity)
    change 8*(A+BLoc)*(r*t^4) ≤ t*(r*t^4) at h
    dsimp [a]
    nlinarith only [h]
  have hab : a ≤ b := by
    have hm₀ : 0 ≤ LEANJ4A.fittingFloor BLoc n := by rw [hm]; positivity
    have ha : 0 ≤ a := by dsimp [a]; positivity
    linarith only [ha,hm₀,hbuf]
  have hlog : 20*Real.log ((n : ℝ)+1) ≤ U := by
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm : (n : ℝ)+1 ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-1)]
    have hh := Real.strictMonoOn_log.monotoneOn
      (show (n : ℝ)+1 ∈ Ioi 0 by change 0 < (n : ℝ)+1; positivity)
      (show (n : ℝ)^2 ∈ Ioi 0 by change 0 < (n : ℝ)^2; positivity) hnm
    rw [Real.log_pow] at hh
    norm_num at hh
    change _ ≤ 40*t^12
    rw [show t^12 = Real.log n from hT]
    linarith only [hh]
  have hsample := growing_sampling_event μ hJ hμ hK.le (fun p hp => hcap p (hsub hp))
    (zero_lt_one.trans hn) hnlarge N hr hP₀ hlo hhi hab hb₀
    (x := t^3) (by positivity) (ε := (Real.sqrt t)⁻¹) (by positivity) (d := d)
  refine (hsample.union hfin).mono le_rfl ?_
  intro row hrow
  refine ⟨hrow.1.2.1,fun F hF p hp hpp => ?_⟩
  obtain ⟨hshort,j,hcover,hinner⟩ := hrow.1.2.2 p hp hpp
  obtain ⟨hball,hτ⟩ := hrow.2 F hF
  have htmem : l n+r*p ≤ y+a := (add_le_add_left (mul_le_mul_of_nonneg_left hpp hr.le) _).trans hhi
  have hlt : l n ≤ l n+r*p := le_add_of_nonneg_right (mul_nonneg hr.le hp)
  have hs := exterior_prefix_of_fitting_balls μ hJ hμ hK hJ₀ hcap hLip row hlt hcover hlo htmem
    hb₀ hbd hdD le_rfl (by rw [hm]; positivity) hbuf hD₀ hD₁ N H hdepthN hdepthH hF.1 hw hlevel
    hball (show 0 ≤ U by dsimp [U]; positivity) (eligibleCounts_enlarge hlog hrow.1.1) hinner
  dsimp only at hs
  rw [add_sub_cancel_left, hm, hE, hb] at hs
  have hscale := exterior_budget_scaling (B := BLoc) (C := B) (A := A) (M := K) (K := K)
    (D := D) (U₀ := 40) (H := Real.sqrt (4*K)) (q := max 1 (2*p)) (p := p)
    (N := (N : ℝ)) hr ht₀ hnorm
  dsimp only at hscale
  rw [mul_comm (max 1 (2*p)) r] at hscale
  have herr := scaled_prefix_of_signed_tilt hr hL hp (by
    rw [← hT]; exact hnorm) hs hτ
  rw [hscale] at herr
  have hfinal := hbud p _ N hp (zero_le_one.trans (le_max_left _ _)) le_rfl
    (Nat.cast_nonneg _) hdepthC
  have hE' := add_le_add_right hfinal (p*τ n)
  have := add_le_add (herr.trans hE') hshort
  simpa only [← hb, mul_comm p (τ n)] using this

#print axioms eventual_uniform_exterior

end
end GW.LEANUNIF
