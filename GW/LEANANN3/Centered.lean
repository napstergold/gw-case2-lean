import GW.LEANANN3.Outer
import GW.LEANANN3.Scales

open Set MeasureTheory
open GW.LEANANN2 GW.LEANG1 GW.LEANMIX GW.LEANK1B

namespace GW.LEANANN3

/-- At the minimal upward dyadic depth, every indexed parent has a
nonempty radial interval and the original dyadic lower cut. -/
theorem active_cut_of_depth {a b : ℝ} {k : ℕ} {i : Fin k}
    (ha : 0 < a) (hk : a*2^k < 2*b) :
    radialCut a b i = a*2^(i : ℕ) ∧ radialCut a b (i+1) ≤ 2*radialCut a b i := by
  have hi : (i : ℕ)+1 ≤ k := i.isLt
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) ha.le
  rw [pow_succ] at hpow
  have hsmall : a*2^(i : ℕ) < b := by linarith only [hpow,hk]
  exact ⟨min_eq_right hsmall.le, by
    rw [show radialCut a b i = a*2^(i : ℕ) from min_eq_right hsmall.le]
    exact (min_le_right _ _).trans_eq (by rw [pow_succ]; ring)⟩

/-- Build the calibrated error and variation certificate for either half of
one dyadic segment. This consumes the two fitted balls only at the cuts. -/
noncomputable def dyadicFittedParent {F φ ψ : ℝ → ℝ} {y s b D a Δ ε K : ℝ} {k : ℕ}
    (w : AnnularWindow y s D) (hsa : 8*s ≤ a) (hab : a ≤ b) (hbD : b ≤ D)
    (hk : a*2^k < 2*b) (right : Bool) (i : Fin k)
    (hΔ : Δ ≤ s/2) (hε : ε ≤ a/8) (hF : Monotone F)
    (hLl : |F (y-3*s)-(y-3*s)| ≤ Δ) (hLu : |F (y+3*s)-(y+3*s)| ≤ Δ)
    (herror : ∀ t, |t-y| ∈ Icc a b → |F t-t| ≤ ε)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (hK : 0 ≤ K) (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s) :
    let P := dyadicParent w (by linarith [w.scale_pos] : 0 ≤ a) hab hbD right i
    {A : LEANANN.FittedParent P F F (972*K/(a*2^(i : ℕ))) //
      ∀ x v, A.weight x v = parentWeight (LEANTILT2.score ψ) P.tag x v} := by
  dsimp only
  have hs := w.scale_pos
  have ha : 0 < a := (show 0 < 8*s by positivity).trans_le hsa
  let d := radialCut a b i
  let d' := radialCut a b (i+1)
  have hd₀ : a ≤ d := by
    have hp : 1 ≤ (2:ℝ)^(i : ℕ) := one_le_pow₀ (by norm_num)
    exact le_min hab (by simpa using mul_le_mul_of_nonneg_left hp ha.le)
  have hd₁ : d ≤ d' := radialCut_mono ha.le (Nat.le_succ _)
  have hd₂ : d' ≤ b := min_le_left _ _
  have hG := active_cut_of_depth ha hk (i := i)
  have hfit (u : ℝ) (hu : u ∈ Icc a b) (r : Bool) :
      |F (y + (if r then u else -u))-(y + (if r then u else -u))| ≤ ε := by
    apply herror
    rw [add_sub_cancel_left]
    cases r <;> simpa [abs_of_nonneg (ha.le.trans hu.1)] using hu
  have hLo : |F (y + (if right then d else -d'))-(y + (if right then d else -d'))| ≤ ε := by
    cases right
    · exact hfit d' ⟨hd₀.trans hd₁,hd₂⟩ false
    · exact hfit d ⟨hd₀,hd₁.trans hd₂⟩ true
  have hHi : |F (y + (if right then d' else -d))-(y + (if right then d' else -d))| ≤ ε := by
    cases right
    · exact hfit d ⟨hd₀,hd₁.trans hd₂⟩ false
    · exact hfit d' ⟨hd₀.trans hd₁,hd₂⟩ true
  let T := bandFittedParent w right (hsa.trans hd₀) hd₁ hG.2
    (ha.le.trans hd₀) (hd₁.trans (hd₂.trans hbD)) (ha.le.trans (hd₀.trans hd₁)) (hd₂.trans hbD)
    hΔ (hε.trans (by linarith)) hF hLl hLu hLo hHi hφ hder hψc hK h₀ h₁
  have hbound : 972*K/d ≤ 972*K/(a*2^(i : ℕ)) := by rw [show d = a*2^(i : ℕ) from hG.1]
  refine ⟨increaseBudget T hbound,?_⟩
  cases right <;> intros <;> rfl

/-- Construct all five fixed certificates and both orientations of both
dyadic segments for an actual compact fitted bump. -/
noncomputable def concrete_fitted_parents
    {y s b D Δ δ K : ℝ} {k m : ℕ} {F φ ψ ψ₁ ψ₂ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hk : (8*s)*2^k < 2*b) (hm : b*2^m < 2*D)
    (hF : Monotone F) (hunit : ∀ x, F x ∈ Icc 0 1)
    (hΔ : Δ ≤ s/2) (hδ : δ ≤ b/8)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Icc b D → |F t-t| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u)
    (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u) (hc₂ : Continuous ψ₂)
    (hK : 0 ≤ K) (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s)
    (h₂ : ∀ u, |ψ₁ u| ≤ K/(s*s)) (h₃ : ∀ u, |ψ₂ u| ≤ K/(s*s^2))
    (i : ParentIndex k m) :
    let A := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+A+A+A*A)*(3*K)/(D/4)
    let P := annularParent w hsb hbD i
    {T : LEANANN.FittedParent P F F (V/parentRadius s b i) //
      ∀ x v, T.weight x v = parentWeight (LEANTILT2.score ψ) P.tag x v} := by
  dsimp only
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hb : 0 < b := (show 0 < 8*s by positivity).trans_le hsb
  have hδD : δ ≤ D/8 := by linarith
  have hLl : |F (y-3*s)-(y-3*s)| ≤ Δ := hlocal _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]; linarith)
  have hLu : |F (y+3*s)-(y+3*s)| ≤ Δ := hlocal _ (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]; linarith)
  have hFl : |F (y-D)-(y-D)| ≤ δ := hcoarse _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hD]; exact ⟨hbD,le_rfl⟩)
  have hFu : |F (y+D)-(y+D)| ≤ δ := hcoarse _ (by rw [add_sub_cancel_left,abs_of_pos hD]; exact ⟨hbD,le_rfl⟩)
  have hN₀ : |F (y-8*s)-(y-8*s)| ≤ Δ := hlocal _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]; exact hsb)
  have hN₁ : |F (y+8*s)-(y+8*s)| ≤ Δ := hlocal _ (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]; exact hsb)
  have h0 : φ 0 = 0 := hφ _ ((show 2*s < -(0-y) by linarith [w.left_nonneg,w.near_le_outer]).trans_le (neg_le_abs _))
  have h1 : φ 1 = 0 := hφ _ ((show 2*s < 1-y by linarith [w.right_le_one,w.near_le_outer]).trans_le (le_abs_self _))
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt
  let A : ℝ := 8+4/D
  let V := 972*K + 18*(3*K/(D/4)) + (1+A+A+A*A)*(3*K)/(D/4)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ht : 0 ≤ 18*(3*K/(D/4)) := by positivity
  have hf : 0 ≤ (1+A+A+A*A)*(3*K)/(D/4) := by positivity
  have hV₀ : 972*K ≤ V := by dsimp only [V]; linarith only [ht,hf]
  have hVnear : 361*K ≤ V := by linarith only [hV₀,hK]
  have hV₁ : 18*(3*K/(D/4)) ≤ V := by dsimp only [V]; linarith only [hK,hf]
  have hV₂ : (1+A+A+A*A)*(3*K)/(D/4) ≤ V := by dsimp only [V]; linarith only [hK,ht]
  have hinner (right : Bool) (j : Fin k) := dyadicFittedParent w le_rfl hsb hbD hk right j
    hΔ (by linarith) hF hLl hLu (fun t h => hlocal t h.2) hφ hder hc hK h₀ h₁
  have houter (right : Bool) (j : Fin m) := dyadicFittedParent w hsb hbD le_rfl hm right j
    hΔ hδ hF hLl hLu hcoarse hφ hder hc hK h₀ h₁
  rcases i with i | ((i | i) | (i | i))
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j =>
      Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j) j) i
    · exact ⟨increaseBudget (fixedNearFittedParent w hF (by linarith) hK hN₀ hN₁
        hψ hψ₁ hc₂ h₁ h₂ h₃) (div_le_div_of_nonneg_right hVnear hs.le),
        fun _ _ => rfl⟩
    · exact ⟨increaseBudget (tailFittedParent true w hF hunit hΔ hLl hLu h0 h1 hder hc hK h₀ h₁)
        (by change _ ≤ V/1; rw [div_one]; exact hV₁), fun _ _ => rfl⟩
    · exact ⟨increaseBudget (tailFittedParent false w hF hunit hΔ hLl hLu h0 h1 hder hc hK h₀ h₁)
        (by change _ ≤ V/1; rw [div_one]; exact hV₁), fun _ _ => rfl⟩
    · exact ⟨increaseBudget (farFittedParent false w hF hunit hΔ hδD hLl hLu hFl hFu hφ hder hc hK h₀ h₁)
        (by change _ ≤ V/1; rw [div_one]; exact hV₂), fun _ _ => rfl⟩
    · exact ⟨increaseBudget (farFittedParent true w hF hunit hΔ hδD hLl hLu hFl hFu hφ hder hc hK h₀ h₁)
        (by change _ ≤ V/1; rw [div_one]; exact hV₂), fun _ _ => rfl⟩
  · exact ⟨increaseBudget (hinner false i).1 (div_le_div_of_nonneg_right hV₀ (by positivity)), (hinner false i).2⟩
  · exact ⟨increaseBudget (houter false i).1 (div_le_div_of_nonneg_right hV₀ (by positivity)), (houter false i).2⟩
  · exact ⟨increaseBudget (hinner true i).1 (div_le_div_of_nonneg_right hV₀ (by positivity)), (hinner true i).2⟩
  · exact ⟨increaseBudget (houter true i).1 (div_le_div_of_nonneg_right hV₀ (by positivity)), (houter true i).2⟩

#print axioms active_cut_of_depth
#print axioms dyadicFittedParent
#print axioms concrete_fitted_parents


/-- The common rectangle event bounds the signed population score for any
maximizing fit whose endpoint values are clipped to the CDF range. -/
theorem centered_annular_fit
    {n : ℕ} (row : Sample n) (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} {C : ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hC : 0 ≤ C) (hJcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D L Lcount Δ δ K : ℝ} {k m : ℕ} {F φ ψ ψ₁ ψ₂ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hk : b ≤ (8*s)*2^k) (hm : D ≤ b*2^m) (hk' : (8*s)*2^k < 2*b) (hm' : b*2^m < 2*D)
    (hdepth : (k : ℝ)+m ≤ L) (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L)
    (hscale : Δ*L^6 ≤ s) (heff : 1 ≤ (n : ℝ)*Δ^3)
    (hF : F ∈ fits row) (hunit : ∀ x, F x ∈ Icc 0 1)
    (hΔs : Δ ≤ s/2) (hδ : δ ≤ b/8)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Icc b D → |F t-t| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ₀ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u)
    (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u) (hc₂ : Continuous ψ₂)
    (hK : 0 ≤ K) (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s)
    (h₂ : ∀ u, |ψ₁ u| ≤ K/(s*s)) (h₃ : ∀ u, |ψ₂ u| ≤ K/(s*s^2))
    (hLc : 0 ≤ Lcount) (hCL : Lcount ≤ 40*L)
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ j, R.event.indicator (fun _ => (1 : ℝ)) (LEANC3.taggedObservation (row j))) -
        n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event| ≤
        2 * Real.sqrt (n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event * Lcount) + 5 * Lcount) :
    let A := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+A+A+A*A)*(3*K)/(D/4)
    |(∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id)/s| ≤
      (200*V*(Real.sqrt (4096*C)+1))*(7+6)*Δ := by
  dsimp only
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hLl : |F (y-3*s)-(y-3*s)| ≤ Δ := hlocal _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]; linarith)
  have hLu : |F (y+3*s)-(y+3*s)| ≤ Δ := hlocal _ (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]; linarith)
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt
  have h0 : φ 0 = 0 := hφ _ ((show 2*s < -(0-y) by linarith [w.left_nonneg,w.near_le_outer]).trans_le (neg_le_abs _))
  have h1 : φ 1 = 0 := hφ _ ((show 2*s < 1-y by linarith [w.right_le_one,w.near_le_outer]).trans_le (le_abs_self _))
  obtain ⟨hl,hr,hmiddle⟩ := annular_bump_support w hF.1.1 (by linarith) hLl hLu hder hc hφ hψ₀
  let T := concrete_fitted_parents w hsb hbD hk' hm' hF.1.1 hunit hΔs hδ
    hlocal hcoarse hφ hder hψ hψ₁ hc₂ hK h₀ h₁ h₂ h₃
  let P := annularParent (k := k) (m := m) w hsb hbD
  let d := parentRadius (k := k) (m := m) s b
  let A : ℝ := 8+4/D
  let V := 972*K+18*(3*K/(D/4))+(1+A+A+A*A)*(3*K)/(D/4)
  let W (i : ParentIndex k m) (p : Fin 3 × ℝ × ℝ) := (T i).1.weight (F p.2.1) (F p.2.2)
  let z (j : Fin n) := LEANC3.taggedObservation (row j)
  let ν := (observationLaw μ id).map LEANC3.taggedObservation
  letI := observationLaw_probability μ validCDF_id
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let pop (i : ParentIndex k m) := ∫ p in (P i).event, W i p ∂ν
  let obs (i : ParentIndex k m) := ∑ j, (P i).event.indicator (W i) (z j)
  have hV : 0 ≤ V := by dsimp [V,A]; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hLp : 0 < L := by linarith
  have hd (i : ParentIndex k m) : 0 < d i := parentRadius_pos hs hsb i
  obtain ⟨hcard,hinv⟩ := concrete_parent_budgets hs
    (by linarith [w.left_nonneg,w.right_le_one,w.near_le_outer]) hsb hL hdepth
  have hSm : Measurable (fun p : ℝ × ℝ => LEANTILT2.score ψ p.1 p.2) := by
    simpa only [LEANTILT2.score, one_mul] using
      (continuous_affine_average (c := fun _ => 1) hc continuous_const).measurable
  have hD₁ (u v : ℝ) : |LEANTILT2.score ψ u v| ≤ K/s :=
    (LEANL6.near_weight_envelopes (x := u) (y := v) h₁ h₂ h₃).1
  have hInt (i : ParentIndex k m) : IntegrableOn (W i) (P i).event ν := by
    have hf₁ := hF.1.1.measurable.comp (measurable_fst.comp measurable_snd :
      Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.1))
    have hf₂ := hF.1.1.measurable.comp (measurable_snd.comp measurable_snd :
      Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.2))
    have hW (p) : W i p = parentWeight (LEANTILT2.score ψ) (P i).tag (F p.2.1) (F p.2.2) :=
      (T i).2 _ _
    apply Integrable.integrableOn
    rw [funext hW]
    generalize (P i).tag = tag
    fin_cases tag
    · exact (integrable_const (K/s)).mono' (hSm.comp (measurable_const.prodMk hf₁)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by simpa only [parentWeight,Real.norm_eq_abs] using hD₁ 0 (F p.2.1))
    · exact (integrable_const (K/s)).mono' (hSm.comp (hf₁.prodMk hf₂)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by simpa only [parentWeight,Real.norm_eq_abs] using hD₁ (F p.2.1) (F p.2.2))
    · exact (integrable_const (K/s)).mono' (hSm.comp (hf₂.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by simpa only [parentWeight,Real.norm_eq_abs] using hD₁ (F p.2.2) 1)
  have hparts (o : Observation) : weakScore (LEANTILT2.score ψ) F (reduce o) =
      ∑ i, (P i).event.indicator (W i) (LEANC3.taggedObservation o) := by
    rw [annular_parent_decomposition w hsb hbD hk hm hl hr hmiddle o]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : LEANC3.taggedObservation o ∈ (P i).event
    · rw [indicator_of_mem h, indicator_of_mem h]
      change parentWeight _ _ _ _ = (T i).1.weight _ _
      rw [(T i).2]
      exact congrArg (fun tag => parentWeight (LEANTILT2.score ψ) tag _ _) h.1
    · rw [indicator_of_not_mem h, indicator_of_not_mem h]
  have hweighted (i : ParentIndex k m) : |obs i - n*pop i| ≤
      (200*(V/d i))*(Real.sqrt (n*ν.real (P i).event*L)+L) := by
    have hraw := LEANANN.localized_parent_count z ν (P i) hF.1.1 hF.1.1 hLc (T i).1 hcount
    have hx : 0 ≤ (n:ℝ)*ν.real (P i).event := by positivity
    have hX : 0 ≤ (n:ℝ)*ν.real (P i).event*L := mul_nonneg hx hLp.le
    have hroot : Real.sqrt (n*ν.real (P i).event*Lcount) ≤
        40*Real.sqrt (n*ν.real (P i).event*L) := by
      apply Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hX]
      nlinarith only [mul_le_mul_of_nonneg_left hCL hx,hX]
    have hB : 2*Real.sqrt (n*ν.real (P i).event*Lcount)+5*Lcount ≤
        200*(Real.sqrt (n*ν.real (P i).event*L)+L) := by
      linarith only [hroot,hCL,Real.sqrt_nonneg (n*ν.real (P i).event*L)]
    exact hraw.trans ((mul_le_mul_of_nonneg_right hB (div_nonneg hV (hd i).le)).trans_eq (by ring))
  have hb := LEANL6.annular_centred_cost (ι := ParentIndex k m) Finset.univ hn' hΔ hL hscale heff
    (show 0 ≤ 4096*C by positivity) hV (by norm_num : (0:ℝ) ≤ 200) (by norm_num : (0:ℝ) ≤ 7)
    (by norm_num : (0:ℝ) ≤ 6) (by simpa using hcard) hinv (fun i _ => hd i)
    (fun i _ => concrete_parent_mass μ hJ hμ hC hJcap w hsb hbD i) (fun i _ => hweighted i)
  have hzero : ∑ i, obs i = 0 := by
    have h := sample_weak_score_zero hF h0 h1
      (fun u _ v _ => (LEANTILT2.gap_mul_score hder hc u v).symm) (fun u _ v _ => hD₁ u v)
    simp_rw [hparts] at h
    rw [Finset.sum_comm] at h
    exact h
  have hdivide : (∑ i, (obs i-n*pop i)/(n*s)) = -(∑ i, pop i)/s := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, zero_sub]
    field_simp
    ring
  rw [hdivide,neg_div,abs_neg] at hb
  have hsum : (∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id) = ∑ i, pop i := by
    have hPm (i : ParentIndex k m) : MeasurableSet (P i).event :=
      (measurableSet_singleton _).prod (P i).measurable_region
    have hI (i : ParentIndex k m) : Integrable ((P i).event.indicator (W i)) ν :=
      (integrable_indicator_iff (hPm i)).2 (hInt i)
    have ht := LEANC3.measurable_taggedObservation.aemeasurable (μ := observationLaw μ id)
    simp_rw [hparts]
    change (∫ o, ∑ i, ((P i).event.indicator (W i) ∘ LEANC3.taggedObservation) o
      ∂observationLaw μ id) = _
    rw [integral_finset_sum Finset.univ (fun i _ => (hI i).comp_aemeasurable ht)]
    exact Finset.sum_congr rfl fun i _ =>
      (integral_map ht (hI i).aestronglyMeasurable).symm.trans (integral_indicator (hPm i))
  have hLg : 1 ≤ L*Real.sqrt L := one_le_mul_of_one_le_of_one_le hL
    (by simpa using Real.sqrt_le_sqrt hL)
  have hLpow : 1 ≤ L^11 := one_le_pow₀ hL
  rw [hsum]
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_self hΔ.le hLg) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_self hΔ.le hLpow) (by norm_num)))
    (show 0 ≤ 200*V*(Real.sqrt (4096*C)+1) by positivity)).trans_eq ?_)
  change 200*V*(Real.sqrt (4096*C)+1)*(7*Δ+6*Δ) = _
  ring

#print axioms centered_annular_fit

end GW.LEANANN3
