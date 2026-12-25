import GW.LEANFULLA.ProfileSpatialGap
import GW.LEANFULLA.FixedOracleWindow

/-! The bounded-band likelihood functional of a continuous window path. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace GW.LEANFULLA

/-- The affine tilt uses the same left-end anchor as the zero-level oracle. -/
def profilePathTilt {R : ℝ} (f : C(LEANG4.Window R, ℝ)) (c z x : ℝ) : ℝ :=
  (if hx : x ∈ Icc (-R) R then f ⟨x,hx⟩ else 0) - z*(c*(x+R))

private theorem profile_path_tilt_bdd {R : ℝ} (f : C(LEANG4.Window R, ℝ)) (c z : ℝ) :
    BddBelow (profilePathTilt f c z '' Icc (-R) R) := by
  let g (x : LEANG4.Window R) := f x - z*(c*((x : ℝ)+R))
  have hg : Continuous g := f.continuous.sub (by fun_prop)
  apply (isCompact_range hg).bddBelow.mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,by simp only [g,profilePathTilt,dif_pos hx]⟩

theorem profile_path_gap_integrable {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (f : C(LEANG4.Window R, ℝ)) (c : ℝ) :
    IntervalIntegrable (profileSpatialGap R (profilePathTilt f c)) volume (-K) K := by
  let v (x : ℝ) := if hx : x ∈ Icc (-R) R then f ⟨x,hx⟩ else 0
  have hv : BddBelow (v '' Icc (-R) R) := by
    simpa only [v,profilePathTilt,zero_mul,sub_zero] using profile_path_tilt_bdd f c 0
  let C : ℝ≥0 := ⟨|c| * (2*R),mul_nonneg (abs_nonneg _) (mul_nonneg two_pos.le hR)⟩
  apply profile_tilted_gap_intervalIntegrable hR hK hv (C := C)
  intro x hx
  have h0 : 0 ≤ x+R := by linarith only [hx.1]
  have h2 : x+R ≤ 2*R := by linarith only [hx.2]
  rw [abs_mul,abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- The integrated gap is a continuous functional of the zero-level path,
including when the minimizing location is not unique. -/
theorem profile_compact_integral_lipschitz {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (c : ℝ) :
    LipschitzWith ⟨8*K,mul_nonneg (by norm_num) hK⟩
      (fun f : C(LEANG4.Window R, ℝ) => profileWindowGapIntegral R K (profilePathTilt f c)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq]
  apply profile_window_gap_integral_bound hR hK (profile_path_gap_integrable hR hK f c)
    (profile_path_gap_integrable hR hK g c) (fun z _ => profile_path_tilt_bdd f c z)
    (fun z _ => profile_path_tilt_bdd g c z)
  intro z _ x hx
  have hd := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (⟨x,hx⟩ : LEANG4.Window R)
  simpa only [Real.dist_eq,profilePathTilt,dif_pos hx,sub_sub_sub_cancel_right] using hd

/-- The signed comparison at a trial level is continuous in the same
zero-level path that supplies the integrated gap. -/
theorem profile_compact_endpoint_lipschitz {R : ℝ} {A : Set ℝ}
    (hA : A.Nonempty) (hsub : A ⊆ Icc (-R) R) (c z : ℝ) :
    LipschitzWith 2 (fun f : C(LEANG4.Window R, ℝ) =>
      sInf (profilePathTilt f c z '' A) - sInf (profilePathTilt f c z '' Icc (-R) R)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hB := hA.mono hsub
  have hF := profile_path_tilt_bdd f c z
  have hG := profile_path_tilt_bdd g c z
  have hclose : ∀ x ∈ Icc (-R) R, |profilePathTilt f c z x - profilePathTilt g c z x| ≤ dist f g := by
    intro x hx
    simpa only [Real.dist_eq,profilePathTilt,dif_pos hx,sub_sub_sub_cancel_right] using
      (ContinuousMap.dist_apply_le_dist (f := f) (g := g) (⟨x,hx⟩ : LEANG4.Window R))
  have hhalf := profile_spatial_inf_abs_sub_le hA (hF.mono (image_mono hsub))
    (hG.mono (image_mono hsub)) (fun x hx => hclose x (hsub hx))
  have hfull := profile_spatial_inf_abs_sub_le hB hF hG hclose
  rw [Real.dist_eq,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hhalf hfull).trans_eq (by norm_num; ring))

def profileCompactStatistics {R : ℝ} (K c : ℝ) (f : C(LEANG4.Window R, ℝ)) :
    ℝ × ℝ × ℝ :=
  (profileWindowGapIntegral R K (profilePathTilt f c),
    sInf (profilePathTilt f c (-K) '' Icc 0 R) -
      sInf (profilePathTilt f c (-K) '' Icc (-R) R),
    sInf (profilePathTilt f c K '' Icc (-R) 0) -
      sInf (profilePathTilt f c K '' Icc (-R) R))

theorem profile_compact_statistics_continuous {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (c : ℝ) :
    Continuous (profileCompactStatistics (R := R) K c) := by
  have h0 := neg_nonpos.mpr hR
  exact (profile_compact_integral_lipschitz hR hK c).continuous.prodMk
    ((profile_compact_endpoint_lipschitz (A := Icc 0 R) ⟨0,le_rfl,hR⟩
      (Icc_subset_Icc h0 le_rfl) c (-K)).continuous.prodMk
    (profile_compact_endpoint_lipschitz (A := Icc (-R) 0) ⟨0,h0,le_rfl⟩
      (Icc_subset_Icc le_rfl hR) c K).continuous)

/-- The reconstructed gap and its two endpoint comparisons converge
jointly at each fixed band and window, using only the zero-level traces. -/
theorem profile_compact_integral_reconstruction
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : ℕ → ProbabilityMeasure Ω} {Q : ProbabilityMeasure Θ} {R : ℕ}
    {score : Θ → ℝ → ℝ} {oracle : ℕ → Ω → ℝ → ℝ}
    (lim : LEANINT2.WindowLimit P Q R score oracle) {K : ℝ} (hK : 0 ≤ K) (c : ℝ) :
    let Φ := profileCompactStatistics (R := (R : ℝ)) K c
    ∃ (X : Θ → C(LEANG4.Window (R : ℝ), ℝ)),
      (∀ᵐ ω ∂(Q : Measure Θ), ∀ t : LEANG4.Window (R : ℝ),
        X ω t = score ω t - score ω (-(R : ℝ))) ∧
      ∃ (G : ℕ → Ω → C(LEANG4.Window (R : ℝ), ℝ))
        (hX : Measurable (Φ ∘ X)) (hG : ∀ n, Measurable (Φ ∘ G n)),
        Tendsto (fun n => (P n).map (hG n).aemeasurable) atTop (𝓝 (Q.map hX.aemeasurable)) ∧
        ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∀ᶠ n in atTop,
          (P n : Measure Ω) {ω | ∃ t, a < dist (G n ω t) (oracle n ω t)} ≤ e := by
  intro Φ
  letI : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) := borel _
  letI : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩
  obtain ⟨X,hX,hmatch,htrace⟩ := lim.traces
  obtain ⟨G,hG,hweak,herr⟩ := LEANFCLT3.exists_reconstruction_tendsto P Q
    (fun n ω (t : LEANG4.Window (R : ℝ)) => oracle n ω t) X
    (fun n t => lim.eval_measurable n t) hX htrace lim.oscillation
  have hΦ : Continuous Φ := profile_compact_statistics_continuous (Nat.cast_nonneg R) hK c
  refine ⟨X,hmatch,G,hΦ.measurable.comp hX,fun n => hΦ.measurable.comp (hG n),?_,herr⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hΦ
  convert hm using 1
  · funext n
    apply Subtype.ext
    exact (Measure.map_map hΦ.measurable (hG n)).symm
  · congr 1
    apply Subtype.ext
    exact (Measure.map_map hΦ.measurable hX).symm

#print axioms profile_path_gap_integrable
#print axioms profile_compact_integral_lipschitz
#print axioms profile_compact_endpoint_lipschitz
#print axioms profile_compact_statistics_continuous
#print axioms profile_compact_integral_reconstruction

end GW.LEANFULLA
