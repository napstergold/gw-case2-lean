import GW.LEANFULLC.CombReturnSlabGeometry
import GW.LEANFULLC.CombReturnSlabLayer
import GW.LEANFULLC.CombReturnInitialBall

/-! The initial fitting event supplies the hypotheses of the two
excursion comparisons for every fit and retained return. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX LEANFBALL LEANINT9

/-- Use the smaller of the two already proved forcing bounds. The first
bound places the tests between the checkpoints, and the second is
available for absorption after integrating their excursions. -/
theorem eventual_comb_return_slab_fitted {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let h := (n:ℝ)^(-1/3:ℝ)
      let R := (n:ℝ)^(-1/7:ℝ)
      0 < n ∧ 0 < h ∧ (n:ℝ)*h^3 = 1 ∧ R ≤ 1 ∧
      ∀ j : ℕ, (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let V := Icc (D.start j) (combReturnEnd D)
        let γ := fun i => (D.profileLink i).restrict V
        (∀ u ∈ V, ∀ x ∈ Ioc h R, Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand) ∧
        LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
          ∀ F ∈ fits w,
          let e := fun u => F u-u
          let A := ∑ i : Fin 3, ∫ u, |e u| ∂γ i
          ∃ b ≥ (0:ℝ), b ≤ C*(A+h*(n:ℝ)^(-6/1000:ℝ)) ∧
            (∀ i v y, v ∈ combCheckpointBand → y ∈ Icc (79/100:ℝ) (87/100) →
              |∫ u, e u*combReturnForcing D i v y u ∂combCoreLaw i| ≤ b) ∧
            (∀ i : Fin 3, ENNReal.ofReal (∫ u, |e u| ∂γ i) ≤
              ENNReal.ofReal (3*b+h)*D.profileLink i V +
                combReturnSlabIntegral D (γ i) h R w)) := by
  obtain ⟨B,hB,hball⟩ := eventual_comb_return_initial_ball hD μ hμ d hε
  obtain ⟨C,hC,hforce⟩ := comb_return_forcing_bound hD hB.le
  refine ⟨C,hC,?_⟩
  filter_upwards [hball, hforce, comb_return_slab_scales (D := D) hD
    (mul_nonneg hC hB.le), eventually_ge_atTop (1:ℕ)] with n hball hforce hsc hn
  intro h R
  obtain ⟨hh,hscale,heR,hR,hew,hCB,hs,hρ⟩ := hsc
  let e₀ := coarseRadius n
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have he₀ : 0 ≤ e₀ := Real.rpow_nonneg hn₀.le _
  have he₁ : e₀ ≤ 1/1000 := heR.trans hR
  have hwidth : 500*D.peakWidth ≤ 1 := by
    have hb := hD.2.2.2.2.2.2.2.1
    linarith only [hb]
  have hband {j : ℕ} {u x : ℝ} (hu : u ∈ Icc (D.start j) (combReturnEnd D)) (hx : x ∈ Ioc h R) :
      Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand :=
    (comb_return_slab_geometry (F := id) hD (by simp) (by simp) hu
      (hh.trans hx.1).le (hx.2.trans hR) (B := 0) le_rfl (by norm_num)).1
  refine ⟨by omega,hh,hscale,hR.trans (by norm_num),?_⟩
  intro j hj V γ
  refine ⟨fun _ hu _ hx => hband hu hx, ?_⟩
  have hAE := comb_return_slab_excursions_ae hD μ hμ n
  have hex := LEANG3.Except.of_outer (μ := sampleLaw μ id n) (budget := 0)
    (ae_iff.1 hAE).le
  refine (hball.union hex).mono (by simp) fun w hw F hF => ?_
  intro e A
  obtain ⟨hweight,hcoarse⟩ := hw.1.2 F hF
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  let b := min (C * preliminaryRadius B n) (C*(A+h*(n:ℝ)^(-6/1000:ℝ)))
  have hb : 0 ≤ b := le_min (by unfold preliminaryRadius; positivity) (by positivity)
  have hb₁ : b ≤ 1/1000 := (min_le_left _ _).trans
    (show C*preliminaryRadius B n ≤ 1/1000 by
      simpa only [preliminaryRadius,mul_assoc] using hs)
  have hforce' i v y (hv : v ∈ combCheckpointBand) (hy : y ∈ Icc (79/100:ℝ) (87/100)) :
      |∫ u, e u*combReturnForcing D i v y u ∂combCoreLaw i| ≤ b := by
    have H := hforce j hj μ hμ hw.1.1 hF
      (by simpa only [preliminaryRadius,neg_div] using hweight) i hv hy
    exact le_min (by simpa only [preliminaryRadius,neg_div] using H.2) H.1
  refine ⟨b,hb,min_le_right _ _,hforce',?_⟩
  have hcoarseV u (hu : u ∈ V) : |e u| ≤ R := by
    have hu₀ := (comb_stage_locations hD j).1.trans hu.1
    have hu₁ := hu.2.trans (comb_return_end_bounds hD).2
    exact (hcoarse u ⟨by linarith only [hu₀],by linarith only [hu₁]⟩).trans heR
  have hlo : |F (78/100)-78/100| ≤ 1/1000 :=
    (hcoarse _ (by constructor <;> norm_num)).trans he₁
  have hhi : |F (869/1000)-869/1000| ≤ 1/1000 :=
    (hcoarse _ (by constructor <;> norm_num)).trans he₁
  have hpeak i z (hz : z ∈ combPeakInterval D i) : |F z-z| ≤ e₀ := by
    have H := comb_peak_interval_range hD i hz
    exact hcoarse z ⟨by linarith only [H.1], by linarith only [H.2]⟩
  intro i
  letI := comb_profile_finite hD i
  apply comb_return_slab_layer hD w (D.profileLink i) measurableSet_Icc
    (hF.1.1.measurable.sub measurable_id) hh.le hb hcoarseV
  intro u hu x hx he
  have hx₀ := hh.trans hx.1
  have hg := (comb_return_slab_geometry hD hlo hhi hu hx₀.le (hx.2.trans hR) hb hb₁).2
  have hfailure backward
      (hex : if backward then u+(3*b+x) < F u else F u ≤ u-(3*b+x)) :
      w ∈ combReturnSlabFailure D backward u x := by
    obtain ⟨hslab,hy,hleft,hright⟩ := hg backward
    apply hw.2 F hF backward u x e₀ b hx₀ he₀ he₁ hew hb
      (hρ.trans (div_le_div_of_nonneg_right hx.1.le (by norm_num))) hwidth hpeak hslab hy
      hleft hright (fun i v hv => hforce' i v _ hv hy)
    cases backward <;> simpa [sub_eq_add_neg] using hex
  rcases lt_abs.mp he with he | he
  · change 3*b+x < F u-u at he
    exact Or.inl (hfailure true (by
      change u+(3*b+x) < F u
      linarith only [he]))
  · change 3*b+x < -(F u-u) at he
    exact Or.inr (hfailure false (by
      change F u ≤ u-(3*b+x)
      linarith only [he]))

#print axioms eventual_comb_return_slab_fitted

end GW.LEANFULLC
