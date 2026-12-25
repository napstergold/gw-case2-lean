import GW.LEANFULLA.JointOracleCLT

/-! The joint limit uses one independent Brownian pair at each target. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private integral_phase_sum from GW.LEANFCLT.TriangularCLT

/-- Independent copies of the two-sided Brownian path construction. -/
def jointBrownianProbability (d : ℕ) : ProbabilityMeasure (Fin d → LEANI1.BrownianPair) :=
  ⟨Measure.pi (fun _ => (LEANI1.brownianProbability : Measure LEANI1.BrownianPair)), inferInstance⟩

theorem jointBrownian_eval (d : ℕ) (i : Fin d) :
    (jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair)).map (fun w => w i) =
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair) := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  change Measure.pi (fun _ : Fin d => (LEANI1.brownianProbability : Measure LEANI1.BrownianPair))
    (Function.eval i ⁻¹' S) = _
  rw [← Set.univ_pi_update_univ, Measure.pi_pi,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    rw [Function.update_of_ne hj, measure_univ]

theorem jointBrownian_independent (d : ℕ) :
    iIndepFun (fun (i : Fin d) (w : Fin d → LEANI1.BrownianPair) => w i)
      (jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  simp_rw [jointBrownian_eval]
  exact Measure.map_id

/-- For each target the cuts can have their own number of increments. -/
theorem jointBrownian_increment_gaussian {d : ℕ} {k : Fin d → ℕ}
    (σ : Fin d → ℝ) {s t : (j : Fin d) → Fin (k j) → ℝ}
    (hst : ∀ j i, s j i ≤ t j i) (horder : ∀ j i l, i < l → t j i ≤ s j l)
    (a : (j : Fin d) → Fin (k j) → ℝ) :
    charFun ((jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair)).map (fun w =>
      ∑ j, ∑ i, a j i * LEANI1.brownianCell (σ j) (s j i) (t j i) (w j))) 1 =
      Complex.exp (-(↑(∑ j, ∑ i, a j i ^ 2 * ((σ j)^2*(t j i-s j i)) : ℝ) : ℂ) / 2) := by
  classical
  let Q := jointBrownianProbability d
  let L (j : Fin d) (w : LEANI1.BrownianPair) :=
    ∑ i, a j i * LEANI1.brownianCell (σ j) (s j i) (t j i) w
  let X (j : Fin d) (w : Fin d → LEANI1.BrownianPair) := L j (w j)
  have hB j := LEANI1.brownianCell_kernel (hst j) (horder j) (σ j)
  have hL j : Measurable (L j) :=
    Finset.measurable_sum _ fun i _ => ((hB j).1 i).const_mul _
  have hX (j : Fin d) : Measurable (X j) := (hL j).comp (measurable_pi_apply j)
  have hind : iIndepFun X (Q : Measure (Fin d → LEANI1.BrownianPair)) :=
    (jointBrownian_independent d).comp L hL
  have hφ : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) := by fun_prop
  have hsum : Measurable (fun w => ∑ j, X j w) :=
    Finset.measurable_sum _ fun j _ => hX j
  change charFun ((Q : Measure (Fin d → LEANI1.BrownianPair)).map (fun w => ∑ j, X j w)) 1 = _
  rw [charFun_apply_real]
  simp only [Complex.ofReal_one, one_mul]
  rw [integral_map hsum.aemeasurable hφ.aestronglyMeasurable,
    integral_phase_sum Finset.univ hX hind]
  have hphase (j : Fin d) :
      (∫ w, Complex.exp ((X j w : ℂ) * Complex.I) ∂(Q : Measure (Fin d → LEANI1.BrownianPair))) =
      Complex.exp (-(↑(∑ i, a j i ^ 2 * ((σ j)^2*(t j i-s j i)) : ℝ) : ℂ) / 2) := by
    have hi : charFun ((LEANI1.brownianProbability : Measure _).map (L j)) 1 = _ :=
      (hB j).2 (Fin (k j)) id (a j)
    have hd : charFun ((LEANI1.brownianProbability : Measure _).map (L j)) 1 =
        Complex.exp (-(↑(∑ i, a j i ^ 2 * ((σ j)^2*(t j i-s j i)) : ℝ) : ℂ) / 2) := by
      rw [hi]
      congr 4
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    rw [charFun_apply_real] at hd
    simp only [Complex.ofReal_one, one_mul] at hd
    rw [integral_map (hL j).aemeasurable hφ.aestronglyMeasurable] at hd
    rw [← jointBrownian_eval d j, integral_map (measurable_pi_apply j).aemeasurable
      (hφ.measurable.comp (hL j)).aestronglyMeasurable] at hd
    exact hd
  simp_rw [hphase, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

abbrev JointCut {d : ℕ} (k : Fin d → ℕ) := Σ j : Fin d, Fin (k j)

/-- Joint finite-dimensional convergence on the actual occupied sample to
independent Brownian increments with the corresponding quadratic drifts. -/
theorem tendsto_mixed_joint_oracle_increments {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {d m : ℕ}
    {y z : Fin d → ℝ} (hy : ∀ j, y j ∈ Ioo 0 1) (hyinj : Injective y)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1) {k : Fin d → ℕ}
    (e : Fin m ≃ JointCut k) {s t : (j : Fin d) → Fin (k j) → ℝ}
    (hst : ∀ j i, s j i ≤ t j i) (horder : ∀ j i l, i < l → t j i ≤ s j l) :
    let σ := fun j => Real.sqrt (2*J (y j,y j)/3)
    let source := mixedJointIncrementSum y z α (fun j => (e j).1)
      (fun j => s (e j).1 (e j).2) (fun j => t (e j).1 (e j).2)
    let limit := fun (w : Fin d → LEANI1.BrownianPair) j =>
      mixedBrownianIncrement (σ (e j).1) (z (e j).1) (s (e j).1) (t (e j).1) (w (e j).1) (e j).2
    ∃ (hsource : ∀ n, Measurable (source n)) (hlimit : Measurable limit),
      Tendsto (fun n => (mixedOracleSampleProbability hμ n).map (hsource n).aemeasurable) atTop
        (𝓝 ((jointBrownianProbability d).map hlimit.aemeasurable)) := by
  classical
  intro σ source limit
  let target (j : Fin m) := (e j).1
  let s' (j : Fin m) := s (e j).1 (e j).2
  let t' (j : Fin m) := t (e j).1 (e j).2
  let B (j : Fin m) (w : Fin d → LEANI1.BrownianPair) :=
    LEANI1.brownianCell (σ (target j)) (s' j) (t' j) (w (target j))
  have hB (j : Fin m) : Measurable (B j) :=
    ((LEANI1.brownianCell_kernel (hst (target j)) (horder (target j)) (σ (target j))).1
      (e j).2).comp (measurable_pi_apply (target j))
  have hσ j : σ j ^ 2 = 2*J (y j,y j)/3 := by
    have hj := hμ.2.2.2.2.2.2.1 (y j,y j)
      ⟨Ioo_subset_Icc_self (hy j), Ioo_subset_Icc_self (hy j), le_rfl⟩
    exact Real.sq_sqrt (by positivity)
  have hsep' (a b : JointCut k) (hne : a ≠ b) (h : a.1 = b.1) :
      t a.1 a.2 ≤ s b.1 b.2 ∨ t b.1 b.2 ≤ s a.1 a.2 := by
    rcases a with ⟨p,i⟩
    rcases b with ⟨q,u⟩
    change p = q at h
    subst q
    rcases lt_or_gt_of_ne (show i ≠ u from fun he => hne (by rw [he])) with hi | hu
    · exact Or.inl (horder _ _ _ hi)
    · exact Or.inr (horder _ _ _ hu)
  have hsep (j l : Fin m) (hjl : j ≠ l) (h : target j = target l) :
      t' j ≤ s' l ∨ t' l ≤ s' j :=
    hsep' (e j) (e l) (e.injective.ne hjl) h
  have hGaussian (a : Fin m → ℝ) :
      charFun ((jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair)).map (fun w => ∑ j, a j * B j w)) 1 =
        Complex.exp (-(↑(∑ j, a j ^ 2 * ((2*J (y (target j),y (target j))/3)*(t' j-s' j)) : ℝ) : ℂ) / 2) := by
    have h := jointBrownian_increment_gaussian σ hst horder (fun j i => a (e.symm ⟨j,i⟩))
    have hreindex (f : JointCut k → ℝ) : (∑ j, ∑ i, f ⟨j,i⟩) = ∑ j, f (e j) :=
      (Fintype.sum_sigma f).symm.trans (e.sum_comp f).symm
    have hh (w : Fin d → LEANI1.BrownianPair) :
        (∑ j, ∑ i, a (e.symm ⟨j,i⟩) *
          LEANI1.brownianCell (σ j) (s j i) (t j i) (w j)) = ∑ j, a j * B j w := by
      simpa only [B,target,s',t',Equiv.symm_apply_apply] using
        hreindex (fun b => a (e.symm b) * LEANI1.brownianCell (σ b.1) (s b.1 b.2) (t b.1 b.2) (w b.1))
    have hv : (∑ j, ∑ i, a (e.symm ⟨j,i⟩) ^ 2 * (σ j ^ 2 * (t j i-s j i))) =
        ∑ j, a j ^ 2 * ((2*J (y (target j),y (target j))/3)*(t' j-s' j)) := by
      simpa only [target,s',t',Equiv.symm_apply_apply,hσ] using
        hreindex (fun b => a (e.symm b) ^ 2 * ((2*J (y b.1,y b.1)/3)*(t b.1 b.2-s b.1 b.2)))
    simp_rw [hh, hv] at h
    exact h
  have hlim := tendsto_mixed_joint_oracle_increments_of_gaussian hμ (z := z) (target := target) hy hyinj hα hα'
    (fun j => hst (e j).1 (e j).2) hsep (jointBrownianProbability d) hB hGaussian
  have hm : Measurable limit := measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply (e j).2).comp
      (measurable_mixedBrownianIncrement (σ (e j).1) (z (e j).1) (s (e j).1) (t (e j).1))).comp
        (measurable_pi_apply (e j).1)
  refine ⟨measurable_mixedJointIncrementSum y z α target s' t', hm, ?_⟩
  convert hlim using 2
  apply Subtype.ext
  change Measure.map limit _ = Measure.map _ _
  apply Measure.map_congr
  exact ae_of_all _ fun w => funext fun j => by simp only [limit,mixedBrownianIncrement,hσ,B,target,s',t']

#print axioms jointBrownian_increment_gaussian
#print axioms tendsto_mixed_joint_oracle_increments

end GW.LEANFULLA
