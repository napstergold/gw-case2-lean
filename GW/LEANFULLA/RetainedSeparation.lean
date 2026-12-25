import GW.LEANFULLA.OracleMoments
import GW.LEANFULLB.ShortGap
import GW.LEANI1.Window

/-! Short middle marks disappear from a fixed window at the retained
cutoff, on an event that depends only on the occupied cells. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFULLB
open LEANG3 (Except)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

/-- The expected count on a parent interval uses the actual occupied-cell
law and is linear in the sample size and the parent length. -/
theorem mixed_short_gap_expected_count {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    {a h b M : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hcap : ∀ p ∈ LEANG1.orderedTriangle 0 1, J p ≤ M) (n : ℕ) :
    (∫ cells : CellSample n, ∑ i, shortGapWeight a h b (cells i) ∂cellSampleLaw μ n) ≤
      (n:ℝ)*(8*M*h*b^2) := by
  let w := shortGapWeight a h b
  have hw : Measurable w := measurable_shortGapWeight a h b
  have hmean : (∫ c, w c ∂cellLaw μ) ≤ 8*M*h*b^2 := by
    simpa only [cellLaw, withDensity_eq_occupied] using mixed_short_gap_mean hμ hh hb hM hcap
  have hint (i : Fin n) : Integrable (fun cells : CellSample n => w (cells i)) (cellSampleLaw μ n) := by
    apply integrable_of_abs_le (M := 1) (hw.comp (measurable_pi_apply i))
    exact ae_of_all _ fun cells => by
      obtain ⟨h₀,h₁⟩ := shortGapWeight_bounds a h b (cells i)
      exact (abs_of_nonneg h₀).trans_le h₁
  have hmap (i : Fin n) : (∫ cells : CellSample n, w (cells i) ∂cellSampleLaw μ n) =
      ∫ c, w c ∂cellLaw μ := by
    rw [← (cell_sample_iid μ n).2 i,
      integral_map (measurable_pi_apply i).aemeasurable hw.aestronglyMeasurable]
  change (∫ cells : CellSample n, ∑ i, w (cells i) ∂cellSampleLaw μ n) ≤ _
  rw [integral_finset_sum _ fun i _ => hint i]
  simp_rw [hmap]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n)

/-- The probability of even one short middle mark incident to the window
is bounded by the sum of the single-row probabilities. -/
theorem mixed_short_gap_exception {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    {a h b M : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hcap : ∀ p ∈ LEANG1.orderedTriangle 0 1, J p ≤ M) (n : ℕ) :
    Except (cellSampleLaw μ n) (ENNReal.ofReal (8*(n:ℝ)*M*h*b^2))
      (fun cells => ∀ i, shortGapWeight a h b (cells i) = 0) := by
  classical
  let w := shortGapWeight a h b
  let S : Set Cell := {c | w c ≠ 0}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_shortGapWeight a h b) measurable_const).compl
  have hw : w = S.indicator (1 : Cell → ℝ) := by
    funext c
    rcases c with t | p | t
    · simp [w, S, shortGapWeight]
    · by_cases hp : p ∈ retainedWindow a h 0 b <;> simp [w, S, shortGapWeight, hp]
    · simp [w, S, shortGapWeight]
  have hmean := mixed_short_gap_mean (a := a) hμ hh hb hM hcap
  have hmass : (cellLaw μ).real S ≤ 8*M*h*b^2 := by
    change (∫ c, w c ∂(cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))) ≤ _
      at hmean
    rw [hw, integral_indicator_one hS, ← withDensity_eq_occupied, ← cellLaw] at hmean
    exact hmean
  have hprob : cellLaw μ S ≤ ENNReal.ofReal (8*M*h*b^2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (cellLaw μ) S)]
    exact ENNReal.ofReal_le_ofReal hmass
  apply Except.of_outer
  let P := cellSampleLaw μ n
  let E (i : Fin n) : Set (CellSample n) := (fun row : CellSample n => row i) ⁻¹' S
  have heq : {row : CellSample n | ¬ ∀ i, w (row i) = 0} = ⋃ i, E i := by
    ext row
    simp [E, S, not_forall]
  rw [heq]
  calc
    P (⋃ i, E i) ≤ ∑ i, P (E i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (8*M*h*b^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Measure.map_apply (measurable_pi_apply i) hS, (cell_sample_iid μ n).2 i]
      exact hprob
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      ring

/-- In a fixed window every incident middle mark has its other visit
outside the retained cutoff, apart from an event of vanishing probability. -/
theorem eventual_mixed_retained_separation {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    {y R ε : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      let W := Icc (y-R*r) (y+R*r)
      Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
        ∀ i p, cells i = Sum.inr (Sum.inl p) →
          p ∈ LEANG1.orderedTriangle 0 1 →
          (p.1 ∈ W → b ≤ |p.2-y|) ∧ (p.2 ∈ W → b ≤ |p.1-y|)) := by
  obtain ⟨M,hM,_,_,hcap⟩ := mixed_density_caps hμ
  let A := R+1
  have hA : 0 < A := by dsimp [A]; linarith
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (32*M*A)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const hε, eventually_gt_atTop (1:ℕ),
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := 0) (R := R)
      hy.1 hy.2 (by norm_num)] with n hlim hn hgeom
  dsimp only [Function.comp_apply] at hlim
  obtain ⟨hb,_,_,_,hRb⟩ := hgeom
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let h := A*r
  let L := Real.log n
  change r*|R| < b/2 at hRb
  have hn₁ : (1:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := Real.log_pos hn₁
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) hL) _)
  have hb' : 0 < b := hb
  have hnorm : (n:ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization (by linarith) hL
  have hbudget : 8*(n:ℝ)*M*h*(2*b)^2 ≤ ε := by
    have hlim' : 32*M*A*L^(-1/6 : ℝ) ≤ ε := by simpa only [L, neg_div] using hlim
    refine le_trans ?_ hlim'
    dsimp only [h,b,LEANI1.cutoff]
    change 8*(n:ℝ)*M*(A*r)*(2*(r*L^(5/12 : ℝ)))^2 ≤ _
    have hpower : (L^(5/12 : ℝ))^2 = L^(-1/6 : ℝ)*L := by
      calc
        _ = L^(5/6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
          norm_num
        _ = _ := by
          conv_rhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL]
          norm_num
    calc
      _ = 32*M*A*((n:ℝ)*r^3)*(L^(5/12 : ℝ))^2 := by ring
      _ = 32*M*A*L^(-1/6 : ℝ)*((n:ℝ)*r^3*L) := by rw [hpower]; ring
      _ = 32*M*A*L^(-1/6 : ℝ) := by rw [hnorm, mul_one]
      _ ≤ 32*M*A*L^(-1/6 : ℝ) := le_rfl
  refine (mixed_short_gap_exception hμ (a := y) (h := h) (b := 2*b)
    (mul_nonneg hA.le hr.le) (by positivity) hM hcap n).mono (ENNReal.ofReal_le_ofReal hbudget) ?_
  intro cells hc i p hp hpt
  have hwin {t : ℝ} (ht : t ∈ Icc (y-R*r) (y+R*r)) :
      t ∈ Ioc (y-2*h) (y+2*h) ∧ |t-y| < b := by
    have hRh : R*r < 2*h := by
      have hh := mul_lt_mul_of_pos_right (show R < 2*A by dsimp [A]; linarith) hr
      dsimp only [h]
      linarith
    have hdist : |t-y| ≤ R*r := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [abs_of_nonneg hR, mul_comm] at hRb
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩, hdist.trans_lt (by linarith)⟩
  have hnot : p ∉ retainedWindow y h 0 (2*b) := by
    intro hmem
    have hi := hc i
    rw [hp] at hi
    simp [shortGapWeight,hmem] at hi
  have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hpt.2.2.le
  constructor
  · intro ht
    have ⟨ht',hd⟩ := hwin ht
    refine le_of_not_gt fun hnear => ?_
    exact hnot ⟨⟨hgap,by linarith [(abs_lt.mp hd).1,(abs_lt.mp hnear).2]⟩,Or.inl ht'⟩
  · intro ht
    have ⟨ht',hd⟩ := hwin ht
    refine le_of_not_gt fun hnear => ?_
    exact hnot ⟨⟨hgap,by linarith [(abs_lt.mp hd).2,(abs_lt.mp hnear).1]⟩,Or.inr ht'⟩

#print axioms mixed_short_gap_expected_count
#print axioms mixed_short_gap_exception
#print axioms eventual_mixed_retained_separation

end GW.LEANFULLA
