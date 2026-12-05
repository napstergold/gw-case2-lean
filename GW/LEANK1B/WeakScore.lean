import GW.LEANH1.Sampling
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! The weak likelihood score on the actual compact-design maximizing fibre. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANK1B

open LEANMIX LEANG1

noncomputable section

/-- The two arguments of the weak score for each occupied cell, with sentinels. -/
def weakScore (D : ℝ → ℝ → ℝ) (F : ℝ → ℝ) : Cell → ℝ
  | .inl u => D 0 (F u)
  | .inr (.inl (u, v)) => D (F u) (F v)
  | .inr (.inr v) => D (F v) 1

private theorem weakScore_middle (v : Schedule 1) :
    occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
  occupied_middle v 0

private theorem weakScore_last (v : Schedule 1) :
    occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) :=
  occupied_last v

private theorem scalar_perturbation
    {φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {K t : ℝ}
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      φ v - φ u = (v - u) * D u v)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K)
    (ht : |t| * K < 1) {F : ℝ → ℝ} (hF : ValidCDF F) :
    let G := fun x => let f := max 0 (min 1 (F x)); f + t * φ f
    ValidCDF G ∧ ∀ o : Observation,
      cellMass G (reduce o) =
        cellMass F (reduce o) * (1 + t * weakScore D F (reduce o)) := by
  dsimp only
  have hmap : MonotoneOn (fun u => u + t * φ u) (Icc (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hs : 0 ≤ 1 + t * D u v := by
      have ha := (neg_abs_le (t * D u v))
      rw [abs_mul] at ha
      linarith [mul_le_mul_of_nonneg_left (hbound u hu v hv) (abs_nonneg t)]
    have hdiff : (v + t * φ v) - (u + t * φ u) = (v - u) * (1 + t * D u v) := by
      linear_combination t * hsec u hu v hv
    exact sub_nonneg.mp (hdiff.symm ▸ mul_nonneg (sub_nonneg.mpr huv) hs)
  have hr (x : ℝ) : max 0 (min 1 (F x)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  have hclamp (v : Schedule 1) (i : Fin 2) :
      max 0 (min 1 (F (v.val i))) = F (v.val i) := by
    have h := hF.2 _ (v.property.2 i)
    rw [min_eq_right h.2, max_eq_right h.1]
  refine ⟨⟨fun x y hxy => hmap (hr x) (hr y) (max_le_max_left _ (min_le_min_left _ (hF.1 hxy))),
    fun x _ => ⟨by simpa [h0] using hmap (left_mem_Icc.mpr zero_le_one) (hr x) (hr x).1,
      by simpa [h1] using hmap (hr x) (right_mem_Icc.mpr zero_le_one) (hr x).2⟩⟩, ?_⟩
  rintro ⟨v, i⟩
  have hv0 := hF.2 _ (v.property.2 0)
  have hv1 := hF.2 _ (v.property.2 1)
  fin_cases i
  · change cellMass _ (occupied v 0) = cellMass F (occupied v 0) *
      (1 + t * weakScore D F (occupied v 0))
    simp only [occupied_zero, cellMass, weakScore, hclamp]
    linear_combination t * hsec 0 (left_mem_Icc.mpr zero_le_one) _ hv0 + t * h0
  · change cellMass _ (occupied v 1) = cellMass F (occupied v 1) *
      (1 + t * weakScore D F (occupied v 1))
    simp only [weakScore_middle, cellMass, weakScore, hclamp]
    linear_combination t * hsec _ hv0 _ hv1
  · change cellMass _ (occupied v 2) = cellMass F (occupied v 2) *
      (1 + t * weakScore D F (occupied v 2))
    simp only [weakScore_last, cellMass, weakScore, hclamp]
    linear_combination t * hsec _ hv1 1 (right_mem_Icc.mpr zero_le_one) - t * h1

/-- A scalar perturbation leaves every observed zero gap unchanged and gives
a normalized polynomial likelihood. Its first derivative vanishes at every
maximizer, including arbitrary monotone interpolations. -/
theorem sample_weak_score_zero {n : ℕ} {w : Sample n} {F φ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} {K : ℝ} (hF : F ∈ fits w)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      φ v - φ u = (v - u) * D u v)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    ∑ i, weakScore D F (reduce (w i)) = 0 := by
  let A := fun i => weakScore D F (reduce (w i))
  let p := fun t : ℝ => ∏ i, (1 + t * A i)
  let L := fullLikelihood (fun _ => 1) w F
  have hL : 0 < L :=
    Finset.prod_pos (fun i _ => ((LEANH1.fit_log_superlevel hF).1 i).2)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1 :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp : |(0 : ℝ)| * K < 1))
  have hp : IsLocalMax p 0 := by
    filter_upwards [hn] with t ht
    obtain ⟨hG, heq⟩ := scalar_perturbation h0 h1 hsec hbound ht hF.1
    have hlike := hF.2 _ hG
    change (∏ i, cellMass _ (reduce (w i))) ≤ L at hlike
    simp_rw [heq, Finset.prod_mul_distrib] at hlike
    change L * p t ≤ L at hlike
    change p t ≤ p 0
    have hpt : p t ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using hlike) hL
    simpa [p] using hpt
  have hd : HasDerivAt p (∑ i, A i) 0 := by
    have hf (i : Fin n) : HasDerivAt (fun t : ℝ => 1 + t * A i) (A i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i)).const_add 1
    simpa [p] using (HasDerivAt.finset_prod (u := Finset.univ) fun i _ => hf i)
  exact hp.hasDerivAt_eq_zero hd

#print axioms sample_weak_score_zero

open LEANH1
open private density_measurable density_nonneg density_le_one integral_density
  from GW.LEANH1.Sampling

private theorem weakScore_measurable {F : ℝ → ℝ} (hF : ValidCDF F)
    {D : ℝ → ℝ → ℝ} (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2)) :
    Measurable (fun o : Observation => weakScore D F (reduce o)) := by
  have hm := hF.1.measurable
  have hA : Measurable (fun u => D 0 (F u)) := hD.comp (measurable_const.prodMk hm)
  have hB : Measurable (fun p : ℝ × ℝ => D (F p.1) (F p.2)) :=
    hD.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
  have hC : Measurable (fun v => D (F v) 1) := hD.comp (hm.prodMk measurable_const)
  have heq : weakScore D F = Sum.elim (fun u => D 0 (F u))
      (Sum.elim (fun p : ℝ × ℝ => D (F p.1) (F p.2)) (fun v => D (F v) 1)) := by
    funext c
    rcases c with u | (⟨u, v⟩ | v) <;> rfl
  rw [heq]
  exact (hA.sumElim (hB.sumElim hC)).comp measurable_reduce

private theorem weakScore_bound {F : ℝ → ℝ} (hF : ValidCDF F)
    {D : ℝ → ℝ → ℝ} {K : ℝ}
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K)
    (o : Observation) : |weakScore D F (reduce o)| ≤ K := by
  obtain ⟨v, i⟩ := o
  change |weakScore D F (occupied v i)| ≤ K
  have h0 := hF.2 _ (v.property.2 0)
  have h1 := hF.2 _ (v.property.2 1)
  fin_cases i
  · exact hbound _ (left_mem_Icc.mpr zero_le_one) _ h0
  · change |weakScore D F (occupied v 1)| ≤ K
    rw [weakScore_middle]
    exact hbound _ h0 _ h1
  · change |weakScore D F (occupied v 2)| ≤ K
    rw [weakScore_last]
    exact hbound _ h1 _ (right_mem_Icc.mpr zero_le_one)

/-- The population residual uses the sum of the two squared visit errors. -/
def visitEnergy (F : ℝ → ℝ) (v : Schedule 1) : ℝ :=
  (F (v.val 0) - v.val 0) ^ 2 + (F (v.val 1) - v.val 1) ^ 2

private theorem visitEnergy_measurable {F : ℝ → ℝ} (hF : ValidCDF F) :
    Measurable (visitEnergy F) := by
  exact (((hF.1.measurable.comp (measurable_visit 0)).sub (measurable_visit 0)).pow_const 2).add
    (((hF.1.measurable.comp (measurable_visit 1)).sub (measurable_visit 1)).pow_const 2)

private theorem visitEnergy_integrable (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    Integrable (fun o : Observation => visitEnergy F o.1) (observationBase μ) := by
  haveI : IsFiniteMeasure (observationBase μ) := by unfold observationBase; infer_instance
  refine (integrable_const (2 : ℝ)).mono'
    ((visitEnergy_measurable hF).comp measurable_fst).aestronglyMeasurable ?_
  filter_upwards with o
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold visitEnergy; positivity)]
  have hs (i : Fin 2) : (F (o.1.val i) - o.1.val i) ^ 2 ≤ 1 := by
    have hf := hF.2 _ (o.1.property.2 i)
    have hv := o.1.property.2 i
    have ha : |F (o.1.val i) - o.1.val i| ≤ 1 := abs_le.mpr ⟨by linarith [hf.1, hv.2],
      by linarith [hf.2, hv.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  unfold visitEnergy
  linarith [hs 0, hs 1]

/-- The quadratic residual is controlled by the row-weighted error
appearing in the existing preliminary fitting ball. -/
theorem visitEnergy_eq_row_error (design : Design) [IsProbabilityMeasure (design 1)]
    (htwo : ∀ j ≠ 1, design j = 0) {F : ℝ → ℝ} (hF : ValidCDF F) :
    2 * ENNReal.ofReal (∫ o : Observation, visitEnergy F o.1 ∂observationBase (design 1)) =
      3 * ∫⁻ x, sqError F id x ∂rowMeasure design := by
  rw [ofReal_integral_eq_lintegral_ofReal (visitEnergy_integrable (design 1) hF)
    (ae_of_all _ fun _ => by unfold visitEnergy; positivity)]
  have hm (i : Fin 3) : Measurable (fun v : Schedule 1 => (v, i)) :=
    measurable_id.prodMk measurable_const
  have hE : Measurable (fun o : Observation => ENNReal.ofReal (visitEnergy F o.1)) :=
    ((visitEnergy_measurable hF).comp measurable_fst).ennreal_ofReal
  rw [observationBase, lintegral_finset_sum_measure]
  simp_rw [lintegral_map hE (hm _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have herr : Measurable (sqError F id) :=
    ((hF.1.measurable.sub measurable_id).pow_const 2).ennreal_ofReal
  rw [rowMeasure_eq, lintegral_smul_measure,
    lintegral_visitMeasure _ herr]
  rw [tsum_eq_single 1 (fun j hj => by simp [htwo j hj])]
  have hAdd (v : Schedule 1) :
      (∑ i : Fin (1 + 1), sqError F id (v.val i)) = ENNReal.ofReal (visitEnergy F v) := by
    change (∑ i : Fin 2, sqError F id (v.val i)) = _
    rw [Fin.sum_univ_two]
    unfold visitEnergy sqError
    exact (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  simp_rw [hAdd, smul_eq_mul]
  let E := ∫⁻ v : Schedule 1, ENNReal.ofReal (visitEnergy F v) ∂design 1
  change (2 : ℝ≥0∞) * (3 * E) = 3 * (2 * E)
  exact mul_left_comm 2 3 E

#print axioms visitEnergy_eq_row_error

private theorem pointwise_remainder {F : ℝ → ℝ} (hF : ValidCDF F)
    {D : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      |D u v - D u' v'| ≤ M * (|u - u'| + |v - v'|))
    (o : Observation) :
    |(density F o - density id o) *
      (weakScore D F (reduce o) - weakScore D id (reduce o))| ≤
      2 * M * visitEnergy F o.1 := by
  obtain ⟨v, i⟩ := o
  have h0 : v.val 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (v.property.2 0)
  have h1 : v.val 1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (v.property.2 1)
  have hf0 := hF.2 _ (v.property.2 0)
  have hf1 := hF.2 _ (v.property.2 1)
  have zero_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have one_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  let a := F (v.val 0) - v.val 0
  let b := F (v.val 1) - v.val 1
  change |(cellMass F (occupied v i) - cellMass id (occupied v i)) *
    (weakScore D F (occupied v i) - weakScore D id (occupied v i))| ≤
    2 * M * (a ^ 2 + b ^ 2)
  rw [abs_mul]
  have hs : M * (|a| + |b|) ^ 2 ≤ 2 * M * (a ^ 2 + b ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (sq_nonneg (|a| - |b|)) hM
    nlinarith [sq_abs a, sq_abs b]
  have hab : |b - a| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg, add_comm |a| |b|] using abs_add_le b (-a)
  have hproduct {x y : ℝ} (hx : |x| ≤ |a| + |b|)
      (hy : |y| ≤ M * (|a| + |b|)) :
      |x| * |y| ≤ 2 * M * (a ^ 2 + b ^ 2) := by
    calc
      _ ≤ (|a| + |b|) * (M * (|a| + |b|)) :=
        mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = M * (|a| + |b|) ^ 2 := by ring
      _ ≤ _ := hs
  fin_cases i
  · change |a| * |D 0 (F (v.val 0)) - D 0 (v.val 0)| ≤ _
    exact hproduct (le_add_of_nonneg_right (abs_nonneg _))
      ((by simpa [a] using hLip 0 zero_mem _ hf0 0 zero_mem _ h0 :
          |D 0 (F (v.val 0)) - D 0 (v.val 0)| ≤ M * |a|).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hM))
  · change |cellMass F (occupied v 1) - cellMass id (occupied v 1)| *
      |weakScore D F (occupied v 1) - weakScore D id (occupied v 1)| ≤ _
    rw [weakScore_middle]
    simp only [cellMass, weakScore, id_eq]
    rw [show F (v.val 1) - F (v.val 0) - (v.val 1 - v.val 0) = b - a by dsimp [a, b]; ring]
    exact hproduct hab (hLip _ hf0 _ hf1 _ h0 _ h1)
  · change |cellMass F (occupied v 2) - cellMass id (occupied v 2)| *
      |weakScore D F (occupied v 2) - weakScore D id (occupied v 2)| ≤ _
    rw [weakScore_last]
    simp only [cellMass, weakScore, id_eq]
    rw [show 1 - F (v.val 1) - (1 - v.val 1) = -b by dsimp [b]; ring, abs_neg]
    exact hproduct (le_add_of_nonneg_left (abs_nonneg _))
      ((by simpa [b] using hLip _ hf1 1 one_mem _ h1 1 one_mem :
          |D (F (v.val 1)) 1 - D (v.val 1) 1| ≤ M * |b|).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hM))

/-- The linear functional in the true cell scores obeys the weak-score bound.
The centered empirical discrepancy is the sole statistical input here. -/
theorem weak_score_of_centered_discrepancy
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {w : Sample n} {F φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    {K M B : ℝ} (hF : F ∈ fits w)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      φ v - φ u = (v - u) * D u v)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K)
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2)) (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      |D u v - D u' v'| ≤ M * (|u - u'| + |v - v'|))
    (hB : |(∑ i, weakScore D F (reduce (w i))) / n -
      ∫ o, weakScore D F (reduce o) ∂observationLaw μ id| ≤ B) :
    |∫ o, (density F o - density id o) * weakScore D id (reduce o) ∂observationBase μ| ≤
      B + 2 * M * ∫ o, visitEnergy F o.1 ∂observationBase μ := by
  let base := observationBase μ
  let U (G : ℝ → ℝ) (o : Observation) := weakScore D G (reduce o)
  let d (o : Observation) := density F o - density id o
  haveI : IsFiniteMeasure base := by dsimp [base, observationBase]; infer_instance
  have hI (G : ℝ → ℝ) (hG : ValidCDF G) : Integrable (density G) base :=
    (integrable_const (μ := base) (1 : ℝ)).mono' (density_measurable hG).aestronglyMeasurable
      (ae_of_all _ fun o => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (density_nonneg hG o)] using density_le_one hG o)
  have hIU (G J : ℝ → ℝ) (hG : ValidCDF G) (hJ : ValidCDF J) :
      Integrable (fun o => density G o * U J o) base := by
    refine ((hI G hG).const_mul K).mono'
      ((density_measurable hG).mul (weakScore_measurable hJ hD)).aestronglyMeasurable ?_
    filter_upwards with o
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg hG o)]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (weakScore_bound hJ hbound o) (density_nonneg hG o)
  have henergy := visitEnergy_integrable μ hF.1
  have hK : 0 ≤ K := (abs_nonneg _).trans
    (hbound 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one))
  let t := (K + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have ht : |t| * K < 1 := by
    rw [abs_of_pos ht_pos, inv_mul_eq_div]
    exact (div_lt_one (by linarith : 0 < K + 1)).mpr (by linarith)
  obtain ⟨hG, heq⟩ := scalar_perturbation h0 h1 hsec hbound ht hF.1
  have hcancel : ∫ o, density F o * U F o ∂base = 0 := by
    have htotal := integral_density μ hG
    change (∫ o, cellMass _ (reduce o) ∂base) = 1 at htotal
    simp_rw [heq] at htotal
    change (∫ o, density F o * (1 + t * U F o) ∂base) = 1 at htotal
    simp_rw [mul_add, mul_one, show ∀ u v : ℝ, u * (t * v) = t * (u * v)
      from fun u v => by ring] at htotal
    rw [integral_add (hI F hF.1) ((hIU F F hF.1 hF.1).const_mul t), integral_const_mul,
      integral_density μ hF.1] at htotal
    exact (mul_eq_zero.mp (by linarith : t * (∫ o, density F o * U F o ∂base) = 0)).resolve_left ht_pos.ne'
  rw [sample_weak_score_zero hF h0 h1 hsec hbound, zero_div, zero_sub, abs_neg] at hB
  change |∫ o, U F o ∂(base.withDensity (fun o => ENNReal.ofReal (density id o)))| ≤ B at hB
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_measurable validCDF_id).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hB
  simp_rw [show ∀ o, (ENNReal.ofReal (density id o)).toReal = density id o
    from fun o => ENNReal.toReal_ofReal (density_nonneg validCDF_id o), smul_eq_mul] at hB
  have hId (J : ℝ → ℝ) (hJ : ValidCDF J) : Integrable (fun o => d o * U J o) base := by
    simpa only [d, sub_mul] using (hIU F J hF.1 hJ).sub (hIU id J validCDF_id hJ)
  have hlin : ∫ o, d o * U F o ∂base = -(∫ o, density id o * U F o ∂base) := by
    simp_rw [d, sub_mul]
    rw [integral_sub (hIU F F hF.1 hF.1) (hIU id F validCDF_id hF.1), hcancel, zero_sub]
  have hrem : |∫ o, d o * (U F o - U id o) ∂base| ≤
      2 * M * ∫ o, visitEnergy F o.1 ∂base := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (henergy.const_mul _)
    filter_upwards with o
    rw [Real.norm_eq_abs]
    exact pointwise_remainder hF.1 hM hLip o
  simp_rw [mul_sub] at hrem
  rw [integral_sub (hId F hF.1) (hId id validCDF_id)] at hrem
  change |∫ o, d o * U id o ∂base| ≤ _
  calc
    _ ≤ |∫ o, d o * U F o ∂base| +
        |(∫ o, d o * U F o ∂base) - ∫ o, d o * U id o ∂base| := by
      let a := ∫ o, d o * U F o ∂base
      let b := ∫ o, d o * U id o ∂base
      change |b| ≤ |a| + |a - b|
      have h := abs_add_le a (b - a)
      rwa [show a + (b - a) = b by ring, abs_sub_comm b a] at h
    _ ≤ _ := add_le_add (by simpa [hlin] using hB) hrem

#print axioms weak_score_of_centered_discrepancy

/-- A continuous extension of the divided difference across zero gaps. -/
def dividedDifference (g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, g ((1 - t) * u + t * v)

private theorem segment_mem_unit {u v t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * u + t * v ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu.1) (mul_nonneg ht.1 hv.1), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hv.2 ht.1]

/-- Derive the secant identity from the affine path even when both
fitted endpoints coincide. -/
theorem dividedDifference_secant {φ g : ℝ → ℝ} (hg : Continuous g)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt φ (g x) x)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    φ v - φ u = (v - u) * dividedDifference g u v := by
  rw [dividedDifference, ← intervalIntegral.integral_const_mul]
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z => φ ((1 - z) * u + z * v))
        ((v - u) * g ((1 - t) * u + t * v)) t := by
    have ha : HasDerivAt (fun z : ℝ => (1 - z) * u + z * v) (v - u) t := by
      convert (((hasDerivAt_id t).const_sub 1).mul_const u).add
        ((hasDerivAt_id t).mul_const v) using 1; ring
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    simpa only [Function.comp_def, mul_comm (v-u)] using
      (hderiv _ (segment_mem_unit hu hv ht')).comp t ha
  have hi : IntervalIntegrable (fun t => (v - u) * g ((1 - t) * u + t * v)) volume 0 1 :=
    (show Continuous (fun t => (v - u) * g ((1 - t) * u + t * v)) by fun_prop).intervalIntegrable ..
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm

private theorem dividedDifference_measurable {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun p : ℝ × ℝ => dividedDifference g p.1 p.2) := by
  simp only [dividedDifference, intervalIntegral.integral_of_le zero_le_one]
  exact (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
    g ((1 - p.2) * p.1.1 + p.2 * p.1.2)) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

private theorem dividedDifference_bound {g : ℝ → ℝ} {K : ℝ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ K) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |dividedDifference g u v| ≤ K := by
  simpa [dividedDifference, Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => g ((1 - t) * u + t * v)) (a := 0) (b := 1) (C := K)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have h : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
        exact hg _ (segment_mem_unit hu hv (Ioc_subset_Icc_self h))))

private theorem dividedDifference_lipschitz {g : ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ M * |u - v|)
    {u v u' v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    |dividedDifference g u v - dividedDifference g u' v'| ≤
      M * (|u - u'| + |v - v'|) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun t => g ((1 - t) * a + t * b)) volume 0 1 :=
    (show Continuous (fun t => g ((1 - t) * a + t * b)) by fun_prop).intervalIntegrable ..
  rw [dividedDifference, dividedDifference, ← intervalIntegral.integral_sub (hi u v) (hi u' v')]
  have h (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      |g ((1 - t) * u + t * v) - g ((1 - t) * u' + t * v')| ≤ M * (|u - u'| + |v - v'|) := by
    refine (hLip _ (segment_mem_unit hu hv (Ioc_subset_Icc_self ht)) _
      (segment_mem_unit hu' hv' (Ioc_subset_Icc_self ht))).trans
      (mul_le_mul_of_nonneg_left ?_ hM)
    rw [show (1 - t) * u + t * v - ((1 - t) * u' + t * v') =
      (1 - t) * (u - u') + t * (v - v') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1.le]
    exact add_le_add
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1]))
      (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  simpa [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => g ((1 - t) * u + t * v) - g ((1 - t) * u' + t * v'))
      (a := 0) (b := 1) (C := M * (|u - u'| + |v - v'|))
      (fun t ht => by
        have hh : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
        simpa only [Real.norm_eq_abs] using h t hh))

/-- Weak-score linearization for a smooth test function vanishing at the
sentinels. The empirical input is the centered score under the true law. -/
theorem smooth_weak_score_of_centered_discrepancy
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {w : Sample n} {F φ g : ℝ → ℝ}
    {K M B : ℝ} (hF : F ∈ fits w)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hg : Continuous g) (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt φ (g x) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ K) (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ M * |u - v|)
    (hB : |(∑ i, weakScore (dividedDifference g) F (reduce (w i))) / n -
      ∫ o, weakScore (dividedDifference g) F (reduce o) ∂observationLaw μ id| ≤ B) :
    |∫ o, (density F o - density id o) *
      weakScore (dividedDifference g) id (reduce o) ∂observationBase μ| ≤
      B + 2 * M * ∫ o, visitEnergy F o.1 ∂observationBase μ :=
  weak_score_of_centered_discrepancy μ hF h0 h1
    (fun _ hu _ hv => dividedDifference_secant hg hderiv hu hv)
    (fun _ hu _ hv => dividedDifference_bound hbound hu hv) (dividedDifference_measurable hg)
    hM (fun _ hu _ hv _ hu' _ hv' => dividedDifference_lipschitz hg hM hLip hu hv hu' hv') hB

#print axioms dividedDifference_secant
#print axioms smooth_weak_score_of_centered_discrepancy

end

end GW.LEANK1B
