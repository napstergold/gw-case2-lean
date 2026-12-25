import GW.LEANFULLA.RetainedMark
import GW.LEANJ3.Mesh

/-! Fourth moments of marked prefixes under the mixed occupied-cell law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ3
open private integrable_bounded maskSign exists_signed_mark_envelope fourth_sub_le from GW.LEANJ3.Mesh

/-- Independence of distinct occupied cells gives the squared-energy bound. -/
theorem mixed_sample_squared_energy_le (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ) {Y : Cell → ℝ} (hY : Measurable Y)
    {B : ℝ} (hB : ∀ o, |Y o| ≤ B) :
    (∫ s : CellSample n, (∑ i, Y (s i) ^ 2) ^ 2 ∂cellSampleLaw μ n) ≤
      n * (∫ o, Y o ^ 4 ∂cellLaw μ) +
        (n * (∫ o, Y o ^ 2 ∂cellLaw μ)) ^ 2 := by
  classical
  let P := cellSampleLaw μ n
  let m₂ := ∫ o, Y o ^ 2 ∂cellLaw μ
  let m₄ := ∫ o, Y o ^ 4 ∂cellLaw μ
  let X (i : Fin n) (s : CellSample n) := Y (s i) ^ 2
  have hX (i : Fin n) : Measurable (X i) :=
    (hY.comp (measurable_pi_apply i)).pow_const 2
  have hprod (i j : Fin n) : Integrable (fun s => X i s * X j s) P := by
    refine ⟨((hX i).mul (hX j)).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := B ^ 2 * B ^ 2)
        (Eventually.of_forall fun s => ?_)⟩
    rw [norm_mul]
    exact mul_le_mul
      (by simpa [X, Real.norm_eq_abs, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hB (s i)) 2)
      (by simpa [X, Real.norm_eq_abs, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hB (s j)) 2)
      (norm_nonneg _) (sq_nonneg _)
  have hm (i : Fin n) (q : ℕ) :
      (∫ s : CellSample n, Y (s i) ^ q ∂P) =
        ∫ o, Y o ^ q ∂cellLaw μ := by
    rw [← (cell_sample_iid μ n).2 i,
      integral_map (measurable_pi_apply i).aemeasurable (hY.pow_const q).aestronglyMeasurable]
  have hpair (i j : Fin n) :
      (∫ s, X i s * X j s ∂P) = if i = j then m₄ else m₂ ^ 2 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      simpa only [X, ← pow_add] using hm i 4
    · rw [if_neg hij]
      have hind := (((cell_sample_iid μ n).1).indepFun hij).comp
        (hY.pow_const 2) (hY.pow_const 2)
      change IndepFun (X i) (X j) P at hind
      change (∫ s, (X i * X j) s ∂P) = _
      rw [hind.integral_mul (hX i).aestronglyMeasurable (hX j).aestronglyMeasurable]
      change (∫ s : CellSample n, Y (s i) ^ 2 ∂P) *
        (∫ s : CellSample n, Y (s j) ^ 2 ∂P) = _
      rw [hm, hm, sq]
  have hrow (i : Fin n) : (∑ j : Fin n, if i = j then m₄ else m₂ ^ 2) ≤
      m₄ + n * m₂ ^ 2 := by
    calc
      _ ≤ ∑ j : Fin n, ((if i = j then m₄ else 0) + m₂ ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        split
        · linarith [sq_nonneg m₂]
        · simp only [zero_add, le_refl]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq, eq_comm]
  change (∫ s, (∑ i, X i s) ^ 2 ∂P) ≤ n * m₄ + (n * m₂) ^ 2
  conv_lhs =>
    arg 2
    ext s
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hprod i j]
  simp_rw [integral_finset_sum _ (fun j _ => hprod _ j), hpair]
  calc
    _ ≤ ∑ _i : Fin n, (m₄ + n * m₂ ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- From the finite sign bound to the centered fourth moment on the
actual fixed-size sample. The hypothesis is pointwise in the two rows:
all its randomness is carried by the finite sign mask. -/
private theorem mixed_sample_centered_trace_fourth_le_of_sign_budget
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {I : Type*} [Nonempty I] [Countable I]
    (F : I → CellSample n → ℝ) (hF : ∀ i, Measurable (F i))
    {B : ℝ} (hB : ∀ i x, |F i x| ≤ B)
    (G : CellSample n × CellSample n → ℝ) (hG : Measurable G)
    {D : ℝ} (hD : ∀ p, |G p| ≤ D)
    (hdom : ∀ i x y, (F i x - F i y) ^ 4 ≤ G (x, y))
    {Y : Cell → ℝ} (hY : Measurable Y) {K C : ℝ}
    (hK : ∀ o, |Y o| ≤ K) (hC : 0 ≤ C)
    (hsign : ∀ (x : Fin n → Cell × Cell),
      ((∑ e : Fin n → Bool,
        G (fun i => if e i then (x i).2 else (x i).1,
           fun i => if e i then (x i).1 else (x i).2)) /
        (Fintype.card (Fin n → Bool) : ℝ)) ≤
      C * ((∑ i, Y (x i).1 ^ 2) ^ 2 + (∑ i, Y (x i).2 ^ 2) ^ 2)) :
    (∫ s, ⨆ i, (F i s - ∫ u, F i u ∂cellSampleLaw μ n) ^ 4 ∂cellSampleLaw μ n) ≤
      2 * C * (n * (∫ o, Y o ^ 4 ∂cellLaw μ) +
        (n * (∫ o, Y o ^ 2 ∂cellLaw μ)) ^ 2) := by
  let P := cellSampleLaw μ n
  let Q := cellLaw μ
  let M := Measure.pi fun _ : Fin n => Q.prod Q
  let E := MeasurableEquiv.arrowProdEquivProdArrow Cell Cell (Fin n)
  have hE : MeasurePreserving E M (P.prod P) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => Q) (fun _ => Q)
  let A (x : CellSample n) : ℝ := (∑ i, Y (x i) ^ 2) ^ 2
  have hA : Measurable A :=
    (Finset.measurable_sum _ fun i _ => (hY.comp (measurable_pi_apply i)).pow_const 2).pow_const 2
  have hAB (x : CellSample n) : |A x| ≤ (n * K ^ 2) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) _ 2
    calc
      _ ≤ ∑ _ : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hK (x i)) 2
      _ = _ := by simp
  have hIfst : Integrable (fun p : CellSample n × CellSample n => A p.1) (P.prod P) :=
    integrable_bounded _ (hA.comp measurable_fst) (fun p => hAB p.1)
  have hIsnd : Integrable (fun p : CellSample n × CellSample n => A p.2) (P.prod P) :=
    integrable_bounded _ (hA.comp measurable_snd) (fun p => hAB p.2)
  let H (p : CellSample n × CellSample n) := C * (A p.1 + A p.2)
  have hIH : Integrable H (P.prod P) :=
    (hIfst.add hIsnd).const_mul C
  have hIG : Integrable G (P.prod P) := integrable_bounded _ hG hD
  have hIC : Integrable (G ∘ E) M :=
    (hE.integrable_comp hIG.aestronglyMeasurable).2 hIG
  have hBudget : (∫ p, G p ∂P.prod P) ≤ ∫ p, H p ∂P.prod P := by
    rw [← hE.integral_comp' G, ← hE.integral_comp' H]
    change (∫ x, (G ∘ E) x ∂M) ≤ _
    rw [← integral_pair_swap_average Q hIC]
    simp only [div_eq_mul_inv]
    apply integral_mono
    · apply Integrable.mul_const
      exact integrable_finset_sum _ fun e _ =>
        ((measurePreserving_swap_pairs Q e).integrable_comp hIC.aestronglyMeasurable).2 hIC
    · exact (hE.integrable_comp hIH.aestronglyMeasurable).2 hIH
    · intro x
      simpa [E, H, A, Function.comp_def, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, apply_ite, div_eq_mul_inv] using hsign x
  refine (integral_centered_trace_fourth_le_ghost P F hF hB G hG hD hdom).trans
    (hBudget.trans ?_)
  have hsplit : (∫ p, H p ∂P.prod P) = 2 * C * ∫ x, A x ∂P := by
    unfold H
    rw [integral_const_mul, integral_add hIfst hIsnd,
      integral_fun_fst, integral_fun_snd]
    simp
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (mixed_sample_squared_energy_le μ n hY hK) (by positivity)

open Classical in
/-- Centered marked-prefix fourth moment on the actual iid sample law.
The countable trace may include arbitrary thresholds. The mark must
already be set to zero outside the cell under consideration. -/
private theorem mixed_sample_centered_marked_trace_fourth (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ) {I : Type*} [Nonempty I] [Countable I]
    (q : I → ℝ) {T Y : Cell → ℝ} (hT : Measurable T) (hY : Measurable Y)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ o, |Y o| ≤ K) :
    let F (i : I) (s : CellSample n) := ∑ j, if T (s j) ≤ q i then Y (s j) else 0
    (∫ s, ⨆ i, (F i s - ∫ u, F i u ∂cellSampleLaw μ n) ^ 4 ∂cellSampleLaw μ n) ≤
      96 * (n * (∫ o, Y o ^ 4 ∂cellLaw μ) +
        (n * (∫ o, Y o ^ 2 ∂cellLaw μ)) ^ 2) := by
  dsimp only
  let F (i : I) (s : CellSample n) := ∑ j, if T (s j) ≤ q i then Y (s j) else 0
  have hF (i : I) : Measurable (F i) :=
    Finset.measurable_sum _ fun j _ =>
      (hY.comp (measurable_pi_apply j)).ite
        ((hT.comp (measurable_pi_apply j)) measurableSet_Iic) measurable_const
  have hBF (i : I) (s : CellSample n) : |F i s| ≤ n * K := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin n, K := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact hK _
        · simpa only [abs_zero] using hK₀
      _ = _ := by simp
  let G (p : CellSample n × CellSample n) := ⨆ i, (F i p.1 - F i p.2) ^ 4
  have hG : Measurable G := Measurable.iSup fun i =>
    (((hF i).comp measurable_fst).sub ((hF i).comp measurable_snd)).pow_const 4
  have hb (p : CellSample n × CellSample n) (i : I) : (F i p.1 - F i p.2) ^ 4 ≤ (n * K + n * K) ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (F i p.1 - F i p.2))
      ((by simpa using abs_sub_le (F i p.1) (0 : ℝ) (F i p.2) :
        |F i p.1 - F i p.2| ≤ |F i p.1| + |F i p.2|).trans
        (add_le_add (hBF i p.1) (hBF i p.2))) 4
    rwa [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul] at h
  have hdom (i : I) (x y : CellSample n) : (F i x - F i y) ^ 4 ≤ G (x,y) :=
    le_ciSup ⟨_, by rintro _ ⟨j,rfl⟩; exact hb (x,y) j⟩ i
  have hBG (p : CellSample n × CellSample n) : |G p| ≤ (n * K + n * K) ^ 4 := by
    inhabit I
    rw [abs_of_nonneg ((show 0 ≤ (F default p.1 - F default p.2) ^ 4 by positivity).trans
      (hdom default p.1 p.2))]
    exact ciSup_le (hb p)
  change (∫ s, ⨆ i, (F i s - ∫ u, F i u ∂cellSampleLaw μ n) ^ 4 ∂cellSampleLaw μ n) ≤ _
  rw [show (96 : ℝ) = 2 * 48 by norm_num]
  refine mixed_sample_centered_trace_fourth_le_of_sign_budget μ n F hF hBF G hG hBG hdom hY hK
    (C := 48) (by norm_num) ?_
  intro x
  obtain ⟨A, hA, hsumA⟩ := exists_signed_mark_envelope (fun j => T (x j).1) (fun j => Y (x j).1)
  obtain ⟨B, hB, hsumB⟩ := exists_signed_mark_envelope (fun j => T (x j).2) (fun j => Y (x j).2)
  let c := (Fintype.card (Fin n → Bool) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ e : Fin n → Bool, 8 * (A e + B e) := by
      apply Finset.sum_le_sum
      intro e _
      apply ciSup_le
      intro i
      have heq :
          F i (fun j => if e j then (x j).2 else (x j).1) -
            F i (fun j => if e j then (x j).1 else (x j).2) =
          (∑ j, if T (x j).1 ≤ q i then maskSign (e j) * Y (x j).1 else 0) -
            (∑ j, if T (x j).2 ≤ q i then maskSign (e j) * Y (x j).2 else 0) := by
        simp only [F, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases he : e j
        · simp [he, maskSign]
        · by_cases h₁ : T (x j).1 ≤ q i <;> by_cases h₂ : T (x j).2 ≤ q i <;>
            simp [he, maskSign, h₁, h₂, sub_eq_add_neg, add_comm]
      rw [heq]
      exact (fourth_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hA e (q i)) (hB e (q i))) (by norm_num))
    _ = 8 * ((∑ e, A e) + (∑ e, B e)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

open Classical in
/-- A real threshold is approached from the right by rational
thresholds. Every fixed row eventually has identical readout along
this sequence, and dominated convergence handles its deterministic mean. -/
theorem mixed_sample_centered_marked_prefix_fourth (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ) {T Y : Cell → ℝ}
    (hT : Measurable T) (hY : Measurable Y)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ o, |Y o| ≤ K) :
    let F (t : ℝ) (s : CellSample n) := ∑ j, if T (s j) ≤ t then Y (s j) else 0
    ∃ V : CellSample n → ℝ, Measurable V ∧
      (∀ s t, |F t s - ∫ u, F t u ∂cellSampleLaw μ n| ≤ V s) ∧
      (∫⁻ s, ENNReal.ofReal (V s ^ 4) ∂cellSampleLaw μ n) ≤
        ENNReal.ofReal (96 * (n * (∫ o, Y o ^ 4 ∂cellLaw μ) +
          (n * (∫ o, Y o ^ 2 ∂cellLaw μ)) ^ 2)) := by
  dsimp only
  let P := cellSampleLaw μ n
  let F (t : ℝ) (s : CellSample n) := ∑ j, if T (s j) ≤ t then Y (s j) else 0
  have hF (t : ℝ) : Measurable (F t) :=
    Finset.measurable_sum _ fun j _ =>
      (hY.comp (measurable_pi_apply j)).ite
        ((hT.comp (measurable_pi_apply j)) measurableSet_Iic) measurable_const
  have hBF (t : ℝ) (s : CellSample n) : |F t s| ≤ n * K := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin n, K := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact hK _
        · simpa only [abs_zero] using hK₀
      _ = _ := by simp
  let M (t : ℝ) := ∫ u, F t u ∂P
  let G (s : CellSample n) := ⨆ q : ℚ, (F q s - M q) ^ 4
  have hG : Measurable G := Measurable.iSup fun q : ℚ => ((hF q).sub measurable_const).pow_const 4
  have hM (t : ℝ) : |M t| ≤ n * K := by
    simpa [M, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := P) (f := F t)
      (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hBF t s)
  have hB (t : ℝ) (s : CellSample n) : (F t s - M t) ^ 4 ≤ (n * K + n * K) ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (F t s - M t))
      ((by simpa using abs_sub_le (F t s) (0 : ℝ) (M t) :
        |F t s - M t| ≤ |F t s| + |M t|).trans (add_le_add (hBF t s) (hM t))) 4
    rwa [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul] at h
  have hrat (s : CellSample n) (q : ℚ) : (F q s - M q) ^ 4 ≤ G s :=
    le_ciSup ⟨_, by rintro _ ⟨j, rfl⟩; exact hB j s⟩ q
  have hG₀ (s : CellSample n) : 0 ≤ G s :=
    (show 0 ≤ (F 0 s - M 0) ^ 4 by positivity).trans (by simpa using hrat s 0)
  have hG' (s : CellSample n) : |G s| ≤ (n * K + n * K) ^ 4 := by
    rw [abs_of_nonneg (hG₀ s)]
    exact ciSup_le fun q => hB q s
  let V (s : CellSample n) := Real.sqrt (Real.sqrt (G s))
  have hV (s : CellSample n) : V s ^ 4 = G s := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hG₀ s)]
  refine ⟨V, Real.continuous_sqrt.measurable.comp (Real.continuous_sqrt.measurable.comp hG),
    ?_, ?_⟩
  · intro s t
    have he (m : ℕ) : ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) :=
      exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
    choose q hq using he
    have hqLim : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    have htF (u : CellSample n) : Tendsto (fun m => F (q m) u) atTop (𝓝 (F t u)) := by
      have hui (j : Fin n) : ∀ᶠ m in atTop, (T (u j) ≤ (q m : ℝ)) = (T (u j) ≤ t) := by
        by_cases h : T (u j) ≤ t
        · exact Eventually.of_forall fun m => by simp [h, h.trans (hq m).1.le]
        · filter_upwards [hqLim.eventually_lt_const (lt_of_not_ge h)] with m hm
          simp [h, not_le_of_gt hm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.mpr hui] with m hm
      exact (Finset.sum_congr rfl fun j _ => if_congr (iff_of_eq (hm j)) rfl rfl).symm
    have htM : Tendsto (fun m => M (q m)) atTop (𝓝 (M t)) :=
      tendsto_integral_of_dominated_convergence (μ := P) (fun _ => n * K)
        (fun m => (hF (q m)).aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hBF (q m) u)
        (Eventually.of_forall htF)
    have h := le_of_tendsto (((htF s).sub htM).pow 4) (Eventually.of_forall fun m => hrat s (q m))
    apply le_of_not_gt
    intro hlarge
    have hp := pow_lt_pow_left₀ hlarge (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)
    rw [hV, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] at hp
    exact (not_le_of_gt hp) (by simpa only [← pow_mul] using h)
  · simp_rw [hV]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bounded P hG hG')
      (Eventually.of_forall hG₀)]
    exact ENNReal.ofReal_le_ofReal
      (mixed_sample_centered_marked_trace_fourth μ n (fun q : ℚ => (q : ℝ)) hT hY hK₀ hK)

/-- A single measurable bound controls the centered retained process
at every real cut of a parent. The scale is applied to each score
before forming its second and fourth moments. -/
theorem mixed_retained_prefix_fourth (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {y b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} (hS : MeasurableSet S) (hS' : S ⊆ Iio (y+b))
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ S, |w t-y| ≤ b/2) :
    let Y := fun o => r * mixedMovingOracle y b S w o
    let F := fun t (s : CellSample n) => ∑ i, r * mixedMovingOracle y b (S ∩ Iic t) w (s i)
    ∃ V : CellSample n → ℝ, Measurable V ∧
      (∀ s t, |F t s - ∫ u, F t u ∂cellSampleLaw μ n| ≤ V s) ∧
      (∫⁻ s, ENNReal.ofReal (V s ^ 4) ∂cellSampleLaw μ n) ≤
        ENNReal.ofReal (96 * (n * (∫ o, Y o ^ 4 ∂cellLaw μ) +
          (n * (∫ o, Y o ^ 2 ∂cellLaw μ)) ^ 2)) := by
  dsimp only
  let Y := fun o => r * mixedMovingOracle y b S w o
  have hY : Measurable Y := measurable_const.mul (measurable_mixedMovingOracle hS hw y b)
  have hbound (o : Cell) : |Y o| ≤ r*(2/b) := by
    rw [show Y o = r * mixedMovingOracle y b S w o from rfl, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_mixedMovingOracle_le hb hy₀ hy₁ hwS o) hr
  obtain ⟨V,hV,hdom,hbudget⟩ := mixed_sample_centered_marked_prefix_fourth μ n
    (measurable_mixedRetainedCoordinate hS y b) hY (by positivity) hbound
  refine ⟨V,hV,?_,hbudget⟩
  intro s t
  have heq (v : CellSample n) :
      (∑ i, r * mixedMovingOracle y b (S ∩ Iic t) w (v i)) =
      ∑ i, if mixedRetainedCoordinate y b S (v i) ≤ t then Y (v i) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mixed_retained_mark_prefix hS' w (v i) t, mul_ite, mul_zero]
  simpa only [heq] using hdom s t

#print axioms mixed_sample_squared_energy_le
#print axioms mixed_sample_centered_marked_prefix_fourth
#print axioms mixed_retained_prefix_fourth

end GW.LEANFULLA
