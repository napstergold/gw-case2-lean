import GW.LEANBM.Chernoff
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Independence.Basic

/-! Brownian-motion interfaces and the independent Gaussian gap proof of uniqueness. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace GW.LEANBM

/-- Paste independent copies of a half-line process on the product space.
Subtracting the evaluations at zero also handles a version normalized only almost surely. -/
def twoSided {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω × Ω) : ℝ :=
  (B (Real.toNNReal t) ω.1 - B 0 ω.1) +
    (B (Real.toNNReal (-t)) ω.2 - B 0 ω.2)

@[simp] theorem twoSided_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω × Ω) :
    twoSided B 0 ω = 0 := by simp [twoSided]

theorem twoSided_of_nonneg {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ω : Ω × Ω) :
    twoSided B t ω = B (Real.toNNReal t) ω.1 - B 0 ω.1 := by
  have hz : Real.toNNReal (-t) = 0 := Real.toNNReal_of_nonpos (neg_nonpos.mpr ht)
  simp [twoSided, hz]

theorem twoSided_of_nonpos {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {t : ℝ}
    (ht : t ≤ 0) (ω : Ω × Ω) :
    twoSided B t ω = B (Real.toNNReal (-t)) ω.2 - B 0 ω.2 := by
  simp [twoSided, Real.toNNReal_of_nonpos ht]

theorem measurable_twoSided {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ u, Measurable (B u)) (t : ℝ) :
    Measurable (twoSided B t) :=
  (((hB _).sub (hB _)).comp measurable_fst).add
    (((hB _).sub (hB _)).comp measurable_snd)

theorem continuous_twoSided {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω × Ω}
    (h₁ : Continuous (B · ω.1)) (h₂ : Continuous (B · ω.2)) :
    Continuous (twoSided B · ω) :=
  ((h₁.comp continuous_real_toNNReal).sub continuous_const).add
    ((h₂.comp (continuous_real_toNNReal.comp continuous_neg)).sub continuous_const)

theorem ae_continuous_twoSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ∀ᵐ ω ∂(P.prod P), Continuous (twoSided B · ω) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB,
    Measure.quasiMeasurePreserving_snd.ae hB] with ω h₁ h₂
  exact continuous_twoSided h₁ h₂

theorem indepFun_prod_copies {Ω : Type*} [MeasurableSpace Ω]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (f ∘ Prod.fst) (g ∘ Prod.snd) (P.prod P) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp measurable_fst).aemeasurable (hg.comp measurable_snd).aemeasurable).mpr
  rw [← Measure.map_map hf measurable_fst, ← Measure.map_map hg measurable_snd,
    Measure.map_fst_prod, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact (Measure.map_prod_map P P hf hg).symm

/-- The Chernoff objective. -/
def objective {Ω : Type*} (W : ℝ → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  W t ω - t ^ 2

/-- A failure of the quadratic upper envelope on the nth shell. -/
def shellFailure {Ω : Type*} (W : ℝ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ t : ℝ, |t| ∈ Icc (n : ℝ) ((n : ℝ) + 1) ∧ t ^ 2 / 2 < W t ω}

/-- A bound uniform over finite rational grids also bounds the continuous shell. -/
theorem measure_shellFailure_le_of_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (n : ℕ) {bound : ℝ≥0∞}
    (hgrid : ∀ s : Finset ℚ, P {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧
      (n : ℝ) ^ 2 / 2 < W q ω} ≤ bound) :
    P (shellFailure W n) ≤ bound := by
  let hit (s : Finset ℚ) := {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧
    (n : ℝ) ^ 2 / 2 < W q ω}
  have hmono : Monotone hit := by
    intro s t hst ω
    rintro ⟨q, hq, hcross⟩
    exact ⟨q, hst hq, hcross⟩
  calc
    P (shellFailure W n) ≤ P (⋃ s, hit s) := by
      apply measure_mono_ae
      filter_upwards [hcont] with ω hc hω
      obtain ⟨t, ⟨hlo, hhi⟩, hW⟩ := hω
      have hsquare : (n : ℝ) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlo _
      obtain ⟨u, _, _, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto t
      have hu : ∀ᶠ k in atTop, |(u k : ℝ)| < (n : ℝ) + 2 :=
        (continuous_abs.continuousAt.tendsto.comp hlim).eventually
          (gt_mem_nhds (by linarith))
      have hv : ∀ᶠ k in atTop, (n : ℝ) ^ 2 / 2 < W (u k) ω :=
        (hc.continuousAt.tendsto.comp hlim).eventually (lt_mem_nhds (by linarith))
      obtain ⟨k, huk, hvk⟩ := (hu.and hv).exists
      exact mem_iUnion.mpr ⟨{u k}, u k, Finset.mem_singleton_self _, huk, hvk⟩
    _ = ⨆ s, P (hit s) := hmono.directed_le.measure_iUnion
    _ ≤ bound := iSup_le hgrid

/-- Summable shell crossing probabilities imply almost-sure coercivity. -/
theorem ae_coercive_of_shell_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → ℝ} (h : (∑' n, P (shellFailure W n)) ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (objective W ω) (cocompact ℝ) atBot := by
  filter_upwards [ae_eventually_not_mem h] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine tendsto_atBot.mpr fun b => ?_
  let R := max 1 (max (N : ℝ) (-2 * b))
  refine hasBasis_cocompact.eventually_iff.mpr ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  intro t ht
  have hR : R < |t| := by
    by_contra! hle
    exact ht (abs_le.mp hle)
  have hNR : (N : ℝ) ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hfloor : N ≤ ⌊|t|⌋₊ := Nat.le_floor (hNR.trans hR.le)
  have hmem : |t| ∈ Icc (⌊|t|⌋₊ : ℝ) ((⌊|t|⌋₊ : ℝ) + 1) :=
    ⟨Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
  have hbound : W t ω ≤ t ^ 2 / 2 := by
    by_contra! hlt
    exact hN _ hfloor ⟨t, hmem, hlt⟩
  have ht₁ : 1 ≤ |t| := (le_max_left _ _).trans hR.le
  have htb : -2 * b ≤ |t| :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR.le
  have hsq : |t| ≤ t ^ 2 := by
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht₁), sq_abs t]
  dsimp [objective]
  linarith

/-- The Chernoff statistic, with a measurable choice of version. -/
noncomputable def chernoff {Ω : Type*} (W : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  argmax (objective W ω)

theorem measurable_chernoff {Ω : Type*} [MeasurableSpace Ω] {W : ℝ → Ω → ℝ}
    (hW : ∀ q : ℚ, Measurable (W q)) : Measurable (chernoff W) :=
  measurable_argmax fun q => (hW q).sub_const _

theorem ae_chernoff_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hcoer : ∀ᵐ ω ∂P, Tendsto (objective W ω) (cocompact ℝ) atBot) :
    ∀ᵐ ω ∂P, ∀ t, objective W ω t ≤ objective W ω (chernoff W ω) := by
  filter_upwards [hcont, hcoer] with ω hc hg
  exact (argmax_spec (hc.sub (continuous_id.pow 2)) hg).1

/-- Independent real variables cannot tie when the second variable has a nondegenerate
Gaussian law. The product-law proof integrates singleton sections of the diagonal. -/
theorem ae_ne_of_indepFun_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hYlaw : P.map Y = gaussianReal m v) (hv : v ≠ 0) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [← ae_map_iff (hX.prodMk hY).aemeasurable hm,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
    hYlaw, Measure.ae_prod_iff_ae_ae hm]
  apply Eventually.of_forall
  intro x
  rw [ae_iff]
  have hzero : gaussianReal m v {x} = 0 :=
    gaussianReal_absolutelyContinuous m hv (measure_singleton x)
  simpa [eq_comm] using hzero

/-- Maximum of the centered objective to the left of a cutoff, when it is attained. -/
noncomputable def leftHeight {Ω : Type*} (W : ℝ → Ω → ℝ) (a : ℚ) (ω : Ω) : ℝ :=
  (rationalSup (fun t => objective W ω t - W a ω) (fun q => q ≤ a)).toReal

/-- Maximum of the centered objective to the right of a cutoff, when it is attained. -/
noncomputable def rightHeight {Ω : Type*} (W : ℝ → Ω → ℝ) (b : ℚ) (ω : Ω) : ℝ :=
  (rationalSup (fun t => objective W ω t - W b ω) (fun q => b ≤ q)).toReal

private theorem measurable_leftHeight {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → ℝ} (hW : ∀ q : ℚ, Measurable (W q)) (a : ℚ) :
    Measurable (leftHeight W a) :=
  (measurable_rationalSup (fun q => ((hW q).sub_const _).sub (hW a)) _).ereal_toReal

private theorem measurable_rightHeight {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → ℝ} (hW : ∀ q : ℚ, Measurable (W q)) (b : ℚ) :
    Measurable (rightHeight W b) :=
  (measurable_rationalSup (fun q => ((hW q).sub_const _).sub (hW b)) _).ereal_toReal

/-- If both half-lines contain a global maximizer, the gap increment is forced
to equal the difference of the two centered heights. -/
theorem gap_eq_of_two_maxima {Ω : Type*} {W : ℝ → Ω → ℝ} {ω : Ω}
    (hc : Continuous (W · ω)) {x y : ℝ} {a b : ℚ}
    (ha : x ≤ (a : ℝ)) (hb : (b : ℝ) ≤ y)
    (hx : ∀ t, objective W ω t ≤ objective W ω x)
    (hy : ∀ t, objective W ω t ≤ objective W ω y) :
    leftHeight W a ω - rightHeight W b ω = W b ω - W a ω := by
  have hc' : Continuous (objective W ω) := hc.sub (continuous_id.pow 2)
  have hp (a : ℚ) :
      (fun q : ℚ => q ≤ a) = (fun q : ℚ => (q : ℝ) ≤ (a : ℝ)) := by
    funext q
    simp
  have hq (b : ℚ) :
      (fun q : ℚ => b ≤ q) = (fun q : ℚ => (b : ℝ) ≤ (q : ℝ)) := by
    funext q
    simp
  unfold leftHeight rightHeight
  rw [hp, hq, rationalSup_le_eq (hc'.sub continuous_const) ha
      (fun t _ => sub_le_sub_right (hx t) _),
    rationalSup_ge_eq (hc'.sub continuous_const) hb (fun t _ => sub_le_sub_right (hy t) _)]
  simp only [EReal.toReal_coe]
  rw [(hy x).antisymm (hx y)]
  ring

/-- Any distinct maximizers can be separated by a rational gap. Thus one Gaussian
increment, independent of the centered heights, rules out that pair. -/
theorem ae_chernoff_unique_of_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ} (hW : ∀ q : ℚ, Measurable (W q))
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hcoer : ∀ᵐ ω ∂P, Tendsto (objective W ω) (cocompact ℝ) atBot)
    (hlaw : ∀ a b : ℚ, a < b →
      P.map (fun ω => W b ω - W a ω) = gaussianReal 0 (Real.toNNReal ((b : ℝ) - a)))
    (hind : ∀ a b : ℚ, a < b →
      IndepFun (fun ω => leftHeight W a ω - rightHeight W b ω)
        (fun ω => W b ω - W a ω) P) :
    ∀ᵐ ω ∂P, ∃! x, ∀ t, objective W ω t ≤ objective W ω x := by
  have hgap : ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b →
      leftHeight W a ω - rightHeight W b ω ≠ W b ω - W a ω := by
    simp only [ae_all_iff]
    intro a b h
    have hab : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
    have hv : Real.toNNReal ((b : ℝ) - a) ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hab)).ne'
    exact ae_ne_of_indepFun_gaussian
      ((measurable_leftHeight hW a).sub (measurable_rightHeight hW b))
      ((hW b).sub (hW a)) (hind a b h) (hlaw a b h) hv
  filter_upwards [hcont, ae_chernoff_max hcont hcoer, hgap] with ω hc hm hg
  have sep (x y : ℝ) (h : x < y)
      (hx : ∀ t, objective W ω t ≤ objective W ω x)
      (hy : ∀ t, objective W ω t ≤ objective W ω y) : False := by
    obtain ⟨a, hxa, hay⟩ := exists_rat_btwn h
    obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
    have hab' : a < b := by exact_mod_cast hab
    exact hg a b hab' (gap_eq_of_two_maxima hc hxa.le hby.le hx hy)
  refine ⟨chernoff W ω, hm, ?_⟩
  intro x hx
  rcases lt_trichotomy x (chernoff W ω) with h | h | h
  · exact (sep _ _ h hx hm).elim
  · exact h
  · exact (sep _ _ h hm hx).elim

/-- Independence of all finite coordinate restrictions implies independence of
the entire process against the same random variable. -/
private theorem indepFun_pi_of_finset {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ} {Y : Ω → ℝ}
    (hX : ∀ i, Measurable (fun ω => X ω i)) (hY : Measurable Y)
    (hfin : ∀ s : Finset ι, IndepFun (fun ω (i : s) => X ω i) Y P) :
    IndepFun X Y P := by
  classical
  let m (i : ι) := MeasurableSpace.comap (fun ω => X ω i) (borel ℝ)
  let mfin (s : Finset ι) := ⨆ i : s, m i
  have hcomap (s : Finset ι) :
      MeasurableSpace.comap (fun ω (i : s) => X ω i) MeasurableSpace.pi = mfin s := by
    simp only [mfin, m, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def]
    rfl
  change Indep (MeasurableSpace.comap X MeasurableSpace.pi)
    (MeasurableSpace.comap Y (borel ℝ)) P
  have hfull : MeasurableSpace.comap X MeasurableSpace.pi = ⨆ s, mfin s := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    change (⨆ i, m i) = ⨆ s : Finset ι, ⨆ i : (↑s : Set ι), m (i : ι)
    apply le_antisymm
    · refine iSup_le fun i => ?_
      exact (le_iSup (fun j : (↑({i} : Finset ι) : Set ι) => m j)
        ⟨i, Finset.mem_singleton_self i⟩).trans (le_iSup mfin {i})
    · exact iSup_le fun s => iSup_le fun i : s => le_iSup m (i : ι)
  rw [hfull]
  refine indep_iSup_of_directed_le ?_ ?_ hY.comap_le ?_
  · intro s
    rw [← hcomap s]
    exact hfin s
  · exact fun s => iSup_le fun i : s => (hX i).comap_le
  · intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact iSup_le fun i : s =>
        le_iSup (fun j : (↑(s ∪ t) : Set ι) => m j)
          ⟨i, Finset.mem_union_left t i.property⟩
    · exact iSup_le fun i : t =>
        le_iSup (fun j : (↑(s ∪ t) : Set ι) => m j)
          ⟨i, Finset.mem_union_right s i.property⟩

/-- Center at the corresponding endpoint on either side of a rational gap. -/
def exteriorIncrement {Ω : Type*} (W : ℝ → Ω → ℝ) (a b : ℚ) (ω : Ω) (q : ℚ) : ℝ :=
  if q ≤ a then W q ω - W a ω else if b ≤ q then W q ω - W b ω else 0

/-- A finite-dimensional independence hypothesis is enough for the centered heights. -/
theorem indepFun_height_gap_of_finset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}
    (hW : ∀ q : ℚ, Measurable (W q)) {a b : ℚ} (hab : a < b)
    (hfin : ∀ s : Finset ℚ, IndepFun (fun ω (q : s) => exteriorIncrement W a b ω q)
      (fun ω => W b ω - W a ω) P) :
    IndepFun (fun ω => leftHeight W a ω - rightHeight W b ω)
      (fun ω => W b ω - W a ω) P := by
  classical
  have hcoord (q : ℚ) : Measurable (fun ω => exteriorIncrement W a b ω q) := by
    by_cases ha : q ≤ a
    · simpa only [exteriorIncrement, if_pos ha] using (hW q).sub (hW a)
    by_cases hb : b ≤ q
    · simpa only [exteriorIncrement, if_neg ha, if_pos hb] using (hW q).sub (hW b)
    · simp [exteriorIncrement, ha, hb]
  let height (p : ℚ → Prop) (x : ℚ → ℝ) : ℝ :=
    (⨆ q : ℚ, if p q then ((x q - (q : ℝ) ^ 2 : ℝ) : EReal) else ⊥).toReal
  have hheight (p : ℚ → Prop) : Measurable (height p) := by
    refine Measurable.ereal_toReal (Measurable.iSup fun q => ?_)
    by_cases hq : p q
    · have hqEval : Measurable (fun x : ℚ → ℝ => x q) := measurable_pi_apply q
      simpa only [if_pos hq] using (hqEval.sub_const ((q : ℝ) ^ 2)).coe_real_ereal
    · simp [hq]
  have hleft (ω : Ω) : height (· ≤ a) (exteriorIncrement W a b ω) = leftHeight W a ω := by
    unfold height leftHeight rationalSup
    congr 1
    refine iSup_congr fun q => ?_
    by_cases hq : q ≤ a
    · simp only [if_pos hq, exteriorIncrement, objective]
      congr 1
      ring
    · simp [hq]
  have hright (ω : Ω) : height (b ≤ ·) (exteriorIncrement W a b ω) = rightHeight W b ω := by
    unfold height rightHeight rationalSup
    congr 1
    refine iSup_congr fun q => ?_
    by_cases hq : b ≤ q
    · have hqa : ¬ q ≤ a := not_le.mpr (hab.trans_le hq)
      simp only [if_pos hq, exteriorIncrement, if_neg hqa, objective]
      congr 1
      ring
    · simp [hq]
  simpa only [Function.comp_def, Pi.sub_apply, hleft, hright, id_eq] using
    (indepFun_pi_of_finset hcoord ((hW b).sub (hW a)) hfin).comp
      ((hheight (· ≤ a)).sub (hheight (b ≤ ·))) measurable_id

/-- A measurable Chernoff selector with the almost-sure unique-argmax
specification, given the shell and finite-dimensional increment estimates. -/
theorem chernoff_spec_of_finset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}
    (hW : ∀ q : ℚ, Measurable (W q))
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {bound : ℕ → ℝ≥0∞} (hsum : (∑' n, bound n) ≠ ∞)
    (hgrid : ∀ (n : ℕ) (s : Finset ℚ), P {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧
      (n : ℝ) ^ 2 / 2 < W q ω} ≤ bound n)
    (hlaw : ∀ a b : ℚ, a < b →
      P.map (fun ω => W b ω - W a ω) = gaussianReal 0 (Real.toNNReal ((b : ℝ) - a)))
    (hfin : ∀ a b : ℚ, a < b → ∀ s : Finset ℚ,
      IndepFun (fun ω (q : s) => exteriorIncrement W a b ω q)
        (fun ω => W b ω - W a ω) P) :
    Measurable (chernoff W) ∧
      ∀ᵐ ω ∂P, ∀ x, (∀ t, objective W ω t ≤ objective W ω x) ↔ x = chernoff W ω := by
  refine ⟨measurable_chernoff hW, ?_⟩
  have hshell : (∑' n, P (shellFailure W n)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n =>
      measure_shellFailure_le_of_finset hcont n (hgrid n))
  have hcoer := ae_coercive_of_shell_bound hshell
  have huniq := ae_chernoff_unique_of_gap hW hcont hcoer hlaw
    (fun a b hab => indepFun_height_gap_of_finset hW hab (hfin a b hab))
  filter_upwards [ae_chernoff_max hcont hcoer, huniq] with ω hm hunique
  obtain ⟨z, _, hz⟩ := hunique
  intro x
  exact ⟨fun hx => (hz x hx).trans (hz _ hm).symm, fun hx => hx ▸ hm⟩

#print axioms chernoff_spec_of_finset
#print axioms indepFun_height_gap_of_finset
#print axioms measure_shellFailure_le_of_finset
#print axioms ae_continuous_twoSided
#print axioms continuous_twoSided
#print axioms indepFun_prod_copies
#print axioms measurable_chernoff
#print axioms ae_coercive_of_shell_bound
#print axioms ae_chernoff_max
#print axioms ae_chernoff_unique_of_gap

end GW.LEANBM
