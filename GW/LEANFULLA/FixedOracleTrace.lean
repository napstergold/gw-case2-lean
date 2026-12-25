import GW.LEANFULLA.FixedOracleFourier

/-! The anchored oracle at an arbitrary finite collection of window points. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open private scale_pos from GW.LEANJ2.SecondMoment
open private prefixReadout_differences from GW.LEANI1.Window

/-- Splitting at a common endpoint counts its mark exactly once. -/
theorem mixed_oracle_increment_split {y α z R : ℝ} {n : ℕ} (hn : 1 < (n:ℝ))
    (hb : 0 < cutoff α n) (hR : LEANI1.scale n*|R| < cutoff α n/2)
    {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ R) (c : Cell) :
    mixedOracleIncrement y α z a b n c + mixedOracleIncrement y α z b d n c =
      mixedOracleIncrement y α z a d n c := by
  let r := LEANI1.scale n
  let B := cutoff α n
  let P := Iio (y+B)
  let A := y+r*a
  let H := y+r*b
  let D := y+r*d
  let x := y+r*z
  have hr := (scale_pos hn).le
  have hAH : A ≤ H := add_le_add_left (mul_le_mul_of_nonneg_left hab hr) _
  have hHD : H ≤ D := add_le_add_left (mul_le_mul_of_nonneg_left hbd hr) _
  have hD : D < y+B := by
    have h := mul_le_mul_of_nonneg_left (hd.trans (le_abs_self R)) hr
    dsimp [D,r,B]
    linarith only [h,hR,hb]
  have hAD : Ioc A D ⊆ P := fun _ hu => hu.2.trans_lt hD
  have hleft : Ioc A H ⊆ Ioc A D := fun _ hu => ⟨hu.1,hu.2.trans hHD⟩
  have hright : Ioc H D ⊆ Ioc A D := fun _ hu => ⟨hAH.trans_lt hu.1,hu.2⟩
  change r*mixedMovingOracle y B (Ioc A H) (fun _ => x) c +
    r*mixedMovingOracle y B (Ioc H D) (fun _ => x) c =
      r*mixedMovingOracle y B (Ioc A D) (fun _ => x) c
  -- Keep the parent interval in all three indicators.
  rw [mixed_retained_subinterval_restrict hAD hleft, mixed_retained_subinterval_restrict hAD hright]
  let u := mixedRetainedCoordinate y B (Ioc A D) c
  change r*(Ioc A H).indicator _ u + r*(Ioc H D).indicator _ u = _
  by_cases h₁ : u ∈ Ioc A H
  · have h₂ : u ∉ Ioc H D := fun h => (not_lt_of_ge h₁.2) h.1
    simp only [indicator_of_mem h₁,indicator_of_not_mem h₂,mul_zero,add_zero]
  · by_cases h₂ : u ∈ Ioc H D
    · simp only [indicator_of_not_mem h₁,indicator_of_mem h₂,mul_zero,zero_add]
    · have h₃ : u ∉ Ioc A D := fun h =>
        (le_or_gt u H).elim (fun h' => h₁ ⟨h.1,h'⟩) (fun h' => h₂ ⟨h',h.2⟩)
      have hz := mixed_retained_subinterval_restrict hAD (Subset.rfl : Ioc A D ⊆ Ioc A D)
        (fun _ => x) c
      rw [show mixedRetainedCoordinate y B (Ioc A D) c = u from rfl,
        indicator_of_not_mem h₃] at hz
      simp only [indicator_of_not_mem h₁,indicator_of_not_mem h₂,hz,mul_zero,add_zero]

/-- The sample oracle, anchored at the lower edge of the window. -/
def mixedOracleWindow (y α z R : ℝ) (n : ℕ) (w : CellSample n) (q : ℝ) : ℝ :=
  ∑ i, mixedOracleIncrement y α z (-R) q n (w i)

theorem measurable_mixedOracleWindow (y α z R : ℝ) (n : ℕ) (q : ℝ) :
    Measurable (fun w => mixedOracleWindow y α z R n w q) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_mixedOracleIncrement y α z (-R) q n).comp (measurable_pi_apply i)

/-- Reading the oracle at arbitrary finite window points gives the
anchored Brownian score with its quadratic drift. -/
theorem tendsto_mixed_oracle_traces {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y α : ℝ} (hy : y ∈ Ioo 0 1)
    (hα : 1/3 < α) (hα' : α < 1) {R : ℝ} (hR : 0 ≤ R) (z : ℝ)
    {I : Type} [Fintype I] (q : I → LEANG4.Window R) :
    let σ := Real.sqrt (2*J (y,y)/3)
    Tendsto (fun n => (mixedOracleSampleProbability hμ n).map
      (measurable_pi_lambda _ (fun i => measurable_mixedOracleWindow y α z R n (q i))).aemeasurable)
      atTop (𝓝 (LEANI1.brownianProbability.map
        (measurable_pi_lambda _ (fun i =>
          (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic σ z (q i)).sub
          (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic σ z (-R)))).aemeasurable)) := by
  classical
  intro σ
  let G := insert (-R) (Finset.univ.image fun i => (q i : ℝ))
  have hG₀ : -R ∈ G := Finset.mem_insert_self ..
  have hG i : (q i : ℝ) ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hwin : ∀ x ∈ G, x ∈ Icc (-R) R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, by linarith⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (q i).property
  let m := G.card - 1
  have hcard : G.card = m + 1 := by
    have := Finset.card_pos.mpr ⟨_, hG₀⟩
    dsimp [m]
    omega
  let E := G.orderIsoOfFin hcard
  let u (j : Fin (m + 1)) : ℝ := E j
  have hu j : u j ∈ Icc (-R) R := hwin _ (E j).property
  have hum : Monotone u := fun _ _ hj => E.monotone hj
  have hzero : u 0 = -R := by
    apply le_antisymm _ (hu 0).1
    calc
      u 0 ≤ u (E.symm ⟨-R, hG₀⟩) := hum (Fin.zero_le _)
      _ = _ := congrArg Subtype.val (E.apply_symm_apply _)
  let cut (i : I) := E.symm ⟨q i, hG i⟩
  have hcut i : u (cut i) = q i := congrArg Subtype.val (E.apply_symm_apply _)
  let s (j : Fin m) := u j.castSucc
  let t (j : Fin m) := u j.succ
  have hst (j : Fin m) : s j ≤ t j := hum (by
    change (j : ℕ) ≤ (j : ℕ) + 1
    omega)
  have horder (i j : Fin m) (h : i < j) : t i ≤ s j := hum (by
    change (i : ℕ) + 1 ≤ (j : ℕ)
    exact h)
  have hlim := tendsto_mixed_oracle_increments hμ hy hα hα'
    (fun j => (hu j.succ).2) hst horder z
  let read := LEANFCLT3.prefixReadout cut
  have hread : Continuous read := LEANFCLT3.continuous_prefixReadout cut
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hread
  have heq (F : ℝ → ℝ) :
      read (fun j => F (t j) - F (s j)) = fun i => F (q i) - F (-R) := by
    funext i
    simpa only [read,t,s,Function.comp_apply,hcut,hzero] using
      prefixReadout_differences cut (F ∘ u) i
  have hα₀ : 0 < α := by linarith
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hgeom := eventually_cutoff_geometry (z := z) (R := R) hy.1 hy.2 hα₀
  have htgt : (LEANI1.brownianProbability.map
      (measurable_mixedBrownianIncrement σ z s t).aemeasurable).map hread.measurable.aemeasurable =
        LEANI1.brownianProbability.map (measurable_pi_lambda _ (fun i =>
          (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic σ z (q i)).sub
          (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic σ z (-R)))).aemeasurable := by
    apply Subtype.ext
    change Measure.map read (Measure.map (mixedBrownianIncrement σ z s t)
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair)) = Measure.map _ _
    rw [Measure.map_map hread.measurable (measurable_mixedBrownianIncrement σ z s t)]
    apply Measure.map_congr
    refine ae_of_all _ fun w => ?_
    have hinc : mixedBrownianIncrement σ z s t w = fun j =>
        LEANG5.oracleScore (B := LEANH3.continuousDyadic) σ z w (t j) -
        LEANG5.oracleScore (B := LEANH3.continuousDyadic) σ z w (s j) := by
      funext j
      unfold mixedBrownianIncrement LEANI1.brownianCell LEANG5.oracleScore
      ring
    simpa only [Function.comp_apply,hinc] using heq (LEANG5.oracleScore σ z w)
  rw [htgt] at hmap
  refine hmap.congr' ?_
  filter_upwards [hN,hgeom] with n hn ⟨hb,_,_,_,hRg⟩
  apply Subtype.ext
  change Measure.map read (Measure.map (mixedOracleIncrementSum y α z s t n)
    (cellSampleLaw μ n)) = Measure.map _ _
  rw [Measure.map_map hread.measurable (measurable_mixedOracleIncrementSum y α z s t n)]
  apply Measure.map_congr
  refine ae_of_all _ fun w => ?_
  have hsplit j : mixedOracleIncrementSum y α z s t n w j =
      mixedOracleWindow y α z R n w (t j) - mixedOracleWindow y α z R n w (s j) := by
    unfold mixedOracleIncrementSum mixedOracleWindow
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := mixed_oracle_increment_split (y := y) (z := z) hn hb hRg
      (hu j.castSucc).1 (hst j) (hu j.succ).2 (w i)
    exact eq_sub_of_add_eq' h
  have hanchor : mixedOracleWindow y α z R n w (-R) = 0 := by
    simp [mixedOracleWindow,mixedOracleIncrement,mixedMovingOracle,LEANFBALL.movingOracle]
  have hfun : mixedOracleIncrementSum y α z s t n w = fun j =>
      mixedOracleWindow y α z R n w (t j) - mixedOracleWindow y α z R n w (s j) := funext hsplit
  simpa only [Function.comp_apply,hfun,hanchor,sub_zero] using
    heq (mixedOracleWindow y α z R n w)

#print axioms mixed_oracle_increment_split
#print axioms tendsto_mixed_oracle_traces

end GW.LEANFULLA
