import GW.LEANFULLA.JointOracleBrownian
import GW.LEANFULLA.FixedOracleTrace

/-! Joint convergence at arbitrary finite sets of cuts in the target windows. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private prefixReadout_differences from GW.LEANI1.Window

set_option maxHeartbeats 600000 in
/-- At each target, the trace is the sum of that target's preceding increments.
Each window may have different cut locations and different numbers of cuts. -/
theorem tendsto_mixed_joint_oracle_traces {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {d : ℕ} {y z : Fin d → ℝ}
    (hy : ∀ j, y j ∈ Ioo 0 1) (hyinj : Injective y)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1) {R : ℝ} (hR : 0 ≤ R)
    {I : Fin d → Type} [∀ j, Fintype (I j)] (q : (j : Fin d) → I j → LEANG4.Window R) :
    let σ := fun j => Real.sqrt (2*J (y j,y j)/3)
    Tendsto (fun n => (mixedOracleSampleProbability hμ n).map
      (measurable_pi_lambda _ (fun i : Sigma I =>
        measurable_mixedOracleWindow (y i.1) α (z i.1) R n (q i.1 i.2))).aemeasurable) atTop
      (𝓝 ((jointBrownianProbability d).map
        (measurable_pi_lambda _ (fun i : Sigma I =>
          (((LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic (σ i.1) (z i.1) (q i.1 i.2)).sub
            (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic (σ i.1) (z i.1) (-R))).comp
              (measurable_pi_apply i.1)))).aemeasurable)) := by
  classical
  intro σ
  let score := fun j => LEANG5.oracleScore (B := LEANH3.continuousDyadic) (σ j) (z j)
  let G (j : Fin d) := insert (-R) (Finset.univ.image fun i => (q j i : ℝ))
  have hG₀ j : -R ∈ G j := Finset.mem_insert_self ..
  have hG j i : (q j i : ℝ) ∈ G j :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hwin j : ∀ x ∈ G j, x ∈ Icc (-R) R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, by linarith⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (q j i).property
  let k j := (G j).card - 1
  have hcard j : (G j).card = k j + 1 := by
    have := Finset.card_pos.mpr ⟨_, hG₀ j⟩
    dsimp [k]
    omega
  let E j := (G j).orderIsoOfFin (hcard j)
  let u (j : Fin d) (i : Fin (k j + 1)) : ℝ := E j i
  have hu j i : u j i ∈ Icc (-R) R := hwin j _ (E j i).property
  have hum j : Monotone (u j) := fun _ _ hi => (E j).monotone hi
  have hzero j : u j 0 = -R := by
    apply le_antisymm _ (hu j 0).1
    calc
      u j 0 ≤ u j ((E j).symm ⟨-R, hG₀ j⟩) := hum j (Fin.zero_le _)
      _ = _ := congrArg Subtype.val ((E j).apply_symm_apply _)
  let cut (j : Fin d) (i : I j) := (E j).symm ⟨q j i, hG j i⟩
  have hcut j i : u j (cut j i) = q j i := congrArg Subtype.val ((E j).apply_symm_apply _)
  let s (j : Fin d) (i : Fin (k j)) := u j i.castSucc
  let t (j : Fin d) (i : Fin (k j)) := u j i.succ
  have hst j (i : Fin (k j)) : s j i ≤ t j i := hum j (by
    change (i : ℕ) ≤ (i : ℕ) + 1
    omega)
  have horder j (i l : Fin (k j)) (h : i < l) : t j i ≤ s j l := hum j (by
    change (i : ℕ) + 1 ≤ (l : ℕ)
    exact h)
  let e := (Fintype.equivFin (JointCut k)).symm
  obtain ⟨hs, hb, hlim⟩ := tendsto_mixed_joint_oracle_increments hμ (z := z) hy hyinj hα hα' e hst horder
  let read (x : Fin (Fintype.card (JointCut k)) → ℝ) (i : Sigma I) :=
    LEANFCLT3.prefixReadout (cut i.1) (fun j => x (e.symm ⟨i.1,j⟩)) i.2
  have hread : Continuous read := by
    apply continuous_pi
    intro i
    exact (continuous_apply i.2).comp ((LEANFCLT3.continuous_prefixReadout (cut i.1)).comp
      (continuous_pi fun j => continuous_apply (e.symm ⟨i.1,j⟩)))
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hread
  have hread_eq (F : Fin d → ℝ → ℝ) (i : Sigma I) :
      read (fun l => F (e l).1 (t (e l).1 (e l).2) - F (e l).1 (s (e l).1 (e l).2)) i =
        F i.1 (q i.1 i.2) - F i.1 (-R) := by
    let diff (b : JointCut k) := F b.1 (t b.1 b.2) - F b.1 (s b.1 b.2)
    change LEANFCLT3.prefixReadout (cut i.1) (fun j => diff (e (e.symm ⟨i.1,j⟩))) i.2 = _
    have hdiff : (fun j => diff (e (e.symm ⟨i.1,j⟩))) = fun j => diff ⟨i.1,j⟩ :=
      funext fun j => congrArg diff (e.apply_symm_apply ⟨i.1,j⟩)
    rw [hdiff]
    simpa only [diff,s,t,Function.comp_apply,hcut,hzero] using
      prefixReadout_differences (cut i.1) (F i.1 ∘ u i.1) i.2
  have hα₀ : 0 < α := by linarith
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hgeom j := LEANI1.eventually_cutoff_geometry (z := z j) (R := R)
    (hy j).1 (hy j).2 hα₀
  have hrLim (w : Fin d → LEANI1.BrownianPair) :
      read (fun l => mixedBrownianIncrement (σ (e l).1) (z (e l).1)
        (s (e l).1) (t (e l).1) (w (e l).1) (e l).2) =
      fun i : Sigma I => score i.1 (w i.1) (q i.1 i.2) - score i.1 (w i.1) (-R) := by
    have hinc (l : Fin (Fintype.card (JointCut k))) :
        mixedBrownianIncrement (σ (e l).1) (z (e l).1)
          (s (e l).1) (t (e l).1) (w (e l).1) (e l).2 =
          score (e l).1 (w (e l).1) (t (e l).1 (e l).2) -
          score (e l).1 (w (e l).1) (s (e l).1 (e l).2) := by
      unfold mixedBrownianIncrement LEANI1.brownianCell score LEANG5.oracleScore
      ring
    simp_rw [hinc]
    exact funext (hread_eq fun j => score j (w j))
  have hmapLim :
      ((jointBrownianProbability d).map hb.aemeasurable).map hread.measurable.aemeasurable =
        (jointBrownianProbability d).map
          (measurable_pi_lambda _ (fun i : Sigma I =>
            (((LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic (σ i.1) (z i.1) (q i.1 i.2)).sub
              (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic (σ i.1) (z i.1) (-R))).comp
                (measurable_pi_apply i.1)))).aemeasurable := by
    apply Subtype.ext
    change Measure.map read (Measure.map (fun w l =>
      mixedBrownianIncrement (σ (e l).1) (z (e l).1) (s (e l).1) (t (e l).1) (w (e l).1) (e l).2)
        (jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair))) =
      Measure.map (fun w (i : Sigma I) =>
        score i.1 (w i.1) (q i.1 i.2) - score i.1 (w i.1) (-R))
        (jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair))
    rw [Measure.map_map hread.measurable hb]
    exact Measure.map_congr (ae_of_all _ hrLim)
  rw [hmapLim] at hmap
  refine hmap.congr' ?_
  filter_upwards [hN,eventually_all.mpr hgeom] with n hn hg
  apply Subtype.ext
  change Measure.map read (Measure.map (mixedJointIncrementSum y z α (fun j => (e j).1)
    (fun j => s (e j).1 (e j).2) (fun j => t (e j).1 (e j).2) n) (cellSampleLaw μ n)) =
    Measure.map (fun w (i : Sigma I) =>
      mixedOracleWindow (y i.1) α (z i.1) R n w (q i.1 i.2)) (cellSampleLaw μ n)
  rw [Measure.map_map hread.measurable (hs n)]
  apply Measure.map_congr
  refine ae_of_all _ fun w => ?_
  have hsplit j i : (∑ a : Fin n,
      mixedOracleIncrement (y j) α (z j) (s j i) (t j i) n (w a)) =
      mixedOracleWindow (y j) α (z j) R n w (t j i) -
      mixedOracleWindow (y j) α (z j) R n w (s j i) := by
    rcases hg j with ⟨hb',_,_,_,hR'⟩
    unfold mixedOracleWindow
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact eq_sub_of_add_eq' (mixed_oracle_increment_split (y := y j) (z := z j) hn hb' hR'
      (hu j i.castSucc).1 (hst j i) (hu j i.succ).2 (w a))
  have hanchor j : mixedOracleWindow (y j) α (z j) R n w (-R) = 0 := by
    simp [mixedOracleWindow,mixedOracleIncrement,mixedMovingOracle,LEANFBALL.movingOracle]
  have hfun : mixedJointIncrementSum y z α (fun j => (e j).1)
      (fun j => s (e j).1 (e j).2) (fun j => t (e j).1 (e j).2) n w =
      (fun j => mixedOracleWindow (y (e j).1) α (z (e j).1) R n w (t (e j).1 (e j).2) -
        mixedOracleWindow (y (e j).1) α (z (e j).1) R n w (s (e j).1 (e j).2)) :=
    funext fun j => hsplit (e j).1 (e j).2
  funext i
  simpa only [Function.comp_apply,hfun,hanchor,sub_zero] using
    hread_eq (fun j => mixedOracleWindow (y j) α (z j) R n w) i

#print axioms tendsto_mixed_joint_oracle_traces

end GW.LEANFULLA
