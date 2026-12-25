import GW.LEANFULLC.CombEarlyCounts

/-! The four count bounds hold on the same sample at each construction cell. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

theorem comb_early_cell_count_failure {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (j : ℕ) (i : Fin (D.cells j)) :
    let s := D.spacing j
    let d := D.stripWidth j
    let z := D.center j i
    let a := z-s/2+s/8
    let N := (D.n j : ℝ)*D.a j/D.cells j
    sampleLaw μ id (D.n j) {w | ¬ (
      combSampleSlabCount w (z-2*d) (z-d) ∈ Icc (N/8) N ∧
      combSampleSlabCount w (z+d) (z+2*d) ∈ Icc (N/8) N ∧
      combSampleSlabCount w (z-d) (z+d) ≤ D.filler*D.theta*N ∧
      combSampleSlabCount w a (z-2*d) ≤ D.filler*N/4)} ≤
      ENNReal.ofReal (8*Real.exp (-(D.filler*D.theta*N)/1024)) := by
  intro s d z a N
  let n := D.n j
  let Z := combNonLeftMass D
  let M (x y : ℝ) := (n : ℝ)*(observationLaw μ id).real (combReturnSlab x y)
  let e := D.filler*D.theta*N
  let b := D.filler*N/4
  let P := sampleLaw μ id n
  let bad (x y B : ℝ) : Set (Sample n) := {w | B/12 ≤ |combSampleSlabCount w x y-M x y|}
  let t := 2*Real.exp (-e/1024)
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have ⟨_, _, hθ, hθmax, _, _, _, _, hε, hεmax, _⟩ := hD
  have he : 0 < e := by dsimp only [e]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hθε : D.filler*D.theta ≤ 1 :=
    (mul_le_mul hεmax hθmax hθ.le (by norm_num)).trans (by norm_num)
  have heN : e ≤ N := mul_le_of_le_one_left hN.le hθε
  have heb : e ≤ b := by
    dsimp only [e,b]
    have h := mul_le_mul_of_nonneg_right (show D.theta ≤ 1/4 by linarith only [hθmax])
      (mul_nonneg hε.le hN.le)
    linarith only [h]
  have hns : (n : ℝ)*s = N/4 := by
    change (n : ℝ)*(D.a j/4/(D.cells j : ℝ)) = (n : ℝ)*D.a j/D.cells j/4
    ring
  have hnd : (n : ℝ)*d = D.theta*N/16 := by
    change (n : ℝ)*(D.theta*s/4) = _
    calc
      _ = D.theta*((n : ℝ)*s)/4 := by ring
      _ = _ := by rw [hns]; ring
  obtain ⟨hE,hG,hL,hB⟩ := comb_early_cell_slab_masses hD μ hμ j i
  have hM (x y q : ℝ) (hp : observationLaw μ id (combReturnSlab x y) = ENNReal.ofReal q)
      (hq : 0 ≤ q) : M x y = (n : ℝ)*q := by
    simp only [M,measureReal_def,hp,ENNReal.toReal_ofReal hq]
  have hz₀ : ∀ p, 0 ≤ Z p := fun p => (by norm_num : (0:ℝ) ≤ 44/100).trans
    (comb_non_left_mass hD p).1
  have hw := (comb_strip_inside_cell hD j i).1
  have hd : 0 < d := hw
  have hs : 0 < s := by
    have hs' : 2*d ≤ s/16 := (comb_strip_inside_cell hD j i).2.1
    linarith only [hd,hs']
  have hmE : M (z-2*d) (z-d) = (N/2)*Z 1 := by
    rw [hM _ _ (2*s*Z 1) hE (mul_nonneg (by positivity) (hz₀ 1))]
    calc
      _ = 2*((n : ℝ)*s)*Z 1 := by ring
      _ = _ := by rw [hns]; ring
  have hmL : M (z+d) (z+2*d) = (N/2)*Z 2 := by
    rw [hM _ _ (2*s*Z 2) hL (mul_nonneg (by positivity) (hz₀ 2))]
    calc
      _ = 2*((n : ℝ)*s)*Z 2 := by ring
      _ = _ := by rw [hns]; ring
  have hmG : M (z-d) (z+d) = (e/8)*Z 0 := by
    rw [hM _ _ (2*d*D.filler*Z 0) hG (mul_nonneg (by positivity) (hz₀ 0))]
    calc
      _ = 2*((n : ℝ)*d)*D.filler*Z 0 := by ring
      _ = _ := by rw [hnd]; dsimp only [e]; ring
  have hbuffer : 0 ≤ 3*s/8-2*d := by
    have hs' : 2*d ≤ s/16 := (comb_strip_inside_cell hD j i).2.1
    linarith only [hs,hs']
  have hmB : M a (z-2*d) ≤ 3*b/8 := by
    rw [hM _ _ ((3*s/8-2*d)*D.filler*Z 0) hB
      (mul_nonneg (mul_nonneg hbuffer hε.le) (hz₀ 0))]
    calc
      (n : ℝ)*((3*s/8-2*d)*D.filler*Z 0) =
          ((n : ℝ)*(3*s/8-2*d)*D.filler)*Z 0 := by ring
      _ ≤ (n : ℝ)*(3*s/8)*D.filler*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hd]) (Nat.cast_nonneg _)) hε.le)
          (comb_non_left_mass hD 0).2 (hz₀ 0) (by positivity)
      _ = (3*((n : ℝ)*s)/8)*D.filler := by ring
      _ = _ := by rw [hns]; dsimp only [b]; ring
  have htooth (p : Fin 3) : (22:ℝ)*N/100 ≤ (N/2)*Z p ∧ (N/2)*Z p ≤ N/2 := by
    obtain ⟨hlo,hhi⟩ := comb_non_left_mass hD p
    have hlo' := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ N/2)
    have hhi' := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ N/2)
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hgap : M (z-d) (z+d) ≤ e/8 := by
    rw [hmG]
    exact mul_le_of_le_one_right (by positivity) (comb_non_left_mass hD 0).2
  have htail (x y B : ℝ) (hpos : 0 < B) (hlarge : e ≤ B) (hmean : M x y ≤ B) :
      P (bad x y B) ≤ ENNReal.ofReal t := by
    refine (comb_sample_slab_count_deviation μ n x y hpos hmean).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith only [hlarge])) (by norm_num))
  have htailE := htail (z-2*d) (z-d) N hN heN (by rw [hmE]; linarith only [(htooth 1).2,hN])
  have htailL := htail (z+d) (z+2*d) N hN heN (by rw [hmL]; linarith only [(htooth 2).2,hN])
  have htailG := htail (z-d) (z+d) e he le_rfl (by linarith only [hgap,he])
  have htailB := htail a (z-2*d) b hb heb (by linarith only [hmB,hb])
  let U := bad (z-2*d) (z-d) N ∪ bad (z+d) (z+2*d) N
  let V := bad (z-d) (z+d) e ∪ bad a (z-2*d) b
  have hU : P U ≤ ENNReal.ofReal t + ENNReal.ofReal t :=
    (measure_union_le _ _).trans (add_le_add htailE htailL)
  have hV : P V ≤ ENNReal.ofReal t + ENNReal.ofReal t :=
    (measure_union_le _ _).trans (add_le_add htailG htailB)
  refine (measure_mono (t := U ∪ V) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hU hV).trans_eq ?_))
  · intro w hbad
    classical
    by_cases hn : w ∈ U ∪ V
    · exact hn
    exfalso
    have hEn : w ∉ bad (z-2*d) (z-d) N := fun h => hn (Or.inl (Or.inl h))
    have hLn : w ∉ bad (z+d) (z+2*d) N := fun h => hn (Or.inl (Or.inr h))
    have hGn : w ∉ bad (z-d) (z+d) e := fun h => hn (Or.inr (Or.inl h))
    have hBn : w ∉ bad a (z-2*d) b := fun h => hn (Or.inr (Or.inr h))
    have hdist {x y B : ℝ} (h : w ∉ bad x y B) :=
      abs_lt.1 (lt_of_not_ge (show ¬ B/12 ≤ |combSampleSlabCount w x y-M x y| from h))
    obtain ⟨hel,heu⟩ := hdist hEn
    obtain ⟨hll,hlu⟩ := hdist hLn
    exact hbad ⟨⟨by linarith only [hel,hmE,(htooth 1).1,hN],
        by linarith only [heu,hmE,(htooth 1).2,hN]⟩,
      ⟨by linarith only [hll,hmL,(htooth 2).1,hN],
        by linarith only [hlu,hmL,(htooth 2).2,hN]⟩,
      by change combSampleSlabCount w (z-d) (z+d) ≤ e; linarith only [(hdist hGn).2,hgap,he],
      by change combSampleSlabCount w a (z-2*d) ≤ b; linarith only [(hdist hBn).2,hmB,hb]⟩
  · have ht : 0 ≤ t := by positivity
    rw [← ENNReal.ofReal_add ht ht, ← ENNReal.ofReal_add (add_nonneg ht ht) (add_nonneg ht ht)]
    congr 1
    dsimp only [t,e]
    ring

#print axioms comb_early_cell_count_failure

end

end GW.LEANFULLC
