import GW.LEANFULLC.CombLawLinks

/-! Decompose the ordinary visit law into the components used in the
population score calculation of S10.2. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle originalDesign)

noncomputable section

def combInternalComponent (D : CombDesign) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  D.kappa * (D.bumpAt i z.1 * D.bumpAt i z.2)

def combOutsideComponent : ℝ × ℝ → ℝ :=
  (((Icc (0 : ℝ) (68/100) \ ⋃ i : Fin 3, core i) ∪ Icc (74/100) (75/100)) ×ˢ
    Icc (87/100) 1).indicator (fun _ => 1)

private theorem design_add {f g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z) :
    originalDesign 0 1 (f + g) = originalDesign 0 1 f + originalDesign 0 1 g := by
  have hfg : ENNReal.ofReal ∘ (f+g) = (ENNReal.ofReal ∘ f)+(ENNReal.ofReal ∘ g) :=
    funext fun z => ENNReal.ofReal_add (hf₀ z) (hg₀ z)
  unfold originalDesign
  rw [hfg,withDensity_add_right _ (ENNReal.measurable_ofReal.comp hg)]

private theorem design_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hm : ∀ i ∈ s, Measurable (f i)) (hn : ∀ i ∈ s, ∀ z, 0 ≤ f i z) :
    originalDesign 0 1 (∑ i ∈ s, f i) = ∑ i ∈ s, originalDesign 0 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [originalDesign, Function.comp_def]
  | insert i s his ih =>
      simp only [Finset.sum_insert his]
      have hsM : Measurable (∑ j ∈ s, f j) := by
        change Measurable (fun z => (∑ j ∈ s, f j) z)
        simp only [Finset.sum_apply]
        exact Finset.measurable_sum _ fun j hj => hm j (Finset.mem_insert_of_mem hj)
      rw [design_add hsM (hn i (Finset.mem_insert_self _ _)) (fun z => by
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun j hj => hn j (Finset.mem_insert_of_mem hj) z)]
      rw [ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
        (fun j hj => hn j (Finset.mem_insert_of_mem hj))]

private theorem component_sum {D : CombDesign} (z : ℝ × ℝ) (hz : z ∈ orderedTriangle 0 1) :
    D.density z =
      (∑ i : Fin 3, (combInternalComponent D i z + combRectangleComponent i z +
        D.profileComponent i z)) + combOutsideComponent z := by
  have hz' : z ∈ closedOrdered 0 1 :=
    ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2.1,hz.2.2.le⟩
  unfold CombDesign.density
  rw [indicator_of_mem hz']
  simp only [Finset.sum_add_distrib,CombDesign.profileComponent,Fin.sum_univ_three,
    CombDesign.profileRegion,CombDesign.profileHeight,combRectangleComponent,
    combInternalComponent,combOutsideComponent]
  norm_num
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [if_neg h20,if_neg h21]
  ring

/-- The first three summands for each core are its internal pairs, its
fixed rectangle, and its strip or filler profile. -/
theorem comb_visit_law_components {D : CombDesign} (h : D.allowed) :
    D.visitLaw = (∑ i : Fin 3, (originalDesign 0 1 (combInternalComponent D i) +
      (((combCoreLaw i).withDensity (fun _ => (10:ℝ≥0∞))).prod (combRectangleLink i)) +
      (((combCoreLaw i).withDensity (ENNReal.ofReal ∘ D.peakAt i)).prod (D.profileLink i)))) +
        originalDesign 0 1 combOutsideComponent := by
  have hk := (comb_kappa_pos h).le
  have hcopy := h
  obtain ⟨_,_,ht,_,_,_,_,_,hfill,_,_,_,hb,_,hb₀,_,hp,_,hp₀,_⟩ := hcopy
  have hbM (i : Fin 3) : Measurable (D.bumpAt i) :=
    hb.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hpM (i : Fin 3) : Measurable (D.peakAt i) :=
    hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hcM (i : Fin 3) : Measurable (combInternalComponent D i) :=
    measurable_const.mul (((hbM i).comp measurable_fst).mul ((hbM i).comp measurable_snd))
  have hrM (i : Fin 3) : Measurable (combRectangleComponent i) := by
    have hc : MeasurableSet (core i) := measurableSet_Icc
    exact measurable_const.indicator (hc.prod measurableSet_Icc)
  have hPM (i : Fin 3) : Measurable (D.profileComponent i) := by
    let R : Set (ℝ × ℝ) := Prod.snd ⁻¹' D.profileRegion i
    change Measurable (R.indicator (fun z : ℝ × ℝ => D.profileHeight i * D.peakAt i z.1))
    exact (measurable_const.mul ((hpM i).comp measurable_fst)).indicator
      (measurable_snd (comb_profile_region h i).1)
  have hoM : Measurable combOutsideComponent := measurable_const.indicator
    (((measurableSet_Icc.diff (MeasurableSet.iUnion
      (fun i : Fin 3 => (show MeasurableSet (core i) from measurableSet_Icc)))).union
        measurableSet_Icc).prod measurableSet_Icc)
  have hc₀ (i : Fin 3) (z : ℝ × ℝ) : 0 ≤ combInternalComponent D i z :=
    mul_nonneg hk (mul_nonneg (hb₀ _).1 (hb₀ _).1)
  have hr₀ (i : Fin 3) (z : ℝ × ℝ) : 0 ≤ combRectangleComponent i z :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hP₀ (i : Fin 3) (z : ℝ × ℝ) : 0 ≤ D.profileComponent i z := by
    unfold CombDesign.profileComponent
    apply indicator_nonneg _ _
    intro _ _
    refine mul_nonneg ?_ (hp₀ _).1
    unfold CombDesign.profileHeight
    split_ifs
    · exact hfill.le
    · exact div_nonneg (by norm_num) ht.le
  let f := fun i : Fin 3 => combInternalComponent D i + combRectangleComponent i + D.profileComponent i
  have hfM (i : Fin 3) : Measurable (f i) := ((hcM i).add (hrM i)).add (hPM i)
  have hf₀ (i : Fin 3) (z : ℝ × ℝ) : 0 ≤ f i z :=
    add_nonneg (add_nonneg (hc₀ i z) (hr₀ i z)) (hP₀ i z)
  have heq : (ENNReal.ofReal ∘ D.density) =ᵐ[volume.restrict (orderedTriangle 0 1)]
      ENNReal.ofReal ∘ ((∑ i : Fin 3, f i) + combOutsideComponent) := by
    have htri : MeasurableSet (orderedTriangle (0:ℝ) 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    filter_upwards [ae_restrict_mem (μ := volume) htri] with z hz
    change ENNReal.ofReal (D.density z) = ENNReal.ofReal (((∑ i : Fin 3, f i) + combOutsideComponent) z)
    simp only [Pi.add_apply,Finset.sum_apply]
    exact congrArg ENNReal.ofReal (component_sum z hz)
  calc
    _ = originalDesign 0 1 ((∑ i : Fin 3, f i) + combOutsideComponent) :=
      withDensity_congr_ae heq
    _ = (∑ i : Fin 3, originalDesign 0 1 (f i)) + originalDesign 0 1 combOutsideComponent := by
      rw [design_add hoM (fun z => by
        simp only [Finset.sum_apply]
        exact Finset.sum_nonneg fun i _ => hf₀ i z) (indicator_nonneg (fun _ _ => zero_le_one)),
        design_sum _ _ (fun i _ => hfM i) (fun i _ => hf₀ i)]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f]
      rw [design_add (f := combInternalComponent D i + combRectangleComponent i) (hPM i) (fun z => add_nonneg (hc₀ i z) (hr₀ i z)) (hP₀ i),
        design_add (hrM i) (hc₀ i) (hr₀ i),comb_profile_link_factor h,comb_rectangle_link_factor]

end

end GW.LEANFULLC
