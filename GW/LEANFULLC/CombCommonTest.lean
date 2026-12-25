import GW.LEANFULLC.CombCoreSmoothing
import GW.LEANFULLC.CombCutoff
import GW.LEANFULLC.CombPopulationTest
import GW.LEANFULLC.CombReturnQuotient

/-! One test for the core and both types of eliminated visits. -/

open Set

namespace GW.LEANFULLC

open private openRectangleBand openProfileRegion rectangle_open_range
  from GW.LEANFULLC.CombPopulationTest

def combStableMembership (E B : Set ℝ) (r : ℝ) : Prop :=
  ∀ x ∉ B, ∀ y, |y-x| ≤ r → (y ∈ E ↔ x ∈ E)

private theorem region_cutoff :
    ∃ A ≥ (0:ℝ), ∀ {E B : Set ℝ} {a b ε : ℝ},
      MeasurableSet E → E ⊆ Icc a b → 0 < ε → combStableMembership E B (ε/2) →
      ∃ χ : ℝ → ℝ, ContDiff ℝ 3 χ ∧
        (∀ x ∉ B, χ x = E.indicator (fun _ => 1) x) ∧
        (∀ x ∉ Icc (a-ε) (b+ε), χ x = 0) ∧
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j χ x| ≤ A*(ε⁻¹)^j) := by
  obtain ⟨A,hA,hs⟩ := comb_indicator_cutoff
  refine ⟨A,hA,?_⟩
  intro E B a b ε hE hsub hε hstab
  obtain ⟨χ,hχ,_,hχloc,hχD⟩ := hs hE hε
  refine ⟨χ,hχ,?_,?_,hχD⟩
  · intro x hx
    apply hχloc
    intro y hy
    by_cases hmem : x ∈ E
    · rw [indicator_of_mem ((hstab x hx y hy).2 hmem), indicator_of_mem hmem]
    · rw [indicator_of_not_mem (fun hyE => hmem ((hstab x hx y hy).1 hyE)),
        indicator_of_not_mem hmem]
  · intro x hx
    apply hχloc
    intro y hy
    apply indicator_of_not_mem
    intro hyE
    have hyab := hsub hyE
    have hd := abs_le.mp hy
    exact hx ⟨by linarith only [hyab.1,hd.2,hε],by linarith only [hyab.2,hd.1,hε]⟩

private noncomputable def returnTest (i : Fin 3) (p u : ℝ → ℝ) (x : ℝ) : ℝ :=
  combLinkTest (combCoreLaw i) p u x / combLinkDiagonal i p x

private theorem mul_region_indicator (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    f x * E.indicator (fun _ => 1) x = E.indicator f x := by
  by_cases hx : x ∈ E <;> simp [hx]

/-- The same smoothing on the core is used in both return quotients.
Away from the collars, the smooth test agrees with the exact
population test of this smoothed core input. -/
theorem comb_common_test {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ A ≥ (0:ℝ), ∀ {v : ℝ → ℝ} {removed B : Set ℝ} {V ε : ℝ} {L : NNReal},
      0 < ε → ε ≤ 1/100 → 0 ≤ V → MeasurableSet removed →
      LipschitzOnWith L v (core i) → (∀ x ∈ core i, |v x| ≤ V) →
      (Icc (coreStart i-ε) (coreStart i+1/10+ε) \ core i) ⊆ B →
      combStableMembership (openRectangleBand i) B (ε/2) →
      combStableMembership (openProfileRegion D i ∩ removed) B (ε/2) →
      ∃ u φ : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
        (∀ x, |u x| ≤ V) ∧ (∀ x ∈ core i, |u x-v x| ≤ (L:ℝ)*ε) ∧
        ContDiff ℝ 3 φ ∧ φ 0 = 0 ∧ φ 1 = 0 ∧
        (∀ x ∉ B, φ x = combPopulationTest D i removed u x) ∧
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j φ x| ≤ A*V*(ε⁻¹)^j) := by
  obtain ⟨C,hC,hcut⟩ := region_cutoff
  obtain ⟨G,hG,hcutCore⟩ := comb_interval_union_cutoff
  obtain ⟨U,hU,hsmooth⟩ := comb_core_smoothing_orders i
  obtain ⟨R,hR,hr⟩ := comb_return_quotient i (p := fun _ => 10) (P := 10)
    measurable_const (by norm_num) (fun _ _ => by norm_num)
  have hcopy := h
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hp,_,hpB,_⟩ := hcopy
  have hpM : Measurable (D.peakAt i) :=
    hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  obtain ⟨Q,hQ,hq⟩ := comb_return_quotient i hpM (P := 2/D.peakWidth) (by positivity)
    (fun x _ => hpB (x-coreStart i))
  let A := 8*U*G + 8*R*C + 8*Q*C
  refine ⟨A,by dsimp [A]; positivity, ?_⟩
  intro v removed B V ε L hε hε₁ hV hm hv hvB hcS hrS hqS
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  obtain ⟨u,huc,huL,huB,huclose,huD⟩ := hsmooth hε hV hv hvB
  obtain ⟨χc,hχc,_,hχcore,hχcz,hχcD⟩ := hcutCore ({()} : Finset Unit)
    (fun _ => coreStart i) (fun _ => coreStart i+1/10) hε
  have hs (J : Set ℝ) : (⋃ k ∈ ({()} : Finset Unit), (fun _ : Unit => J) k) = J := by
    ext y
    constructor
    · intro hy
      obtain ⟨_,_,hmem⟩ := mem_iUnion₂.mp hy
      exact hmem
    · exact fun hy => mem_iUnion₂.mpr ⟨(),by simp,hy⟩
  rw [hs] at hχcore hχcz
  have hχcE (x : ℝ) (hx : x ∉ B) : χc x = (core i).indicator (fun _ => 1) x := by
    by_cases hi : x ∈ core i
    · rw [indicator_of_mem hi]
      exact hχcore x hi
    · rw [indicator_of_not_mem hi]
      exact hχcz x (fun hm => hx (hcS ⟨hm,hi⟩))
  obtain ⟨χr,hχr,hχrE,hχrz,hχrD⟩ := hcut (E := openRectangleBand i) (a := 68/100) (b := 87/100) measurableSet_Ioo
    (fun _ hx => ⟨(rectangle_open_range hx).1.le,by linarith only [(rectangle_open_range hx).2]⟩) hε hrS
  obtain ⟨χq,hχq,hχqE,hχqz,hχqD⟩ := hcut (E := openProfileRegion D i ∩ removed) (a := 68/100) (b := 87/100)
    (((comb_profile_region h i).1.inter measurableSet_Ioo).inter hm)
    (fun _ hx => ⟨by linarith only [hx.1.2.1],hx.1.2.2.le⟩) hε hqS
  obtain ⟨hrc,hrB⟩ := hr huc.continuous.measurable hV (fun x _ => huB x)
  obtain ⟨hqc,hqB⟩ := hq huc.continuous.measurable hV (fun x _ => huB x)
  let a := fun x => u x*χc x
  let b := fun x => returnTest i (fun _ => 10) u x*χr x
  let c := fun x => returnTest i (D.peakAt i) u x*χq x
  let φ := a+b+c
  have ha : ContDiff ℝ 3 a := huc.mul hχc
  have haD (j : ℕ) (hj : j ≤ 3) (x : ℝ) : |iteratedDeriv j a x| ≤ 8*(U*V)*G*(ε⁻¹)^j :=
    comb_test_product_bound isOpen_univ huc.contDiffOn hχc.contDiffOn (mem_univ x)
      (mul_nonneg hU hV) hG hεinv (fun k hk => huD k hk x) (fun k hk => hχcD k hk x) hj
  let K := Icc (67/100 : ℝ) (88/100)
  have hKI : K ⊆ Ioo (65/100 : ℝ) (95/100) := fun _ hx =>
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hKsub {x : ℝ} : x ∈ Icc (68/100 - ε : ℝ) (87/100+ε) → x ∈ K := fun hx =>
    ⟨by linarith only [hx.1,hε₁],by linarith only [hx.2,hε₁]⟩
  have hχrz' (x : ℝ) (hx : x ∉ K) : χr x = 0 := hχrz x (fun hmem => hx (hKsub hmem))
  have hχqz' (x : ℝ) (hx : x ∉ K) : χq x = 0 := hχqz x (fun hmem => hx (hKsub hmem))
  obtain ⟨hb,hbD⟩ := comb_test_cutoff_product (K := K) isOpen_Ioo isClosed_Icc hKI hrc hχr
    hχrz' (mul_nonneg hR hV) hC hεinv hrB hχrD
  obtain ⟨hc,hcD⟩ := comb_test_cutoff_product (K := K) isOpen_Ioo isClosed_Icc hKI hqc hχq
    hχqz' (mul_nonneg hQ hV) hC hεinv hqB hχqD
  have hz (x : ℝ) (hw : x = 0 ∨ x = 1) : φ x = 0 := by
    have hzc : χc x = 0 := hχcz x (fun hx => by
      have hci : coreStart i ∈ core i := ⟨le_rfl,by linarith⟩
      have hcj : coreStart i+1/10 ∈ core i := ⟨by linarith,le_rfl⟩
      rcases hw with rfl | rfl
      · linarith only [hx.1,hε₁,(comb_core_range hci).1]
      · linarith only [hx.2,hε₁,(comb_core_range hcj).2])
    have hxK : x ∉ K := fun hx => by
      rcases hw with rfl | rfl
      · norm_num [K] at hx
      · norm_num [K] at hx
    simp only [φ, Pi.add_apply, a, b, c, hzc, hχrz' _ hxK, hχqz' _ hxK, mul_zero, add_zero]
  refine ⟨u,φ,huc,huL,huB,huclose,(ha.add hb).add hc,hz 0 (Or.inl rfl),
    hz 1 (Or.inr rfl),?_,?_⟩
  · intro x hx
    simp only [φ, Pi.add_apply, a, b, c, hχcE x hx, hχrE x hx, hχqE x hx]
    rw [mul_region_indicator (core i) u x,
      mul_region_indicator (openRectangleBand i) (returnTest i (fun _ => 10) u) x,
      mul_region_indicator (openProfileRegion D i ∩ removed) (returnTest i (D.peakAt i) u) x]
    rfl
  · intro j hj x
    have ha' : ContDiffAt ℝ j a x := (ha.of_le (by exact_mod_cast hj)).contDiffAt
    have hb' : ContDiffAt ℝ j b x := (hb.of_le (by exact_mod_cast hj)).contDiffAt
    have hc' : ContDiffAt ℝ j c x := (hc.of_le (by exact_mod_cast hj)).contDiffAt
    dsimp only [φ]
    have hab' : ContDiffAt ℝ j (a+b) x := ha'.add hb'
    rw [iteratedDeriv_add hab' hc', iteratedDeriv_add ha' hb']
    calc
      _ ≤ |iteratedDeriv j a x| + |iteratedDeriv j b x| + |iteratedDeriv j c x| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ _ := add_le_add (add_le_add (haD j hj x) (hbD j hj x)) (hcD j hj x)
      _ = A*V*(ε⁻¹)^j := by dsimp [A]; ring

#print axioms comb_common_test

end GW.LEANFULLC
