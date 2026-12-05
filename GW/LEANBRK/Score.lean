import GW.LEANBRK.Band
import GW.LEANBRK.Entropy
import GW.LEANK2.Cut

/-! Affine decoding of the normalized exterior score on an oriented band. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace GW.LEANBRK

open LEANG1 LEANMIX
open GW.LEANPRE (bernsteinSq entropyMajorant)
open GW.LEANEMP (centeredCount)

noncomputable section

/-- Rescale the fitting ball on a band of length `w` to a unit-range
monotone function. The clipping extends the profile to all of ℝ. -/
def profile (F : ℝ → ℝ) (b w m : ℝ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((F (b+w*t) - (b-m))/(w+2*m)))

private theorem profile_mono {F : ℝ → ℝ} (hF : Monotone F)
    {b w m : ℝ} (hw : 0 < w) (hm : 0 < m) : Monotone (profile F b w m) := by
  intro s t hst
  have harg := hF (add_le_add_left (mul_le_mul_of_nonneg_left hst hw.le) b)
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right harg _) (by positivity)))

private theorem profile_range (F : ℝ → ℝ) (b w m t : ℝ) :
    profile F b w m t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem profile_decode {F : ℝ → ℝ} {b w m v : ℝ}
    (hw : 0 < w) (hm : 0 < m) (hv : v ∈ Icc b (b+w)) (hfit : |F v-v| ≤ m) :
    b-m + (w+2*m) * profile F b w m ((v-b)/w) = F v := by
  have hwidth : 0 < w+2*m := by positivity
  have hx : b + w * ((v-b)/w) = v := by field_simp
  have hf := abs_le.mp hfit
  have hlow : 0 ≤ (F v-(b-m))/(w+2*m) := div_nonneg (by linarith [hv.1]) hwidth.le
  have hupp : (F v-(b-m))/(w+2*m) ≤ 1 := (div_le_iff₀ hwidth).2 (by linarith [hv.2])
  rw [profile, hx, max_eq_right hlow, min_eq_right hupp]
  field_simp

private def coefficient (d m y v : ℝ) : ℝ :=
  (d^2 / |v-y|^2) / (2*m)

private theorem coefficient_bound {d m y v : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hgap : d ≤ |v-y|) : coefficient d m y v ≤ 1/(2*m) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ (sq_pos_of_pos (hd.trans_le hgap))).2
    (by simpa using pow_le_pow_left₀ hd.le hgap 2)

private def decoder (b w m d y v t : ℝ) : ℝ :=
  min (1/2) (max (-(1/2)) (coefficient d m y v * (b-m+(w+2*m)*t-v)))

private theorem decoder_measurable (b w m d y : ℝ) :
    Measurable (fun p : ℝ × ℝ => decoder b w m d y p.1 p.2) := by
  unfold decoder coefficient
  fun_prop

private theorem decoder_range (b w m d y v t : ℝ) :
    |decoder b w m d y v t| ≤ 1/2 :=
  abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem decoder_lip {b w m d y v s t : ℝ} (hw : 0 < w) (hm : 0 < m)
    (hd : 0 < d) (hgap : d ≤ |v-y|) (hst : s ≤ t) :
    0 ≤ decoder b w m d y v t - decoder b w m d y v s ∧
    decoder b w m d y v t - decoder b w m d y v s ≤
      ((w+2*m)/(2*m)) * (t-s) := by
  let k := coefficient d m y v
  have hk : 0 ≤ k := by dsimp [k, coefficient]; positivity
  have hc : 0 ≤ k*(w+2*m) := mul_nonneg hk (by positivity)
  have he (q : ℝ) : k * (b-m+(w+2*m)*q-v) =
      (k*(w+2*m))*q + k*(b-m-v) := by ring
  have h := (GW.LEANL1.clipped_affine_score (k*(w+2*m)) (k*(b-m-v)) s t hc hst).2.2
  unfold decoder
  simp only [show coefficient d m y v = k by rfl, he]
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hst))⟩
  rw [show (w+2*m)/(2*m) = (1/(2*m))*(w+2*m) by ring]
  exact mul_le_mul_of_nonneg_right (coefficient_bound hd hm hgap) (by positivity)

/-- The normalized linear term whose centered sum is needed on a moving slab. -/
def bandScore (upper : Bool) (A B : Set ℝ) (s t : ℝ) (F : ℝ → ℝ)
    (m d y : ℝ) : Observation → ℝ :=
  (eligible upper A B ∩ (fun o => (visits upper o).1) ⁻¹' Ioc s t).indicator
    (fun o => coefficient d m y (visits upper o).2 * (F (visits upper o).2 - (visits upper o).2))

private theorem decoder_exact {F : ℝ → ℝ} {b w m d y v : ℝ}
    (hw : 0 < w) (hm : 0 < m) (hd : 0 < d) (hgap : d ≤ |v-y|)
    (hv : v ∈ Icc b (b+w)) (hfit : |F v-v| ≤ m) :
    decoder b w m d y v (profile F b w m ((v-b)/w)) =
      coefficient d m y v * (F v - v) := by
  have hc : 0 ≤ coefficient d m y v := by unfold coefficient; positivity
  have hbound : |coefficient d m y v * (F v-v)| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ (1/(2*m))*m :=
        mul_le_mul (coefficient_bound hd hm hgap) hfit (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  rw [decoder, profile_decode hw hm hv hfit,
    max_eq_right (abs_le.mp hbound).1, min_eq_right (abs_le.mp hbound).2]

/-- Every admissible partner score is the actual reciprocal increment to first
order. This uses the same sign for lower and upper local visits. -/
theorem reciprocal_matches_band {F : ℝ → ℝ} {v x y m M : ℝ}
    (hm : 0 < m) (hfit : |F v-v| ≤ m) (hlevel : |x-y|+m ≤ M)
    (hgap : 4*M ≤ |v-y|) :
    |((x-F v)⁻¹ - (x-v)⁻¹) - (F v-v)/|v-y|^2| ≤
      6*m*M/|v-y|^3 := by
  have hM : m ≤ M := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hlevel
  have hpos : 0 < |v-y| := lt_of_lt_of_le (by linarith) hgap
  have hx := abs_le.mp (show |x-y| ≤ M by linarith)
  have hf := abs_le.mp hfit
  have hor : (v < x ∧ F v < x) ∨ (x < v ∧ x < F v) := by
    rcases le_total v y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
      left
      constructor <;> linarith [hx.1, hf.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
      right
      constructor <;> linarith [hx.2, hf.1]
  rw [GW.LEANP13.reciprocal_score_difference hor]
  exact GW.LEANP13.linearization_error hm.le hfit hlevel hpos hgap

/-- On a band disjoint from the local window, the two orientation masks select
exactly the middle partner selected by the existing half-open slab. -/
theorem slabPartner_middle_iff (upper : Bool) {W B : Set ℝ} {s t u v : ℝ}
    (hWB : Disjoint W B)
    (hp : (orient upper (u,v)).2 ∈ B) :
    GW.LEANK2.slabPartner W s t (.middle u v) =
      if (orient upper (u,v)).1 ∈ W ∩ Ioc s t then some (orient upper (u,v)).2 else none := by
  cases upper
  · change v ∈ B at hp
    have hv : v ∉ W := fun h => Set.disjoint_left.mp hWB h hp
    by_cases hl : s < u
    · by_cases hz : u ≤ t <;> by_cases hu : u ∈ W <;>
        simp [GW.LEANK2.slabPartner, GW.LEANJ4C.cutPartner, orient, hu, hv, hz, hl, not_le.mpr hl]
    · by_cases hz : u ≤ t <;> by_cases hu : u ∈ W <;>
        simp [GW.LEANK2.slabPartner, GW.LEANJ4C.cutPartner, orient, hu, hv, hz, hl, le_of_not_gt hl]
  · change u ∈ B at hp
    have hu : u ∉ W := fun h => Set.disjoint_left.mp hWB h hp
    by_cases hl : s < v
    · by_cases hz : v ≤ t <;> by_cases hv : v ∈ W <;>
        simp [GW.LEANK2.slabPartner, GW.LEANJ4C.cutPartner, orient, hu, hv, hz, hl, not_le.mpr hl]
    · by_cases hz : v ≤ t <;> by_cases hv : v ∈ W <;>
        simp [GW.LEANK2.slabPartner, GW.LEANJ4C.cutPartner, orient, hu, hv, hz, hl, le_of_not_gt hl]

/-- The squared-gap normalization acts only on the selected middle rows. -/
theorem bandScore_of_mem (upper : Bool) {A B : Set ℝ} {s t : ℝ} (F : ℝ → ℝ)
    (m d y : ℝ) {o : Observation}
    (ho : o ∈ eligible upper A B ∩ (fun o => (visits upper o).1) ⁻¹' Ioc s t) :
    bandScore upper A B s t F m d y o =
      (d^2/(2*m))*((F (visits upper o).2-(visits upper o).2)/|(visits upper o).2-y|^2) := by
  rw [bandScore, indicator_of_mem ho, coefficient]
  ring

/-- The true marked density is bounded by the design-density cap times the
sum of the two radii, in either orientation. -/
theorem marked_density_cap (upper : Bool) {J : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {Jmax y localRadius partnerRadius : ℝ}
    (hJmax : 0 ≤ Jmax) (hJ : J p ≤ Jmax)
    (hlocal : |(orient upper p).1-y| ≤ localRadius)
    (hpartner : |(orient upper p).2-y| ≤ partnerRadius) :
    ENNReal.ofReal (J p) * ENNReal.ofReal (p.2-p.1) ≤
      ENNReal.ofReal (Jmax*(localRadius+partnerRadius)) := by
  have hgap : p.2-p.1 ≤ localRadius+partnerRadius := by
    cases upper <;> simp only [orient, Bool.false_eq_true, if_false, if_true,
      Prod.swap] at hlocal hpartner <;>
      linarith [(abs_le.mp hlocal).1, (abs_le.mp hlocal).2,
        (abs_le.mp hpartner).1, (abs_le.mp hpartner).2]
  rw [ENNReal.ofReal_mul hJmax]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hJ) (ENNReal.ofReal_le_ofReal hgap)

/-- At every positive radius, the compact-ball scores have joint brackets
under the actual marked design. The same bounds work for the upper local
visit. The fit and both cut coordinates can share an arbitrary index. -/
theorem compact_band_inputs {ι : Type*} (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    [IsProbabilityMeasure (observationLaw μ id)]
    (upper : Bool) {a ℓ b w C m d y : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) (hC : 0 < C) (hm : 0 < m) (hd : 0 < d)
    (hcap : ∀ p ∈ orderedTriangle 0 1,
      orient upper p ∈ Icc a (a+ℓ) ×ˢ Icc b (b+w) →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2-p.1) ≤ ENNReal.ofReal C)
    (hgap : ∀ v ∈ Icc b (b+w), d ≤ |v-y|)
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (hfit : ∀ i v, v ∈ Icc b (b+w) → |F i v-v| ≤ m)
    (s t : ι → ℝ) (hcuts : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a+ℓ) :
    let P := observationLaw μ id
    let R := Real.sqrt (C*ℓ*w)
    let W := (w+2*m)/(2*m)
    let g i := bandScore upper (Icc a (a+ℓ)) (Icc b (b+w)) (s i) (t i) (F i) m d y
    (∀ i, Measurable (g i) ∧ Integrable (g i) P ∧
      bernsteinSq P (g i) ≤ ENNReal.ofReal (R^2)) ∧
    boundedEntropyMajorant P g (jointEntropy R W) := by
  intro P R W g
  let A := Icc a (a+ℓ)
  let B := Icc b (b+w)
  let E := eligible upper A B
  let τ : Observation → ℝ := fun o => (visits upper o).1
  let v : Observation → ℝ := fun o => (visits upper o).2
  let σ : Observation → ℝ := fun o => (v o-b)/w
  let D := fun (o : Observation) q => decoder b w m d y (v o) q
  let f : ι → ℝ → ℝ := fun i => profile (F i) b w m
  have hE : MeasurableSet E := measurable_eligible upper measurableSet_Icc measurableSet_Icc
  have hτ : Measurable τ := measurable_fst.comp (measurable_visits upper)
  have hv : Measurable v := measurable_snd.comp (measurable_visits upper)
  have hσ : Measurable σ := (hv.sub_const b).div_const w
  have hD : Measurable (fun p : Observation × ℝ => D p.1 p.2) := by
    have hp : Measurable (fun p : Observation × ℝ => (v p.1, p.2)) :=
      (hv.comp measurable_fst).prodMk measurable_snd
    have hd' : Measurable ((fun p : ℝ × ℝ => decoder b w m d y p.1 p.2) ∘
        (fun p : Observation × ℝ => (v p.1, p.2))) :=
      (decoder_measurable b w m d y).comp hp
    exact hd'
  have hM : 0 < C*ℓ*w := mul_pos (mul_pos hC hℓ) hw
  have hR : 0 < R := Real.sqrt_pos.mpr hM
  have hR2 : R^2 = C*ℓ*w := Real.sq_sqrt hM.le
  have hW : 1/2 ≤ W := (le_div_iff₀ (mul_pos two_pos hm)).2 (by linarith only [hw, hm])
  obtain ⟨hτdom, hσdom⟩ := marked_band_marginals μ hJ hμ upper hℓ hw hC.le hcap
  have hτ' : (P.restrict E).map τ ≤ ENNReal.ofReal (R^2/ℓ) • volume := by
    rw [hR2, show C*ℓ*w/ℓ = C*w by
      rw [show C*ℓ*w = (C*w)*ℓ by ring, mul_div_cancel_right₀ _ hℓ.ne']]
    exact hτdom
  have hσ' : (P.restrict E).map σ ≤
      ENNReal.ofReal (R^2) • (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [hR2]
    exact hσdom
  have hg (i : ι) :
      g i = (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (fun o => D o (f i (σ o))) := by
    ext o
    change (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator
      (fun p => coefficient d m y (v p) * (F i (v p)-v p)) o = _
    by_cases ho : o ∈ E ∩ τ ⁻¹' Ioc (s i) (t i)
    · have hB : v o ∈ B := ho.1.2.2
      simpa only [indicator_of_mem ho] using (decoder_exact hw hm hd (hgap _ hB)
        hB (hfit i _ hB)).symm
    · simp [indicator_of_not_mem ho]
  have hbound (i : ι) (o : Observation) : |g i o| ≤ 1/2 := by
    rw [hg i]
    by_cases ho : o ∈ E ∩ τ ⁻¹' Ioc (s i) (t i)
    · simpa only [indicator_of_mem ho] using decoder_range b w m d y (v o) (f i (σ o))
    · simp [indicator_of_not_mem ho]
  constructor
  · intro i
    have hmeas : Measurable (g i) := by
      rw [hg i]
      exact (hD.comp (measurable_id.prodMk
        ((profile_mono (hF i) hw hm).measurable.comp hσ))).indicator
          (hE.inter (hτ measurableSet_Ioc))
    refine ⟨hmeas, (integrable_const (1/2 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun o => by simpa only [Real.norm_eq_abs] using hbound i o), ?_⟩
    have hmass : P E ≤ ENNReal.ofReal (R^2) := by
      have h := hσ' univ
      rw [Measure.map_apply hσ MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ, Real.volume_Icc] at h
      simpa using h
    refine (GW.LEANL1.bernsteinSq_le_half_mass P hE (g i) (hbound i) ?_).trans ?_
    · intro o ho
      rw [hg i, indicator_of_not_mem (fun h => ho h.1)]
    · exact (mul_le_mul_left' hmass _).trans
        (mul_le_of_le_one_left' (by norm_num : ENNReal.ofReal (1/2 : ℝ) ≤ 1))
  · apply bounded_brackets _ hbound
    rw [funext hg]
    exact masked_decoded_brackets P hE hτ hσ hℓ hR hW hτ' hσ' D hD
      (fun o ho l u hlu => decoder_lip hw hm hd (hgap _ ho.2.2) hlu)
      (fun o q => decoder_range b w m d y (v o) q) f
      (fun i => profile_mono (hF i) hw hm) (fun i => profile_range (F i) b w m) s t hcuts

/-- The band-level centered bound on a common measurable event. A local
fitting ball supplies all partner-envelope hypotheses, including when the
fit is chosen after observing the sample. -/
theorem compact_band_centered {Ω ι : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (μ : Measure (Schedule 1))
    [IsProbabilityMeasure (observationLaw μ id)]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} {sample : Fin n → Ω → Observation} (hn : 0 < n)
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = observationLaw μ id)
    (upper : Bool) {a ℓ b w C m d y radius z : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) (hC : 0 < C) (hm : 0 < m) (hd : 0 < d) (hz : 0 < z)
    (hcap : ∀ p ∈ orderedTriangle 0 1,
      orient upper p ∈ Icc a (a+ℓ) ×ˢ Icc b (b+w) →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2-p.1) ≤ ENNReal.ofReal C)
    (hgap : ∀ v ∈ Icc b (b+w), d ≤ |v-y|)
    (hB : Icc b (b+w) ⊆ Icc (y-radius) (y+radius))
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (hfit : ∀ i, GW.LeanHalv.fitsOn (F i) y radius m)
    (s t : ι → ℝ) (hcuts : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a+ℓ) :
    let P := observationLaw μ id
    let E := 360*((w+2*m)/(2*m))+16
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ENNReal.ofReal (6*Real.exp (-z)) ∧
      ∀ ω ∉ bad, ∀ i, |centeredCount P (fun j => sample j ω)
        (bandScore upper (Icc a (a+ℓ)) (Icc b (b+w)) (s i) (t i) (F i) m d y)| ≤
          45*Real.sqrt (n*(C*ℓ*w)*(z+9*E+1)) + 4*(z+E) := by
  intro P E
  let R := Real.sqrt (C*ℓ*w)
  let W := (w+2*m)/(2*m)
  have hM : 0 < C*ℓ*w := mul_pos (mul_pos hC hℓ) hw
  have hR : 0 < R := Real.sqrt_pos.mpr hM
  have hR2 : R^2 = C*ℓ*w := Real.sq_sqrt hM.le
  have hW : 1/2 ≤ W := (le_div_iff₀ (mul_pos two_pos hm)).2 (by linarith only [hw, hm])
  have hE : 0 ≤ E := by change 0 ≤ 360*W+16; linarith
  obtain ⟨hball, hentropy⟩ := compact_band_inputs μ hJ hμ upper hℓ hw hC hm hd hcap hgap
    F hF (fun i _ hv => hfit i _ (hB hv)) s t hcuts
  obtain ⟨bad, hb, hmass, hgood⟩ := GW.LEANL1.centered_brackets Q P hs hind hlaw hn
    _ (jointEntropy R W) hR hE hz (jointEntropy_dyadic hR hW) hball hentropy.toEntropy
  rw [hR2] at hgood
  exact ⟨bad, hb, hmass, hgood⟩

#print axioms bandScore_of_mem
#print axioms marked_density_cap
#print axioms compact_band_inputs
#print axioms compact_band_centered
#print axioms reciprocal_matches_band
#print axioms slabPartner_middle_iff

end
end GW.LEANBRK
