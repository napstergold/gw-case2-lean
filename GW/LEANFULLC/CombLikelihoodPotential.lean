import GW.LEANH4.Direction

/-! The cumulative fitted likelihood score on the visits that enter the
occupied cell of each observation, as in S10.3. -/

open Set Finset

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANH1 LEANH4

noncomputable section

def combCellVisits : Cell → Finset ℝ
  | .inl t => {t}
  | .inr (.inl (t,u)) => {t,u}
  | .inr (.inr u) => {u}

def combActiveVisits {n : ℕ} (w : Sample n) : Finset ℝ :=
  univ.biUnion fun i => combCellVisits (reduce (w i))

def combPrefixDirection (F : ℝ → ℝ) (b x : ℝ) : ℝ :=
  if 0 < F x ∧ x ≤ b then 1 else 0

def combPrefixPotential {n : ℕ} (w : Sample n) (F : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∑ i, cellDerivative (combPrefixDirection F b) (reduce (w i)) / density F (w i)

private theorem cellDerivative_mul_of_eqOn (c : Cell) (V W : ℝ → ℝ) (s : ℝ)
    (h : ∀ x ∈ combCellVisits c, V x = s * W x) :
    cellDerivative V c = s * cellDerivative W c := by
  rcases c with t | ⟨t,u⟩ | u
  · exact h t (by simp [combCellVisits])
  · simp only [cellDerivative, h t (by simp [combCellVisits]), h u (by simp [combCellVisits]),
      mul_sub]
  · simp only [cellDerivative, h u (by simp [combCellVisits]), mul_neg]

private theorem comb_fit_trial_score {n : ℕ} {w : Sample n} {F G : ℝ → ℝ}
    (hF : F ∈ fits w) (hG : ValidCDF G) (b s : ℝ)
    (heq : ∀ x ∈ combActiveVisits w, G x - F x = s * combPrefixDirection F b x) :
    s * combPrefixPotential w F b ≤ 0 := by
  have hsign := fit_direction_nonpos (V := fun x => G x - F x) hF zero_lt_one (by
    intro θ hθ
    have hθ' : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
    have he (x : ℝ) : F x + θ * (G x - F x) = (1-θ)*F x + θ*G x := by ring
    simp only [he]
    constructor
    · exact (hF.1.1.const_mul hθ').add (hG.1.const_mul hθ.1)
    · intro x hx
      have h₁ := hF.1.2 x hx
      have h₂ := hG.2 x hx
      exact ⟨add_nonneg (mul_nonneg hθ' h₁.1) (mul_nonneg hθ.1 h₂.1),
        calc
          _ ≤ (1-θ)*1 + θ*1 := add_le_add (mul_le_mul_of_nonneg_left h₁.2 hθ')
            (mul_le_mul_of_nonneg_left h₂.2 hθ.1)
          _ = 1 := by ring⟩)
  unfold combPrefixPotential
  rw [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hsign
  rw [cellDerivative_mul_of_eqOn (reduce (w i)) _ _ s
    (fun x hx => heq x (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)), mul_div_assoc]

/-- Lower all positive fitted levels in the prefix by the same small
amount. At unused coordinates one can truncate the decrease at zero. -/
theorem comb_prefix_potential_nonneg {n : ℕ} {w : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits w) (b : ℝ) : 0 ≤ combPrefixPotential w F b := by
  classical
  let A := (combActiveVisits w).filter (fun x => 0 < F x)
  have hδ : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ A, d ≤ F x := by
    by_cases hA : A.Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image A F hA
      exact ⟨F x, (mem_filter.1 hx).2, hmin⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hA ⟨x, hx⟩).elim⟩
  obtain ⟨d, hd, hsmall⟩ := hδ
  let L (y : ℝ) := min y (max 0 (y-d))
  have hL : Monotone L := fun _ _ huv =>
    min_le_min huv (max_le_max le_rfl (sub_le_sub_right huv d))
  have hLy (y : ℝ) : L y ≤ y := min_le_left _ _
  let G (x : ℝ) := if x ≤ b then L (F x) else F x
  have hG : ValidCDF G := by
    constructor
    · intro x y hxy
      by_cases hy : y ≤ b
      · simpa only [G, if_pos hy, if_pos (hxy.trans hy)] using hL (hF.1.1 hxy)
      · by_cases hx : x ≤ b
        · simpa only [G, if_pos hx, if_neg hy] using (hLy (F x)).trans (hF.1.1 hxy)
        · simpa only [G, if_neg hx, if_neg hy] using hF.1.1 hxy
    · intro x hx
      obtain ⟨hx₀,hx₁⟩ := hF.1.2 x hx
      by_cases hb : x ≤ b
      · simp only [G, if_pos hb]
        exact ⟨le_min hx₀ (le_max_left _ _), (hLy (F x)).trans hx₁⟩
      · simpa only [G, if_neg hb] using And.intro hx₀ hx₁
  have hs := comb_fit_trial_score hF hG b (-d) (by
    intro x hx
    by_cases hb : x ≤ b
    · by_cases hp : 0 < F x
      · have hh := hsmall x (mem_filter.2 ⟨hx,hp⟩)
        simp [G, L, combPrefixDirection, hb, hp, max_eq_right (sub_nonneg.mpr hh),
          min_eq_right (sub_le_self _ hd.le)]
      · have hh := le_of_not_gt hp
        simp [G, L, combPrefixDirection, hb, hp, max_eq_left (by linarith : F x-d ≤ 0),
          min_eq_left hh]
    · simp [G, combPrefixDirection, hb])
  rw [neg_mul, neg_nonpos] at hs
  exact nonneg_of_mul_nonneg_right hs hd

/-- A strict fitted gap after the cut permits the reverse perturbation.
The cap can be one when there is no subsequent active visit. -/
theorem comb_prefix_potential_zero {n : ℕ} {w : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits w) {b cap : ℝ} (hcap : F b < cap) (hcap₁ : cap ≤ 1)
    (hnext : ∀ x ∈ combActiveVisits w, b < x → cap ≤ F x) :
    combPrefixPotential w F b = 0 := by
  let d := cap - F b
  have hd : 0 < d := sub_pos.mpr hcap
  let H (y : ℝ) := if 0 < y then max y (min cap (y+d)) else y
  have hH : Monotone H := by
    intro u v huv
    by_cases hu : 0 < u
    · simpa only [H, if_pos hu, if_pos (hu.trans_le huv)] using
        max_le_max huv (min_le_min le_rfl (add_le_add_right huv d))
    · by_cases hv : 0 < v
      · simpa only [H, if_neg hu, if_pos hv] using huv.trans (le_max_left v (min cap (v+d)))
      · simpa only [H, if_neg hu, if_neg hv] using huv
  have hG : ValidCDF (H ∘ F) := by
    refine ⟨hH.comp hF.1.1, fun x hx => ?_⟩
    obtain ⟨hy₀,hy₁⟩ := hF.1.2 x hx
    by_cases hp : 0 < F x
    · simp only [Function.comp_apply, H, if_pos hp]
      exact ⟨hy₀.trans (le_max_left _ _), max_le hy₁ ((min_le_left _ _).trans hcap₁)⟩
    · simpa only [Function.comp_apply, H, if_neg hp] using And.intro hy₀ hy₁
  have hs := comb_fit_trial_score hF hG b d (by
    intro x hx
    by_cases hp : 0 < F x
    · by_cases hb : x ≤ b
      · have hf := hF.1.1 hb
        have hxc : F x + d ≤ cap := by dsimp [d]; linarith
        simp [H, Function.comp_apply, hp, hb, combPrefixDirection, min_eq_right hxc,
          max_eq_right (le_add_of_nonneg_right hd.le)]
      · have hxc := hnext x hx (lt_of_not_ge hb)
        have hm : min cap (F x+d) ≤ F x := (min_le_left _ _).trans hxc
        simp [H, Function.comp_apply, hp, hb, combPrefixDirection, max_eq_left hm]
    · simp [H, hp, combPrefixDirection])
  exact le_antisymm (nonpos_of_mul_nonpos_right hs hd) (comb_prefix_potential_nonneg hF b)

#print axioms comb_prefix_potential_nonneg
#print axioms comb_prefix_potential_zero

end

end GW.LEANFULLC
