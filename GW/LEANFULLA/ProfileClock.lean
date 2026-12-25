import GW.LEANFULLA.ProfileGrid

/-! The ordinary free and pinned log likelihoods on the quantile clock. -/

open Function MeasureTheory ProbabilityTheory Set

noncomputable section

namespace GW.LEANFULLA

open private isCDF_comp from GW.LEANFULLA.Experiment

private theorem likelihood_pullback_clock {a b : ℝ} {n : ℕ} {H : ℝ → ℝ}
    (e : ℝ ≃o ℝ) (he : EqOn e H (Ioo a b)) (hH : StrictMonoOn H (Ioo a b))
    (hI : MapsTo H (Ioo a b) (Ioo 0 1)) (w : Sample a b n) (G : ℝ → ℝ) :
    likelihood w (G ∘ e) = LEANMIX.reducedLikelihood (quantileOccupied hH hI ∘ w) G := by
  have heI : MapsTo e (Ioo a b) (Ioo 0 1) := fun x hx => he hx ▸ hI hx
  rw [likelihood_transform (e.strictMono.strictMonoOn _) heI]
  unfold LEANMIX.fullLikelihood LEANMIX.reducedLikelihood
  apply Finset.prod_congr rfl
  intro i _
  have hsame : transformSchedule (e.strictMono.strictMonoOn _) heI (w i).2.1 =
      transformSchedule hH hI (w i).2.1 := by
    apply Subtype.ext
    funext j
    exact he ((w i).2.1.property.2 j)
  change LEANMIX.cellMass G (LEANMIX.occupied
    (transformSchedule (e.strictMono.strictMonoOn _) heI (w i).2.1) (w i).2.2) = _
  rw [hsame]
  rfl

/-- Changing to quantile time takes the exact pin at the interior target
to the exact pin at its quantile and preserves the full log profile. -/
theorem pinnedProfile_quantile {a b t : ℝ} {n : ℕ} (w : Sample a b n)
    (ht : t ∈ Ioo a b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf ν) (Icc a b))
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1))
    (l : ℝ) :
    pinnedProfile w t l =
      ⨆ G : {G : ℝ → ℝ // IsCDF G ∧ G (cdf ν t) = l},
        logLikelihood (LEANMIX.reducedLikelihood (quantileOccupied hH hI ∘ w) G) := by
  let Q := quantileOccupied hH hI ∘ w
  let fit (s : ℝ) := {F : ℝ → ℝ // IsCDF F ∧ F s = l}
  have hclock (G : ℝ → ℝ) : likelihood w (G ∘ e) = LEANMIX.reducedLikelihood Q G :=
    likelihood_pullback_clock e (he.mono Ioo_subset_Icc_self) hH hI w G
  have ht' : e t = cdf ν t := he (Ioo_subset_Icc_self ht)
  have hback (F : ℝ → ℝ) : (F ∘ e.symm) ∘ e = F := by funext u; simp
  have hset : let p := (fun F : fit t => logLikelihood (likelihood w F))
      let q := (fun G : fit (cdf ν t) => logLikelihood (LEANMIX.reducedLikelihood Q G))
      (⨆ F, p F) = ⨆ G, q G := by
    intro p q
    apply le_antisymm
    · apply iSup_le
      intro F
      have hpin : (F.val ∘ e.symm) (cdf ν t) = l := by
        rw [← ht', comp_apply, e.symm_apply_apply]
        exact F.property.2
      let G : fit (cdf ν t) := ⟨F.val ∘ e.symm, isCDF_comp F.property.1 e.symm, hpin⟩
      have hp : p F = q G := by
        change logLikelihood (likelihood w F.val) =
          logLikelihood (LEANMIX.reducedLikelihood Q (F.val ∘ e.symm))
        rw [← hclock, hback]
      exact hp.le.trans (le_iSup q G)
    · apply iSup_le
      intro G
      have hpin : (G.val ∘ e) t = l := by
        rw [comp_apply, ht']
        exact G.property.2
      let F : fit t := ⟨G.val ∘ e, isCDF_comp G.property.1 e, hpin⟩
      have hp : q G = p F := by
        change logLikelihood (LEANMIX.reducedLikelihood Q G.val) =
          logLikelihood (likelihood w (G.val ∘ e))
        rw [hclock]
      exact hp.le.trans (le_iSup p F)
  exact hset

#print axioms pinnedProfile_quantile

end GW.LEANFULLA
