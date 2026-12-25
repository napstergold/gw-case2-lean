import GW.LEANFULLA.ProfileAttainment

/-! The exact likelihood-ratio sandwich for the two frozen exteriors. -/

open Set

noncomputable section

namespace GW.LEANFULLA

/-- The whole log likelihood with the CDF held fixed outside the open
window. A pin, when present, constrains one additional CDF value. -/
def frozenProfile {a b : ℝ} {n : ℕ} (w : Sample a b n) (exterior : ℝ → ℝ)
    (l u : ℝ) (pin : Option (ℝ × ℝ)) : EReal :=
  ⨆ F : {F : ℝ → ℝ // IsCDF F ∧ EqOn F exterior (Ioo l u)ᶜ ∧
      ∀ p ∈ pin, F p.1 = p.2}, logLikelihood (likelihood w F)

theorem frozenProfile_le_free {a b l u : ℝ} {n : ℕ} (w : Sample a b n)
    (exterior : ℝ → ℝ) (pin : Option (ℝ × ℝ)) :
    frozenProfile w exterior l u pin ≤ freeProfile w := by
  apply iSup_le
  intro F
  exact le_iSup_of_le ⟨F,F.2.1⟩ le_rfl

theorem frozenProfile_le_pinned {a b l u t level : ℝ} {n : ℕ}
    (w : Sample a b n) (exterior : ℝ → ℝ) :
    frozenProfile w exterior l u (some (t,level)) ≤ pinnedProfile w t level := by
  apply iSup_le
  intro F
  exact le_iSup_of_le ⟨F,F.2.1,F.2.2.2 (t,level) (by simp)⟩ le_rfl

/-- Freezing the two actual global optima gives the exact inequalities
in (S11.2). The suprema use the full ordinary likelihood on each side. -/
theorem likelihoodRatio_frozen_sandwich {a b l u t level : ℝ} {n : ℕ} (w : Sample a b n)
    {Ffree Fpin : ℝ → ℝ}
    (hu : IsCDF Ffree) (hfree : logLikelihood (likelihood w Ffree) = freeProfile w)
    (hp : IsCDF Fpin) (hpin : Fpin t = level)
    (hpinned : logLikelihood (likelihood w Fpin) = pinnedProfile w t level) :
    let lower := frozenProfile w Fpin l u none - frozenProfile w Fpin l u (some (t,level))
    let upper := frozenProfile w Ffree l u none - frozenProfile w Ffree l u (some (t,level))
    lower + lower ≤ likelihoodRatio w t level ∧ likelihoodRatio w t level ≤ upper + upper := by
  have hPu : frozenProfile w Ffree l u none = freeProfile w := by
    refine le_antisymm (frozenProfile_le_free w Ffree none) ?_
    rw [← hfree]
    exact le_iSup_of_le ⟨Ffree,hu,(fun _ _ => rfl),by simp⟩ le_rfl
  have hPp : frozenProfile w Fpin l u (some (t,level)) = pinnedProfile w t level := by
    refine le_antisymm (frozenProfile_le_pinned w Fpin) ?_
    rw [← hpinned]
    have hpin' : ∀ p ∈ some (t,level), Fpin p.1 = p.2 := by
      intro p hp'
      have he : (t,level) = p := by simpa using hp'
      simpa only [← he] using hpin
    exact le_iSup_of_le ⟨Fpin,hp,(fun _ _ => rfl),hpin'⟩ le_rfl
  dsimp only [likelihoodRatio]
  rw [hPu,hPp]
  have hlo := EReal.sub_le_sub (frozenProfile_le_free (l := l) (u := u) w Fpin none)
    (le_refl (pinnedProfile w t level))
  have hhi := EReal.sub_le_sub (le_refl (freeProfile w))
    (frozenProfile_le_pinned (l := l) (u := u) (t := t) (level := level) w Ffree)
  exact ⟨add_le_add hlo hlo,add_le_add hhi hhi⟩

#print axioms likelihoodRatio_frozen_sandwich

end GW.LEANFULLA
