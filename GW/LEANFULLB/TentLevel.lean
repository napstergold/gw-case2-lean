import GW.LEANFULLB.LowerWindow
import Mathlib.Order.Interval.Set.OrdConnected

/-! The superlevel sets of the fitted tent support a layer-cake prefix bound. -/

open Set

namespace GW.LEANFULLB

theorem fitted_tent_strict_superlevel (a h s : ℝ) (hs : 0 ≤ s) (F : ℝ → ℝ) :
    {t | s < windowBump a h (F t)} = F ⁻¹' Ioo (a-h/2+s) (a+h/2-s) := by
  ext t
  simp only [mem_setOf_eq, windowBump, lt_max_iff, not_lt.mpr hs, false_or, mem_preimage, mem_Ioo]
  rw [show s < h/2 - |F t - a| ↔ |F t - a| < h/2 - s by
    constructor <;> intro hlevel <;> linarith, abs_lt]
  constructor <;> intro ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem fitted_tent_strict_superlevel_ordConnected (a h s : ℝ) (hs : 0 ≤ s)
    {F : ℝ → ℝ} (hF : Monotone F) : OrdConnected {t | s < windowBump a h (F t)} := by
  rw [fitted_tent_strict_superlevel a h s hs F]
  exact ordConnected_Ioo.preimage_mono hF

#print axioms fitted_tent_strict_superlevel
#print axioms fitted_tent_strict_superlevel_ordConnected

end GW.LEANFULLB
