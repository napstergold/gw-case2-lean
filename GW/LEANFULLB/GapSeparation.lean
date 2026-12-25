import GW.LEANFULLB.LowerWindow

/-! A close fit inside the target interval keeps the gaps to distant
partners uniformly positive. -/

open Set

namespace GW.LEANFULLB

/-- Closeness at the local endpoint and at the nearer edge of the target
interval is enough to control the fitted gap in either orientation. -/
theorem distant_partner_gap_lower {F : ℝ → ℝ} (hF : Monotone F)
    {l r t v d E : ℝ} (hd : 0 < d) (hE : 4*E ≤ d)
    (ht : t ∈ Icc (l+d) (r-d)) (hv : v ∉ Icc l r)
    (hc : |F t-t| ≤ E) (hl : |F l-l| ≤ E) (hr : |F r-r| ≤ E) :
    d/2 ≤ |v-t| ∧ d/2 ≤ |F v-F t| := by
  by_cases hv₀ : v < l
  · have hm := hF hv₀.le
    have hfit : d/2 ≤ F t-F v := by
      linarith [(abs_le.mp hc).1, (abs_le.mp hl).2, ht.1]
    exact ⟨by linarith [ht.1, neg_abs_le (v-t)],
      by linarith [neg_abs_le (F v-F t)]⟩
  · have hv₁ : r < v := lt_of_not_ge (fun h => hv ⟨le_of_not_gt hv₀,h⟩)
    have hm := hF hv₁.le
    have hfit : d/2 ≤ F v-F t := by
      linarith [(abs_le.mp hc).2, (abs_le.mp hr).1, ht.2]
    exact ⟨by linarith [ht.2, le_abs_self (v-t)], hfit.trans (le_abs_self _)⟩

#print axioms distant_partner_gap_lower

end GW.LEANFULLB
