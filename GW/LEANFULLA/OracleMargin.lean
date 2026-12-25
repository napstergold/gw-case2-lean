import GW.LEANFULLA.OracleLattice
import GW.LEANHALV2.Budgets

/-! The positive oracle margin on the preliminary halving scales. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2 LEANJ4A LEANTERM
open LEANG1 (reduce)
open LEANG3 (Except)
open private mixed_density_caps from GW.LEANFULLB.MixedBand

/-- With diagonal positivity, the observed mixed oracle has a positive
margin of order `n * Δ^2 * log (n+1)` simultaneously over the halving scales
and all real comparison cuts. The rectangle counts share its exception. -/
theorem mixed_oracle_margin_eventually {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1)
    (hpos : 0 < J (y₀,y₀)) :
    ∃ D > 0, ∃ m > 0, ∃ K ≥ (1 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (cellSampleLaw μ n)
        (ENNReal.ofReal (4/((n:ℝ)+1)^11) + ENNReal.ofReal (12/((n:ℝ)+1)^4))
        (fun row => RectangleCounts μ row ∧
          ∀ (s : LEANG1.Sample n), reduce ∘ s = row →
            ∀ y ∈ Icc (y₀-D) (y₀+D), y ∈ halvingGrid n →
              ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2^k →
                ∀ c ∈ Icc y (y+3*(coarseRadius n / 2^k)),
                  let Δ := coarseRadius n / 2^k
                  let b := Δ*Real.log n^(2/5:ℝ)
                  m*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)) ≤
                    retainedPrefixScore s id y Δ b c) := by
  obtain ⟨D,hD,κ,hκ,hleft,hright,hpositive⟩ :=
    mixed_oracle_positive_annulus hμ.2.2.2.2.2.1.continuousOn hy₀ hpos
  obtain ⟨M,hM,hs₀,hs₁,hJM⟩ := mixed_density_caps hμ
  let rate : ℝ := 1/20
  let Λ : ℝ := 1/3
  let α : ℝ := 2/5
  let m := κ*rate/384
  let V := 10*(4*M/D+4*M*Λ)
  have hm : 0 < m := by dsimp [m,rate]; positivity
  have hV : 0 ≤ V := by dsimp [V,Λ]; positivity
  have hrate : 0 < rate := by norm_num [rate]
  have hΛ : 0 ≤ Λ := by norm_num [Λ]
  have hα : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  obtain ⟨_,_,K,hK,_,_,hbudget⟩ := LEANHALV2.eventual_comparison_budgets hm
    (show (0:ℝ) ≤ 0 by norm_num) hV (show 0 ≤ 3*M by positivity)
  refine ⟨D,hD,m/2,half_pos hm,K,hK,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hcoarse := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/5 by norm_num)).comp hnat
  have hlarge := ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hnat).eventually_ge_atTop (8*(3*M))
  filter_upwards [eventually_gt_atTop (0:ℕ), hlarge, hcoarse.eventually_le_const (show 0 < D/3 by positivity),
    eventual_preliminary_cutoff hα hα₁ hD hD hM (show 0 < κ*rate/48 by positivity) hK,
    hbudget] with n hn hlarge hsmall hscale hbudget
  let A := Icc (y₀-D) (y₀+D)
  let L := Real.log ((n:ℝ)+1)
  have hA (y : ℝ) (hy : y ∈ A) : D ≤ y ∧ D ≤ 1-y ∧ D < 1-y :=
    ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.2]⟩
  have hscale' Δ (hΔ : Δ ∈ Icc (fittingFloor K n) (coarseRadius n)) :
      let b := Δ*Real.log n^α
      0 < Δ ∧ 10*Δ ≤ b ∧ b ≤ D ∧ b ≤ D ∧ rate*L ≤ Real.log (D/b) ∧
        Real.log (1/b) ≤ Λ*L ∧ 4*M*b ≤ κ*rate*Δ*L/48 := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hscale.2 Δ hΔ
    exact ⟨h₀,by linarith,h₂,h₃,h₄,h₅,h₆.trans_eq (by ring)⟩
  have hsamp := mixed_oracle_lattice hμ hM hJM hs₀ hs₁ hD hκ hrate hΛ hK hn hlarge A
    hA hscale.1 hscale' (fun y hy Δ hΔ t ht v hv =>
      let ⟨h₀,hb,_,_⟩ := hscale' Δ hΔ
      hpositive y hy h₀ hb (by linarith [hΔ.2, hsmall]) t ht v hv)
  refine hsamp.mono le_rfl ?_
  rintro row ⟨hrect,horacle⟩
  refine ⟨hrect, fun s hs y hy hygrid k hk c hc => ?_⟩
  let Δ := coarseRadius n / 2^k
  let T := (n:ℝ)*Δ^2*L
  have hΔ : Δ ∈ Icc (fittingFloor K n) (coarseRadius n) :=
    ⟨hk, div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))⟩
  obtain ⟨hBern,hround,_⟩ := hbudget Δ hΔ
  have hscore := horacle s hs y hy hygrid k hk c hc
  have hdrift : (n:ℝ)*(κ*rate*Δ^2*L/384) = m*T := by dsimp [m,T]; ring
  change m/2*T ≤ retainedPrefixScore s id y Δ (Δ*Real.log n^α) c
  change (n:ℝ)*(κ*rate*Δ^2*L/384) - _ - _ ≤
    retainedPrefixScore s id y Δ (Δ*Real.log n^α) c at hscore
  rw [hdrift] at hscore
  let b := Δ*Real.log n^α
  let E := 2*Real.sqrt (n*(V*Δ*L)*(20*L))+(8/b)*(20*L)
  let R := (2/b)*(12*n*(3*M)*halvingMesh n+36*(20*L))
  have hE : E ≤ m/8*T := hBern
  have hR : R ≤ m/8*T := hround
  change m*T-E-R ≤ retainedPrefixScore s id y Δ b c at hscore
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (by positivity) (zero_le_one.trans hscale.1)
  exact le_trans (by linarith only [hE,hR,mul_nonneg hm.le hT] : m/2*T ≤ m*T-E-R) hscore

#print axioms mixed_oracle_margin_eventually

end GW.LEANFULLA
