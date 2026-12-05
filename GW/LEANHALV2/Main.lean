import GW.LEANHALV2.Lattice
import GW.LEANHALV2.Margin

/-! Assemble the two single-scale comparisons on one original sample event. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANHALV2

open LEANG1 LEANMIX LEANG3 LEANJ4A LEANJ4C LEANFBALL LEANFBALL2 LEANTERM LEANH4 LEANJ5B

noncomputable section

private theorem reflect_grid {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ halvingGrid n) :
    1-s ∈ halvingGrid n := by
  obtain ⟨k,hk⟩ := hs
  change (k:ℝ)*halvingMesh n = s at hk
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hunit : (n:ℝ)^4 * halvingMesh n = 1 := by
    rw [halvingMesh, Real.rpow_neg hN.le, show (4:ℝ) = (4:ℕ) by norm_num,
      Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
  refine ⟨(n:ℤ)^4-k, ?_⟩
  change _ * halvingMesh n = 1-s
  push_cast
  rw [sub_mul, hunit, hk]

private theorem reflect_ball {F : ℝ → ℝ} {s d Δ : ℝ}
    (h : GW.LeanHalv.fitsOn F s d Δ) :
    GW.LeanHalv.fitsOn (reflectFit F) (1-s) d Δ := by
  intro t ht
  have ht' : 1-t ∈ Icc (s-d) (s+d) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [reflectFit, show 1-F (1-t)-t = -(F (1-t)-(1-t)) by ring, abs_neg]
  exact h _ ht'

/-- The residual signed fitted-exterior estimate, with the current halving
ball as input. The rectangle predicates can be used in its proof. -/
def PreliminaryExterior (design : Design) (y r B K m : ℝ) {n : ℕ} (row : Sample n) : Prop :=
  ∀ F ∈ fits row,
    weightedErrorSq design F ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) →
    GW.LeanHalv.fitsOn F y r (coarseRadius n) →
    ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2^k →
      ∀ s ∈ halvingGrid n, s ∈ Icc (y-r/4) (y+r/4) →
        GW.LeanHalv.fitsOn F s (halvingBuffer r n) (coarseRadius n / 2^k) →
        let Δ := coarseRadius n / 2^k
        let b := Δ*Real.log n^(2/5:ℝ)
        let T := (n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)
        (∀ c ∈ Icc s (s+3*Δ), -(m/8*T) ≤ fittedExterior row F s Δ b c) ∧
        (∀ c ∈ Icc (1-s) (1-s+3*Δ),
          -(m/8*T) ≤ fittedExterior (reflectSample row) (reflectFit F) (1-s) Δ b c)

/-- From compact sampling, the preliminary oracle tests, cut rounding,
discarded count and terminal comparison hold on one common row event in
both orientations. The only remaining score premise is the uniform
signed fitted exterior on the current halving ball. -/
theorem eventual_halving_margins_of_signed_exterior
    (design : Design) [IsProbabilityMeasure (design 1)]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : (design 1).map visitPair = originalDesign 0 1 J)
    {M κ q D y r B : ℝ} (hJ₀ : ∀ p, 0 ≤ J p) (hM : ∀ p, |J p| ≤ M)
    (hκ : 0 < κ) (hq : 0 < q) (hD : 0 < D) (hDq : D ≤ q)
    (hr : 0 < r) (hDr : D ≤ 3*r/4)
    (hy₀ : 2*q ≤ y-r/4) (hy₁ : 2*q ≤ 1-(y+r/4))
    (hpositive : ∀ t ∈ Icc (y-r) (y+r), ∀ v ∈ Icc (y-r) (y+r), t < v → κ ≤ J (t,v))
    (hexterior : ∀ K ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ row : Sample n,
      RectangleCounts (observationLaw (design 1) id) row (20*Real.log ((n:ℝ)+1)) →
      RectangleCounts (observationLaw ((design 1).map reverseVisits) id) (reflectSample row)
        (20*Real.log ((n:ℝ)+1)) →
      PreliminaryExterior design y r B K (κ*(1/20:ℝ)/384) row) :
    ∃ K > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw (design 1) id n) (ENNReal.ofReal δ) (HalvingMargins design y r B K) := by
  let μ := design 1
  let μ' := μ.map reverseVisits
  let J' (p : ℝ × ℝ) := J (1-p.2,1-p.1)
  let rate : ℝ := 1/20
  let Λ : ℝ := 1/3
  let α : ℝ := 2/5
  let m := κ*rate/384
  let V := 26*(4*M/q+4*M*Λ)
  let C := Real.exp (25/16) * ((q^2)⁻¹*(13*M+240) +
    ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960))
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (0,0))
  have hm : 0 < m := by dsimp [m,rate]; positivity
  have hrate : 0 < rate := by norm_num [rate]
  have hΛ : 0 ≤ Λ := by norm_num [Λ]
  have hα : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  have hC : 0 ≤ C := by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); dsimp [C,Λ]; positivity
  have hV : 0 ≤ V := by dsimp [V,Λ]; positivity
  have hD₁ : D ≤ 1 := by linarith
  obtain ⟨ε,hε,K,hK,hη,hεC,hbudget⟩ := eventual_comparison_budgets hm hC hV hM₀
  refine ⟨K,by linarith,fun δ hδ => ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hcoarse := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/5 by norm_num)).comp hnat
  have hlarge := ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hnat).eventually_ge_atTop (8*M)
  have hfailure := hnat.eventually_ge_atTop (56/δ)
  filter_upwards [eventually_gt_atTop (0:ℕ), hlarge, hcoarse.eventually_le_const (show 0 < min (q/4) (r/4) by positivity),
    eventual_preliminary_cutoff hα hα₁ hq hD hM₀ (show 0 < κ*rate/48 by positivity) hK,
    eventual_terminal_buffers hr hD hα, hbudget, hexterior K hK, hfailure] with
    n hn hlarge hsmall hscale hbuffers hbudget hext hfailure
  let A := Icc (y-r/4) (y+r/4)
  let A' := Icc ((1-y)-r/4) ((1-y)+r/4)
  let L := Real.log ((n:ℝ)+1)
  let β := ENNReal.ofReal (4/((n:ℝ)+1)^11) + ENNReal.ofReal (12/((n:ℝ)+1)^4) +
    ENNReal.ofReal (12/((n:ℝ)+1)^4)
  letI : IsProbabilityMeasure μ' := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  have hμ' : μ'.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμ
  have hA {z : ℝ} (hz : z ∈ A) : 2*q ≤ z ∧ 2*q ≤ 1-z :=
    ⟨hy₀.trans hz.1, by linarith [hz.2]⟩
  have hA' {z : ℝ} (hz : z ∈ A') : 2*q ≤ z ∧ 2*q ≤ 1-z :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hscale' Δ (hΔ : Δ ∈ Icc (fittingFloor K n) (coarseRadius n)) :
      let b := Δ*Real.log n^α
      0 < Δ ∧ 10*Δ ≤ b ∧ b ≤ q ∧ b ≤ D ∧ rate*L ≤ Real.log (D/b) ∧
        Real.log (1/b) ≤ Λ*L ∧ 4*M*b ≤ κ*rate*Δ*L/48 := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hscale.2 Δ hΔ
    exact ⟨h₀, by linarith, h₂,h₃,h₄,h₅,h₆.trans_eq (by ring)⟩
  have hposGeom {z a Δ t v : ℝ} (hz : z ∈ Icc (a-r/4) (a+r/4))
      (hΔ : Δ ∈ Icc (fittingFloor K n) (coarseRadius n))
      (ht : t ∈ comparisonWindow z Δ) (hv : v ∈ Icc (Δ*Real.log n^α) D) :
      t ∈ Icc (a-r) (a+r) ∧ z+v ∈ Icc (a-r) (a+r) ∧ t < z+v := by
    obtain ⟨hp,hb,_,_,_⟩ := hscale' _ hΔ
    have hs : Δ ≤ r/4 := hΔ.2.trans (hsmall.trans (min_le_right _ _))
    exact ⟨⟨by linarith [hz.1,ht.1],by linarith [hz.2,ht.2]⟩,
      ⟨by linarith [hz.1,hv.1],by linarith [hz.2,hv.2]⟩,by linarith [ht.2,hv.1]⟩
  have hsamp := preliminary_oracle_lattice μ hJ hμ hJ₀ hM hq hκ hrate hΛ hK hn hlarge A
    (fun z hz => ⟨by linarith [(hA hz).1],by linarith [(hA hz).2],by linarith [(hA hz).2]⟩)
    hscale.1 hscale' (fun z hz Δ hΔ t ht v hv =>
      let ⟨ht',hv',hlt⟩ := hposGeom hz hΔ ht hv
      hpositive t ht' (z+v) hv' hlt)
  have hsamp' := preliminary_oracle_lattice μ' hJ' hμ' (fun p => hJ₀ _) (fun p => hM _)
    hq hκ hrate hΛ hK hn hlarge A'
    (fun z hz => ⟨by linarith [(hA' hz).1],by linarith [(hA' hz).2],by linarith [(hA' hz).2]⟩)
    hscale.1 hscale' (fun z hz Δ hΔ t ht v hv => by
      obtain ⟨ht',hv',hlt⟩ := hposGeom hz hΔ ht hv
      exact hpositive (1-(z+v)) ⟨by linarith [hv'.2],by linarith [hv'.1]⟩
        (1-t) ⟨by linarith [ht'.2],by linarith [ht'.1]⟩ (by linarith))
  have hfail : β+β ≤ ENNReal.ofReal δ := by
    dsimp [β]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hN : 1 ≤ (n:ℝ)+1 := by linarith
    have h₄ : (n:ℝ)+1 ≤ ((n:ℝ)+1)^4 := by
      simpa using pow_le_pow_right₀ hN (show 1 ≤ (4:ℕ) by norm_num)
    have h₁₁ : (n:ℝ)+1 ≤ ((n:ℝ)+1)^11 := by
      simpa using pow_le_pow_right₀ hN (show 1 ≤ (11:ℕ) by norm_num)
    have hfour := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 12 by norm_num) (by positivity) h₄
    have heleven := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) (by positivity) h₁₁
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hbound : 56/((n:ℝ)+1) ≤ δ := by
      apply (div_le_iff₀ (by positivity)).2
      have hh := (div_le_iff₀ hδ).mp (show (56:ℝ)/δ ≤ n from hfailure)
      nlinarith only [hh,hδ]
    linarith only [hfour,heleven,hbound,
      show (2:ℝ)*(4/((n:ℝ)+1)+12/((n:ℝ)+1)+12/((n:ℝ)+1)) = 56/((n:ℝ)+1) by ring]
  refine (except_two_orientations μ hsamp hsamp').mono hfail ?_
  rintro row ⟨⟨hrect,horacle⟩,⟨hrect',horacle'⟩⟩
  intro F hF hweighted hcoarseFit k hk s hs hsA hlocal
  let Δ := coarseRadius n / 2^k
  let b := Δ*Real.log n^α
  let T := (n:ℝ)*Δ^2*L
  have hd : Δ ∈ Icc (fittingFloor K n) (coarseRadius n) := ⟨hk,
    div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))⟩
  obtain ⟨hΔ,hb,_,_,_,hlog,_⟩ := hscale' _ hd
  obtain ⟨_,hbd,hdD,hbuf⟩ := hbuffers Δ ⟨hΔ,hd.2⟩
  obtain ⟨hBern,hRound,hShort⟩ := hbudget Δ hd
  have hcubic : 1 ≤ (n:ℝ)*Δ^3 :=
    (one_le_pow₀ hK).trans (cubic_floor_of_fittingFloor hn (by linarith) hk)
  have hqΔ : 4*Δ ≤ q := by linarith only [hd.2.trans (hsmall.trans (min_le_left _ _))]
  have hlocalExt := hext row hrect hrect' F hF hweighted hcoarseFit k hk s hs hsA hlocal
  have build (ν : Measure (Schedule 1)) [IsProbabilityMeasure ν]
      (j : ℝ × ℝ → ℝ) (hj : Measurable j) (hν : ν.map visitPair = originalDesign 0 1 j)
      (hjM : ∀ p, |j p| ≤ M) {w : Sample n} {G : ℝ → ℝ} (hG : G ∈ fits w) {z : ℝ}
      (hz₀ : 2*q ≤ z) (hz₁ : 2*q ≤ 1-z)
      (hw : RectangleCounts (observationLaw ν id) w (20*L))
      (hfit : GW.LeanHalv.fitsOn G z (halvingBuffer r n) Δ)
      (hfitCoarse : ∀ t, |t-z| ≤ D → |G t-t| ≤ coarseRadius n)
      (ho : ∀ c ∈ Icc z (z+3*Δ),
        n*(κ*rate*Δ^2*L/384) -
            (2*Real.sqrt (n*(V*Δ*L)*(20*L))+(8/b)*(20*L)) -
            (2/b)*(12*n*M*halvingMesh n+36*(20*L)) ≤ retainedPrefixScore w id z Δ b c)
      (he : ∀ c ∈ Icc z (z+3*Δ), -(m/8*T) ≤ fittedExterior w G z Δ b c) :
      Nonempty (SamplePrefixMargin w G z (z-Δ/4)) := by
    refine preliminary_margin_on_rectangles ν hj hν hG hΔ hb hbd hdD hD₁ hq
      ⟨by linarith,by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith)
      (fun t ht => hfit t ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩)
      hfitCoarse hbuf hε hscale.1 hlog hcubic hM₀ (fun p _ => (le_abs_self _).trans (hjM p))
      hw hm hη hεC hShort ?_ he
    intro c hc
    have h := ho c hc
    have heq : (n:ℝ)*(κ*rate*Δ^2*L/384) = m*T := by dsimp [m,T]; ring
    rw [heq] at h
    change 2*Real.sqrt (n*(V*Δ*L)*(20*L))+(8/b)*(20*L) ≤ m/8*T at hBern
    change (2/b)*(12*n*M*halvingMesh n+36*(20*L)) ≤ m/8*T at hRound
    change 3*m/4*T ≤ retainedPrefixScore w id z Δ b c
    linarith only [h,hBern,hRound,show 3*m/4*T = m*T-m/8*T-m/8*T by ring]
  have hsA' : 1-s ∈ A' := ⟨by linarith [hsA.2],by linarith [hsA.1]⟩
  have hcoarseAt (t : ℝ) (ht : |t-s| ≤ D) : |F t-t| ≤ coarseRadius n :=
    hcoarseFit t ⟨by linarith [(abs_le.mp ht).1,hsA.1],by linarith [(abs_le.mp ht).2,hsA.2]⟩
  have hcoarseAt' (t : ℝ) (ht : |t-(1-s)| ≤ D) : |reflectFit F t-t| ≤ coarseRadius n := by
    have ht' : |1-t-s| ≤ D := by rw [show 1-t-s = -(t-(1-s)) by ring,abs_neg]; exact ht
    rw [reflectFit, show 1-F (1-t)-t = -(F (1-t)-(1-t)) by ring,abs_neg]
    exact hcoarseAt (1-t) ht'
  exact ⟨build μ J hJ hμ hM hF (hA hsA).1 (hA hsA).2 hrect hlocal hcoarseAt
      (horacle s hsA hs k hk) hlocalExt.1,
    build μ' J' hJ' hμ' (fun p => hM _) (reflect_mem_fits hF) (hA' hsA').1 (hA' hsA').2
      hrect' (reflect_ball hlocal) hcoarseAt' (horacle' (1-s) hsA' (reflect_grid hn hs) k hk) hlocalExt.2⟩

#print axioms eventual_halving_margins_of_signed_exterior

end
end GW.LEANHALV2
