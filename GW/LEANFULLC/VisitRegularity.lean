import GW.LEANFULLC.VisitGeometry
import GW.LEANFULLC.Transport
import GW.LEANFULLC.RowCriterion

/-! Hölder bounds for the Jacobian and the reflected visit density. -/

open Function MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

private theorem holder_of_dist_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f : X → ℝ} {C γ : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (γ : ℝ)) :
    HolderOnWith C γ f s := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  simpa only [← dist_nndist, NNReal.coe_mul, NNReal.coe_rpow] using h x hx y hy

private theorem holder_of_exponent_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f : X → ℝ} {C α γ : ℝ≥0} (h : HolderOnWith C α f s) (hγα : γ ≤ α)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1) : HolderOnWith C γ f s := by
  apply holder_of_dist_le
  intro x hx y hy
  refine (h.dist_le hx hy).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  exact Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (hdiam x hx y hy) γ.coe_nonneg
    (NNReal.coe_le_coe.mpr hγα)

private theorem holder_mul_of_abs_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f g : X → ℝ} {Cf Cg Bf Bg γ : ℝ≥0}
    (hf : HolderOnWith Cf γ f s) (hg : HolderOnWith Cg γ g s)
    (hBf : ∀ x ∈ s, |f x| ≤ Bf) (hBg : ∀ x ∈ s, |g x| ≤ Bg) :
    HolderOnWith (Bf * Cg + Cf * Bg) γ (fun x => f x * g x) s := by
  apply holder_of_dist_le
  intro x hx y hy
  rw [Real.dist_eq, show f x * g x - f y * g y =
    f x * (g x - g y) + (f x - f y) * g y by ring]
  have hf' := hf.dist_le hx hy
  have hg' := hg.dist_le hx hy
  rw [Real.dist_eq] at hf' hg'
  calc
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Bf : ℝ) * ((Cg : ℝ) * dist x y ^ (γ : ℝ)) +
        ((Cf : ℝ) * dist x y ^ (γ : ℝ)) * (Bg : ℝ) :=
      add_le_add (mul_le_mul (hBf x hx) hg' (abs_nonneg _) Bf.coe_nonneg)
        (mul_le_mul hf' (hBg y hy) (abs_nonneg _) (by positivity))
    _ = _ := by push_cast; ring

/-- Reciprocation costs at most the inverse square of the density floor. -/
theorem holder_inverse_of_floor {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f : X → ℝ} {C γ c : ℝ≥0} (hf : HolderOnWith C γ f s) (hc : 0 < c)
    (hfloor : ∀ x ∈ s, (c : ℝ) ≤ f x) :
    HolderOnWith (c⁻¹ * c⁻¹ * C) γ (fun x => (f x)⁻¹) s := by
  apply holder_of_dist_le
  intro x hx y hy
  have hc' := NNReal.coe_pos.mpr hc
  have px := hc'.trans_le (hfloor x hx)
  have py := hc'.trans_le (hfloor y hy)
  have hx' := inv_nonneg.mpr px.le
  have hy' := inv_nonneg.mpr py.le
  have hcx := (inv_le_inv₀ px hc').mpr (hfloor x hx)
  have hcy := (inv_le_inv₀ py hc').mpr (hfloor y hy)
  have h := hf.dist_le hy hx
  rw [Real.dist_eq, dist_comm y x] at h
  rw [Real.dist_eq, inv_sub_inv' px.ne' py.ne', abs_mul, abs_mul, abs_of_nonneg hx',
    abs_of_nonneg hy']
  calc
    _ ≤ ((c : ℝ)⁻¹ * ((C : ℝ) * dist x y ^ (γ : ℝ))) * (c : ℝ)⁻¹ :=
      mul_le_mul (mul_le_mul hcx h (abs_nonneg _) (by positivity)) hcy
        hy' (by positivity)
    _ = _ := by push_cast; ring

noncomputable def reflectedQuantileDensity (Q f : ℝ → ℝ) (k : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  k (sortVisits (Prod.map Q Q p)) * ((f (Q p.1))⁻¹ * (f (Q p.2))⁻¹)

theorem reflectedQuantileDensity_eq_ordered {Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hQ : Monotone Q) {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    reflectedQuantileDensity Q f k p = LEANG1.quantileDensity Q f k p := by
  rw [reflectedQuantileDensity, sortVisits_eq_self (hQ hp), LEANG1.quantileDensity,
    div_eq_mul_inv, mul_inv]
  rfl

theorem reflectedQuantileDensity_symmetric (Q f : ℝ → ℝ) (k : ℝ × ℝ → ℝ) (x u : ℝ) :
    reflectedQuantileDensity Q f k (x,u) = reflectedQuantileDensity Q f k (u,x) := by
  simp only [reflectedQuantileDensity, Prod.map_apply, sortVisits]
  rw [min_comm (Q x), max_comm (Q x), mul_comm (f (Q x))⁻¹]

private theorem unit_dist_le_one {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist x y ≤ 1 := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- The same lemma applies on the whole probability square and on a
narrow strip. The exponent can be the smaller of the two physical exponents. -/
theorem reflected_quantile_holder {a b : ℝ} {Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    {s T : Set (ℝ × ℝ)} (hs : s ⊆ Icc (0 : ℝ) 1 ×ˢ Icc 0 1)
    {L Cf Ck α β γ c B : ℝ≥0} (hQ : LipschitzWith L Q)
    (hmap : MapsTo Q (Icc 0 1) (Icc a b))
    (hT : MapsTo (sortVisits ∘ Prod.map Q Q) s T)
    (hf : HolderOnWith Cf α f (Icc a b)) (hk : HolderOnWith Ck β k T)
    (hγα : γ ≤ α) (hγβ : γ ≤ β) (hc : 0 < c)
    (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x) (hcap : ∀ p ∈ T, |k p| ≤ B) :
    ∃ C : ℝ≥0, HolderOnWith C γ (reflectedQuantileDensity Q f k) s := by
  let w (x : ℝ) := (f (Q x))⁻¹
  have hw₀ : HolderOnWith (Cf * L ^ (α : ℝ)) α (f ∘ Q) (Icc 0 1) := by
    simpa only [mul_one] using hf.comp (hQ.holderWith.holderOnWith (Icc 0 1)) hmap
  have hw₁ := holder_inverse_of_floor hw₀ hc (fun x hx => hfloor (Q x) (hmap hx))
  have hw := holder_of_exponent_le hw₁ hγα (fun _ hx _ hy => unit_dist_le_one hx hy)
  have hB (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |w x| ≤ (c⁻¹ : ℝ≥0) := by
    have hcx := hfloor (Q x) (hmap hx)
    have hc' := NNReal.coe_pos.mpr hc
    rw [show w x = (f (Q x))⁻¹ from rfl, NNReal.coe_inv,
      abs_of_nonneg (inv_nonneg.mpr (hc'.le.trans hcx))]
    exact (inv_le_inv₀ (hc'.trans_le hcx) hc').mpr hcx
  have hwfst := hw.comp (LipschitzWith.prod_fst.holderWith.holderOnWith s) (fun p hp => (hs hp).1)
  have hwsnd := hw.comp (LipschitzWith.prod_snd.holderWith.holderOnWith s) (fun p hp => (hs hp).2)
  simp only [NNReal.one_rpow, mul_one] at hwfst hwsnd
  have hweights := holder_mul_of_abs_le hwfst hwsnd
    (fun p hp => hB p.1 (hs hp).1) (fun p hp => hB p.2 (hs hp).2)
  have hk₀ := hk.comp ((lipschitzWith_sorted_clock hQ).holderWith.holderOnWith s) hT
  simp only [mul_one] at hk₀
  have hk₁ := holder_of_exponent_le hk₀ hγβ (fun p hp q hq => by
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨unit_dist_le_one (hs hp).1 (hs hq).1, unit_dist_le_one (hs hp).2 (hs hq).2⟩)
  refine ⟨_, holder_mul_of_abs_le (Bg := c⁻¹ * c⁻¹) hk₁ hweights (fun p hp => hcap _ (hT hp)) (fun p hp => ?_)⟩
  change |w p.1 * w p.2| ≤ (c⁻¹ * c⁻¹ : ℝ≥0)
  rw [abs_mul, NNReal.coe_mul]
  exact mul_le_mul (hB _ (hs hp).1) (hB _ (hs hp).2) (abs_nonneg _) (by positivity)

#print axioms holder_inverse_of_floor
#print axioms reflectedQuantileDensity_eq_ordered
#print axioms reflectedQuantileDensity_symmetric
#print axioms reflected_quantile_holder

end GW.LEANFULLC
