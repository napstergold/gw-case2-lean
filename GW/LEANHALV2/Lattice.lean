import GW.LEANHALV2.Rounding
import GW.LEANFBALL2.Event
import GW.LEANFBALL2.Scales

/-! Resolve the finite oracle tests into the exact halving centres and scales. -/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANHALV2

open LEANG1 LEANMIX LEANG3 LEANJ4A LEANFBALL LEANFBALL2 LEANTERM

noncomputable section

private def meshPoint {n : ℕ} (j : Fin (n^4+1)) : ℝ :=
  (j.val : ℝ) * halvingMesh n

private theorem mesh_normalization {n : ℕ} (hn : 0 < n) :
    (n^4 : ℕ) * halvingMesh n = (1 : ℝ) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [halvingMesh, Real.rpow_neg h.le, show (4:ℝ) = (4:ℕ) by norm_num,
    Real.rpow_natCast, Nat.cast_pow, mul_inv_cancel₀ (by positivity)]

private theorem mesh_point_mem {n : ℕ} (hn : 0 < n) (j : Fin (n^4+1)) :
    meshPoint j ∈ Icc (0 : ℝ) 1 := by
  have h : 0 ≤ halvingMesh n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hj : j.val ≤ n^4 := Nat.le_of_lt_succ j.isLt
  exact ⟨mul_nonneg (Nat.cast_nonneg _) h, (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hj) h).trans_eq (mesh_normalization hn)⟩

private theorem mesh_point_of_mem {n : ℕ} (hn : 0 < n) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (hygrid : y ∈ halvingGrid n) :
    ∃ j : Fin (n^4+1), meshPoint j = y := by
  have hm : 0 < halvingMesh n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨k, hk⟩ := hygrid
  change (k:ℝ)*halvingMesh n = y at hk
  have hk₀ : (0:ℝ) ≤ k := nonneg_of_mul_nonneg_left (hk ▸ hy.1) hm
  have hkn : (k:ℝ) ≤ ((n^4 : ℕ) : ℝ) := le_of_mul_le_mul_right
    (calc (k:ℝ)*halvingMesh n = y := hk
          _ ≤ 1 := hy.2
          _ = _ := (mesh_normalization hn).symm) hm
  have hkcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by exact_mod_cast hk₀)
  have hkbound : k.toNat ≤ n^4 := by exact_mod_cast (show (k.toNat : ℝ) ≤ ((n^4 : ℕ) : ℝ) by
    rw [← Int.cast_natCast, hkcast]; exact hkn)
  refine ⟨⟨k.toNat, Nat.lt_succ_of_le hkbound⟩, ?_⟩
  change (k.toNat:ℝ)*halvingMesh n = y
  rwa [← Int.cast_natCast, hkcast]

private theorem mesh_cut_above {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ j : Fin (n^4+1), c ≤ meshPoint j ∧ meshPoint j - c ≤ halvingMesh n := by
  let m := halvingMesh n
  have hm : 0 < m := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hnorm : ((n^4 : ℕ) : ℝ)*m = 1 := mesh_normalization hn
  have hidx : ⌈c/m⌉₊ ≤ n^4 := Nat.ceil_le.mpr ((div_le_iff₀ hm).mpr (hnorm ▸ hc.2))
  have hlo := mul_le_mul_of_nonneg_right (Nat.le_ceil (c/m)) hm.le
  have hhi := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hc.1 hm.le)).le hm.le
  rw [div_mul_cancel₀ _ hm.ne'] at hlo
  rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at hhi
  exact ⟨⟨⌈c/m⌉₊, Nat.lt_succ_of_le hidx⟩, hlo, by dsimp [meshPoint, m] at hhi ⊢; linarith⟩

private theorem halving_step_le_sample {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : 1 ≤ K)
    {k : ℕ} (hk : fittingFloor K n ≤ coarseRadius n / 2^k) : k ≤ n := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (n:ℝ)^(-(1/3):ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hpow : (n:ℝ)^(-(1/3):ℝ) * (n:ℝ)^(2/15:ℝ) = coarseRadius n := by
    rw [← Real.rpow_add hn₀, coarseRadius]
    norm_num
  have hk' := (le_mul_of_one_le_left ha.le hK).trans hk
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^k), ← hpow] at hk'
  have h₂ := le_of_mul_le_mul_left hk' ha
  have hn' : (n:ℝ)^(2/15:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁
      (show (2/15:ℝ) ≤ 1 by norm_num)
  have hkn : (2:ℕ)^k ≤ n := by exact_mod_cast h₂.trans hn'
  exact (Nat.lt_two_pow_self (n := k)).le.trans hkn

/-- For the finite oracle test family, centre and rounded cut are unit mesh
points, and only scales above the deterministic halving floor are used.
The conclusion reinstates every real cut in the full comparison window. -/
theorem preliminary_oracle_lattice (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M κ q D rate Λ K α : ℝ} (hJ₀ : ∀ p, 0 ≤ J p) (hM : ∀ p, |J p| ≤ M)
    (hq : 0 < q) (hκ : 0 < κ) (hrate : 0 < rate) (hΛ : 0 ≤ Λ) (hK : 1 ≤ K)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*M ≤ (n:ℝ)^3)
    (A : Set ℝ) (hA : ∀ y ∈ A, q ≤ y ∧ q ≤ 1-y ∧ D ≤ 1-y)
    (hL : 1 ≤ Real.log ((n:ℝ)+1))
    (hscale : ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
      let b := Δ*Real.log n^α
      0 < Δ ∧ 10*Δ ≤ b ∧ b ≤ q ∧ b ≤ D ∧
        rate*Real.log ((n:ℝ)+1) ≤ Real.log (D/b) ∧
        Real.log (1/b) ≤ Λ*Real.log ((n:ℝ)+1) ∧
        4*M*b ≤ κ*rate*Δ*Real.log ((n:ℝ)+1)/48)
    (hpositive : ∀ y ∈ A, ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
      ∀ t ∈ comparisonWindow y Δ, ∀ v ∈ Icc (Δ*Real.log n^α) D, κ ≤ J (t,y+v)) :
    let L := Real.log ((n:ℝ)+1)
    let β := ENNReal.ofReal (4/((n:ℝ)+1)^11) + ENNReal.ofReal (12/((n:ℝ)+1)^4)
    Except (sampleLaw μ id n) (β + ENNReal.ofReal (12/((n:ℝ)+1)^4))
      (fun row => RectangleCounts (observationLaw μ id) row (20*L) ∧
        ∀ y ∈ A, y ∈ halvingGrid n → ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2^k →
          ∀ c ∈ Icc y (y+3*(coarseRadius n / 2^k)),
            let Δ := coarseRadius n / 2^k
            let b := Δ*Real.log n^α
            let V := 26*(4*M/q+4*M*Λ)*Δ*L
            n*(κ*rate*Δ^2*L/384) -
                (2*Real.sqrt (n*V*(20*L))+(8/b)*(20*L)) -
                (2/b)*(12*n*M*halvingMesh n+36*(20*L)) ≤
              retainedPrefixScore row id y Δ b c) := by
  classical
  intro L β
  let ι := {j : Fin (n^4+1) × Fin (n+1) × Fin (n^4+1) //
    meshPoint j.1 ∈ A ∧ fittingFloor K n ≤ coarseRadius n / 2^(j.2.1.val) ∧
    meshPoint j.1 ≤ meshPoint j.2.2}
  let embed : ι ↪ HalvingMeshIndex n :=
    ⟨fun j => (false,j.val), fun a b h => Subtype.ext (congrArg Prod.snd h)⟩
  let y (j : ι) := meshPoint j.val.1
  let Δ (j : ι) := coarseRadius n / 2^(j.val.2.1.val)
  let b (j : ι) := Δ j*Real.log n^α
  let c (j : ι) := meshPoint j.val.2.2
  have hΔ (j : ι) : Δ j ∈ Icc (fittingFloor K n) (coarseRadius n) := by
    refine ⟨j.property.2.1, div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_⟩
    exact one_le_pow₀ (by norm_num)
  have hgeom (j : ι) := hscale (Δ j) (hΔ j)
  have ho := preliminary_oracle_and_rectangles μ hJ hμ hJ₀ hM hq hκ hrate hΛ hn hlarge
    embed y Δ b c (fun j => (hA _ j.property.1).1) (fun j => (hA _ j.property.1).2.1)
    (fun j => (hgeom j).1) (fun j => (hgeom j).2.1) (fun j => (hgeom j).2.2.1)
    (fun j => (hgeom j).2.2.2.1) (fun j => (hA _ j.property.1).2.2) (fun j => j.property.2.2)
    hL (fun j => (hgeom j).2.2.2.2.1) (fun j => (hgeom j).2.2.2.2.2.1)
    (fun j t ht v hv => hpositive _ j.property.1 _ (hΔ j) t ht.1 v hv)
    (fun j => (hgeom j).2.2.2.2.2.2)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (0,0))
  have hJM (p : ℝ × ℝ) (_ : p ∈ orderedTriangle 0 1) : J p ≤ M :=
    (le_abs_self _).trans (hM p)
  have hrect := compact_rectangle_exception μ hJ hμ hM₀ hJM hn hlarge
  refine (ho.union hrect).mono le_rfl ?_
  rintro row ⟨⟨hrow, _⟩, hrect⟩
  refine ⟨hrect, ?_⟩
  intro s hs hsgrid k hk cut hcut
  have hsunit : s ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hA s hs).1], by linarith [(hA s hs).2.1]⟩
  obtain ⟨j, hj⟩ := mesh_point_of_mem hn hsunit hsgrid
  let l : Fin (n+1) := ⟨k, Nat.lt_succ_of_le (halving_step_le_sample hn hK hk)⟩
  have hl : l.val = k := rfl
  have hsize : coarseRadius n / 2^k ∈ Icc (fittingFloor K n) (coarseRadius n) :=
    ⟨hk, div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))⟩
  have hG := hscale _ hsize
  have hcutunit : cut ∈ Icc (0:ℝ) 1 := by
    refine ⟨hsunit.1.trans hcut.1, ?_⟩
    linarith [hcut.2, hG.2.1, hG.2.2.1, (hA s hs).2.1, hG.1]
  obtain ⟨e, he, hedist⟩ := mesh_cut_above hn hcutunit
  let test : ι := ⟨(j,l,e), by rw [show (j,l,e).1 = j from rfl, hj]; exact
    ⟨hs, hk, hcut.1.trans he⟩⟩
  have htest := hrow test
  dsimp only [y, Δ, b, c, test] at htest
  rw [hj, hl] at htest
  obtain ⟨hpos,hcutoff,hqcut,_,_⟩ := hG
  have hr := retained_prefix_rounding_on_rectangles μ hJ hμ hM₀ hJM
    (show 0 ≤ 20*L by linarith) hrect hpos hcutoff
    (hqcut.trans (hA s hs).1) (hqcut.trans (hA s hs).2.1) he
  have hr' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hedist
    (show 0 ≤ 12*(n:ℝ)*M by positivity)) (show 0 ≤ 2/((coarseRadius n / 2^k)*Real.log n^α) by
      exact div_nonneg (by norm_num) (show 0 ≤ (coarseRadius n / 2^k)*Real.log n^α by linarith))
  dsimp only
  change _ ≤ retainedPrefixScore row id s _ _ cut
  have hrew : (2/((coarseRadius n / 2^k)*Real.log n^α)) *
      (12*(n:ℝ)*M*(meshPoint e-cut)+36*(20*L)) ≤
      (2/((coarseRadius n / 2^k)*Real.log n^α)) *
        (12*(n:ℝ)*M*halvingMesh n+36*(20*L)) := by
    simpa only [mul_add] using add_le_add_right hr' _
  linarith only [htest,(abs_le.mp (hr.trans hrew)).2]

#print axioms preliminary_oracle_lattice

end
end GW.LEANHALV2
