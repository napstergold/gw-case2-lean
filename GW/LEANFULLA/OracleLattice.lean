import GW.LEANFULLA.OracleMesh
import GW.LEANFULLB.MixedRounding
import GW.LEANHALV2.Lattice

/-! Move the mixed-design oracle from mesh cuts to all comparison prefixes. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2 LEANJ4A LEANTERM
open LEANG1 (orderedTriangle reduce)
open LEANG3 (Except)
open private cellBase_of_smooth from GW.LEANFULLA.OracleMesh
open private meshPoint mesh_point_mem mesh_point_of_mem mesh_cut_above halving_step_le_sample
  from GW.LEANHALV2.Lattice

/-- Positivity at the target supplies a band with a uniform positive
density for all centers and preliminary windows sufficiently close to it. -/
theorem mixed_oracle_positive_annulus {J : ℝ × ℝ → ℝ} {y₀ : ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) (hy₀ : y₀ ∈ Ioo 0 1)
    (hpos : 0 < J (y₀,y₀)) :
    ∃ D > 0, ∃ κ > 0, 0 < y₀ - 4*D ∧ y₀ + 4*D < 1 ∧
      ∀ y ∈ Icc (y₀-D) (y₀+D), ∀ {Δ b : ℝ}, 0 < Δ → 10*Δ ≤ b →
        3*Δ ≤ D → ∀ t ∈ comparisonWindow y Δ, ∀ d ∈ Icc b D, κ ≤ J (t,y+d) := by
  obtain ⟨D, hD, κ, hκ, hleft, hright, hsquare⟩ :=
    mixed_positive_square hJ hy₀ hpos (show (0:ℝ) < 4 by norm_num)
  refine ⟨D,hD,κ,hκ,hleft,hright,?_⟩
  intro y hy Δ b hΔ hb hΔD t ht d hd
  change y-Δ/8 ≤ t ∧ t < y+3*Δ at ht
  have htt : |t-y₀| ≤ 4*D := abs_le.mpr
    ⟨by linarith [hy.1, ht.1], by linarith [hy.2, ht.2]⟩
  have hvv : |y+d-y₀| ≤ 4*D := abs_le.mpr
    ⟨by linarith [hy.1, hd.1], by linarith [hy.2, hd.2]⟩
  have htv : t ≤ y+d := by linarith [ht.2, hd.1]
  simpa [LEANQR.symmetricRow, min_eq_left htv, max_eq_right htv] using hsquare t (y+d) htt hvv

/-- On the same event as the mixed rectangle bounds, every halving
center and scale has a lower oracle bound at every real cut in its
comparison window. The score is evaluated on any representation of the cells. -/
theorem mixed_oracle_lattice {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {M κ q D rate Λ K α : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hs₀ : ∀ t ∈ Ioo 0 1, s₀ t ≤ M) (hs₁ : ∀ t ∈ Ioo 0 1, s₁ t ≤ M)
    (hq : 0 < q) (hκ : 0 < κ) (hrate : 0 < rate) (hΛ : 0 ≤ Λ) (hK : 1 ≤ K)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*(3*M) ≤ (n:ℝ)^3)
    (A : Set ℝ) (hA : ∀ y ∈ A, q ≤ y ∧ q ≤ 1-y ∧ D < 1-y)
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
    Except (cellSampleLaw μ n)
      (ENNReal.ofReal (4/((n:ℝ)+1)^11) + ENNReal.ofReal (12/((n:ℝ)+1)^4))
      (fun row => RectangleCounts μ row ∧
        ∀ (s : LEANG1.Sample n), reduce ∘ s = row →
          ∀ y ∈ A, y ∈ halvingGrid n → ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2^k →
            ∀ c ∈ Icc y (y+3*(coarseRadius n / 2^k)),
              let Δ := coarseRadius n / 2^k
              let b := Δ*Real.log n^α
              let V := 10*(4*M/q+4*M*Λ)*Δ*L
              n*(κ*rate*Δ^2*L/384) -
                  (2*Real.sqrt (n*V*(20*L))+(8/b)*(20*L)) -
                  (2/b)*(12*n*(3*M)*halvingMesh n+36*(20*L)) ≤
                retainedPrefixScore s id y Δ b c) := by
  classical
  intro L
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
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
  have ho := mixed_oracle_and_rectangles hμ hM hJM hs₀ hs₁ hq hκ hrate hΛ hn hlarge
    embed y Δ b c (fun j => (hA _ j.property.1).1) (fun j => (hA _ j.property.1).2.1)
    (fun j => (hgeom j).1) (fun j => (hgeom j).2.1) (fun j => (hgeom j).2.2.1)
    (fun j => (hgeom j).2.2.2.1) (fun j => (hA _ j.property.1).2.2) (fun j => j.property.2.2)
    hL (fun j => (hgeom j).2.2.2.2.1) (fun j => (hgeom j).2.2.2.2.2.1)
    (fun j t ht v hv => hpositive _ j.property.1 _ (hΔ j) t ht.1 v hv)
    (fun j => (hgeom j).2.2.2.2.2.2)
  refine ho.mono le_rfl ?_
  rintro row ⟨hrect,hrow⟩
  refine ⟨hrect, ?_⟩
  intro s hs z hz hzgrid k hk cut hcut
  have hlegal (i : Fin n) : row i ∈ legalCells := by
    rw [← hs]
    exact occupied_legal (s i).1 (s i).2
  have hzunit : z ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [(hA z hz).1], by linarith [(hA z hz).2.1]⟩
  obtain ⟨j, hj⟩ := mesh_point_of_mem hn hzunit hzgrid
  let l : Fin (n+1) := ⟨k, Nat.lt_succ_of_le (halving_step_le_sample hn hK hk)⟩
  have hl : l.val = k := rfl
  let d := coarseRadius n / 2^k
  let B := d*Real.log n^α
  have hsize : d ∈ Icc (fittingFloor K n) (coarseRadius n) :=
    ⟨hk, div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))⟩
  have hG := hscale d hsize
  have hcutunit : cut ∈ Icc (0:ℝ) 1 := by
    refine ⟨hzunit.1.trans hcut.1, ?_⟩
    linarith [hcut.2, hG.2.1, hG.2.2.1, (hA z hz).2.1, hG.1]
  obtain ⟨e, he, hedist⟩ := mesh_cut_above hn hcutunit
  let test : ι := ⟨(j,l,e), by rw [show (j,l,e).1 = j from rfl, hj]; exact
    ⟨hz, hk, hcut.1.trans he⟩⟩
  have htest := hrow test
  dsimp only [y, Δ, b, c, test] at htest
  rw [hj, hl] at htest
  obtain ⟨hpos,hcutoff,hqcut,_,_⟩ := hG
  have hr := LEANFULLB.mixed_retained_prefix_rounding_on_rectangles (cellBase_of_smooth hμ)
    hM hs₀ hs₁ hJM hs hlegal hrect hpos hcutoff (hqcut.trans (hA z hz).1)
    (hqcut.trans (hA z hz).2.1) hcutunit (mesh_point_mem hn e) he
  have hrew : (2/B)*(12*n*((3*M)*(meshPoint e-cut))+36*(20*L)) ≤
      (2/B)*(12*n*(3*M)*halvingMesh n+36*(20*L)) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (show 0 ≤ B by dsimp [B]; linarith))
    simpa only [mul_assoc] using add_le_add_right
      (mul_le_mul_of_nonneg_left hedist (show 0 ≤ 12*(n:ℝ)*(3*M) by positivity)) (36*(20*L))
  rw [← mixed_retained_prefix_eq hs hpos hcutoff] at htest
  dsimp only
  linarith only [htest, (abs_le.mp (hr.trans hrew)).2]

#print axioms mixed_oracle_positive_annulus
#print axioms mixed_oracle_lattice

end GW.LEANFULLA
