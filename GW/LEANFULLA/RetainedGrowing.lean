import GW.LEANFULLA.RetainedPrefix
import GW.LEANFULLA.RowRegularity
import GW.LEANUNIF.Oracle

/-! The growing-prefix moments at the cutoff used for the strict
boundary comparison. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANI1
open LEANUNIF (crossingParent crossing_parent_geometry)
open private mixed_density_caps from GW.LEANFULLB.MixedBand

/-- At the retained cutoff the fixed outer radius changes the normalized
logarithm by a term tending to zero. -/
theorem retained_log_ratio {D : ℝ} (hD : 0 < D) :
    Tendsto (fun n : ℕ => Real.log (D/cutoff (5/12) n)/Real.log n) atTop (𝓝 (1/3)) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((tendsto_inv_atTop_zero.comp hL).const_mul (Real.log D)).add
    (tendsto_log_inv_cutoff (5/12))
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_cutoff_geometry (α := 5/12) (y := 1/2) (z := 0) (R := 0)
    (by norm_num) (by norm_num) (by norm_num)] with n hn
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_inv D, Real.log_mul hD.ne' (inv_ne_zero hn.1.ne'), add_div]
  rfl

/-- The growing strips use the actual mixed-law moments. The physical
length is clipped at the last comparison point and the scale of a
dyadic block remains its lower endpoint. -/
theorem eventual_mixed_retained_growing_moments
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y C : ℝ}
    (hy : y ∈ Ioo 0 1) (hpos : 0 < J (y,y)) :
    ∃ c > 0, ∃ V ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∀ a z P : ℝ, 1 ≤ a → z ≤ a/2 → 0 ≤ P →
        LEANI1.scale n * |z| ≤ C * cutoff (1/3) n →
        LEANI1.scale n * |a+P| ≤ C * cutoff (1/3) n →
        let r := LEANI1.scale n
        let b := cutoff (5/12) n
        let x := y+r*z
        let l := y+r*a
        let w (t : ℝ) := (x+t)/2
        let parent := crossingParent l r a P
        (∀ j, parent j < y+b ∧ (∀ t ∈ Ioc l (parent j), |w t-y| ≤ b/2) ∧
          (n:ℝ)*r^2*(∫ o, (mixedMovingOracle y b (Ioc l (parent j)) w o)^2 ∂cellLaw μ) ≤
            V*(a*2^j)) ∧
        ∀ p ∈ Icc (0:ℝ) P,
          c*(p*(a+p)) ≤ (n:ℝ)*r*
            (∫ o, mixedMovingOracle y b (Ioc l (l+r*p)) w o ∂cellLaw μ) := by
  obtain ⟨M,hM,hs₀,hs₁,hJM⟩ := mixed_density_caps hμ
  obtain ⟨D,hD,κ,hκ,hleft,hright,hsquare⟩ :=
    mixed_positive_square hμ.2.2.2.2.2.1.continuousOn hy hpos
      (show (0:ℝ) < 4 by norm_num)
  let q := min y (1-y)
  have hq : 0 < q := lt_min hy.1 (sub_pos.mpr hy.2)
  let B := 3*(4*M/q+4*M)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₁ : D < 1-y := by linarith
  let width (n : ℕ) := C * cutoff (1/3) n
  obtain ⟨hwidth,hratio⟩ := LEANK1.cube_root_strip_limits (C := C)
    (show (1:ℝ)/3 < 5/12 by norm_num)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbias0 := (cutoff_bias_scale_vanish (α := 5/12) (by norm_num)).const_mul (4*M)
  rw [mul_zero] at hbias0
  refine ⟨κ/72, by positivity, 2*B, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ), hL.eventually_ge_atTop 1,
    eventually_cutoff_geometry (α := 5/12) (z := 0) (R := 0) hy.1 hy.2 (by norm_num),
    hwidth.eventually_le_const hD, hratio.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    (retained_log_ratio hD).eventually_const_lt (show (1:ℝ)/6 < 1/3 by norm_num),
    (tendsto_log_inv_cutoff (5/12)).eventually_le_const (show (1:ℝ)/3 < 1 by norm_num),
    hbias0.eventually_le_const (show 0 < κ/72 by positivity)] with
      n hn hL₁ hgeom hwidth' hratio' hlogD hlogb hbias'
  intro a z P ha hz hP hx hP'
  dsimp only
  let r := LEANI1.scale n
  let b := cutoff (5/12) n
  let L := Real.log (n:ℝ)
  let x := y+r*z
  let l := y+r*a
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hL₀ : 0 < L := Real.log_pos hn'
  have hL₁' : 1 ≤ L := hL₁
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL₀) _)
  have hnr : 0 < (n:ℝ)*r^2 := mul_pos hn₀ (sq_pos_of_pos hr)
  have hnorm : (n:ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization hn₀ hL₀
  obtain ⟨hb,hby,hby',_,_⟩ := hgeom
  have hb' : 0 < b := hb
  have hbq : b ≤ q := le_min hby hby'
  have hsmall : width n ≤ b/2 := by
    have hm := (div_le_iff₀ hb').mp hratio'
    change width n ≤ (1/2:ℝ)*b at hm
    linarith only [hm]
  have hlogD' : L/6 ≤ Real.log (D/b) := by
    have hm := (le_div_iff₀ hL₀).mp hlogD.le
    change (1/6:ℝ)*L ≤ Real.log (D/b) at hm
    linarith only [hm]
  have hlogD₀ : 0 ≤ Real.log (D/b) := by linarith only [hlogD', hL₀]
  have hbD : b ≤ D := by
    simpa only [one_mul] using (le_div_iff₀ hb').mp ((Real.log_nonneg_iff (div_pos hD hb')).mp hlogD₀)
  have hlogb' : Real.log (1/b) ≤ L := by
    simpa [L,b,one_div] using (div_le_iff₀ hL₀).mp hlogb
  have hl : y ≤ l := le_add_of_nonneg_right (mul_nonneg hr.le (by linarith))
  have htop : r*(a+P) ≤ width n := by
    simpa only [abs_of_nonneg (show 0 ≤ a+P by linarith)] using hP'
  have htwidth t (htl : l ≤ t) (htu : t ≤ l+r*P) : |t-y| ≤ width n := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans htl))]
    calc
      _ ≤ l+r*P-y := sub_le_sub_right htu _
      _ = r*(a+P) := by dsimp [l]; ring
      _ ≤ _ := htop
  have hxb : |x-y| ≤ b/2 := by
    simpa only [x,add_sub_cancel_left,abs_mul,abs_of_pos hr] using hx.trans hsmall
  have hxl : x ≤ l := add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hr.le) _
  have hxl' : r/2 ≤ l-x := by
    have h := mul_le_mul_of_nonneg_left (show 1/2 ≤ a-z by linarith) hr.le
    dsimp [l,x]
    linarith only [h]
  have hbias1 : 4*M*b ≤ (κ/72)*(r*L) := by
    apply (le_of_mul_le_mul_left ?_ hnr)
    have hh : (4*M)*((n:ℝ)*r^2*b) ≤ κ/72 := hbias'
    have hcancel : (n:ℝ)*r^2*(r*L) = 1 := by
      calc
        _ = (n:ℝ)*r^3*L := by ring
        _ = _ := hnorm
    calc
      _ = (4*M)*((n:ℝ)*r^2*b) := by ring
      _ ≤ κ/72 := hh
      _ = (n:ℝ)*r^2*((κ/72)*(r*L)) := by linear_combination -(κ/72)*hcancel
  have hbias : 4*M*b ≤ (κ/6)*Real.log (D/b)*(l-x) := by
    refine hbias1.trans ?_
    calc
      _ = (κ/6)*(L/6)*(r/2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlogD' (by positivity))
        hxl' (by positivity) (mul_nonneg (by positivity) hlogD₀)
  have hmom (u : ℝ) (hlu : l ≤ u) (hu : u ≤ l+r*P) :=
    mixed_retained_midpoint_prefix_moments (y := y) (M := M) (κ := κ) (q := q)
      hμ hJM hs₀ hs₁ hκ.le hq (min_le_left _ _) (min_le_right _ _) hb' hbq hbD hD₁
      hxl hlu (fun t ht => (htwidth t ht.1.le (ht.2.trans hu)).trans hsmall) hxb
      (fun t ht d hd => by
        have htD := (htwidth t ht.1.le (ht.2.trans hu)).trans hwidth'
        have htd : t ≤ y+d := by
          have ht' := (abs_le.mp ((htwidth t ht.1.le (ht.2.trans hu)).trans hsmall)).2
          linarith [hd.1]
        have hv : |y+d-y| ≤ 4*D := by
          rw [add_sub_cancel_left, abs_of_nonneg (hb'.le.trans hd.1)]
          linarith [hd.2]
        simpa [LEANQR.symmetricRow, min_eq_left htd, max_eq_right htd] using
          hsquare t (y+d) (htD.trans (by linarith)) hv) hbias
  constructor
  · intro j
    let u := crossingParent l r a P j
    have hg := crossing_parent_geometry (l := l) hr ha hP j
    have hu := (abs_le.mp ((htwidth u hg.1 hg.2.1).trans hsmall)).2
    have hmoment := (hmom u hg.1 hg.2.1).2
    refine ⟨by linarith, ?_, ?_⟩
    · intro t ht
      obtain ⟨h₁,h₂⟩ := abs_le.mp ((htwidth t ht.1.le (ht.2.trans hg.2.1)).trans hsmall)
      obtain ⟨h₃,h₄⟩ := abs_le.mp hxb
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have hcomp : 3*(4*M/q+4*M*Real.log (1/b)) ≤ B*L := by
        have h₁ := mul_le_mul_of_nonneg_left hlogb' (show 0 ≤ 4*M by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hL₁' (show 0 ≤ 4*M/q by positivity)
        dsimp [B]
        linarith only [h₁,h₂]
      have hlen := (div_le_iff₀ hr).mp hg.2.2.1
      have hV : 0 ≤ B*L := mul_nonneg hB hL₀.le
      calc
        _ ≤ (n:ℝ)*r^2*((B*L)*(u-l)) := mul_le_mul_of_nonneg_left
          (hmoment.trans (mul_le_mul_of_nonneg_right hcomp (sub_nonneg.mpr hg.1))) hnr.le
        _ ≤ (n:ℝ)*r^2*((B*L)*(2*(a*2^j)*r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hV) hnr.le
        _ = _ := by linear_combination (2*B*(a*2^j))*hnorm
  · intro p hp
    have hlu := le_add_of_nonneg_right (a := l) (mul_nonneg hr.le hp.1)
    have hu := add_le_add_left (mul_le_mul_of_nonneg_left hp.2 hr.le) l
    have hgap : r*(a+p)/2 ≤ (l+(l+r*p))/2-x := by
      have h := mul_le_mul_of_nonneg_left (show (a+p)/2 ≤ a-z+p/2 by linarith) hr.le
      dsimp [l,x]
      linarith only [h]
    have hlen : l+r*p-l = r*p := add_sub_cancel_left _ _
    have hp₀ : 0 ≤ p := hp.1
    have ha₀ : 0 ≤ a := zero_le_one.trans ha
    have h0 : 0 ≤ r*(a+p)/2 := by positivity
    have hmain : (κ/6)*(L/6)*(r*p)*(r*(a+p)/2) ≤
        (κ/6)*Real.log (D/b)*(l+r*p-l)*((l+(l+r*p))/2-x) := by
      rw [hlen]
      have hcoef : 0 ≤ κ/6 := by positivity
      have hlen₀ := mul_nonneg hr.le hp₀
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogD' hcoef) hlen₀)
        hgap h0 (mul_nonneg (mul_nonneg hcoef hlogD₀) hlen₀)
    have hne : 0 ≤ (n:ℝ)*r := by positivity
    calc
      _ = (n:ℝ)*r*((κ/6)*(L/6)*(r*p)*(r*(a+p)/2)) := by
        linear_combination -(κ/72*(p*(a+p)))*hnorm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmain.trans (hmom _ hlu hu).1) hne

#print axioms retained_log_ratio
#print axioms eventual_mixed_retained_growing_moments

end GW.LEANFULLA
