import GW.LEANFULLA.ProfileFullBand
import GW.LEANFULLA.FixedPrefix
import GW.LEANFULLA.ProfileClock

/-! Describe the finite profile and the sample score with the same sorted marks. -/

open Set
open scoped BigOperators Interval

noncomputable section

namespace GW.LEANFULLA

open LEANSW (Mark)
open LEANG2 (observations sampleScore)
open private profile_vector_split_le profile_prefix_with_fin_scores from GW.LEANFULLA.ProfileContracted

/-- The auxiliary quantile sample carries the same occupied cells as the
ordinary likelihood on a sample of schedules of length two. -/
def quantileProfileSample {n : ℕ} (s : LEANG1.Sample n) : Sample 0 1 n :=
  fun i => ⟨1,(s i).1,(s i).2⟩

theorem quantileProfileSample_likelihood {n : ℕ} (s : LEANG1.Sample n) (F : ℝ → ℝ) :
    likelihood (quantileProfileSample s) F = LEANMIX.reducedLikelihood (LEANG1.reduce ∘ s) F :=
  rfl

theorem quantileProfileSample_observations {n : ℕ} (s : LEANG1.Sample n) :
    frozenObservations (quantileProfileSample s) = observations s :=
  rfl

/-- The informative marks can be sorted whenever their coordinates are
distinct, with the score and likelihood factors carried along. -/
theorem exists_sorted_profile_marks {W : Set ℝ} {E : ℝ → ℝ}
    {data : List LEANSW.Observation}
    (hdistinct : ((data.filterMap (LEANSW.Observation.localize W E)).map Prod.fst).Nodup) :
    ∃ N : ℕ, ∃ T : Fin N → ℝ, ∃ m : Fin N → Mark, StrictMono T ∧
      (data.filterMap (LEANSW.Observation.localize W E)).Perm (List.ofFn (fun i => (T i,m i))) := by
  let raw := data.filterMap (LEANSW.Observation.localize W E)
  let leCoord (p q : ℝ × Mark) := decide (p.1 ≤ q.1)
  let xs := raw.mergeSort leCoord
  have hp : xs.Perm raw := List.mergeSort_perm _ _
  have hsort : xs.Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [xs,leCoord] using (List.sorted_mergeSort (le := leCoord)
      (fun a b c => by simp [leCoord]; exact le_trans)
      (fun a b => by simp [leCoord]; exact le_total _ _) raw)
  have hne : (xs.map Prod.fst).Nodup := (hp.map _).nodup_iff.mpr hdistinct
  refine ⟨xs.length,fun i => (xs[i.1]'i.isLt).1,fun i => (xs[i.1]'i.isLt).2,?_⟩
  constructor
  · intro i j hij
    have hd := List.pairwise_iff_getElem.mp hne i.1 j.1
      (by simp) (by simp) hij
    simp only [List.getElem_map] at hd
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsort i.1 j.1 i.isLt j.isLt hij) hd
  · have he : List.ofFn (fun i : Fin xs.length => xs[i.1]'i.isLt) = xs := List.ofFn_getElem xs
    exact he.symm ▸ hp.symm

/-- The prefix of the sorted derivative scores is exactly the raw
sample score evaluated at the corresponding spatial cut. -/
theorem profilePrefix_eq_sampleScore {N : ℕ} {T : Fin N → ℝ} (ht : Monotone T)
    {m : Fin N → Mark} {data : List LEANSW.Observation} {E : ℝ → ℝ}
    {y r R : ℝ}
    (henum : (data.filterMap
      (LEANSW.Observation.localize (Ioo (y-r*R) (y+r*R)) E)).Perm
        (List.ofFn (fun i => (T i,m i)))) (v s : ℝ) :
    sampleScore data E v y r R s =
      r * profilePrefix (profileNatScore (fun i => (m i).score)) v
        (profileVectorSplit T (y+r*s)) := by
  classical
  unfold sampleScore
  rw [(henum.map (fun tm => if tm.1 ≤ y+r*s then tm.2.score v else 0)).sum_eq,
    List.map_ofFn,List.sum_ofFn,
    profile_prefix_with_fin_scores (profile_vector_split_le T (y+r*s))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (if T i ≤ y+r*s then (m i).score v else 0) =
    (if i.1 < profileVectorSplit T (y+r*s) then (m i).score v else 0)
  by_cases h : T i ≤ y+r*s
  · simp only [if_pos h,if_pos ((profile_vector_split_iff ht _ i).mp h)]
  · simp only [if_neg h,if_neg (fun hh => h ((profile_vector_split_iff ht _ i).mpr hh))]

#print axioms quantileProfileSample_likelihood
#print axioms quantileProfileSample_observations
#print axioms exists_sorted_profile_marks
#print axioms profilePrefix_eq_sampleScore

open private ordered_observations from GW.LEANG2.Model
open private outside_band_of_distance from GW.LEANFULLA.FixedPrefix

private theorem profile_localized_in_window {W : Set ℝ} {E : ℝ → ℝ}
    {o : LEANSW.Observation} {tm : ℝ × Mark}
    (hm : o.localize W E = some tm) : tm.1 ∈ W := by
  classical
  cases o with
  | left t =>
    by_cases ht : t ∈ W <;> simp [LEANSW.Observation.localize,ht] at hm
    exact hm ▸ ht
  | right t =>
    by_cases ht : t ∈ W <;> simp [LEANSW.Observation.localize,ht] at hm
    exact hm ▸ ht
  | middle t u =>
    by_cases ht : t ∈ W
    · simp [LEANSW.Observation.localize,ht] at hm
      exact hm ▸ ht
    · by_cases hu : u ∈ W <;> simp [LEANSW.Observation.localize,ht,hu] at hm
      exact hm ▸ hu

/-- The finite minimum-gap formula and its score representation for a
single exterior on the quantile clock. -/
def MixedFrozenWindowIdentity {n : ℕ} (s : LEANG1.Sample n)
    (y r R : ℝ) (E : ℝ → ℝ) : Prop :=
    let a := y-r*R
    let d := y+r*R
    let w := quantileProfileSample s
    ∃ (N : ℕ) (T : Fin N → ℝ) (m : Fin N → Mark) (cu cp : ℝ → ℕ),
      StrictMono T ∧ (∀ i, T i ∈ Ioo a d ∧ T i ≠ y) ∧
      (∀ i v, v ∈ Icc (E a) (E d) → 0 < (m i).gap v) ∧
      let q := profileNatScore (fun i => (m i).score)
      let cuts := Finset.range (N+1)
      let k := profileVectorSplit T y
      (∀ v p, sampleScore (observations s) E v y r R p =
        r * profilePrefix q v (profileVectorSplit T (y+r*p))) ∧
      (∀ v ∈ Icc (E a) (E d), IsLeastProfileSplit q v cuts (cu v)) ∧
      (∀ v ∈ Icc (E a) (E d),
        IsLeastProfileSplit q v (pinnedProfileCuts cuts k y v) (cp v)) ∧
      frozenProfile w E a d none - frozenProfile w E a d (some (y,y)) =
        ((∫ v in E a..E d, profilePrefix q v (cp v) - profilePrefix q v (cu v)) : ℝ)

/-- On an occupied-cell representation of a separated sample, use the same
sorted marks for the actual frozen likelihood gap and the score process. -/
theorem mixed_profile_finite_gap_of_separation {n : ℕ} (s : LEANG1.Sample n)
    {y r R b : ℝ} (hr : 0 < r) (hR : 0 < R)
    {E : ℝ → ℝ} (hE : IsCDF E)
    (hpos : 0 < LEANMIX.reducedLikelihood (LEANG1.reduce ∘ s) E)
    (hb : r*R < b) (hcut : E (y-r*R) ≤ y ∧ y ≤ E (y+r*R))
    (hlo : E (y-b) < E (y-r*R)) (hhi : E (y+r*R) < E (y+b))
    (hdistinct : (((observations s).filterMap
      (LEANSW.Observation.localize (Ioo (y-r*R) (y+r*R)) id)).map Prod.fst).Nodup)
    (hno : y ∉ (((observations s).filterMap
      (LEANSW.Observation.localize (Ioo (y-r*R) (y+r*R)) id)).map Prod.fst))
    (hremote : ∀ v w, LEANSW.Observation.middle v w ∈ observations s →
      (v ∈ Ioo (y-r*R) (y+r*R) → b ≤ |w-y|) ∧ (w ∈ Ioo (y-r*R) (y+r*R) → b ≤ |v-y|)) :
    MixedFrozenWindowIdentity s y r R E := by
  let a := y-r*R
  let d := y+r*R
  let W := Ioo a d
  let data := observations s
  have hRr := mul_pos hr hR
  have hy : y ∈ W := by
    change y-r*R < y ∧ y < y+r*R
    constructor <;> linarith
  have hremote' (v w : ℝ) (hm : LEANSW.Observation.middle v w ∈ data) :
      (v ∈ W → y+b ≤ w) ∧ (w ∈ W → v ≤ y-b) := by
    have hvw := ordered_observations hm
    obtain ⟨hv,hw⟩ := hremote v w hm
    constructor
    · intro hin
      have hfar := outside_band_of_distance (hv hin)
      have hv' : y-r*R < v := hin.1
      exact le_of_not_gt fun h => hfar ⟨by linarith only [hv',hvw,hb],h⟩
    · intro hin
      have hfar := outside_band_of_distance (hw hin)
      have hw' : w < y+r*R := hin.2
      exact le_of_not_gt fun h => hfar ⟨h,by linarith only [hw',hvw,hb]⟩
  have hsep (o : LEANSW.Observation) (ho : o ∈ data) : o.separated W := by
    cases o with
    | left _ | right _ => trivial
    | middle v w =>
        intro hh
        have h := (hremote' v w ho).1 hh.1
        exact not_lt_of_ge h (hh.2.2.trans (by dsimp only [d]; linarith))
  have hcoords := LEANG2.localized_coords W E id data
  obtain ⟨N,T,m,ht,henum⟩ := exists_sorted_profile_marks (hcoords.symm ▸ hdistinct)
  have hmark (i : Fin N) : ∃ o ∈ data, o.localize W E = some (T i,m i) :=
    List.mem_filterMap.mp (henum.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hw (i : Fin N) : T i ∈ W := by
    obtain ⟨o,_,ho⟩ := hmark i
    exact profile_localized_in_window ho
  have hne (i : Fin N) : T i ≠ y := by
    intro he
    apply hno
    rw [← hcoords]
    exact List.mem_map.mpr ⟨(T i,m i),henum.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),he⟩
  have hleft (i : Fin N) : T i < y ↔ i.1 < profileVectorSplit T y :=
    (lt_iff_le_and_ne.trans (and_iff_left (hne i))).trans (profile_vector_split_iff ht.monotone y i)
  have hgap (i : Fin N) (v : ℝ) (hv : v ∈ Icc (E a) (E d)) : 0 < (m i).gap v := by
    obtain ⟨o,ho,hm⟩ := hmark i
    exact profile_retained_gap_positive hE hlo hhi (fun x x' he => hremote' x x' (he ▸ ho)) hm hv
  obtain ⟨cu,cp,hcu,hcp,hval⟩ := profile_full_band_gap (quantileProfileSample s) hy hE
    (by rwa [quantileProfileSample_likelihood]) hcut ht hw hne hleft
    (profile_vector_split_le T y) m
    (by rwa [quantileProfileSample_observations])
    (by rwa [quantileProfileSample_observations]) hgap
  exact ⟨N,T,m,cu,cp,ht,fun i => ⟨hw i,hne i⟩,
    hgap,profilePrefix_eq_sampleScore ht.monotone henum,hcu,hcp,hval⟩

#print axioms mixed_profile_finite_gap_of_separation

open private isCDF_comp from GW.LEANFULLA.Experiment
open private likelihood_pullback_clock from GW.LEANFULLA.ProfileClock

/-- Any auxiliary representation of the quantile occupied cells carries
exactly the original likelihood ratio at the transformed target. -/
theorem likelihoodRatio_quantileProfileSample {a b t : ℝ} {n : ℕ} (w : Sample a b n)
    (ht : t ∈ Ioo a b) {ν : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure ν]
    (e : ℝ ≃o ℝ) (he : EqOn e (ProbabilityTheory.cdf ν) (Icc a b))
    (hH : StrictMonoOn (ProbabilityTheory.cdf ν) (Ioo a b))
    (hI : MapsTo (ProbabilityTheory.cdf ν) (Ioo a b) (Ioo 0 1))
    (s : LEANG1.Sample n) (hs : LEANG1.reduce ∘ s = quantileOccupied hH hI ∘ w)
    (level : ℝ) :
    likelihoodRatio w t level = likelihoodRatio (quantileProfileSample s) (ProbabilityTheory.cdf ν t) level := by
  have hmatch (G : ℝ → ℝ) :
      likelihood w (G ∘ e) = likelihood (quantileProfileSample s) G := by
    rw [quantileProfileSample_likelihood,hs]
    exact likelihood_pullback_clock e (he.mono Ioo_subset_Icc_self) hH hI w G
  have hu : freeProfile w = freeProfile (quantileProfileSample s) := by
    unfold freeProfile
    apply le_antisymm
    · apply iSup_le
      rintro ⟨F,hF⟩
      let G := F ∘ e.symm
      have heq : G ∘ e = F := by funext u; simp [G]
      change logLikelihood (likelihood w F) ≤ _
      rw [← heq,hmatch]
      exact le_iSup_of_le ⟨G,isCDF_comp hF e.symm⟩ le_rfl
    · apply iSup_le
      rintro ⟨G,hG⟩
      change logLikelihood (likelihood (quantileProfileSample s) G) ≤ _
      rw [← hmatch]
      exact le_iSup_of_le ⟨G ∘ e,isCDF_comp hG e⟩ le_rfl
  have hp : pinnedProfile w t level =
      pinnedProfile (quantileProfileSample s) (ProbabilityTheory.cdf ν t) level := by
    rw [pinnedProfile_quantile w ht e he hH hI]
    unfold pinnedProfile
    simp only [quantileProfileSample_likelihood,hs]
  simp only [likelihoodRatio,hu,hp]

#print axioms likelihoodRatio_quantileProfileSample

end GW.LEANFULLA
