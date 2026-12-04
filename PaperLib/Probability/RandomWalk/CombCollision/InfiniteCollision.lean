module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.RandomWalk.CombCollision.ToothCollision

import PaperLib.Probability.RandomWalk.CombCollision.HorizontalWalk
import Mathlib.Analysis.PSeries
import TauCeti.Probability.MarkovChain.Product.Basic
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Infinite Collision Property on Two-Sided and First-Quadrant Comb Graphs

Establishes the Chen–Chen (2011) divergence criterion for the infinite collision property of two
independent simple random walks on the two-sided comb graph `SimpleGraph.combGraph f` and its
first-quadrant counterpart `SimpleGraph.halfCombGraph g`:

1. **Two-sided comb graph (`SimpleGraph.combGraph_hasInfiniteCollisionProperty`)**:
   If `∑' n, (combRunningMax f n)⁻¹ = ∞` (equivalently
   `¬ Summable (fun n ↦ 1 / combRunningMax f n)`), then `combGraph f` has
   `SimpleGraph.HasInfiniteCollisionProperty`.
2. **First-quadrant comb graph (`SimpleGraph.halfCombGraph_hasInfiniteCollisionProperty`)**:
   If `∑' n, (halfCombRunningMax g n)⁻¹ = ∞`, then `halfCombGraph g` has
   `SimpleGraph.HasInfiniteCollisionProperty`.
3. **Concrete examples**:
   `SimpleGraph.hasse ℤ`, `SimpleGraph.hasse ℕ`, the two-sided wedge comb `combGraph Int.natAbs`,
   and the first-quadrant wedge comb `halfCombGraph id` all have the infinite collision property.

## Main declarations

* `SimpleGraph.combGraph_hasInfiniteCollisionProperty`,
  `SimpleGraph.combGraph_hasInfiniteCollisionProperty_of_tsum_eq_top`,
  `SimpleGraph.combGraph_hasInfiniteCollisionPropertyAt_of_not_summable`.
* `SimpleGraph.halfCombGraph_hasInfiniteCollisionProperty`,
  `SimpleGraph.halfCombGraph_hasInfiniteCollisionProperty_of_tsum_eq_top`,
  `SimpleGraph.halfCombGraph_hasInfiniteCollisionPropertyAt_of_not_summable`.
* `SimpleGraph.instLocallyFiniteHasseNat`,
  `SimpleGraph.hasse_int_hasInfiniteCollisionProperty`,
  `SimpleGraph.hasse_nat_hasInfiniteCollisionProperty`,
  `SimpleGraph.combGraph_natAbs_hasInfiniteCollisionProperty`,
  `SimpleGraph.halfCombGraph_id_hasInfiniteCollisionProperty`.
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set TauCeti.Probability
  Topology
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. Abstract Multi-Scale Collision Specification and Stopping-Time Utilities -/

section AbstractSpec

private structure InfCollWalkSpec {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (coordX : S → ℤ) (env : ℕ → ℕ) : Prop where
  deg_pos : ∀ u : S, 0 < G.degree u
  step_coordX_le_one : ∀ {u v : S}, G.Adj u v → (coordX v - coordX u).natAbs ≤ 1
  env_pos : ∀ n : ℕ, 1 ≤ env n
  env_mono : Monotone env
  env_not_summable : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (env n : ℝ))
  horizMeetTime_ge_exitTime_lt : ∀ {ε : ℝ}, 0 < ε → ∃ d : ℕ, 2 ≤ d ∧
    ∀ N : ℕ, 1 ≤ N → ∀ u u' : S, G.SameWalkParity u u' →
      (coordX u).natAbs ≤ N → (coordX u').natAbs ≤ N →
      ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).real
        {p : (ℕ → S) × (ℕ → S) |
          horizMeetTime coordX N p.1 p.2 ≥
            min (exitTime coordX (d * N) p.1) (exitTime coordX (d * N) p.2)} < ε
  sameHorizCollision_ge_env : ∀ {R : ℕ} {u u' : S},
    G.SameWalkParity u u' → coordX u = coordX u' → (coordX u).natAbs ≤ R →
    (1 : ℝ) / (4 * (env R : ℝ)) ≤
      ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).real
        {p | SameHorizCollision coordX p.1 p.2}
  ae_exit_ball : ∀ R : ℕ, 1 ≤ R → ∀ u : S,
    ∀ᵐ ω ∂pathLaw G.srwMatrix u, ∃ n : ℕ, R ≤ (coordX (ω n)).natAbs

private lemma countable_measurableSet' {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (A : Set α) : MeasurableSet A :=
  A.to_countable.measurableSet

private lemma ae_iff_measure_eq_one' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    (∀ᵐ x ∂μ, x ∈ s) ↔ μ s = 1 := by
  rw [← prob_compl_eq_zero_iff hs]
  exact ae_iff

private lemma measurableSet_piLE_of_prefix {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} {E : Set (ℕ → α)}
    (hE : ∀ x y : ℕ → α, (∀ k ≤ n, x k = y k) → (x ∈ E ↔ y ∈ E)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) n] E := by
  rw [Filtration.piLE_eq_comap_prefix n]
  refine ⟨{w : Fin (n + 1) → α | ∃ y ∈ E, ∀ i : Fin (n + 1), y i.1 = w i},
    countable_measurableSet' _, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hyE, hyx⟩ ↦ (hE y x fun k hk ↦ hyx ⟨k, Nat.lt_succ_of_le hk⟩).mp hyE,
    fun hxE ↦ ⟨x, hxE, fun _ ↦ rfl⟩⟩

private lemma measurableSet_stopped_of_prefix {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) τ)
    {A : Set (ℕ → α)} (hfin : ∀ x ∈ A, τ x ≠ ⊤)
    (hpre : ∀ (i : ℕ) (x y : ℕ → α), (∀ k ≤ i, x k = y k) →
      (x ∈ A ∧ τ x = (i : WithTop ℕ) ↔ y ∈ A ∧ τ y = (i : WithTop ℕ))) :
    MeasurableSet[hτ.measurableSpace] A := by
  have hunion : A = ⋃ i : ℕ, A ∩ {x | τ x = (i : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hxA ↦ ?_, fun ⟨_, hxA, _⟩ ↦ hxA⟩
    cases hτx : τ x with
    | top => exact absurd hτx (hfin x hxA)
    | coe i => exact ⟨i, hxA, rfl⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun i ↦ (hτ.measurableSet_inter_eq_iff A i).mpr ?_
  exact measurableSet_piLE_of_prefix (hpre i)

private lemma sameWalkParity_adj_step {V : Type*} {G : SimpleGraph V} {u u' v v' : V}
    (hpar : G.SameWalkParity u u') (h1 : G.Adj u v) (h2 : G.Adj u' v') :
    G.SameWalkParity v v' := by
  obtain ⟨w, hw⟩ := hpar
  refine ⟨(Walk.cons h1.symm w).append (Walk.cons h2 Walk.nil), ?_⟩
  simpa [Walk.length_append, Walk.length_cons, Nat.add_assoc] using hw.add even_two

private lemma sameWalkParity_of_adj_prefix {V : Type*} {G : SimpleGraph V} {w : ℕ → V × V}
    {t : ℕ} (h0 : G.SameWalkParity (w 0).1 (w 0).2)
    (hadj : ∀ j < t, G.Adj (w j).1 (w (j + 1)).1 ∧ G.Adj (w j).2 (w (j + 1)).2) :
    G.SameWalkParity (w t).1 (w t).2 := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have ht := hadj t (Nat.lt_succ_self t)
    exact sameWalkParity_adj_step (ih fun j hj ↦ hadj j (by omega)) ht.1 ht.2

private lemma exists_natCast_eq_of_ne_top {x : WithTop ℕ} (hx : x ≠ ⊤) :
    ∃ t : ℕ, x = (t : WithTop ℕ) := by
  cases x with
  | top => exact absurd rfl hx
  | coe t => exact ⟨t, (Nat.cast_withTop t).symm⟩

private noncomputable def pairChainLaw {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (hdeg : ∀ v : S, 0 < G.degree v) (u u' : S) :
    Measure (ℕ → S × S) :=
  let _ := isMarkovKernel_transitionKernelOfMatrix (G.isStochasticMatrix_srwMatrix hdeg)
  markovChainLaw (Measure.dirac (u, u'))
    (transitionKernelOfMatrix G.srwMatrix ∥ₖ transitionKernelOfMatrix G.srwMatrix)

private def zipPaths {S : Type*} (p : (ℕ → S) × (ℕ → S)) : ℕ → S × S :=
  fun n ↦ (p.1 n, p.2 n)

private def unzipPaths {S : Type*} (w : ℕ → S × S) : (ℕ → S) × (ℕ → S) :=
  (fun n ↦ (w n).1, fun n ↦ (w n).2)

private lemma measurable_zipPaths {S : Type*} [MeasurableSpace S] :
    Measurable (zipPaths (S := S)) := by
  unfold zipPaths; fun_prop

private lemma measurable_unzipPaths {S : Type*} [MeasurableSpace S] :
    Measurable (unzipPaths (S := S)) := by
  unfold unzipPaths; fun_prop

private lemma pairPathLaw_map_zip {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (hdeg : ∀ v : S, 0 < G.degree v) (u u' : S) :
    ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).map zipPaths =
      pairChainLaw G hdeg u u' := by
  have hst := G.isStochasticMatrix_srwMatrix hdeg
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  rw [pathLaw_eq_markovChainLaw hst u, pathLaw_eq_markovChainLaw hst u']
  dsimp [pairChainLaw]
  rw [← Measure.dirac_prod_dirac, Measure.markovChainLaw_parallelComp]
  rfl

private lemma pairPathLaw_real_apply_eq {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (hdeg : ∀ v : S, 0 < G.degree v) (u u' : S) {E : Set ((ℕ → S) × (ℕ → S))}
    (hE : MeasurableSet E) :
    ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).real E =
      (pairChainLaw G hdeg u u').real (unzipPaths ⁻¹' E) := by
  have hpre : zipPaths ⁻¹' (unzipPaths ⁻¹' E) = E := by ext p; rfl
  simp only [measureReal_def]
  rw [← pairPathLaw_map_zip G hdeg u u',
    Measure.map_apply measurable_zipPaths (hE.preimage measurable_unzipPaths), hpre]

private lemma isProbabilityMeasure_pairChainLaw {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (hdeg : ∀ v : S, 0 < G.degree v) (u u' : S) :
    IsProbabilityMeasure (pairChainLaw G hdeg u u') := by
  have hst := G.isStochasticMatrix_srwMatrix hdeg
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  dsimp [pairChainLaw]
  infer_instance

private lemma ae_validPath_srwMatrix {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    [IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix)] (u : V) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix G.srwMatrix),
      ω 0 = u ∧ ∀ k : ℕ, G.Adj (ω k) (ω (k + 1)) := by
  let κ := transitionKernelOfMatrix G.srwMatrix
  have hstep : ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) κ, ∀ k : ℕ, G.Adj (ω k) (ω (k + 1)) := by
    rw [ae_all_iff]; intro k
    let E : Set (V × V) := {ab | G.Adj ab.1 ab.2}
    have hE : MeasurableSet E := countable_measurableSet' E
    have hlaw : ((markovChainLaw (Measure.dirac u) κ).map fun ω ↦ (ω k, ω (k + 1))) Eᶜ = 0 := by
      rw [markovChainLaw_map_pair_succ, Measure.compProd_apply hE.compl]
      refine (lintegral_eq_zero_iff (measurable_of_countable _)).mpr
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.zero_apply]; rw [← setLIntegral_one, lintegral_countable', tsum_eq_zero_iff]
      intro y; rw [one_mul, Measure.restrict_apply (measurableSet_singleton y)]
      by_cases hy : y ∈ Prod.mk x ⁻¹' Eᶜ
      · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hy),
          transitionKernelOfMatrix_apply_singleton, G.srwMatrix_of_not_adj hy,
          ENNReal.ofReal_zero]
      · rw [(Set.disjoint_singleton_left.mpr hy).inter_eq, measure_empty]
    rw [Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
      hE.compl] at hlaw
    exact ae_iff.mpr hlaw
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ u, hstep] with ω h0 hs
  exact ⟨h0, hs⟩

private def validPairSet {S : Type*} (G : SimpleGraph S) (u u' : S) : Set (ℕ → S × S) :=
  {w | w 0 = (u, u') ∧ ∀ k : ℕ, G.Adj (w k).1 (w (k + 1)).1 ∧ G.Adj (w k).2 (w (k + 1)).2}

private lemma measurableSet_validPairSet {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) (u u' : S) :
    MeasurableSet (validPairSet G u u') := by
  have hset : validPairSet G u u' =
      ((fun w : ℕ → S × S ↦ w 0) ⁻¹' {(u, u')}) ∩
        ⋂ k : ℕ, (fun w : ℕ → S × S ↦ (w k, w (k + 1))) ⁻¹'
          {ab : (S × S) × (S × S) | G.Adj ab.1.1 ab.2.1 ∧ G.Adj ab.1.2 ab.2.2} := by
    ext w; simp [validPairSet]
  rw [hset]
  exact ((measurableSet_singleton _).preimage (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun k ↦ (countable_measurableSet' _).preimage
      ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))))

private lemma ae_validPair_pairChainLaw {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (hdeg : ∀ v : S, 0 < G.degree v) (u u' : S) :
    ∀ᵐ w ∂pairChainLaw G hdeg u u', w ∈ validPairSet G u u' := by
  have hst := G.isStochasticMatrix_srwMatrix hdeg
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  have h1 : ∀ᵐ ω₁ ∂pathLaw G.srwMatrix u, ω₁ 0 = u ∧ ∀ k : ℕ, G.Adj (ω₁ k) (ω₁ (k + 1)) := by
    rw [pathLaw_eq_markovChainLaw hst u]; exact ae_validPath_srwMatrix G u
  have h2 : ∀ᵐ ω₂ ∂pathLaw G.srwMatrix u',
      ω₂ 0 = u' ∧ ∀ k : ℕ, G.Adj (ω₂ k) (ω₂ (k + 1)) := by
    rw [pathLaw_eq_markovChainLaw hst u']; exact ae_validPath_srwMatrix G u'
  have hp1 : ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')),
      p.1 0 = u ∧ ∀ k : ℕ, G.Adj (p.1 k) (p.1 (k + 1)) :=
    Measure.quasiMeasurePreserving_fst.ae h1
  have hp2 : ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')),
      p.2 0 = u' ∧ ∀ k : ℕ, G.Adj (p.2 k) (p.2 (k + 1)) :=
    Measure.quasiMeasurePreserving_snd.ae h2
  have h_ae : ∀ᵐ w ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).map zipPaths,
      w ∈ validPairSet G u u' := by
    rw [ae_map_iff measurable_zipPaths.aemeasurable
      (p := fun w : ℕ → S × S ↦ w ∈ validPairSet G u u') (measurableSet_validPairSet G u u')]
    filter_upwards [hp1, hp2] with p ⟨hp10, hp1s⟩ ⟨hp20, hp2s⟩
    exact ⟨Prod.ext hp10 hp20, fun k ↦ ⟨hp1s k, hp2s k⟩⟩
  rwa [pairPathLaw_map_zip G hdeg u u'] at h_ae

private lemma horizMeetCount_prefix {S : Type*} (coordX : S → ℤ) {w₁ w₂ : ℕ → S × S}
    {i : ℕ} (hw : ∀ k ≤ i, w₁ k = w₂ k) :
    horizMeetCount coordX (fun k ↦ (w₁ k).1) (fun k ↦ (w₁ k).2) i =
      horizMeetCount coordX (fun k ↦ (w₂ k).1) (fun k ↦ (w₂ k).2) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [horizMeetCount_succ]
    rw [ih fun k hk ↦ hw k (by omega), hw i (by omega), hw (i + 1) le_rfl]

private lemma horizMeetTime_le_prefix {S : Type*} (coordX : S → ℤ) (m : ℕ)
    {w₁ w₂ : ℕ → S × S} {i : ℕ} (hw : ∀ k ≤ i, w₁ k = w₂ k) :
    horizMeetTime coordX m (fun k ↦ (w₁ k).1) (fun k ↦ (w₁ k).2) ≤ (i : WithTop ℕ) ↔
      horizMeetTime coordX m (fun k ↦ (w₂ k).1) (fun k ↦ (w₂ k).2) ≤ (i : WithTop ℕ) := by
  rw [horizMeetTime_le_iff_le_horizMeetCount, horizMeetTime_le_iff_le_horizMeetCount,
    horizMeetCount_prefix coordX hw]

private lemma withTop_eq_coe_iff_le {α : Type*} (τ : α → WithTop ℕ) (i : ℕ) (z : α) :
    τ z = (i : WithTop ℕ) ↔ τ z ≤ (i : WithTop ℕ) ∧ ∀ r < i, ¬ (τ z ≤ (r : WithTop ℕ)) := by
  refine ⟨fun hz ↦ ⟨hz.le, fun r hri hle ↦ ?_⟩, fun ⟨hlei, hmin⟩ ↦ le_antisymm hlei ?_⟩
  · rw [hz, Nat.cast_le] at hle; omega
  · by_contra! hlt
    cases hτ : τ z with
    | top => simp [hτ] at hlt
    | coe r => exact hmin r (Nat.cast_lt.mp (hτ ▸ hlt)) hτ.le

private lemma min_exitTime_le_prefix {S : Type*} (coordX : S → ℤ) {R : ℕ} (hR : 1 ≤ R)
    {w₁ w₂ : ℕ → S × S} {i : ℕ} (hw : ∀ k ≤ i, w₁ k = w₂ k) :
    min (exitTime coordX R (fun k ↦ (w₁ k).1)) (exitTime coordX R (fun k ↦ (w₁ k).2)) ≤
        (i : WithTop ℕ) ↔
      min (exitTime coordX R (fun k ↦ (w₂ k).1)) (exitTime coordX R (fun k ↦ (w₂ k).2)) ≤
        (i : WithTop ℕ) := by
  simp only [min_le_iff, exitTime_le_iff coordX hR _ i]
  constructor
  · rintro (⟨j, hj, hjR⟩ | ⟨j, hj, hjR⟩)
    · exact Or.inl ⟨j, hj, hw j hj ▸ hjR⟩
    · exact Or.inr ⟨j, hj, hw j hj ▸ hjR⟩
  · rintro (⟨j, hj, hjR⟩ | ⟨j, hj, hjR⟩)
    · exact Or.inl ⟨j, hj, (hw j hj).symm ▸ hjR⟩
    · exact Or.inr ⟨j, hj, (hw j hj).symm ▸ hjR⟩

private lemma isStoppingTime_horizMeetTime {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (coordX : S → ℤ) (m : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S))
      (fun w ↦ horizMeetTime coordX m (fun k ↦ (w k).1) (fun k ↦ (w k).2)) :=
  fun _ ↦ measurableSet_piLE_of_prefix fun _ _ hw ↦ horizMeetTime_le_prefix coordX m hw

private lemma isStoppingTime_min_exitTime {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (coordX : S → ℤ) {R : ℕ} (hR : 1 ≤ R) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S))
      (fun w ↦ min (exitTime coordX R (fun k ↦ (w k).1))
        (exitTime coordX R (fun k ↦ (w k).2))) :=
  fun _ ↦ measurableSet_piLE_of_prefix fun _ _ hw ↦ min_exitTime_le_prefix coordX hR hw

private lemma horizMeetCount_add {S : Type*} (coordX : S → ℤ) (p₁ p₂ : ℕ → S) (r t : ℕ) :
    horizMeetCount coordX p₁ p₂ (r + t) =
      horizMeetCount coordX p₁ p₂ t +
        horizMeetCount coordX (fun k ↦ p₁ (k + t)) (fun k ↦ p₂ (k + t)) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_right_comm, horizMeetCount_succ, horizMeetCount_succ, ih, Nat.add_assoc,
      show r + 1 + t = r + t + 1 by omega]

private lemma horizMeetTime_mono_le {S : Type*} (coordX : S → ℤ) (p₁ p₂ : ℕ → S)
    {m n : ℕ} (hmn : m ≤ n) :
    horizMeetTime coordX m p₁ p₂ ≤ horizMeetTime coordX n p₁ p₂ := by
  cases hn : horizMeetTime coordX n p₁ p₂ with
  | top => exact le_top
  | coe t =>
    have ht := (horizMeetTime_le_iff_le_horizMeetCount coordX p₁ p₂ n t).mp hn.le
    exact (horizMeetTime_le_iff_le_horizMeetCount coordX p₁ p₂ m t).mpr (hmn.trans ht)

private lemma horizMeetCount_eq_of_horizMeetTime_eq_pos {S : Type*} (coordX : S → ℤ)
    (p₁ p₂ : ℕ → S) {m t : ℕ} (hm : 1 ≤ m)
    (ht : horizMeetTime coordX m p₁ p₂ = (t : WithTop ℕ)) :
    1 ≤ t ∧ coordX (p₁ t) = coordX (p₂ t) ∧ horizMeetCount coordX p₁ p₂ t = m := by
  have hm_le := (horizMeetTime_le_iff_le_horizMeetCount coordX p₁ p₂ m t).mp ht.le
  have ht_pos : 1 ≤ t := by
    by_contra! h0
    have ht0 : t = 0 := by omega
    rw [ht0, horizMeetCount_zero] at hm_le
    omega
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hlt : ¬ (horizMeetTime coordX m p₁ p₂ ≤ (s : WithTop ℕ)) := by
    rw [ht, Nat.cast_le]; omega
  rw [horizMeetTime_le_iff_le_horizMeetCount] at hlt
  have hlt_s : horizMeetCount coordX p₁ p₂ s < m := Nat.lt_of_not_le hlt
  rw [hs, horizMeetCount_succ] at hm_le ⊢
  by_cases hstep : HorizMeetStep coordX (p₁ s, p₂ s) (p₁ (s + 1), p₂ (s + 1))
  · simp only [hstep, ↓reduceIte] at hm_le ⊢
    exact ⟨by omega, hstep.1, by omega⟩
  · simp only [hstep, ↓reduceIte, add_zero] at hm_le
    omega

private lemma exitTime_mono {S : Type*} (coordX : S → ℤ) {R₁ R₂ : ℕ} (h1 : 1 ≤ R₁)
    (h12 : R₁ ≤ R₂) (ω : ℕ → S) :
    exitTime coordX R₁ ω ≤ exitTime coordX R₂ ω := by
  cases h2 : exitTime coordX R₂ ω with
  | top => exact le_top
  | coe t =>
    obtain ⟨j, hjt, hjR⟩ := (exitTime_le_iff coordX (h1.trans h12) ω t).mp h2.le
    exact (exitTime_le_iff coordX h1 ω t).mpr ⟨j, hjt, h12.trans hjR⟩

private lemma coordX_natAbs_lt_of_lt_exitTime {S : Type*} {coordX : S → ℤ} {R : ℕ}
    (hR : 1 ≤ R) {ω : ℕ → S} {j : ℕ} (hj : (j : WithTop ℕ) < exitTime coordX R ω) :
    (coordX (ω j)).natAbs < R := by
  by_contra! hge
  exact absurd ((exitTime_le_iff coordX hR ω j).mpr ⟨j, le_rfl, hge⟩) (not_le.mpr hj)

private lemma coordX_natAbs_le_of_eq_min_exitTime {S : Type*} {G : SimpleGraph S}
    {coordX : S → ℤ} (hstep : ∀ {u v : S}, G.Adj u v → (coordX v - coordX u).natAbs ≤ 1)
    {R t : ℕ} (hR : 1 ≤ R) {w : ℕ → S × S}
    (hη : min (exitTime coordX R (fun k ↦ (w k).1)) (exitTime coordX R (fun k ↦ (w k).2)) =
      (t : WithTop ℕ))
    (h01 : (coordX (w 0).1).natAbs ≤ R) (h02 : (coordX (w 0).2).natAbs ≤ R)
    (hadj : ∀ j < t, G.Adj (w j).1 (w (j + 1)).1 ∧ G.Adj (w j).2 (w (j + 1)).2) :
    (coordX (w t).1).natAbs ≤ R ∧ (coordX (w t).2).natAbs ≤ R := by
  cases t with
  | zero => exact ⟨h01, h02⟩
  | succ s =>
    have hlt : (s : WithTop ℕ) <
        min (exitTime coordX R (fun k ↦ (w k).1)) (exitTime coordX R (fun k ↦ (w k).2)) := by
      rw [hη, Nat.cast_lt]; omega
    have hs1 := coordX_natAbs_lt_of_lt_exitTime hR (lt_of_lt_of_le hlt (min_le_left _ _))
    have hs2 := coordX_natAbs_lt_of_lt_exitTime hR (lt_of_lt_of_le hlt (min_le_right _ _))
    have hadj_s := hadj s (Nat.lt_succ_self s)
    have hdx1 := hstep hadj_s.1
    have hdx2 := hstep hadj_s.2
    exact ⟨by omega, by omega⟩

private lemma ae_min_exitTime_ne_top {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    {coordX : S → ℤ} {env : ℕ → ℕ} (hs : InfCollWalkSpec G coordX env)
    {R : ℕ} (hR : 1 ≤ R) (u u' : S) :
    ∀ᵐ w ∂pairChainLaw G hs.deg_pos u u',
      min (exitTime coordX R (fun k ↦ (w k).1)) (exitTime coordX R (fun k ↦ (w k).2)) ≠ ⊤ := by
  have hex : ∀ᵐ ω₁ ∂pathLaw G.srwMatrix u, exitTime coordX R ω₁ ≠ ⊤ := by
    filter_upwards [hs.ae_exit_ball R hR u] with ω₁ ⟨n, hn⟩
    exact ne_top_of_le_ne_top (WithTop.natCast_ne_top n)
      ((exitTime_le_iff coordX hR ω₁ n).mpr ⟨n, le_rfl, hn⟩)
  have hhex : ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')),
      exitTime coordX R p.1 ≠ ⊤ := Measure.quasiMeasurePreserving_fst.ae hex
  have hmeas : MeasurableSet {w : ℕ → S × S | exitTime coordX R (fun k ↦ (w k).1) ≠ ⊤} := by
    have hpre : {w : ℕ → S × S | exitTime coordX R (fun k ↦ (w k).1) ≠ ⊤} =
        ⋃ n : ℕ, {w : ℕ → S × S | exitTime coordX R (fun k ↦ (w k).1) ≤ (n : WithTop ℕ)} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hne ↦ ?_, fun ⟨n, hn⟩ ↦ ne_top_of_le_ne_top (WithTop.natCast_ne_top n) hn⟩
      cases hexw : exitTime coordX R (fun k ↦ (w k).1) with
      | top => exact absurd hexw hne
      | coe n => exact ⟨n, le_rfl⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦ Filtration.piLE.le n _
      (measurableSet_piLE_of_prefix fun w₁ w₂ hw ↦ by
        simp only [Set.mem_ofPred_eq, exitTime_le_iff coordX hR _ n]
        exact ⟨fun ⟨j, hj, hjR⟩ ↦ ⟨j, hj, hw j hj ▸ hjR⟩,
          fun ⟨j, hj, hjR⟩ ↦ ⟨j, hj, (hw j hj).symm ▸ hjR⟩⟩)
  have h1 : ∀ᵐ w ∂pairChainLaw G hs.deg_pos u u', exitTime coordX R (fun k ↦ (w k).1) ≠ ⊤ := by
    rw [← pairPathLaw_map_zip G hs.deg_pos u u',
      ae_map_iff measurable_zipPaths.aemeasurable hmeas]
    exact hhex
  filter_upwards [h1] with w hw
  exact ne_top_of_le_ne_top hw (min_le_left _ _)

private lemma measurableSet_withTop_lt {Ω : Type*} [MeasurableSpace Ω]
    {α β : Ω → WithTop ℕ} (hα : ∀ m : ℕ, MeasurableSet {w | α w ≤ (m : WithTop ℕ)})
    (hβ : ∀ m : ℕ, MeasurableSet {w | β w ≤ (m : WithTop ℕ)}) :
    MeasurableSet {w | α w < β w} := by
  have hset : {w | α w < β w} =
      ⋃ m : ℕ, {w | α w ≤ (m : WithTop ℕ)} ∩ {w | β w ≤ (m : WithTop ℕ)}ᶜ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · intro hlt
      have hne : α w ≠ ⊤ := lt_top_iff_ne_top.mp (lt_of_lt_of_le hlt le_top)
      obtain ⟨m, hαw⟩ := exists_natCast_eq_of_ne_top hne
      exact ⟨m, hαw.le, not_le.mpr (by rw [← hαw]; exact hlt)⟩
    · rintro ⟨m, hm1, hm2⟩
      exact lt_of_le_of_lt hm1 (not_le.mp hm2)
  rw [hset]
  exact MeasurableSet.iUnion fun m ↦ (hα m).inter (hβ m).compl

end AbstractSpec

/-! ### 2. Single-Scale Collision Lower Bound Before Box Exit -/

section SingleScale

private def collBeforeExitSet {S : Type*} (coordX : S → ℤ) (R : ℕ) : Set (ℕ → S × S) :=
  {w | ∃ n : ℕ, (n : WithTop ℕ) <
    min (exitTime coordX R (fun k ↦ (w k).1)) (exitTime coordX R (fun k ↦ (w k).2)) ∧
    (w n).1 = (w n).2}

private lemma measurableSet_collBeforeExitSet {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (coordX : S → ℤ) {R : ℕ} (hR : 1 ≤ R) :
    MeasurableSet (collBeforeExitSet coordX R) := by
  have hset : collBeforeExitSet coordX R =
      ⋃ n : ℕ,
        (⋂ j ∈ Finset.range (n + 1),
          (fun w : ℕ → S × S ↦ w j) ⁻¹'
            {q : S × S | (coordX q.1).natAbs < R ∧ (coordX q.2).natAbs < R}) ∩
        ((fun w : ℕ → S × S ↦ w n) ⁻¹' {q : S × S | q.1 = q.2}) := by
    ext w
    simp only [collBeforeExitSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_preimage]
    refine exists_congr fun n ↦ and_congr_left' ?_
    rw [lt_min_iff]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      exact ⟨coordX_natAbs_lt_of_lt_exitTime hR (lt_of_le_of_lt (Nat.cast_le.mpr hj) h1),
        coordX_natAbs_lt_of_lt_exitTime hR (lt_of_le_of_lt (Nat.cast_le.mpr hj) h2)⟩
    · intro h
      refine ⟨?_, ?_⟩ <;> by_contra! hle
      · obtain ⟨j, hjn, hjR⟩ := (exitTime_le_iff coordX hR _ n).mp hle
        exact absurd (h j hjn).1 (not_lt.mpr hjR)
      · obtain ⟨j, hjn, hjR⟩ := (exitTime_le_iff coordX hR _ n).mp hle
        exact absurd (h j hjn).2 (not_lt.mpr hjR)
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦
    (Finset.measurableSet_biInter _ fun j _ ↦
      (countable_measurableSet' _).preimage (measurable_pi_apply j)).inter
    ((countable_measurableSet' _).preimage (measurable_pi_apply n))

private lemma infCollWalkSpec_collBeforeExit_ge {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    {coordX : S → ℤ} {env : ℕ → ℕ} (hs : InfCollWalkSpec G coordX env)
    {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ N : ℕ, 1 ≤ N → ∀ u u' : S, G.SameWalkParity u u' →
      (coordX u).natAbs ≤ N → (coordX u').natAbs ≤ N →
      ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).real
        {p : (ℕ → S) × (ℕ → S) |
          horizMeetTime coordX N p.1 p.2 ≥
            min (exitTime coordX (d * N) p.1) (exitTime coordX (d * N) p.2)} < 1 / 2)
    {N : ℕ} (hN : 2 ≤ N) {u u' : S} (hpar : G.SameWalkParity u u')
    (hu : (coordX u).natAbs ≤ N) (hu' : (coordX u').natAbs ≤ N) :
    (1 / 4 : ℝ) * min 1 ((((N - 1 : ℕ) : ℝ) / (4 * (env (d * N) : ℝ)))) ≤
      (pairChainLaw G hs.deg_pos u u').real (collBeforeExitSet coordX (d * N)) := by
  have hst := G.isStochasticMatrix_srwMatrix hs.deg_pos
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  let _ := isProbabilityMeasure_pairChainLaw G hs.deg_pos u u'
  let κ := transitionKernelOfMatrix G.srwMatrix
  let P := pairChainLaw G hs.deg_pos u u'
  set R : ℕ := d * N
  have hR : 1 ≤ R := Nat.mul_pos (by omega) (by omega)
  let η : (ℕ → S × S) → WithTop ℕ :=
    fun w ↦ min (exitTime coordX R (fun k ↦ (w k).1)) (exitTime coordX R (fun k ↦ (w k).2))
  let hη : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) η :=
    isStoppingTime_min_exitTime coordX hR
  let τ : ℕ → (ℕ → S × S) → WithTop ℕ :=
    fun m w ↦ horizMeetTime coordX m (fun k ↦ (w k).1) (fun k ↦ (w k).2)
  let hτ : ∀ m, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) (τ m) :=
    isStoppingTime_horizMeetTime coordX
  let B_same : Set (ℕ → S × S) :=
    unzipPaths ⁻¹' {p : (ℕ → S) × (ℕ → S) | SameHorizCollision coordX p.1 p.2}
  have hB_same_meas : MeasurableSet B_same :=
    (measurableSet_sameHorizCollision coordX).preimage measurable_unzipPaths
  let Valid : Set (ℕ → S × S) :=
    {w | G.SameWalkParity (w 0).1 (w 0).2 ∧
      ∀ k : ℕ, G.Adj (w k).1 (w (k + 1)).1 ∧ G.Adj (w k).2 (w (k + 1)).2}
  have hValid_meas : MeasurableSet Valid := by
    have hset : Valid = ((fun w : ℕ → S × S ↦ w 0) ⁻¹' {q | G.SameWalkParity q.1 q.2}) ∩
        ⋂ k : ℕ, (fun w : ℕ → S × S ↦ (w k, w (k + 1))) ⁻¹'
          {ab : (S × S) × (S × S) | G.Adj ab.1.1 ab.2.1 ∧ G.Adj ab.1.2 ab.2.2} := by
      ext w; simp [Valid]
    rw [hset]
    exact ((countable_measurableSet' _).preimage (measurable_pi_apply 0)).inter
      (MeasurableSet.iInter fun k ↦ (countable_measurableSet' _).preimage
        ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))))
  have hValid_ae : ∀ᵐ w ∂P, w ∈ Valid := by
    filter_upwards [ae_validPair_pairChainLaw G hs.deg_pos u u'] with w ⟨hw0, hwadj⟩
    refine ⟨?_, hwadj⟩
    rw [hw0]; exact hpar
  let Gm : ℕ → Set (ℕ → S × S) := fun m ↦
    {w | G.SameWalkParity (w 0).1 (w 0).2 ∧
      (∀ j : ℕ, (j : WithTop ℕ) < τ m w →
        G.Adj (w j).1 (w (j + 1)).1 ∧ G.Adj (w j).2 (w (j + 1)).2) ∧
      τ m w < η w ∧
      (∀ k : ℕ, (k : WithTop ℕ) < τ m w → (w k).1 ≠ (w k).2)}
  have hGm_meas : ∀ m : ℕ, MeasurableSet[(hτ m).measurableSpace] (Gm m) := fun m ↦ by
    refine measurableSet_stopped_of_prefix (hτ m)
      (fun w hw ↦ lt_top_iff_ne_top.mp (lt_of_lt_of_le hw.2.2.1 le_top)) ?_
    intro i w₁ w₂ hw
    have himp : ∀ (z₁ z₂ : ℕ → S × S), (∀ k ≤ i, z₁ k = z₂ k) →
        z₁ ∈ Gm m ∧ τ m z₁ = (i : WithTop ℕ) → z₂ ∈ Gm m ∧ τ m z₂ = (i : WithTop ℕ) := by
      rintro z₁ z₂ hz ⟨⟨hz0, hzadj, hzlt, hzne⟩, hτ₁⟩
      have hτ₂ : τ m z₂ = (i : WithTop ℕ) := by
        rw [withTop_eq_coe_iff_le] at hτ₁ ⊢
        exact ⟨(horizMeetTime_le_prefix coordX m hz).mp hτ₁.1,
          fun r hri ↦ mt (horizMeetTime_le_prefix coordX m fun k hk ↦
            hz k (hk.trans hri.le)).mpr (hτ₁.2 r hri)⟩
      have hzη : ¬ (η z₂ ≤ (i : WithTop ℕ)) := by
        rw [← min_exitTime_le_prefix coordX hR hz]
        exact not_le.mpr (hτ₁ ▸ hzlt)
      refine ⟨⟨?_, fun j hj ↦ ?_, hτ₂.symm ▸ not_le.mp hzη, fun k hk ↦ ?_⟩, hτ₂⟩
      · rw [← hz 0 (Nat.zero_le i)]; exact hz0
      · have hji : j < i := Nat.cast_lt.mp (by rw [← hτ₂]; exact hj)
        rw [← hz j hji.le, ← hz (j + 1) (by omega)]
        exact hzadj j (by rw [hτ₁, Nat.cast_lt]; exact hji)
      · have hki : k < i := Nat.cast_lt.mp (by rw [← hτ₂]; exact hk)
        rw [← hz k hki.le]
        exact hzne k (by rw [hτ₁, Nat.cast_lt]; exact hki)
    exact ⟨himp w₁ w₂ hw, himp w₂ w₁ fun k hk ↦ (hw k hk).symm⟩
  let Hm : ℕ → Set (ℕ → S × S) := fun m ↦
    Gm m ∩ {w | τ m w ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift (S × S))^[n]) (τ m) ⁻¹' B_same
  have hHm_meas : ∀ m : ℕ, MeasurableSet (Hm m) := fun m ↦ by
    have hθ : Measurable (stoppedValue (fun n ↦ (shift (S × S))^[n]) (τ m)) :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (hτ m).measurable'
    exact (((hτ m).measurableSpace_le _ (hGm_meas m)).inter
      ((measurableSet_singleton ⊤).preimage (hτ m).measurable').compl).inter
      (hB_same_meas.preimage hθ)
  have hHm_sub : ∀ m, 1 ≤ m → Hm m ⊆ collBeforeExitSet coordX R := by
    intro m _ w ⟨⟨⟨_, _, hτlt, _⟩, hτfin⟩, hw_shift⟩
    obtain ⟨t, hτw⟩ := exists_natCast_eq_of_ne_top hτfin
    rw [Set.mem_preimage, stoppedValue_of_eq hτw] at hw_shift
    simp only [B_same, unzipPaths, Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
      at hw_shift
    have htη : (t : WithTop ℕ) < η w := hτw ▸ hτlt
    have hx1 : (coordX (w (0 + t)).1).natAbs < R := by
      simpa using coordX_natAbs_lt_of_lt_exitTime hR (lt_of_lt_of_le htη (min_le_left _ _))
    have hx2 : (coordX (w (0 + t)).2).natAbs < R := by
      simpa using coordX_natAbs_lt_of_lt_exitTime hR (lt_of_lt_of_le htη (min_le_right _ _))
    obtain ⟨r, hrη, heqr⟩ := hw_shift.exists_lt_min_exitTime hR hx1 hx2
    refine ⟨r + t, lt_min ?_ ?_, heqr⟩ <;> by_contra! hle
    · obtain ⟨j, _, hjR⟩ := (exitTime_le_iff coordX hR _ (r + t)).mp hle
      by_cases hjt : j ≤ t
      · exact absurd (coordX_natAbs_lt_of_lt_exitTime hR
          (lt_of_le_of_lt (Nat.cast_le.mpr hjt) (lt_of_lt_of_le htη (min_le_left _ _))))
          (not_lt.mpr hjR)
      · have h1 := (exitTime_le_iff coordX hR (fun k ↦ (w (k + t)).1) r).mpr
          ⟨j - t, by omega, by simpa [show j - t + t = j by omega] using hjR⟩
        exact absurd h1 (not_le.mpr (lt_of_lt_of_le hrη (min_le_left _ _)))
    · obtain ⟨j, _, hjR⟩ := (exitTime_le_iff coordX hR _ (r + t)).mp hle
      by_cases hjt : j ≤ t
      · exact absurd (coordX_natAbs_lt_of_lt_exitTime hR
          (lt_of_le_of_lt (Nat.cast_le.mpr hjt) (lt_of_lt_of_le htη (min_le_right _ _))))
          (not_lt.mpr hjR)
      · have h1 := (exitTime_le_iff coordX hR (fun k ↦ (w (k + t)).2) r).mpr
          ⟨j - t, by omega, by simpa [show j - t + t = j by omega] using hjR⟩
        exact absurd h1 (not_le.mpr (lt_of_lt_of_le hrη (min_le_right _ _)))
  have hHm_disj_lt : ∀ {m₁ m₂}, 1 ≤ m₁ → m₁ < m₂ → Disjoint (Hm m₁) (Hm m₂) := by
    intro m₁ m₂ hm₁ hm12
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨⟨⟨_, _, _, _⟩, hτ₁fin⟩, hw₁_shift⟩ := hw₁
    obtain ⟨⟨⟨_, _, _, hzne₂⟩, hτ₂fin⟩, _⟩ := hw₂
    obtain ⟨t₁, hτ₁⟩ := exists_natCast_eq_of_ne_top hτ₁fin
    obtain ⟨t₂, hτ₂⟩ := exists_natCast_eq_of_ne_top hτ₂fin
    rw [Set.mem_preimage, stoppedValue_of_eq hτ₁] at hw₁_shift
    simp only [B_same, unzipPaths, Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
      at hw₁_shift
    obtain ⟨r, hr1, heqr⟩ := hw₁_shift.exists_lt_horizMeetTime_one
    have hcnt_r : horizMeetCount coordX
        (fun k ↦ (w (k + t₁)).1) (fun k ↦ (w (k + t₁)).2) r = 0 := by
      have hnot : ¬ (horizMeetTime coordX 1
          (fun k ↦ (w (k + t₁)).1) (fun k ↦ (w (k + t₁)).2) ≤ (r : WithTop ℕ)) :=
        not_le.mpr hr1
      rw [horizMeetTime_le_iff_le_horizMeetCount] at hnot
      omega
    have hcnt_t₁ := (horizMeetCount_eq_of_horizMeetTime_eq_pos coordX _ _ hm₁ hτ₁).2.2
    have hcnt_rt₁ : horizMeetCount coordX (fun k ↦ (w k).1) (fun k ↦ (w k).2) (r + t₁) =
        m₁ := by
      rw [horizMeetCount_add, hcnt_t₁, hcnt_r, add_zero]
    have ht₂_le : t₂ ≤ r + t₁ := by
      by_contra! hlt
      exact hzne₂ (r + t₁) (hτ₂ ▸ Nat.cast_lt.mpr hlt) heqr
    have hle_w : τ m₂ w ≤ ((r + t₁ : ℕ) : WithTop ℕ) := hτ₂ ▸ Nat.cast_le.mpr ht₂_le
    have hm₂_le : m₂ ≤ horizMeetCount coordX (fun k ↦ (w k).1) (fun k ↦ (w k).2) (r + t₁) :=
      (horizMeetTime_le_iff_le_horizMeetCount coordX _ _ m₂ (r + t₁)).mp hle_w
    omega
  have hHm_disj : ((Finset.Ico 1 N : Finset ℕ) : Set ℕ).PairwiseDisjoint Hm := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hHm_disj_lt hm₁.1 hlt
    · exact (hHm_disj_lt hm₂.1 hlt).symm
  set pR : ℝ := (1 : ℝ) / (4 * (env R : ℝ))
  have hpR_nn : 0 ≤ pR := by positivity
  have hHm_ge : ∀ m ∈ Finset.Ico 1 N, pR * P.real (Gm m) ≤ P.real (Hm m) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hSM := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (u, u')) (κ ∥ₖ κ) (hτ m) (hGm_meas m) hB_same_meas
    have hcond : ∀ w ∈ Gm m ∩ {w | τ m w ≠ ⊤},
        ENNReal.ofReal pR ≤
          markovChainLaw
            (Measure.dirac (stoppedValue (fun n (z : ℕ → S × S) ↦ z n) (τ m) w))
            (κ ∥ₖ κ) B_same := by
      rintro w ⟨⟨hw0, hwadj, hτlt, _⟩, hτfin⟩
      obtain ⟨t, hτw⟩ := exists_natCast_eq_of_ne_top hτfin
      rw [stoppedValue_of_eq hτw, Nat.cast_id, ← Prod.eta (w t)]
      change ENNReal.ofReal pR ≤ pairChainLaw G hs.deg_pos (w t).1 (w t).2 B_same
      have hpar_t : G.SameWalkParity (w t).1 (w t).2 :=
        sameWalkParity_of_adj_prefix hw0 fun j hj ↦ hwadj j (hτw ▸ Nat.cast_lt.mpr hj)
      have hxeq : coordX (w t).1 = coordX (w t).2 :=
        (horizMeetCount_eq_of_horizMeetTime_eq_pos coordX _ _ hm.1 hτw).2.1
      have hxR : (coordX (w t).1).natAbs ≤ R :=
        (coordX_natAbs_lt_of_lt_exitTime hR
          (lt_of_lt_of_le (hτw ▸ hτlt) (min_le_left _ _))).le
      have hge := hs.sameHorizCollision_ge_env hpar_t hxeq hxR
      rw [pairPathLaw_real_apply_eq G hs.deg_pos _ _ (measurableSet_sameHorizCollision coordX)]
        at hge
      let _ := isProbabilityMeasure_pairChainLaw G hs.deg_pos (w t).1 (w t).2
      have h_enn := ENNReal.ofReal_le_ofReal hge
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h_enn
    have hGm_fin : Gm m ∩ {w | τ m w ≠ ⊤} = Gm m :=
      Set.inter_eq_left.mpr fun w hw ↦ lt_top_iff_ne_top.mp (lt_of_lt_of_le hw.2.2.1 le_top)
    have hmeas_dom : MeasurableSet (Gm m ∩ {w | τ m w ≠ ⊤}) :=
      ((hτ m).measurableSpace_le _ (hGm_meas m)).inter
        ((measurableSet_singleton ⊤).preimage (hτ m).measurable').compl
    have hP_enn : ENNReal.ofReal pR * P (Gm m) ≤ P (Hm m) := by
      calc ENNReal.ofReal pR * P (Gm m)
          = ∫⁻ _ in Gm m ∩ {w | τ m w ≠ ⊤}, ENNReal.ofReal pR ∂P := by
            rw [MeasureTheory.setLIntegral_const, hGm_fin]
        _ ≤ ∫⁻ w in Gm m ∩ {w | τ m w ≠ ⊤},
              markovChainLaw
                (Measure.dirac (stoppedValue (fun n (z : ℕ → S × S) ↦ z n) (τ m) w))
                (κ ∥ₖ κ) B_same ∂P :=
            setLIntegral_mono' hmeas_dom hcond
        _ = P (Hm m) := hSM.symm
    have htoReal := ENNReal.toReal_mono (measure_ne_top P (Hm m)) hP_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpR_nn] at htoReal
  have hlt_meas : MeasurableSet {w : ℕ → S × S | τ N w < η w} :=
    measurableSet_withTop_lt
      (fun m ↦ Filtration.piLE.le m _ ((hτ N).measurableSet_le m))
      (fun m ↦ Filtration.piLE.le m _ (hη.measurableSet_le m))
  have hge_meas : MeasurableSet {w : ℕ → S × S | η w ≤ τ N w} := by
    rw [show {w : ℕ → S × S | η w ≤ τ N w} = {w | τ N w < η w}ᶜ by ext w; simp]
    exact hlt_meas.compl
  have hgood_prob : (1 / 2 : ℝ) ≤ P.real (Valid ∩ {w | τ N w < η w}) := by
    have hge_real : P.real {w : ℕ → S × S | η w ≤ τ N w} < 1 / 2 := by
      have h1 := hd N (by omega) u u' hpar hu hu'
      have hev_meas : MeasurableSet {p : (ℕ → S) × (ℕ → S) |
          horizMeetTime coordX N p.1 p.2 ≥
            min (exitTime coordX R p.1) (exitTime coordX R p.2)} := by
        have hpre : {p : (ℕ → S) × (ℕ → S) |
            horizMeetTime coordX N p.1 p.2 ≥
              min (exitTime coordX R p.1) (exitTime coordX R p.2)} =
            zipPaths ⁻¹' {w : ℕ → S × S | η w ≤ τ N w} := by
          ext p; rfl
        rw [hpre]
        exact hge_meas.preimage measurable_zipPaths
      rw [pairPathLaw_real_apply_eq G hs.deg_pos u u' hev_meas] at h1
      simpa [unzipPaths, zipPaths, τ, η] using h1
    have hlt_real : 1 / 2 < P.real {w : ℕ → S × S | τ N w < η w} := by
      rw [show {w : ℕ → S × S | τ N w < η w} = {w : ℕ → S × S | η w ≤ τ N w}ᶜ by ext w; simp,
        measureReal_compl hge_meas]
      have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
      linarith
    have hinter_eq : P (Valid ∩ {w | τ N w < η w}) = P {w | τ N w < η w} := by
      refine measure_congr ?_
      filter_upwards [hValid_ae] with w hw
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩
    rw [measureReal_def, hinter_eq, ← measureReal_def]
    exact hlt_real.le
  have hGm_ge : ∀ m ∈ Finset.Ico 1 N,
      1 / 2 - P.real (collBeforeExitSet coordX R) ≤ P.real (Gm m) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hsub : Valid ∩ {w | τ N w < η w} ⊆ Gm m ∪ collBeforeExitSet coordX R := by
      rintro w ⟨⟨hw0, hwadj⟩, hwlt⟩
      by_cases hcol : w ∈ collBeforeExitSet coordX R
      · exact Or.inr hcol
      · refine Or.inl ⟨hw0, fun j _ ↦ hwadj j, ?_, fun k hk heq ↦ hcol ⟨k, ?_, heq⟩⟩
        · exact lt_of_le_of_lt (horizMeetTime_mono_le coordX _ _ hm.2.le) hwlt
        · exact lt_trans hk (lt_of_le_of_lt (horizMeetTime_mono_le coordX _ _ hm.2.le) hwlt)
    have hle := (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_union_le (Gm m) (collBeforeExitSet coordX R))
    linarith
  have hsum_ineq : ((N - 1 : ℕ) : ℝ) * pR * (1 / 2 - P.real (collBeforeExitSet coordX R)) ≤
      P.real (collBeforeExitSet coordX R) := by
    calc ((N - 1 : ℕ) : ℝ) * pR * (1 / 2 - P.real (collBeforeExitSet coordX R))
        = ∑ _m ∈ Finset.Ico 1 N, pR * (1 / 2 - P.real (collBeforeExitSet coordX R)) := by
          simp [Nat.card_Ico, mul_assoc]
      _ ≤ ∑ m ∈ Finset.Ico 1 N, pR * P.real (Gm m) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hGm_ge m hm) hpR_nn
      _ ≤ ∑ m ∈ Finset.Ico 1 N, P.real (Hm m) := Finset.sum_le_sum hHm_ge
      _ = P.real (⋃ m ∈ Finset.Ico 1 N, Hm m) :=
          (measureReal_biUnion_finset hHm_disj (fun m _ ↦ hHm_meas m)).symm
      _ ≤ P.real (collBeforeExitSet coordX R) :=
          measureReal_mono (Set.iUnion₂_subset fun m hm ↦ hHm_sub m (Finset.mem_Ico.mp hm).1)
            (measure_ne_top P _)
  set a : ℝ := ((N - 1 : ℕ) : ℝ) * pR
  set x : ℝ := P.real (collBeforeExitSet coordX R)
  have ha_nn : 0 ≤ a := by positivity
  have hxa : a / (2 * (1 + a)) ≤ x := by
    have h1a : 0 < 1 + a := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmin : (1 / 4 : ℝ) * min 1 a ≤ a / (2 * (1 + a)) := by
    have h1a : 0 < 1 + a := by linarith
    rw [le_div_iff₀ (by positivity)]
    by_cases ha1 : a ≤ 1
    · rw [min_eq_right ha1]; nlinarith
    · rw [min_eq_left (le_of_not_ge ha1)]; nlinarith
  simpa only [a, x, pR, R, mul_one_div] using hmin.trans hxa

end SingleScale

/-! ### 3. Multi-Scale Divergence, First Collision, and Infinite Collision -/

section MultiScale

private lemma sum_Ico_seq_eq_sum_range {M : ℕ} {a : ℕ → ℕ} (ha : Monotone a) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico (a 0) (a M), g n =
      ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (a k) (a (k + 1)), g n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive g (ha (Nat.zero_le M))
      (ha (Nat.le_succ M))]

private lemma not_summable_min_scale_of_not_summable {d N₀ : ℕ} (hd : 2 ≤ d) (hN₀ : 2 ≤ N₀)
    {env : ℕ → ℕ} (henv_pos : ∀ n : ℕ, 1 ≤ env n) (henv_mono : Monotone env)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (env n : ℝ))) :
    ¬ Summable (fun k : ℕ ↦ (1 / 4 : ℝ) *
      min 1 ((((d ^ k * N₀ - 1 : ℕ) : ℝ) / (4 * (env (d * (d ^ k * N₀)) : ℝ))))) := by
  let Nseq : ℕ → ℕ := fun k ↦ d ^ k * N₀
  let b : ℕ → ℝ := fun k ↦ ((Nseq k - 1 : ℕ) : ℝ) / (4 * (env (d * Nseq k) : ℝ))
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by dsimp [b]; positivity
  have hN_ge2 : ∀ k, 2 ≤ Nseq k := fun k ↦ by
    have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    dsimp [Nseq]; nlinarith
  have hN_succ : ∀ k, Nseq (k + 1) = d * Nseq k := fun k ↦ by
    dsimp [Nseq]; rw [pow_succ', mul_assoc]
  have hN_mono : Monotone Nseq := fun m n hmn ↦
    Nat.mul_le_mul_right N₀ (Nat.pow_le_pow_right (by omega) hmn)
  have hnot_b : ¬ Summable b := by
    intro hb
    have hscale : Summable (fun k ↦ (8 * (d : ℝ) ^ 2) * b k) := hb.mul_left _
    have hblock : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico (Nseq (k + 1)) (Nseq (k + 2)), (1 : ℝ) / (env n : ℝ) ≤
          (8 * (d : ℝ) ^ 2) * b k := fun k ↦ by
      have hterm : ∀ n ∈ Finset.Ico (Nseq (k + 1)) (Nseq (k + 2)),
          (1 : ℝ) / (env n : ℝ) ≤ (1 : ℝ) / (env (d * Nseq k) : ℝ) := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        rw [← hN_succ k]
        exact one_div_le_one_div_of_le (by exact_mod_cast henv_pos _)
          (Nat.cast_le.mpr (henv_mono hn.1))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard_le : ((Nseq (k + 2) - Nseq (k + 1) : ℕ) : ℝ) ≤
          (2 * (d : ℝ) ^ 2) * ((Nseq k - 1 : ℕ) : ℝ) := by
        have hk2 : 2 ≤ Nseq k := hN_ge2 k
        have hnat : Nseq (k + 2) - Nseq (k + 1) ≤ 2 * d ^ 2 * (Nseq k - 1) := by
          have h2 : Nseq (k + 2) = d ^ 2 * Nseq k := by
            rw [hN_succ (k + 1), hN_succ k]; ring
          have hN_le : Nseq k ≤ 2 * (Nseq k - 1) := by omega
          calc Nseq (k + 2) - Nseq (k + 1) ≤ Nseq (k + 2) := Nat.sub_le _ _
            _ = d ^ 2 * Nseq k := h2
            _ ≤ d ^ 2 * (2 * (Nseq k - 1)) := Nat.mul_le_mul_left _ hN_le
            _ = 2 * d ^ 2 * (Nseq k - 1) := by ring
        exact_mod_cast hnat
      have he_pos : (0 : ℝ) < (env (d * Nseq k) : ℝ) := by exact_mod_cast henv_pos _
      calc ((Nseq (k + 2) - Nseq (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (env (d * Nseq k) : ℝ))
          ≤ (2 * (d : ℝ) ^ 2 * ((Nseq k - 1 : ℕ) : ℝ)) *
              ((1 : ℝ) / (env (d * Nseq k) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (8 * (d : ℝ) ^ 2) * b k := by dsimp [b]; ring
    let C : ℝ := (∑ n ∈ Finset.range (Nseq 1), (1 : ℝ) / (env n : ℝ)) +
      ∑' k : ℕ, (8 * (d : ℝ) ^ 2) * b k
    have hbound : ∀ K : ℕ, ∑ n ∈ Finset.range K, (1 : ℝ) / (env n : ℝ) ≤ C := fun K ↦ by
      have hK_le : K ≤ Nseq (K + 1) := by
        have h2pow : K + 1 < 2 ^ (K + 1) := Nat.lt_pow_self (by norm_num : 1 < 2)
        have hdpow : 2 ^ (K + 1) ≤ d ^ (K + 1) := Nat.pow_le_pow_left hd _
        have h1 : d ^ (K + 1) ≤ Nseq (K + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hsub : Finset.range K ⊆ Finset.range (Nseq (K + 1)) := Finset.range_mono hK_le
      have hnn : ∀ n, 0 ≤ (1 : ℝ) / (env n : ℝ) := fun n ↦ by positivity
      have hsum_ico :
          ∑ n ∈ Finset.Ico (Nseq 1) (Nseq (K + 1)), (1 : ℝ) / (env n : ℝ) ≤
            ∑' k : ℕ, (8 * (d : ℝ) ^ 2) * b k := by
        rw [sum_Ico_seq_eq_sum_range (a := fun k ↦ Nseq (k + 1))
          (fun _ _ h ↦ hN_mono (by omega)) (fun n ↦ (1 : ℝ) / (env n : ℝ)) (M := K)]
        refine (Finset.sum_le_sum fun k _ ↦ hblock k).trans ?_
        exact hscale.sum_le_tsum (Finset.range K) fun k _ ↦ mul_nonneg (by positivity) (hb_nn k)
      have hsplit : ∑ n ∈ Finset.range (Nseq (K + 1)), (1 : ℝ) / (env n : ℝ) =
          (∑ n ∈ Finset.range (Nseq 1), (1 : ℝ) / (env n : ℝ)) +
            ∑ n ∈ Finset.Ico (Nseq 1) (Nseq (K + 1)), (1 : ℝ) / (env n : ℝ) := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hN_mono (by omega))).symm
      calc ∑ n ∈ Finset.range K, (1 : ℝ) / (env n : ℝ)
          ≤ ∑ n ∈ Finset.range (Nseq (K + 1)), (1 : ℝ) / (env n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hnn n
        _ = (∑ n ∈ Finset.range (Nseq 1), (1 : ℝ) / (env n : ℝ)) +
              ∑ n ∈ Finset.Ico (Nseq 1) (Nseq (K + 1)), (1 : ℝ) / (env n : ℝ) := hsplit
        _ ≤ C := add_le_add le_rfl hsum_ico
    exact hdiv (summable_of_sum_range_le (fun n ↦ by positivity) hbound)
  intro hmin
  have hmin1 : Summable (fun k : ℕ ↦ min 1 (b k)) := by
    simpa [mul_assoc] using hmin.mul_left 4
  have htend : Tendsto (fun k : ℕ ↦ min 1 (b k)) atTop (𝓝 0) :=
    hmin1.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
  have hb_eq : ∀ k : ℕ, min 1 (b (k + K)) = b (k + K) := fun k ↦ by
    have hk := hK (k + K) (Nat.le_add_left K k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min zero_le_one (hb_nn _))] at hk
    exact min_eq_right (by by_contra! hgt; rw [min_eq_left hgt.le] at hk; norm_num at hk)
  have hsum_shift : Summable (fun k ↦ b (k + K)) := by
    simpa only [hb_eq] using (summable_nat_add_iff K).mpr hmin1
  exact hnot_b ((summable_nat_add_iff K).mp hsum_shift)

private lemma tendsto_sum_range_atTop_of_not_summable {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hdiv : ¬ Summable c) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, c k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hex : ∃ M : ℕ, B ≤ ∑ k ∈ Finset.range M, c k := by
    by_contra! hlt
    exact hdiv (summable_of_sum_range_le hc fun M ↦ (hlt M).le)
  obtain ⟨M, hM⟩ := hex
  refine ⟨M, fun N hMN ↦ hM.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun k _ _ ↦ hc k

private lemma infCollWalkSpec_hit_prob_eq_one {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    {coordX : S → ℤ} {env : ℕ → ℕ} (hs : InfCollWalkSpec G coordX env)
    {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ N : ℕ, 1 ≤ N → ∀ u u' : S, G.SameWalkParity u u' →
      (coordX u).natAbs ≤ N → (coordX u').natAbs ≤ N →
      ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).real
        {p : (ℕ → S) × (ℕ → S) |
          horizMeetTime coordX N p.1 p.2 ≥
            min (exitTime coordX (d * N) p.1) (exitTime coordX (d * N) p.2)} < 1 / 2)
    {u u' : S} (hpar : G.SameWalkParity u u') :
    pairChainLaw G hs.deg_pos u u' {w : ℕ → S × S | ∃ n : ℕ, (w n).1 = (w n).2} = 1 := by
  have hst := G.isStochasticMatrix_srwMatrix hs.deg_pos
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  let _ := isProbabilityMeasure_pairChainLaw G hs.deg_pos u u'
  let κ := transitionKernelOfMatrix G.srwMatrix
  let P := pairChainLaw G hs.deg_pos u u'
  let Hit : Set (ℕ → S × S) := {w | ∃ n : ℕ, (w n).1 = (w n).2}
  have hHit_meas : MeasurableSet Hit := by
    rw [show Hit = ⋃ n : ℕ, (fun w : ℕ → S × S ↦ w n) ⁻¹' {q : S × S | q.1 = q.2} by
      ext w; simp [Hit]]
    exact MeasurableSet.iUnion fun n ↦
      (countable_measurableSet' _).preimage (measurable_pi_apply n)
  rw [← prob_compl_eq_zero_iff hHit_meas]
  set N₀ : ℕ := max 2 (max (coordX u).natAbs (coordX u').natAbs)
  have hN₀_ge2 : 2 ≤ N₀ := le_max_left _ _
  have huN₀ : (coordX u).natAbs ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hu'N₀ : (coordX u').natAbs ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  let Nseq : ℕ → ℕ := fun k ↦ d ^ k * N₀
  have hN_ge2 : ∀ k, 2 ≤ Nseq k := fun k ↦ by
    have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    dsimp [Nseq]; nlinarith
  have hN_succ : ∀ k, Nseq (k + 1) = d * Nseq k := fun k ↦ by
    dsimp [Nseq]; rw [pow_succ', mul_assoc]
  have hN_lt : ∀ k, Nseq k < Nseq (k + 1) := fun k ↦ by
    rw [hN_succ k]; have hk := hN_ge2 k; nlinarith
  let σ : ℕ → (ℕ → S × S) → WithTop ℕ :=
    fun k w ↦ min (exitTime coordX (Nseq k) (fun n ↦ (w n).1))
      (exitTime coordX (Nseq k) (fun n ↦ (w n).2))
  let hσ : ∀ k, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) (σ k) :=
    fun k ↦ isStoppingTime_min_exitTime coordX (by have := hN_ge2 k; omega)
  let Ak : ℕ → Set (ℕ → S × S) := fun k ↦
    {w | σ k w ≠ ⊤ ∧ G.SameWalkParity (w 0).1 (w 0).2 ∧
      (coordX (w 0).1).natAbs ≤ N₀ ∧ (coordX (w 0).2).natAbs ≤ N₀ ∧
      (∀ j : ℕ, (j : WithTop ℕ) < σ k w →
        G.Adj (w j).1 (w (j + 1)).1 ∧ G.Adj (w j).2 (w (j + 1)).2) ∧
      (∀ n : ℕ, (n : WithTop ℕ) < σ k w → (w n).1 ≠ (w n).2)}
  have hAk_meas : ∀ k : ℕ, MeasurableSet[(hσ k).measurableSpace] (Ak k) := fun k ↦ by
    have hRk : 1 ≤ Nseq k := by have := hN_ge2 k; omega
    refine measurableSet_stopped_of_prefix (hσ k) (fun _ hw ↦ hw.1) ?_
    intro i w₁ w₂ hw
    have himp : ∀ (z₁ z₂ : ℕ → S × S), (∀ j ≤ i, z₁ j = z₂ j) →
        z₁ ∈ Ak k ∧ σ k z₁ = (i : WithTop ℕ) → z₂ ∈ Ak k ∧ σ k z₂ = (i : WithTop ℕ) := by
      rintro z₁ z₂ hz ⟨⟨_, hzpar, hz01, hz02, hzadj, hzne⟩, hσ₁⟩
      have hσ₂ : σ k z₂ = (i : WithTop ℕ) := by
        rw [withTop_eq_coe_iff_le] at hσ₁ ⊢
        exact ⟨(min_exitTime_le_prefix coordX hRk hz).mp hσ₁.1,
          fun r hri ↦ mt (min_exitTime_le_prefix coordX hRk fun j hj ↦
            hz j (hj.trans hri.le)).mpr (hσ₁.2 r hri)⟩
      refine ⟨⟨by rw [hσ₂]; exact WithTop.natCast_ne_top i, ?_, ?_, ?_, fun j hj ↦ ?_,
          fun n hn ↦ ?_⟩, hσ₂⟩
      · rw [← hz 0 (Nat.zero_le i)]; exact hzpar
      · rw [← hz 0 (Nat.zero_le i)]; exact hz01
      · rw [← hz 0 (Nat.zero_le i)]; exact hz02
      · have hji : j < i := Nat.cast_lt.mp (by rw [← hσ₂]; exact hj)
        rw [← hz j hji.le, ← hz (j + 1) (by omega)]
        exact hzadj j (by rw [hσ₁, Nat.cast_lt]; exact hji)
      · have hni : n < i := Nat.cast_lt.mp (by rw [← hσ₂]; exact hn)
        rw [← hz n hni.le]
        exact hzne n (by rw [hσ₁, Nat.cast_lt]; exact hni)
    exact ⟨himp w₁ w₂ hw, himp w₂ w₁ fun j hj ↦ (hw j hj).symm⟩
  let ck : ℕ → ℝ :=
    fun k ↦ (1 / 4 : ℝ) * min 1 ((((Nseq k - 1 : ℕ) : ℝ) / (4 * (env (d * Nseq k) : ℝ))))
  have hck_nn : ∀ k, 0 ≤ ck k := fun k ↦ by dsimp [ck]; positivity
  have hck_le : ∀ k, ck k ≤ 1 / 4 := fun k ↦ by
    dsimp [ck]
    have hmin : min 1 (((Nseq k - 1 : ℕ) : ℝ) / (4 * (env (d * Nseq k) : ℝ))) ≤ 1 :=
      min_le_left _ _
    linarith
  have hAk_step : ∀ k : ℕ, P.real (Ak (k + 1)) ≤ (1 - ck k) * P.real (Ak k) := by
    intro k
    have hRk : 1 ≤ Nseq k := by have := hN_ge2 k; omega
    have hRk1 : 1 ≤ Nseq (k + 1) := by have := hN_ge2 (k + 1); omega
    have hσ_mono : ∀ w, σ k w ≤ σ (k + 1) w := fun w ↦
      min_le_min (exitTime_mono coordX hRk (hN_lt k).le _)
        (exitTime_mono coordX hRk (hN_lt k).le _)
    let B : Set (ℕ → S × S) := (collBeforeExitSet coordX (Nseq (k + 1)))ᶜ
    have hB_meas : MeasurableSet B := (measurableSet_collBeforeExitSet coordX hRk1).compl
    have hsub : Ak (k + 1) ⊆
        Ak k ∩ {w | σ k w ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift (S × S))^[n]) (σ k) ⁻¹' B := by
      rintro w ⟨hfin1, hw0par, hw01, hw02, hwadj1, hwne1⟩
      have hfin0 : σ k w ≠ ⊤ := ne_top_of_le_ne_top hfin1 (hσ_mono w)
      refine ⟨⟨⟨hfin0, hw0par, hw01, hw02,
          fun j hj ↦ hwadj1 j (lt_of_lt_of_le hj (hσ_mono w)),
          fun n hn ↦ hwne1 n (lt_of_lt_of_le hn (hσ_mono w))⟩, hfin0⟩, ?_⟩
      obtain ⟨t, hσw⟩ := exists_natCast_eq_of_ne_top hfin0
      rw [Set.mem_preimage, stoppedValue_of_eq hσw]
      rintro ⟨r, hrη, heqr⟩
      have hN₀_le : N₀ ≤ Nseq k :=
        Nat.le_mul_of_pos_left N₀ (Nat.one_le_pow k d (by omega))
      have ht_le := coordX_natAbs_le_of_eq_min_exitTime hs.step_coordX_le_one hRk hσw
        (hw01.trans hN₀_le) (hw02.trans hN₀_le)
        fun j hj ↦ hwadj1 j (lt_of_lt_of_le (hσw ▸ Nat.cast_lt.mpr hj) (hσ_mono w))
      have hlt_exit1 : ((r + t : ℕ) : WithTop ℕ) <
          exitTime coordX (Nseq (k + 1)) (fun j ↦ (w j).1) := by
        by_contra! hle
        obtain ⟨j, _, hjR⟩ := (exitTime_le_iff coordX hRk1 _ (r + t)).mp hle
        by_cases hjt : j ≤ t
        · rcases eq_or_lt_of_le hjt with rfl | hlt
          · exact absurd (ht_le.1.trans_lt (hN_lt k)) (not_lt.mpr hjR)
          · exact absurd ((coordX_natAbs_lt_of_lt_exitTime hRk (lt_of_lt_of_le
              (hσw ▸ Nat.cast_lt.mpr hlt) (min_le_left _ _))).trans (hN_lt k)) (not_lt.mpr hjR)
        · have h1 := (exitTime_le_iff coordX hRk1 (fun i ↦ ((shift (S × S))^[t] w i).1) r).mpr
            ⟨j - t, by omega, by simpa [shift_iterate_apply, show j - t + t = j by omega]
              using hjR⟩
          exact absurd h1 (not_le.mpr (lt_of_lt_of_le hrη (min_le_left _ _)))
      have hlt_exit2 : ((r + t : ℕ) : WithTop ℕ) <
          exitTime coordX (Nseq (k + 1)) (fun j ↦ (w j).2) := by
        by_contra! hle
        obtain ⟨j, _, hjR⟩ := (exitTime_le_iff coordX hRk1 _ (r + t)).mp hle
        by_cases hjt : j ≤ t
        · rcases eq_or_lt_of_le hjt with rfl | hlt
          · exact absurd (ht_le.2.trans_lt (hN_lt k)) (not_lt.mpr hjR)
          · exact absurd ((coordX_natAbs_lt_of_lt_exitTime hRk (lt_of_lt_of_le
              (hσw ▸ Nat.cast_lt.mpr hlt) (min_le_right _ _))).trans (hN_lt k)) (not_lt.mpr hjR)
        · have h1 := (exitTime_le_iff coordX hRk1 (fun i ↦ ((shift (S × S))^[t] w i).2) r).mpr
            ⟨j - t, by omega, by simpa [shift_iterate_apply, show j - t + t = j by omega]
              using hjR⟩
          exact absurd h1 (not_le.mpr (lt_of_lt_of_le hrη (min_le_right _ _)))
      have hneq := hwne1 (r + t) (lt_min hlt_exit1 hlt_exit2)
      simp only [shift_iterate_apply] at heqr
      exact hneq heqr
    have hSM := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (u, u')) (κ ∥ₖ κ) (hσ k) (hAk_meas k) hB_meas
    have hcond : ∀ w ∈ Ak k ∩ {w | σ k w ≠ ⊤},
        markovChainLaw (Measure.dirac (stoppedValue (fun n (z : ℕ → S × S) ↦ z n) (σ k) w))
          (κ ∥ₖ κ) B ≤ ENNReal.ofReal (1 - ck k) := by
      rintro w ⟨⟨_, hw0par, hw01, hw02, hwadj, _⟩, hfin⟩
      obtain ⟨t, hσw⟩ := exists_natCast_eq_of_ne_top hfin
      rw [stoppedValue_of_eq hσw, Nat.cast_id, ← Prod.eta (w t)]
      change pairChainLaw G hs.deg_pos (w t).1 (w t).2 B ≤ ENNReal.ofReal (1 - ck k)
      have hpar_t : G.SameWalkParity (w t).1 (w t).2 :=
        sameWalkParity_of_adj_prefix hw0par fun j hj ↦ hwadj j (hσw ▸ Nat.cast_lt.mpr hj)
      have hN₀_le : N₀ ≤ Nseq k :=
        Nat.le_mul_of_pos_left N₀ (Nat.one_le_pow k d (by omega))
      have ht_le := coordX_natAbs_le_of_eq_min_exitTime hs.step_coordX_le_one hRk hσw
        (hw01.trans hN₀_le) (hw02.trans hN₀_le)
        fun j hj ↦ hwadj j (hσw ▸ Nat.cast_lt.mpr hj)
      have hcol_ge : ck k ≤ (pairChainLaw G hs.deg_pos (w t).1 (w t).2).real
          (collBeforeExitSet coordX (Nseq (k + 1))) := by
        rw [hN_succ k]
        exact infCollWalkSpec_collBeforeExit_ge hs hd2 hd (hN_ge2 k) hpar_t ht_le.1 ht_le.2
      let _ := isProbabilityMeasure_pairChainLaw G hs.deg_pos (w t).1 (w t).2
      have hB_real : (pairChainLaw G hs.deg_pos (w t).1 (w t).2).real B ≤ 1 - ck k := by
        dsimp [B]
        rw [measureReal_compl (measurableSet_collBeforeExitSet coordX hRk1)]
        have huniv : (pairChainLaw G hs.deg_pos (w t).1 (w t).2).real Set.univ = 1 := by
          simp [measureReal_def]
        linarith
      have hB_enn := ENNReal.ofReal_le_ofReal hB_real
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hB_enn
    have hAk_fin : Ak k ∩ {w | σ k w ≠ ⊤} = Ak k := Set.inter_eq_left.mpr fun _ hw ↦ hw.1
    have hmeas_dom : MeasurableSet (Ak k ∩ {w | σ k w ≠ ⊤}) :=
      ((hσ k).measurableSpace_le _ (hAk_meas k)).inter
        ((measurableSet_singleton ⊤).preimage (hσ k).measurable').compl
    have hP_enn : P (Ak (k + 1)) ≤ ENNReal.ofReal (1 - ck k) * P (Ak k) := by
      calc P (Ak (k + 1))
          ≤ P (Ak k ∩ {w | σ k w ≠ ⊤} ∩
              stoppedValue (fun n ↦ (shift (S × S))^[n]) (σ k) ⁻¹' B) := measure_mono hsub
        _ = ∫⁻ w in Ak k ∩ {w | σ k w ≠ ⊤},
              markovChainLaw
                (Measure.dirac (stoppedValue (fun n (z : ℕ → S × S) ↦ z n) (σ k) w))
                (κ ∥ₖ κ) B ∂P := hSM
        _ ≤ ∫⁻ _ in Ak k ∩ {w | σ k w ≠ ⊤}, ENNReal.ofReal (1 - ck k) ∂P :=
            setLIntegral_mono' hmeas_dom hcond
        _ = ENNReal.ofReal (1 - ck k) * P (Ak k) := by
            rw [MeasureTheory.setLIntegral_const, hAk_fin]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P (Ak k))) hP_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hck_le k])] at htoReal
    exact htoReal
  have hAk_exp : ∀ M : ℕ, P.real (Ak M) ≤ Real.exp (- ∑ k ∈ Finset.range M, ck k) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero]
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (prob_le_one : P (Ak 0) ≤ 1))
    | succ M ih =>
      have h1_nn : 0 ≤ 1 - ck M := by linarith [hck_le M]
      calc P.real (Ak (M + 1))
          ≤ (1 - ck M) * P.real (Ak M) := hAk_step M
        _ ≤ (1 - ck M) * Real.exp (- ∑ k ∈ Finset.range M, ck k) :=
            mul_le_mul_of_nonneg_left ih h1_nn
        _ ≤ Real.exp (-ck M) * Real.exp (- ∑ k ∈ Finset.range M, ck k) :=
            mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (ck M))
              (Real.exp_pos _).le
        _ = Real.exp (- ∑ k ∈ Finset.range (M + 1), ck k) := by
            rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf
  have hnever_le_Ak : ∀ M : ℕ, P.real Hitᶜ ≤ P.real (Ak M) := fun M ↦ by
    have hRM : 1 ≤ Nseq M := by have := hN_ge2 M; omega
    have hsub_ae : ∀ᵐ w ∂P, w ∈ Hitᶜ → w ∈ Ak M := by
      filter_upwards [ae_validPair_pairChainLaw G hs.deg_pos u u',
        ae_min_exitTime_ne_top hs hRM u u'] with w ⟨hw0, hwadj⟩ hfin hwHit
      refine ⟨hfin, ?_, ?_, ?_, fun j _ ↦ hwadj j, fun n _ heq ↦ hwHit ⟨n, heq⟩⟩
      · rw [hw0]; exact hpar
      · rw [hw0]; exact huN₀
      · rw [hw0]; exact hu'N₀
    have hP_mono : P Hitᶜ ≤ P (Ak M) := measure_mono_ae hsub_ae
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P (Ak M)) hP_mono
  have htend_exp : Tendsto (fun M : ℕ ↦ Real.exp (- ∑ k ∈ Finset.range M, ck k)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
    refine tendsto_sum_range_atTop_of_not_summable hck_nn ?_
    exact not_summable_min_scale_of_not_summable hd2 hN₀_ge2 hs.env_pos hs.env_mono
      hs.env_not_summable
  have hnever_real : P.real Hitᶜ = 0 := by
    have hle0 : P.real Hitᶜ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend_exp
        (Eventually.of_forall fun M ↦ (hnever_le_Ak M).trans (hAk_exp M))
    exact le_antisymm hle0 measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hnever_real
  exact hnever_real.resolve_right (measure_ne_top P Hitᶜ)

private lemma infCollWalkSpec_hasInfiniteCollisionProperty {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    {coordX : S → ℤ} {env : ℕ → ℕ} (hs : InfCollWalkSpec G coordX env) :
    G.HasInfiniteCollisionProperty := by
  obtain ⟨d, hd2, hd⟩ := hs.horizMeetTime_ge_exitTime_lt (ε := 1 / 2) (by norm_num)
  have hst := G.isStochasticMatrix_srwMatrix hs.deg_pos
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  let κ := transitionKernelOfMatrix G.srwMatrix
  intro u u' hpar
  let P := pairChainLaw G hs.deg_pos u u'
  let _ := isProbabilityMeasure_pairChainLaw G hs.deg_pos u u'
  let Hit : Set (ℕ → S × S) := {w | ∃ n : ℕ, (w n).1 = (w n).2}
  have hHit_meas : MeasurableSet Hit := by
    rw [show Hit = ⋃ n : ℕ, (fun w : ℕ → S × S ↦ w n) ⁻¹' {q : S × S | q.1 = q.2} by
      ext w; simp [Hit]]
    exact MeasurableSet.iUnion fun n ↦
      (countable_measurableSet' _).preimage (measurable_pi_apply n)
  have h_shift : ∀ K : ℕ, ∀ᵐ w ∂P, ∃ n ≥ K, (w n).1 = (w n).2 := by
    intro K
    let τK : (ℕ → S × S) → WithTop ℕ := fun _ ↦ (K : WithTop ℕ)
    let hτK : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) τK :=
      isStoppingTime_const _ K
    let AK : Set (ℕ → S × S) :=
      {w | G.SameWalkParity (w 0).1 (w 0).2 ∧
        ∀ j < K, G.Adj (w j).1 (w (j + 1)).1 ∧ G.Adj (w j).2 (w (j + 1)).2}
    have hAK_meas : MeasurableSet[hτK.measurableSpace] AK := by
      rw [IsStoppingTime.measurableSpace_const]
      refine measurableSet_piLE_of_prefix fun w₁ w₂ hw ↦ ?_
      have h0 : w₁ 0 = w₂ 0 := hw 0 (Nat.zero_le K)
      have hadj : (∀ j < K, G.Adj (w₁ j).1 (w₁ (j + 1)).1 ∧ G.Adj (w₁ j).2 (w₁ (j + 1)).2) ↔
          (∀ j < K, G.Adj (w₂ j).1 (w₂ (j + 1)).1 ∧ G.Adj (w₂ j).2 (w₂ (j + 1)).2) :=
        forall₂_congr fun j hj ↦ by rw [hw j hj.le, hw (j + 1) (Nat.succ_le_of_lt hj)]
      simp only [AK, Set.mem_ofPred_eq, h0, hadj]
    have hAK_prob : P AK = 1 := by
      refine (ae_iff_measure_eq_one' P (hτK.measurableSpace_le _ hAK_meas)).mp ?_
      filter_upwards [ae_validPair_pairChainLaw G hs.deg_pos u u'] with w ⟨hw0, hwadj⟩
      refine ⟨?_, fun j _ ↦ hwadj j⟩
      rw [hw0]; exact hpar
    have hSM := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (u, u')) (κ ∥ₖ κ) hτK hAK_meas hHit_meas
    have hP_shift : P ((shift (S × S))^[K] ⁻¹' Hit) = 1 := by
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞)
          = ∫⁻ _ in AK, 1 ∂P := by rw [MeasureTheory.setLIntegral_const, hAK_prob, mul_one]
        _ = ∫⁻ w in AK,
              markovChainLaw
                (Measure.dirac (stoppedValue (fun n (z : ℕ → S × S) ↦ z n) τK w))
                (κ ∥ₖ κ) Hit ∂P := by
            refine setLIntegral_congr_fun (hτK.measurableSpace_le _ hAK_meas) fun w hw ↦ ?_
            have hsw : stoppedValue (fun n (z : ℕ → S × S) ↦ z n) τK w = w K := rfl
            rw [hsw, ← Prod.eta (w K)]
            change 1 = pairChainLaw G hs.deg_pos (w K).1 (w K).2 Hit
            rw [infCollWalkSpec_hit_prob_eq_one hs hd2 hd
              (sameWalkParity_of_adj_prefix hw.1 hw.2)]
        _ = ∫⁻ w in AK ∩ {w | τK w ≠ ⊤},
              markovChainLaw
                (Measure.dirac (stoppedValue (fun n (z : ℕ → S × S) ↦ z n) τK w))
                (κ ∥ₖ κ) Hit ∂P := by
            simp [τK]
        _ = P (AK ∩ {w | τK w ≠ ⊤} ∩
              stoppedValue (fun n ↦ (shift (S × S))^[n]) τK ⁻¹' Hit) := hSM.symm
        _ ≤ P ((shift (S × S))^[K] ⁻¹' Hit) := by
            have hst_eq :
                stoppedValue (fun n ↦ (shift (S × S))^[n]) τK = (shift (S × S))^[K] :=
              funext fun _ ↦ rfl
            have hinter : AK ∩ {w | τK w ≠ ⊤} ∩
                stoppedValue (fun n ↦ (shift (S × S))^[n]) τK ⁻¹' Hit =
                AK ∩ (shift (S × S))^[K] ⁻¹' Hit := by
              rw [hst_eq]; simp [τK]
            rw [hinter]
            exact measure_mono Set.inter_subset_right
    have hmeas_sh : MeasurableSet ((shift (S × S))^[K] ⁻¹' Hit) :=
      hHit_meas.preimage (measurable_shift_iterate K)
    filter_upwards [(ae_iff_measure_eq_one' P hmeas_sh).mpr hP_shift] with w ⟨m, hm⟩
    exact ⟨m + K, Nat.le_add_left K m, by simpa [shift_iterate_apply] using hm⟩
  have hP_inf : ∀ᵐ w ∂P, {n : ℕ | (w n).1 = (w n).2}.Infinite := by
    rw [← ae_all_iff] at h_shift
    filter_upwards [h_shift] with w hw
    exact Nat.frequently_atTop_iff_infinite.mp (Filter.frequently_atTop.mpr hw)
  have hmeas_inf_pair :
      MeasurableSet {p : (ℕ → S) × (ℕ → S) | {n : ℕ | p.1 n = p.2 n}.Infinite} := by
    have hset : {p : (ℕ → S) × (ℕ → S) | {n : ℕ | p.1 n = p.2 n}.Infinite} =
        ⋂ K : ℕ, ⋃ n ≥ K, (fun p : (ℕ → S) × (ℕ → S) ↦ (p.1 n, p.2 n)) ⁻¹'
          {q : S × S | q.1 = q.2} := by
      ext p
      dsimp only [Set.mem_ofPred_eq]
      rw [← Nat.frequently_atTop_iff_infinite (p := fun n ↦ p.1 n = p.2 n),
        Filter.frequently_atTop]
      simp [Set.mem_iInter, Set.mem_iUnion]
    rw [hset]
    exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (countable_measurableSet' _).preimage (by fun_prop)
  have hmeas_inf_w : MeasurableSet {w : ℕ → S × S | {n : ℕ | (w n).1 = (w n).2}.Infinite} := by
    change MeasurableSet
      (unzipPaths ⁻¹' {p : (ℕ → S) × (ℕ → S) | {n : ℕ | p.1 n = p.2 n}.Infinite})
    exact hmeas_inf_pair.preimage measurable_unzipPaths
  rw [show P = ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).map zipPaths from
      (pairPathLaw_map_zip G hs.deg_pos u u').symm,
    ae_map_iff measurable_zipPaths.aemeasurable hmeas_inf_w] at hP_inf
  exact hP_inf

end MultiScale

/-! ### 4. Chen–Chen Theorem on `combGraph` and `halfCombGraph` and Examples -/

section CombTheorems

private lemma not_summable_of_tsum_inv_eq_top {env : ℕ → ℕ} (henv : ∀ n : ℕ, 1 ≤ env n)
    (htop : (∑' n : ℕ, ((env n : ℝ≥0∞))⁻¹) = ⊤) :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (env n : ℝ)) := by
  intro hsum
  have hterm : ∀ n : ℕ, ((env n : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((1 : ℝ) / (env n : ℝ)) := fun n ↦ by
    have hpos : (0 : ℝ) < (env n : ℝ) := by exact_mod_cast henv n
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  have hle : (∑' n : ℕ, ((env n : ℝ≥0∞))⁻¹) ≤
      ENNReal.ofReal (∑' n : ℕ, (1 : ℝ) / (env n : ℝ)) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum s fun _ _ ↦ by positivity)
  rw [htop, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

private lemma combGraph_infCollWalkSpec (f : ℤ → ℕ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (combRunningMax f n : ℝ))) :
    InfCollWalkSpec (combGraph f) (fun v ↦ v.1.1) (combRunningMax f) where
  deg_pos := combGraph_degree_pos f
  step_coordX_le_one hadj := by
    rw [combGraph_adj] at hadj
    rcases hadj with ⟨hx, _⟩ | ⟨_, _, hx⟩ <;> omega
  env_pos := one_le_combRunningMax f
  env_mono := combRunningMax_mono f
  env_not_summable := hdiv
  horizMeetTime_ge_exitTime_lt := combGraph_horizMeetTime_ge_exitTime_lt f
  sameHorizCollision_ge_env {R u u'} hpar hxeq hxR := by
    have hge := combGraph_sameHorizCollision_ge f u u' hpar hxeq
    have hfR : f u.1.1 ≤ combRunningMax f R := by
      have h1 : -(R : ℤ) ≤ u.1.1 := by omega
      have h2 : u.1.1 ≤ (R : ℤ) := by omega
      exact le_combRunningMax f h1 h2
    have hmax : (max 1 (f u.1.1) : ℝ) ≤ (combRunningMax f R : ℝ) := by
      exact_mod_cast max_le (one_le_combRunningMax f R) hfR
    have hden : 4 * (max 1 (f u.1.1) : ℝ) ≤ 4 * (combRunningMax f R : ℝ) := by linarith
    have hpos : (0 : ℝ) < 4 * (max 1 (f u.1.1) : ℝ) := by positivity
    exact (one_div_le_one_div_of_le hpos hden).trans hge
  ae_exit_ball _ hR u := combGraph_ae_exit_ball f hR u

private lemma halfCombGraph_infCollWalkSpec (g : ℕ → ℕ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (halfCombRunningMax g n : ℝ))) :
    InfCollWalkSpec (halfCombGraph g) (fun v ↦ (v.1.1 : ℤ)) (halfCombRunningMax g) where
  deg_pos := halfCombGraph_degree_pos g
  step_coordX_le_one hadj := by
    rw [halfCombGraph_adj] at hadj
    rcases hadj with ⟨hx, _⟩ | ⟨_, _, hx | hx⟩ <;> omega
  env_pos := one_le_halfCombRunningMax g
  env_mono := halfCombRunningMax_mono g
  env_not_summable := hdiv
  horizMeetTime_ge_exitTime_lt := halfCombGraph_horizMeetTime_ge_exitTime_lt g
  sameHorizCollision_ge_env {R u u'} hpar hxeq hxR := by
    have hx : u.1.1 = u'.1.1 := Int.ofNat.inj hxeq
    have hge := halfCombGraph_sameHorizCollision_ge g u u' hpar hx
    have hxR' : u.1.1 ≤ R := by simpa using hxR
    have hgR : g u.1.1 ≤ halfCombRunningMax g R := le_halfCombRunningMax g hxR'
    have hmax : (max 1 (g u.1.1) : ℝ) ≤ (halfCombRunningMax g R : ℝ) := by
      exact_mod_cast max_le (one_le_halfCombRunningMax g R) hgR
    have hden : 4 * (max 1 (g u.1.1) : ℝ) ≤ 4 * (halfCombRunningMax g R : ℝ) := by linarith
    have hpos : (0 : ℝ) < 4 * (max 1 (g u.1.1) : ℝ) := by positivity
    simpa using (one_div_le_one_div_of_le hpos hden).trans hge
  ae_exit_ball _ hR u := by simpa using halfCombGraph_ae_exit_ball g hR u

/-- **Chen–Chen (2011) Theorem 1.1 on `combGraph f`**: if
`∑' n, (combRunningMax f n)⁻¹` diverges (i.e., `¬ Summable (fun n ↦ 1 / combRunningMax f n)`),
then two independent simple random walks on `combGraph f` starting from any same-parity vertices
collide infinitely often almost surely. -/
theorem combGraph_hasInfiniteCollisionProperty (f : ℤ → ℕ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (combRunningMax f n : ℝ))) :
    (combGraph f).HasInfiniteCollisionProperty :=
  infCollWalkSpec_hasInfiniteCollisionProperty (combGraph_infCollWalkSpec f hdiv)

/-- Extended-nonnegative divergence form of
`SimpleGraph.combGraph_hasInfiniteCollisionProperty`: if
`∑' n : ℕ, ((combRunningMax f n : ℝ≥0∞))⁻¹ = ⊤`, then `combGraph f` has the infinite collision
property. -/
theorem combGraph_hasInfiniteCollisionProperty_of_tsum_eq_top (f : ℤ → ℕ)
    (hdiv : (∑' n : ℕ, ((combRunningMax f n : ℝ≥0∞))⁻¹) = ⊤) :
    (combGraph f).HasInfiniteCollisionProperty :=
  combGraph_hasInfiniteCollisionProperty f
    (not_summable_of_tsum_inv_eq_top (one_le_combRunningMax f) hdiv)

/-- Pointwise same-start specialization of `SimpleGraph.combGraph_hasInfiniteCollisionProperty`
at any vertex `u : CombVertex f`. -/
theorem combGraph_hasInfiniteCollisionPropertyAt_of_not_summable (f : ℤ → ℕ)
    (u : CombVertex f)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (combRunningMax f n : ℝ))) :
    (combGraph f).HasInfiniteCollisionPropertyAt u :=
  HasInfiniteCollisionProperty.at_vertex (combGraph f)
    (combGraph_hasInfiniteCollisionProperty f hdiv) u

/-- **First-quadrant Chen–Chen theorem on `halfCombGraph g`**: if
`¬ Summable (fun n ↦ 1 / halfCombRunningMax g n)`, then two independent simple random walks on
`halfCombGraph g` starting from any same-parity vertices collide infinitely often almost
surely. -/
theorem halfCombGraph_hasInfiniteCollisionProperty (g : ℕ → ℕ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (halfCombRunningMax g n : ℝ))) :
    (halfCombGraph g).HasInfiniteCollisionProperty :=
  infCollWalkSpec_hasInfiniteCollisionProperty (halfCombGraph_infCollWalkSpec g hdiv)

/-- Extended-nonnegative divergence form of
`SimpleGraph.halfCombGraph_hasInfiniteCollisionProperty`: if
`∑' n : ℕ, ((halfCombRunningMax g n : ℝ≥0∞))⁻¹ = ⊤`, then `halfCombGraph g` has the infinite
collision property. -/
theorem halfCombGraph_hasInfiniteCollisionProperty_of_tsum_eq_top (g : ℕ → ℕ)
    (hdiv : (∑' n : ℕ, ((halfCombRunningMax g n : ℝ≥0∞))⁻¹) = ⊤) :
    (halfCombGraph g).HasInfiniteCollisionProperty :=
  halfCombGraph_hasInfiniteCollisionProperty g
    (not_summable_of_tsum_inv_eq_top (one_le_halfCombRunningMax g) hdiv)

/-- Pointwise same-start specialization of
`SimpleGraph.halfCombGraph_hasInfiniteCollisionProperty` at any vertex `u : HalfCombVertex g`. -/
theorem halfCombGraph_hasInfiniteCollisionPropertyAt_of_not_summable (g : ℕ → ℕ)
    (u : HalfCombVertex g)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (halfCombRunningMax g n : ℝ))) :
    (halfCombGraph g).HasInfiniteCollisionPropertyAt u :=
  HasInfiniteCollisionProperty.at_vertex (halfCombGraph g)
    (halfCombGraph_hasInfiniteCollisionProperty g hdiv) u

/-- Scoped `LocallyFinite` instance on the half-line graph `hasse ℕ`. -/
noncomputable scoped instance instLocallyFiniteHasseNat : (hasse ℕ).LocallyFinite :=
  fun x ↦
    ((Finset.finite_toSet ({x - 1, x + 1} : Finset ℕ)).subset fun y hy ↦ by
      rw [mem_neighborSet, hasse_adj, Order.covBy_iff_add_one_eq,
        Order.covBy_iff_add_one_eq] at hy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      omega).fintype

/-- The standard nearest-neighbor integer line `hasse ℤ` has the infinite collision property. -/
theorem hasse_int_hasInfiniteCollisionProperty : (hasse ℤ).HasInfiniteCollisionProperty := by
  have hzero : (combGraph (fun _ : ℤ ↦ 0)).HasInfiniteCollisionProperty := by
    refine combGraph_hasInfiniteCollisionProperty (fun _ ↦ 0) ?_
    have hrm : ∀ n : ℕ, combRunningMax (fun _ : ℤ ↦ 0) n = 1 := fun n ↦ by
      rw [combRunningMax_def]
      have hsup : (Finset.Icc (-n : ℤ) n).sup (fun _ ↦ 0) = 0 :=
        le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Nat.zero_le _)
      rw [hsup]; simp
    simp only [hrm, Nat.cast_one, div_one]
    exact (summable_const_iff (1 : ℝ)).not.mpr one_ne_zero
  exact (combGraphZeroIsoHasse.hasInfiniteCollisionProperty_iff (combGraph_degree_pos _)).mp hzero

/-- The standard nearest-neighbor half-line `hasse ℕ` has the infinite collision property. -/
theorem hasse_nat_hasInfiniteCollisionProperty : (hasse ℕ).HasInfiniteCollisionProperty := by
  have hzero : (halfCombGraph (fun _ : ℕ ↦ 0)).HasInfiniteCollisionProperty := by
    refine halfCombGraph_hasInfiniteCollisionProperty (fun _ ↦ 0) ?_
    have hrm : ∀ n : ℕ, halfCombRunningMax (fun _ : ℕ ↦ 0) n = 1 := fun n ↦ by
      rw [halfCombRunningMax_def]
      have hsup : (Finset.Icc 0 n).sup (fun _ ↦ 0) = 0 :=
        le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Nat.zero_le _)
      rw [hsup]; simp
    simp only [hrm, Nat.cast_one, div_one]
    exact (summable_const_iff (1 : ℝ)).not.mpr one_ne_zero
  exact (halfCombGraphZeroIsoHasse.hasInfiniteCollisionProperty_iff
    (halfCombGraph_degree_pos _)).mp hzero

private lemma not_summable_one_div_max_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (max 1 n : ℕ)) := by
  intro hsum
  have hshift := (summable_nat_add_iff 1).mpr hsum
  have heq : (fun n : ℕ ↦ (1 : ℝ) / ((max 1 (n + 1) : ℕ) : ℝ)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    ext n
    rw [max_eq_right (by omega), one_div]
  rw [heq] at hshift
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

/-- The unbounded two-sided wedge comb `combGraph Int.natAbs` (`f(x) = |x|`) has the infinite
collision property. -/
theorem combGraph_natAbs_hasInfiniteCollisionProperty :
    (combGraph Int.natAbs).HasInfiniteCollisionProperty := by
  refine combGraph_hasInfiniteCollisionProperty Int.natAbs ?_
  have hrm : ∀ n : ℕ, combRunningMax Int.natAbs n = max 1 n := fun n ↦ by
    rw [combRunningMax_def]
    have hsup : (Finset.Icc (-n : ℤ) n).sup Int.natAbs = n := by
      refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_
      · rw [Finset.mem_Icc] at hi; omega
      · exact Finset.le_sup (f := Int.natAbs)
          (Finset.mem_Icc.mpr ⟨by linarith [Nat.cast_nonneg (α := ℤ) n], le_rfl⟩) |>.trans_eq'
          (by simp)
    rw [hsup]
  simpa only [hrm] using not_summable_one_div_max_one

/-- The unbounded first-quadrant wedge comb `halfCombGraph id` (`g(n) = n`) has the infinite
collision property. -/
theorem halfCombGraph_id_hasInfiniteCollisionProperty :
    (halfCombGraph id).HasInfiniteCollisionProperty := by
  refine halfCombGraph_hasInfiniteCollisionProperty id ?_
  have hrm : ∀ n : ℕ, halfCombRunningMax id n = max 1 n := fun n ↦ by
    rw [halfCombRunningMax_def]
    have hsup : (Finset.Icc 0 n).sup id = n := by
      refine le_antisymm (Finset.sup_le fun i hi ↦ (Finset.mem_Icc.mp hi).2) ?_
      exact Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨Nat.zero_le n, le_rfl⟩)
    rw [hsup]
  simpa only [hrm] using not_summable_one_div_max_one

end CombTheorems

end SimpleGraph
