module

public import PaperLib.Dynamics.Circle.ExpandingMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Expanding-Map Markov Partitions, Symbolic Coding, and the Binary Cantor Shift

Local open embeddings, uniform open-image covering radii, one-sided topological Markov partitions
(regular closed atoms, disjoint interiors, covering, and interior-to-interior Markov property),
transition matrices, admissible words and sequences, symbolic coding surjectivity, the
Bowen--Ruelle / Przytycki--Urbański existence theorem for arbitrarily small-mesh Markov partitions
of open distance-expanding maps, and the canonical binary Cantor shift witness.

## Main declarations
- Open embeddings & cover radius: `Dynamics.isOpenEmbedding_domRestrict_of_injOn`,
  `Dynamics.interior_image_eq_image_interior_of_injOn`, `Dynamics.uniformCoverRadius`,
  `Dynamics.uniformCoverRadius_pos`, `Dynamics.ball_uniformCoverRadius_subset_image_ball`.
- Markov partitions & symbolic coding: `Dynamics.IsExpandingMarkovPartition`,
  `Dynamics.partitionMesh`, `Dynamics.IsMarkovTransition`, `Dynamics.markovTransitionMatrix`,
  `Dynamics.IsMarkovAdmissibleWord`, `Dynamics.IsMarkovAdmissibleSeq`, `Dynamics.codingMap`,
  `Dynamics.surjective_codingMap`, `Dynamics.exists_isExpandingMarkovPartition_lt`.
- Binary Cantor witness: `Dynamics.CantorSpace`, `Dynamics.cantorShift`,
  `Dynamics.cantorPartition`, `Dynamics.isExpandingOnBalls_cantorShift`,
  `Dynamics.isTopologicallyTransitive_cantorShift`,
  `Dynamics.isExpandingMarkovPartition_cantorPartition`, `Dynamics.partitionMesh_cantorPartition`,
  `Dynamics.not_isExpandingOnBalls_id_cantor`.
-/

@[expose] public section

namespace Dynamics
open Filter Function Set

/-! ### Local open embeddings and uniform cover radius -/

section LocalOpenEmbedding
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- A continuous open map injective on an open set `U` restricts to an `IsOpenEmbedding` on `U`. -/
theorem isOpenEmbedding_domRestrict_of_injOn {f : X → Y} (hf : Continuous f)
    (hopen : IsOpenMap f) {U : Set X} (hU : IsOpen U) (hinj : InjOn f U) :
    Topology.IsOpenEmbedding (U.domRestrict f) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val)
    (Set.injOn_iff_injective.mp hinj) (hopen.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)

/-- On an open set `W` where a continuous open map `f` is injective, `f` commutes with `interior`
on every subset `S ⊆ W`. -/
theorem interior_image_eq_image_interior_of_injOn {f : X → Y} (hf : Continuous f)
    (hopen : IsOpenMap f) {W S : Set X} (hW : IsOpen W) (hSW : S ⊆ W) (hinj : InjOn f W) :
    interior (f '' S) = f '' interior S := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (interior_maximal (image_mono interior_subset) (hopen _ isOpen_interior))
  obtain ⟨x, hxS, rfl⟩ := interior_subset hy
  refine ⟨x, mem_interior.mpr ⟨W ∩ f ⁻¹' interior (f '' S), ?_,
    hW.inter (isOpen_interior.preimage hf), hSW hxS, hy⟩, rfl⟩
  rintro z ⟨hzW, hfz⟩; obtain ⟨a, haS, hfa⟩ := interior_subset hfz
  exact (hinj hzW (hSW haS) hfa.symm) ▸ haS
end LocalOpenEmbedding

section UniformCoverRadius
variable {X : Type*} [PseudoMetricSpace X]
/-- A continuous open map satisfying `IsExpandingOnBalls f ξ lam` restricts to an open embedding
on every open ball `Metric.ball x ξ`. -/
theorem IsExpandingOnBalls.isOpenEmbedding_domRestrict_ball {f : X → X} {ξ lam : ℝ}
    (hexp : IsExpandingOnBalls f ξ lam) (hf : Continuous f) (hopen : IsOpenMap f) (x : X) :
    Topology.IsOpenEmbedding ((Metric.ball x ξ).domRestrict f) :=
  isOpenEmbedding_domRestrict_of_injOn hf hopen Metric.isOpen_ball
    (Set.injOn_iff_injective.mpr (hexp.2.2.2 x).injective)

/-- Uniform open-image covering radius of `f : X → X` at scale `ξ`, capped at `1` so the supremum
is unconditionally bounded above: `sSup {δ ∈ [0, 1] | ∀ x, ball (f x) δ ⊆ f '' ball x ξ}`. -/
noncomputable def uniformCoverRadius (f : X → X) (ξ : ℝ) : ℝ :=
  sSup {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x ξ}

lemma uniformCoverRadius_def (f : X → X) (ξ : ℝ) : uniformCoverRadius f ξ =
    sSup {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x ξ} := rfl

/-- The uniform covering radius is always nonnegative. -/
theorem uniformCoverRadius_nonneg (f : X → X) (ξ : ℝ) : 0 ≤ uniformCoverRadius f ξ :=
  le_csSup ⟨1, fun _ hδ ↦ hδ.2.1⟩ ⟨le_rfl, zero_le_one, fun _ _ hy ↦ by simp at hy⟩

/-- The uniform covering radius is always bounded above by `1`. -/
theorem uniformCoverRadius_le_one (f : X → X) (ξ : ℝ) : uniformCoverRadius f ξ ≤ 1 :=
  csSup_le ⟨0, le_rfl, zero_le_one, fun _ _ hy ↦ by simp at hy⟩ fun _ hδ ↦ hδ.2.1

/-- For every `x : X`, `Metric.ball (f x) (uniformCoverRadius f ξ) ⊆ f '' Metric.ball x ξ`. -/
theorem ball_uniformCoverRadius_subset_image_ball (f : X → X) (ξ : ℝ) (x : X) :
    Metric.ball (f x) (uniformCoverRadius f ξ) ⊆ f '' Metric.ball x ξ := fun _ hy ↦ by
  rw [Metric.mem_ball, uniformCoverRadius_def] at hy
  obtain ⟨_, hδ, hlt⟩ := exists_lt_of_lt_csSup
    (by exact ⟨0, le_rfl, zero_le_one, fun _ _ h ↦ by simp at h⟩) hy
  exact hδ.2.2 x (Metric.mem_ball.mpr hlt)

private lemma exists_uniform_ball_subset_image_ball [CompactSpace X] {f : X → X}
    (hf : Continuous f) (hopen : IsOpenMap f) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ₀ > 0, ∀ x : X, Metric.ball (f x) δ₀ ⊆ f '' Metric.ball x ξ := by
  by_contra! hnot
  have hseq : ∀ k : ℕ, ∃ p q : X, dist (f p) q < 1 / ((k : ℝ) + 1) ∧ q ∉ f '' Metric.ball p ξ :=
    fun k ↦ by
      obtain ⟨x, hx⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨q, hqb, hqn⟩ := Set.not_subset.mp hx
      rw [Metric.mem_ball, dist_comm] at hqb; exact ⟨x, q, hqb, hqn⟩
  choose p q hpq using hseq
  obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (p k))
  have hdist_zero : Tendsto (fun k ↦ dist (f (p (φ k))) (q (φ k))) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hpq (φ k)).1.le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hq_lim : Tendsto (fun k ↦ q (φ k)) atTop (nhds (f z)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hf_lim : Tendsto (fun k ↦ f (p (φ k))) atTop (nhds (f z)) := (hf.tendsto z).comp hφ_lim
    filter_upwards [(Metric.tendsto_nhds.mp hf_lim) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hdist_zero) (ε / 2) (half_pos hε)] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk2
    linarith [dist_triangle (q (φ k)) (f (p (φ k))) (f z), dist_comm (q (φ k)) (f (p (φ k)))]
  have hev1 : ∀ᶠ k in atTop, q (φ k) ∈ f '' Metric.ball z (ξ / 2) := hq_lim.eventually
    ((hopen _ Metric.isOpen_ball).mem_nhds ⟨z, Metric.mem_ball_self (half_pos hξ), rfl⟩)
  obtain ⟨k, hqk, hpk⟩ := (hev1.and ((Metric.tendsto_nhds.mp hφ_lim) (ξ / 2) (half_pos hξ))).exists
  refine (hpq (φ k)).2 (Set.image_mono (fun w hw ↦ ?_) hqk)
  rw [Metric.mem_ball] at hw ⊢; change dist (p (φ k)) z < ξ / 2 at hpk
  linarith [dist_triangle w z (p (φ k)), dist_comm (p (φ k)) z]

/-- On a compact pseudometric space, continuous open `f` has `0 < uniformCoverRadius f ξ`. -/
theorem uniformCoverRadius_pos [CompactSpace X] {f : X → X} (hf : Continuous f)
    (hopen : IsOpenMap f) {ξ : ℝ} (hξ : 0 < ξ) : 0 < uniformCoverRadius f ξ := by
  obtain ⟨δ₀, hδ₀, hball⟩ := exists_uniform_ball_subset_image_ball hf hopen hξ
  exact (lt_min hδ₀ zero_lt_one).trans_le (le_csSup ⟨1, fun _ hδ ↦ hδ.2.1⟩
    ⟨(lt_min hδ₀ zero_lt_one).le, min_le_right _ _,
      fun x ↦ (Metric.ball_subset_ball (min_le_left _ _)).trans (hball x)⟩)
end UniformCoverRadius

/-! ### One-sided topological Markov partitions, mesh, transitions, and words -/

section MarkovPartitionDefs
variable {X ι : Type*} [TopologicalSpace X]
private lemma isClosed_piNat_rel [TopologicalSpace ι] [DiscreteTopology ι] (R : ι → ι → Prop) :
    IsClosed {u : ℕ → ι | ∀ n : ℕ, R (u n) (u (n + 1))} := by
  have heq : {u : ℕ → ι | ∀ n : ℕ, R (u n) (u (n + 1))} =
      ⋂ n : ℕ, (fun u : ℕ → ι ↦ (u n, u (n + 1))) ⁻¹' {p : ι × ι | R p.1 p.2} := by ext u; simp
  rw [heq]; exact isClosed_iInter fun n ↦ (isClosed_discrete _).preimage
    ((continuous_apply n).prodMk (continuous_apply (n + 1)))

/-- A family `A : ι → Set X` is an expanding-map topological Markov partition for `f : X → X` if
every atom is nonempty and regular closed (`closure (interior (A i)) = A i`), distinct atoms have
disjoint interiors, `⋃ i, A i = Set.univ`, and `(f '' interior (A i) ∩ interior (A j)).Nonempty`
implies `interior (A j) ⊆ f '' interior (A i)`. -/
def IsExpandingMarkovPartition (f : X → X) (A : ι → Set X) : Prop :=
  (∀ i : ι, (A i).Nonempty) ∧ (∀ i : ι, closure (interior (A i)) = A i) ∧
  (∀ i j : ι, i ≠ j → Disjoint (interior (A i)) (interior (A j))) ∧
  (⋃ i : ι, A i = Set.univ) ∧
  (∀ i j : ι, (f '' interior (A i) ∩ interior (A j)).Nonempty →
    interior (A j) ⊆ f '' interior (A i))

lemma isExpandingMarkovPartition_def (f : X → X) (A : ι → Set X) :
    IsExpandingMarkovPartition f A =
      ((∀ i : ι, (A i).Nonempty) ∧ (∀ i : ι, closure (interior (A i)) = A i) ∧
       (∀ i j : ι, i ≠ j → Disjoint (interior (A i)) (interior (A j))) ∧
       (⋃ i : ι, A i = Set.univ) ∧
       (∀ i j : ι, (f '' interior (A i) ∩ interior (A j)).Nonempty →
         interior (A j) ⊆ f '' interior (A i))) := rfl

@[simp, grind =] lemma isExpandingMarkovPartition_iff {f : X → X} {A : ι → Set X} :
    IsExpandingMarkovPartition f A ↔
      (∀ i : ι, (A i).Nonempty) ∧ (∀ i : ι, closure (interior (A i)) = A i) ∧
      (∀ i j : ι, i ≠ j → Disjoint (interior (A i)) (interior (A j))) ∧
      (⋃ i : ι, A i = Set.univ) ∧
      (∀ i j : ι, (f '' interior (A i) ∩ interior (A j)).Nonempty →
        interior (A j) ⊆ f '' interior (A i)) := Iff.rfl
namespace IsExpandingMarkovPartition
variable {f : X → X} {A : ι → Set X}
/-- Every atom of a Markov partition is nonempty. -/
theorem nonempty (hA : IsExpandingMarkovPartition f A) (i : ι) : (A i).Nonempty := hA.1 i

/-- Every atom of a Markov partition is regular closed. -/
theorem closure_interior (hA : IsExpandingMarkovPartition f A) (i : ι) :
    closure (interior (A i)) = A i := hA.2.1 i

/-- Every atom of a Markov partition is closed. -/
theorem isClosed (hA : IsExpandingMarkovPartition f A) (i : ι) : IsClosed (A i) :=
  hA.closure_interior i ▸ isClosed_closure

/-- Every atom of a Markov partition is compact when the ambient space is compact. -/
theorem isCompact [CompactSpace X] (hA : IsExpandingMarkovPartition f A) (i : ι) :
    IsCompact (A i) := (hA.isClosed i).isCompact

/-- Every atom of a Markov partition has nonempty interior. -/
theorem interior_nonempty (hA : IsExpandingMarkovPartition f A) (i : ι) :
    (interior (A i)).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  exact (hA.nonempty i).ne_empty (by rw [← hA.closure_interior i, h, closure_empty])

/-- Distinct atoms of a Markov partition have disjoint interiors. -/
theorem disjoint_interior (hA : IsExpandingMarkovPartition f A) {i j : ι} (hij : i ≠ j) :
    Disjoint (interior (A i)) (interior (A j)) := hA.2.2.1 i j hij

/-- The atoms of a Markov partition cover the entire space. -/
theorem iUnion_eq_univ (hA : IsExpandingMarkovPartition f A) : ⋃ i : ι, A i = Set.univ := hA.2.2.2.1

/-- Interior Markov covering: if `f '' interior (A i)` meets `interior (A j)`, it contains it. -/
theorem interior_subset_image_interior (hA : IsExpandingMarkovPartition f A) {i j : ι}
    (h : (f '' interior (A i) ∩ interior (A j)).Nonempty) : interior (A j) ⊆ f '' interior (A i) :=
  hA.2.2.2.2 i j h

/-- For continuous `f`, `f '' interior (A i)` meets `interior (A j)` iff `f '' A i` does. -/
theorem inter_image_interior_iff (hA : IsExpandingMarkovPartition f A) (hf : Continuous f)
    (i j : ι) :
    (f '' interior (A i) ∩ interior (A j)).Nonempty ↔ (f '' A i ∩ interior (A j)).Nonempty := by
  refine ⟨fun ⟨y, hy1, hy2⟩ ↦ ⟨y, image_mono interior_subset hy1, hy2⟩, ?_⟩
  rintro ⟨_, ⟨x, hxA, rfl⟩, hfx⟩; rw [← hA.closure_interior i, mem_closure_iff] at hxA
  obtain ⟨z, hzf, hzi⟩ := hxA (f ⁻¹' interior (A j)) (isOpen_interior.preimage hf) hfx
  exact ⟨f z, ⟨z, hzi, rfl⟩, hzf⟩

/-- On a compact Hausdorff space, continuous `f` upgrades interior covering to `A j ⊆ f '' A i`. -/
theorem subset_image_of_inter_nonempty [CompactSpace X] [T2Space X]
    (hA : IsExpandingMarkovPartition f A) (hf : Continuous f) {i j : ι}
    (h : (f '' interior (A i) ∩ interior (A j)).Nonempty) : A j ⊆ f '' A i :=
  hA.closure_interior j ▸ closure_minimal
    ((hA.interior_subset_image_interior h).trans (image_mono interior_subset))
    ((hA.isCompact i).image hf).isClosed
end IsExpandingMarkovPartition

/-- Markov transition relation: `f '' interior (A i)` intersects `interior (A j)`. -/
def IsMarkovTransition (f : X → X) (A : ι → Set X) (i j : ι) : Prop :=
  (f '' interior (A i) ∩ interior (A j)).Nonempty

lemma isMarkovTransition_def (f : X → X) (A : ι → Set X) (i j : ι) :
    IsMarkovTransition f A i j = (f '' interior (A i) ∩ interior (A j)).Nonempty := rfl

@[simp, grind =] lemma isMarkovTransition_iff {f : X → X} {A : ι → Set X} {i j : ι} :
    IsMarkovTransition f A i j ↔ (f '' interior (A i) ∩ interior (A j)).Nonempty := Iff.rfl

/-- For continuous `f` and Markov partition `A`, `IsMarkovTransition f A i j` holds iff
`f '' A i` intersects `interior (A j)`. -/
theorem IsExpandingMarkovPartition.isMarkovTransition_iff_image_inter {f : X → X} {A : ι → Set X}
    (hA : IsExpandingMarkovPartition f A) (hf : Continuous f) (i j : ι) :
    IsMarkovTransition f A i j ↔ (f '' A i ∩ interior (A j)).Nonempty :=
  hA.inter_image_interior_iff hf i j

/-- The `{0, 1}`-valued transition matrix associated to a partition `A : ι → Set X` under `f`. -/
noncomputable def markovTransitionMatrix (f : X → X) (A : ι → Set X) : Matrix ι ι ℕ := by
  classical exact Matrix.of fun i j ↦ if IsMarkovTransition f A i j then 1 else 0

lemma markovTransitionMatrix_def (f : X → X) (A : ι → Set X) :
    markovTransitionMatrix f A =
      (by classical exact Matrix.of fun i j ↦ if IsMarkovTransition f A i j then 1 else 0) := rfl

lemma markovTransitionMatrix_apply (f : X → X) (A : ι → Set X) (i j : ι)
    [Decidable (IsMarkovTransition f A i j)] :
    markovTransitionMatrix f A i j = if IsMarkovTransition f A i j then 1 else 0 := by
  rw [markovTransitionMatrix_def]; simp only [Matrix.of_apply]; split_ifs <;> rfl
section MatrixAPI
variable {f : X → X} {A : ι → Set X} {i j : ι}
lemma markovTransitionMatrix_apply_of (h : IsMarkovTransition f A i j) :
    markovTransitionMatrix f A i j = 1 := by
  classical rw [markovTransitionMatrix_apply, ite_eq_left h]

lemma markovTransitionMatrix_apply_of_not (h : ¬ IsMarkovTransition f A i j) :
    markovTransitionMatrix f A i j = 0 := by
  classical rw [markovTransitionMatrix_apply, ite_eq_right h]

@[simp, grind =] lemma markovTransitionMatrix_eq_one_iff :
    markovTransitionMatrix f A i j = 1 ↔ IsMarkovTransition f A i j := by
  classical rw [markovTransitionMatrix_apply]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false not_false h

@[simp, grind =] lemma markovTransitionMatrix_eq_zero_iff :
    markovTransitionMatrix f A i j = 0 ↔ ¬ IsMarkovTransition f A i j := by
  classical rw [markovTransitionMatrix_apply]; split_ifs with h
  · exact iff_of_false not_false (not_not.mpr h)
  · exact iff_of_true rfl h
end MatrixAPI
/-- Every entry of `markovTransitionMatrix` equals `0` or `1`. -/
theorem markovTransitionMatrix_zero_or_one (f : X → X) (A : ι → Set X) (i j : ι) :
    markovTransitionMatrix f A i j = 0 ∨ markovTransitionMatrix f A i j = 1 := by
  classical rw [markovTransitionMatrix_apply]; split_ifs <;> simp

/-- A finite word `w : List ι` is Markov-admissible if consecutive symbols are transitions. -/
def IsMarkovAdmissibleWord (f : X → X) (A : ι → Set X) (w : List ι) : Prop :=
  List.IsChain (IsMarkovTransition f A) w

lemma isMarkovAdmissibleWord_def (f : X → X) (A : ι → Set X) (w : List ι) :
    IsMarkovAdmissibleWord f A w = List.IsChain (IsMarkovTransition f A) w := rfl

lemma isMarkovAdmissibleWord_iff {f : X → X} {A : ι → Set X} {w : List ι} :
    IsMarkovAdmissibleWord f A w ↔ List.IsChain (IsMarkovTransition f A) w := Iff.rfl

@[simp] lemma isMarkovAdmissibleWord_nil (f : X → X) (A : ι → Set X) :
    IsMarkovAdmissibleWord f A [] := List.isChain_nil

@[simp] lemma isMarkovAdmissibleWord_singleton (f : X → X) (A : ι → Set X) (i : ι) :
    IsMarkovAdmissibleWord f A [i] := List.isChain_singleton i

@[simp, grind =] lemma isMarkovAdmissibleWord_cons_cons {f : X → X} {A : ι → Set X}
    {i j : ι} {w : List ι} :
    IsMarkovAdmissibleWord f A (i :: j :: w) ↔
      IsMarkovTransition f A i j ∧ IsMarkovAdmissibleWord f A (j :: w) := List.isChain_cons_cons

lemma isMarkovAdmissibleWord_iff_forall_getElem {f : X → X} {A : ι → Set X} {w : List ι} :
    IsMarkovAdmissibleWord f A w ↔
      ∀ (k : ℕ) (hk : k + 1 < w.length), IsMarkovTransition f A w[k] w[k + 1] :=
  List.isChain_iff_getElem

/-- An infinite sequence `u : ℕ → ι` is Markov-admissible if every consecutive pair transitions. -/
def IsMarkovAdmissibleSeq (f : X → X) (A : ι → Set X) (u : ℕ → ι) : Prop :=
  ∀ n : ℕ, IsMarkovTransition f A (u n) (u (n + 1))

lemma isMarkovAdmissibleSeq_def (f : X → X) (A : ι → Set X) (u : ℕ → ι) :
    IsMarkovAdmissibleSeq f A u = ∀ n : ℕ, IsMarkovTransition f A (u n) (u (n + 1)) := rfl

@[simp, grind =] lemma isMarkovAdmissibleSeq_iff {f : X → X} {A : ι → Set X} {u : ℕ → ι} :
    IsMarkovAdmissibleSeq f A u ↔ ∀ n : ℕ, IsMarkovTransition f A (u n) (u (n + 1)) := Iff.rfl

/-- Shifting a Markov-admissible sequence preserves admissibility. -/
theorem IsMarkovAdmissibleSeq.oneSidedShift {f : X → X} {A : ι → Set X} {u : ℕ → ι}
    (hu : IsMarkovAdmissibleSeq f A u) : IsMarkovAdmissibleSeq f A (oneSidedShift u) :=
  fun n ↦ hu (n + 1)

/-- Over a discrete alphabet `ι`, the set of Markov-admissible sequences is closed in `ℕ → ι`. -/
theorem isClosed_setOf_isMarkovAdmissibleSeq [TopologicalSpace ι] [DiscreteTopology ι]
    (f : X → X) (A : ι → Set X) : IsClosed {u : ℕ → ι | IsMarkovAdmissibleSeq f A u} :=
  isClosed_piNat_rel (IsMarkovTransition f A)
end MarkovPartitionDefs

section PartitionMesh
variable {X ι : Type*} [PseudoMetricSpace X]
/-- The mesh of an indexed family `A : ι → Set X`: `sSup (Set.range fun i ↦ Metric.diam (A i))`. -/
noncomputable def partitionMesh (A : ι → Set X) : ℝ :=
  sSup (Set.range fun i : ι ↦ Metric.diam (A i))

lemma partitionMesh_def (A : ι → Set X) :
    partitionMesh A = sSup (Set.range fun i : ι ↦ Metric.diam (A i)) := rfl

/-- The partition mesh is always nonnegative. -/
theorem partitionMesh_nonneg (A : ι → Set X) : 0 ≤ partitionMesh A :=
  Real.sSup_nonneg fun _ ⟨_, hi⟩ ↦ hi ▸ Metric.diam_nonneg

/-- For a finite index type `ι`, every atom's diameter is bounded above by `partitionMesh A`. -/
theorem diam_le_partitionMesh [Finite ι] (A : ι → Set X) (i : ι) :
    Metric.diam (A i) ≤ partitionMesh A := le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- For finite nonempty `ι`, `partitionMesh A ≤ r` iff every atom has diameter `≤ r`. -/
theorem partitionMesh_le_iff [Finite ι] [Nonempty ι] (A : ι → Set X) {r : ℝ} :
    partitionMesh A ≤ r ↔ ∀ i : ι, Metric.diam (A i) ≤ r := by
  rw [partitionMesh_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  simp only [mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- For finite nonempty `ι`, `partitionMesh A < r` iff every atom has diameter `< r`. -/
theorem partitionMesh_lt_iff [Finite ι] [Nonempty ι] (A : ι → Set X) {r : ℝ} :
    partitionMesh A < r ↔ ∀ i : ι, Metric.diam (A i) < r := by
  refine ⟨fun h i ↦ (diam_le_partitionMesh A i).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := (Set.finite_range (fun i : ι ↦ Metric.diam (A i))).isCompact.sSup_mem
    (Set.range_nonempty _)
  rw [partitionMesh_def, ← hi]; exact h i
end PartitionMesh

/-! ### Symbolic coding for small-mesh Markov partitions -/

section SymbolicCoding
variable {X ι : Type*}
/-- Under `IsExpandingOnBalls f ξ lam`, orbits within `ξ` for `k < N` satisfy
`lam ^ N * dist x y ≤ dist (f^[N] x) (f^[N] y)`. -/
theorem pow_mul_dist_le_of_isExpandingOnBalls [PseudoMetricSpace X] {f : X → X} {ξ lam : ℝ}
    (hexp : IsExpandingOnBalls f ξ lam) {x y : X} {N : ℕ}
    (h : ∀ k < N, dist (f^[k] x) (f^[k] y) ≤ ξ) :
    lam ^ N * dist x y ≤ dist (f^[N] x) (f^[N] y) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
      (zero_le_one.trans hexp.2.1.le)).trans (hexp.2.2.1 _ _ (h n (Nat.lt_succ_self n)))

private lemma lt_of_pow_mul_le_and_inv_pow_lt {lam C ε d : ℝ} {N : ℕ} (hlam : 1 < lam)
    (hC : 0 < C) (hpow : lam ^ N * d ≤ C) (hN : lam⁻¹ ^ N < ε / C) : d < ε := by
  have hpos : 0 < lam ^ N := pow_pos (zero_lt_one.trans hlam) N
  rw [inv_pow] at hN; have hmul := mul_lt_mul_of_pos_left hN (mul_pos hpos hC)
  have h1 : lam ^ N * C * (lam ^ N)⁻¹ = C := by field_simp
  have h2 : lam ^ N * C * (ε / C) = lam ^ N * ε := by field_simp
  exact lt_of_mul_lt_mul_left (by linarith) hpos.le

/-- Two points whose forward orbits under an expanding map stay within `ξ` must coincide. -/
theorem eq_of_forall_dist_iterate_le_of_isExpandingOnBalls [MetricSpace X] {f : X → X}
    {ξ lam : ℝ} (hexp : IsExpandingOnBalls f ξ lam) {x y : X}
    (h : ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ ξ) : x = y := by
  by_contra hne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (dist_pos.mpr hne) hexp.1)
    (inv_lt_one_of_one_lt₀ hexp.2.1)
  exact lt_irrefl _ (lt_of_pow_mul_le_and_inv_pow_lt hexp.2.1 hexp.1
    ((pow_mul_dist_le_of_isExpandingOnBalls hexp fun k _ ↦ h k).trans (h N)) hN)

/-- Every nonempty admissible finite word `w` has a nonempty open cylinder. -/
theorem IsExpandingMarkovPartition.nonempty_openCylinder [TopologicalSpace X] {f : X → X}
    {A : ι → Set X} (hA : IsExpandingMarkovPartition f A) {w : List ι} (hw_ne : w ≠ [])
    (hw : IsMarkovAdmissibleWord f A w) :
    (⋂ k : Fin w.length, f^[k.1] ⁻¹' interior (A w[k.1])).Nonempty := by
  induction w with
  | nil => exact absurd rfl hw_ne
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain ⟨x, hx⟩ := hA.interior_nonempty a
      exact ⟨x, mem_iInter.mpr fun k ↦ by
        rw [show k = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (Nat.lt_one_iff.mp k.2)]; simpa using hx⟩
    | cons b tail =>
      obtain ⟨hab, hbt⟩ := isMarkovAdmissibleWord_cons_cons.mp hw
      obtain ⟨y, hy⟩ := ih (List.cons_ne_nil b tail) hbt
      obtain ⟨x, hx_int, hfx⟩ := hA.interior_subset_image_interior hab
        (by simpa using mem_iInter.mp hy ⟨0, Nat.zero_lt_succ _⟩)
      refine ⟨x, mem_iInter.mpr fun k ↦ Fin.cases (by simpa using hx_int) (fun m ↦ ?_) k⟩
      simpa [Function.iterate_succ_apply, hfx] using mem_iInter.mp hy m

/-- On a compact space, every Markov-admissible sequence yields a nonempty nested intersection. -/
theorem IsExpandingMarkovPartition.exists_mem_iInter_of_isMarkovAdmissibleSeq
    [TopologicalSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) {A : ι → Set X}
    (hA : IsExpandingMarkovPartition f A) {u : ℕ → ι} (hu : IsMarkovAdmissibleSeq f A u) :
    ∃ x : X, ∀ n : ℕ, f^[n] x ∈ A (u n) := by
  let K : ℕ → Set X := fun N ↦ ⋂ k : Fin (N + 1), f^[k.1] ⁻¹' A (u k.1)
  have hKc : ∀ N, IsClosed (K N) := fun _ ↦
    isClosed_iInter fun k ↦ (hA.isClosed _).preimage (hf.iterate k.1)
  have hKne : ∀ N, (K N).Nonempty := fun N ↦ by
    let w : List ι := List.ofFn fun k : Fin (N + 1) ↦ u k.1
    have hw_ne : w ≠ [] := fun h ↦ by have := congrArg List.length h; simp [w] at this
    obtain ⟨x, hx⟩ := hA.nonempty_openCylinder hw_ne
      (isMarkovAdmissibleWord_iff_forall_getElem.mpr fun k _ ↦ by
        simp only [w, List.getElem_ofFn]; exact hu k)
    refine ⟨x, mem_iInter.mpr fun k ↦ ?_⟩
    have hm := mem_iInter.mp hx ⟨k.1, by simp only [w, List.length_ofFn]; exact k.2⟩
    simp only [mem_preimage, w, List.getElem_ofFn] at hm ⊢; exact interior_subset hm
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun _ _ hx ↦ mem_iInter.mpr fun k ↦ mem_iInter.mp hx k.castSucc) hKne (hKc 0).isCompact hKc
  exact ⟨x, fun n ↦ mem_iInter.mp (mem_iInter.mp hx n) ⟨n, Nat.lt_succ_self n⟩⟩

/-- Under `IsExpandingOnBalls f ξ lam` and atom diameters `≤ ξ`, orbits are uniquely coded. -/
theorem IsExpandingMarkovPartition.existsUnique_mem_iInter_of_isMarkovAdmissibleSeq
    [MetricSpace X] [CompactSpace X] {f : X → X} {ξ lam : ℝ} (hf : Continuous f)
    (hexp : IsExpandingOnBalls f ξ lam) {A : ι → Set X} (hA : IsExpandingMarkovPartition f A)
    (hmesh : ∀ i : ι, Metric.diam (A i) ≤ ξ) {u : ℕ → ι} (hu : IsMarkovAdmissibleSeq f A u) :
    ∃! x : X, ∀ n : ℕ, f^[n] x ∈ A (u n) :=
  let ⟨x, hx⟩ := hA.exists_mem_iInter_of_isMarkovAdmissibleSeq hf hu
  ⟨x, hx, fun _ hy ↦ eq_of_forall_dist_iterate_le_of_isExpandingOnBalls hexp fun n ↦
    (Metric.dist_le_diam_of_mem (hA.isCompact (u n)).isBounded (hy n) (hx n)).trans (hmesh (u n))⟩

/-- Symbolic coding map sending `u : ℕ → ι` to a point whose orbit visits `A (u n)`. -/
noncomputable def codingMap [Nonempty X] (f : X → X) (A : ι → Set X) (u : ℕ → ι) : X :=
  Classical.epsilon fun x : X ↦ ∀ n : ℕ, f^[n] x ∈ A (u n)

lemma codingMap_def [Nonempty X] (f : X → X) (A : ι → Set X) (u : ℕ → ι) :
    codingMap f A u = Classical.epsilon (fun x : X ↦ ∀ n : ℕ, f^[n] x ∈ A (u n)) := rfl

/-- For every Markov-admissible sequence `u`, `f^[n] (codingMap f A u) ∈ A (u n)`. -/
theorem iterate_codingMap_mem [TopologicalSpace X] [CompactSpace X] [Nonempty X] {f : X → X}
    (hf : Continuous f) {A : ι → Set X} (hA : IsExpandingMarkovPartition f A) {u : ℕ → ι}
    (hu : IsMarkovAdmissibleSeq f A u) (n : ℕ) : f^[n] (codingMap f A u) ∈ A (u n) :=
  Classical.epsilon_spec (p := fun x : X ↦ ∀ n : ℕ, f^[n] x ∈ A (u n))
    (hA.exists_mem_iInter_of_isMarkovAdmissibleSeq hf hu) n

private lemma continuousOn_piNat_of_exp [MetricSpace X] [TopologicalSpace ι] [DiscreteTopology ι]
    {f : X → X} {ξ lam C : ℝ} (hexp : IsExpandingOnBalls f ξ lam) (hC_pos : 0 < C)
    (hC_le : C ≤ ξ) {S : Set (ℕ → ι)} {g : (ℕ → ι) → X}
    (hbound : ∀ u ∈ S, ∀ v ∈ S, ∀ N : ℕ, (∀ k ≤ N, v k = u k) →
      ∀ k ≤ N, dist (f^[k] (g v)) (f^[k] (g u)) ≤ C) : ContinuousOn g S := by
  intro u hu; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) (inv_lt_one_of_one_lt₀ hexp.2.1)
  have hV_open : IsOpen (⋂ k : Fin (N + 1), (fun v : ℕ → ι ↦ v k.1) ⁻¹' {u k.1}) :=
    isOpen_iInter_of_finite fun k ↦ (isOpen_discrete {u k.1}).preimage (continuous_apply k.1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds (mem_iInter.mpr fun _ ↦ rfl)),
    self_mem_nhdsWithin] with v hvV hvS
  have hstep := hbound u hu v hvS N (fun k hk ↦ mem_iInter.mp hvV ⟨k, Nat.lt_succ_of_le hk⟩)
  exact lt_of_pow_mul_le_and_inv_pow_lt hexp.2.1 hC_pos
    ((pow_mul_dist_le_of_isExpandingOnBalls hexp fun k hk ↦
      (hstep k hk.le).trans hC_le).trans (hstep N le_rfl)) hN
section CompactCoding
variable [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X → X} {ξ lam : ℝ} {A : ι → Set X}
/-- Uniqueness of `codingMap` when every atom has diameter at most `ξ`. -/
theorem codingMap_eq_of_forall_mem (hexp : IsExpandingOnBalls f ξ lam)
    (hA : IsExpandingMarkovPartition f A) (hmesh : ∀ i : ι, Metric.diam (A i) ≤ ξ)
    {u : ℕ → ι} {x : X} (hx : ∀ n : ℕ, f^[n] x ∈ A (u n)) : codingMap f A u = x :=
  eq_of_forall_dist_iterate_le_of_isExpandingOnBalls hexp fun n ↦
    (Metric.dist_le_diam_of_mem (hA.isCompact (u n)).isBounded
      (Classical.epsilon_spec (p := fun z : X ↦ ∀ n : ℕ, f^[n] z ∈ A (u n)) ⟨x, hx⟩ n)
      (hx n)).trans (hmesh (u n))

/-- Semiconjugacy between `oneSidedShift` and `f` under `codingMap`. -/
theorem codingMap_oneSidedShift (hf : Continuous f) (hexp : IsExpandingOnBalls f ξ lam)
    (hA : IsExpandingMarkovPartition f A) (hmesh : ∀ i : ι, Metric.diam (A i) ≤ ξ)
    {u : ℕ → ι} (hu : IsMarkovAdmissibleSeq f A u) :
    codingMap f A (oneSidedShift u) = f (codingMap f A u) :=
  codingMap_eq_of_forall_mem hexp hA hmesh fun n ↦ by
    rw [← Function.iterate_succ_apply, oneSidedShift_apply]
    exact iterate_codingMap_mem hf hA hu (n + 1)

/-- Continuity of `codingMap f A` on the subshift of Markov-admissible sequences. -/
theorem continuousOn_codingMap [TopologicalSpace ι] [DiscreteTopology ι] (hf : Continuous f)
    (hexp : IsExpandingOnBalls f ξ lam) (hA : IsExpandingMarkovPartition f A)
    (hmesh : ∀ i : ι, Metric.diam (A i) ≤ ξ) :
    ContinuousOn (codingMap f A) {u : ℕ → ι | IsMarkovAdmissibleSeq f A u} :=
  continuousOn_piNat_of_exp hexp hexp.1 le_rfl fun u hu _ hv _ hagree k hk ↦
    (Metric.dist_le_diam_of_mem (hA.isCompact (u k)).isBounded
      (hagree k hk ▸ iterate_codingMap_mem hf hA hv k)
      (iterate_codingMap_mem hf hA hu k)).trans (hmesh (u k))
end CompactCoding
private lemma isOpenMap_iterate {Y : Type*} [TopologicalSpace Y] {g : Y → Y}
    (hopen : IsOpenMap g) : ∀ n : ℕ, IsOpenMap (g^[n])
  | 0 => IsOpenMap.id
  | n + 1 => by rw [Function.iterate_succ']; exact hopen.comp (isOpenMap_iterate hopen n)

private lemma dense_preimage_of_isOpenMap {Y : Type*} [TopologicalSpace Y] {g : Y → Y}
    (hopen : IsOpenMap g) {U : Set Y} (hU : Dense U) : Dense (g ⁻¹' U) :=
  dense_iff_inter_open.mpr fun W hW hWne ↦ by
    obtain ⟨_, ⟨x, hxW, rfl⟩, hyU⟩ := hU.inter_open_nonempty (g '' W) (hopen W hW) (hWne.image g)
    exact ⟨x, hxW, hyU⟩

/-- Surjectivity of `codingMap f A` onto `X` for a finite Markov partition of mesh `≤ ξ`. -/
theorem surjective_codingMap [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι]
    {f : X → X} {ξ lam : ℝ} (hf : Continuous f) (hopen : IsOpenMap f)
    (hexp : IsExpandingOnBalls f ξ lam) {A : ι → Set X} (hA : IsExpandingMarkovPartition f A)
    (hmesh : ∀ i : ι, Metric.diam (A i) ≤ ξ) (x : X) :
    ∃ u : ℕ → ι, IsMarkovAdmissibleSeq f A u ∧ codingMap f A u = x := by
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let subshift : Set (ℕ → ι) := {u : ℕ → ι | IsMarkovAdmissibleSeq f A u}
  have himg_closed : IsClosed (codingMap f A '' subshift) :=
    ((isClosed_setOf_isMarkovAdmissibleSeq f A).isCompact.image_of_continuousOn
      (continuousOn_codingMap hf hexp hA hmesh)).isClosed
  let U₀ : Set X := ⋃ i : ι, interior (A i)
  have hU₀_dense : Dense U₀ := by
    rw [dense_iff_closure_eq, closure_iUnion_of_finite]
    simp only [hA.closure_interior, hA.iUnion_eq_univ]
  have hres_dense : Dense (⋂ n : ℕ, (f^[n]) ⁻¹' U₀) := dense_iInter_of_isOpen_nat
    (fun n ↦ (isOpen_iUnion fun _ ↦ isOpen_interior).preimage (hf.iterate n))
    (fun n ↦ dense_preimage_of_isOpenMap (isOpenMap_iterate hopen n) hU₀_dense)
  have hsub : (⋂ n : ℕ, (f^[n]) ⁻¹' U₀) ⊆ codingMap f A '' subshift := fun y hy ↦ by
    choose u hu using fun n ↦ mem_iUnion.mp (mem_iInter.mp hy n)
    refine ⟨u, fun n ↦ ⟨f^[n + 1] y, ?_, hu (n + 1)⟩,
      codingMap_eq_of_forall_mem hexp hA hmesh fun n ↦ interior_subset (hu n)⟩
    rw [Function.iterate_succ_apply']; exact ⟨f^[n] y, hu n, rfl⟩
  have huniv : codingMap f A '' subshift = Set.univ :=
    himg_closed.closure_eq ▸ eq_univ_of_subset (closure_mono hsub) hres_dense.closure_eq
  change x ∈ codingMap f A '' subshift; rw [huniv]; exact mem_univ x
end SymbolicCoding

/-! ### Existence of arbitrarily small-mesh Markov partitions (Bowen--Ruelle) -/

section ExistenceMarkovPartition
private lemma closure_interior_closure_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : closure (interior (closure U)) = closure U :=
  Subset.antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (interior_maximal subset_closure hU))

private lemma disjoint_interior_closure_of_disjoint {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hdisj : Disjoint U V) :
    Disjoint (interior (closure U)) (interior (closure V)) := by
  rw [Set.disjoint_left]; intro x hxU hxV
  obtain ⟨z, ⟨_, hzV⟩, hzU⟩ := mem_closure_iff.mp (interior_subset hxU) _
    (isOpen_interior.inter isOpen_interior) ⟨hxU, hxV⟩
  obtain ⟨w, ⟨hwU, _⟩, hwV⟩ := mem_closure_iff.mp (interior_subset hzV) _
    (hU.inter isOpen_interior) ⟨hzU, hzV⟩
  exact Set.disjoint_left.mp hdisj hwU hwV

private lemma dense_sdiff_biUnion_frontier {X ι : Type*} [TopologicalSpace X]
    {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) (s : Finset ι) :
    Dense (⋃ i ∈ s, frontier (C i))ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dense_univ]
  | insert a t _ ih =>
    refine dense_iff_inter_open.mpr fun W hW hWne ↦ ?_
    obtain ⟨x, hxW, hxt⟩ := (dense_iff_inter_open.mp ih) W hW hWne
    have hV : IsOpen (W ∩ (⋃ i ∈ t, frontier (C i))ᶜ) :=
      hW.inter (isClosed_biUnion_finset fun _ _ ↦ isClosed_frontier).isOpen_compl
    have hns : ¬ (W ∩ (⋃ i ∈ t, frontier (C i))ᶜ ⊆ frontier (C a)) := fun hsub ↦ by
      rw [IsClosed.frontier_eq (hC a)] at hsub
      exact (hsub ⟨hxW, hxt⟩).2 (mem_interior.mpr ⟨_, hsub.trans sdiff_subset, hV, hxW, hxt⟩)
    obtain ⟨y, ⟨hyW, hyt⟩, hya⟩ := Set.not_subset.mp hns
    refine ⟨y, hyW, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, Finset.mem_insert, not_exists] at hyt ⊢
    exact fun i hi ↦ hi.elim (fun h ↦ h ▸ hya) (hyt i)

private lemma inter_interior_closure_nonempty_imp {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) (hopen : IsOpenMap f) {U V : Set X} (hV : IsOpen V)
    (h : (f '' interior (closure U) ∩ interior (closure V)).Nonempty) : (f '' U ∩ V).Nonempty := by
  obtain ⟨y, hy1, hy2⟩ := h
  obtain ⟨y₁, ⟨⟨x₁, hx₁, rfl⟩, _⟩, hy₁V⟩ := mem_closure_iff.mp (interior_subset hy2) _
    ((hopen _ isOpen_interior).inter isOpen_interior) ⟨hy1, hy2⟩
  obtain ⟨x₀, ⟨_, hx₀f⟩, hx₀U⟩ := mem_closure_iff.mp (interior_subset hx₁) _
    (isOpen_interior.inter (hV.preimage hf)) ⟨hx₁, hy₁V⟩
  exact ⟨f x₀, ⟨x₀, hx₀U, rfl⟩, hx₀f⟩
section SignatureOpen
variable {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
private def signatureOpen (C : ι → Set X) (S : Finset ι) : Set X :=
  (⋂ i ∈ S, interior (C i)) \ (⋃ j ∈ (Finset.univ \ S), C j)

private lemma isOpen_signatureOpen {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) (S : Finset ι) :
    IsOpen (signatureOpen C S) :=
  (isOpen_biInter_finset fun _ _ ↦ isOpen_interior).sdiff (isClosed_biUnion_finset fun _ _ ↦ hC _)

private lemma mem_signatureOpen_iff {C : ι → Set X} {S : Finset ι} {x : X} :
    x ∈ signatureOpen C S ↔ (∀ i ∈ S, x ∈ interior (C i)) ∧ (∀ j ∉ S, x ∉ C j) := by
  simp [signatureOpen]

private lemma nonempty_of_signatureOpen_nonempty {C : ι → Set X}
    (hC_cover : ⋃ i : ι, C i = Set.univ) {S : Finset ι} (hne : (signatureOpen C S).Nonempty) :
    S.Nonempty := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨i, hi⟩ := mem_iUnion.mp (hC_cover.symm ▸ mem_univ x)
  by_contra hS; rw [Finset.not_nonempty_iff_eq_empty] at hS
  exact (mem_signatureOpen_iff.mp hx).2 i (by simp [hS]) hi
end SignatureOpen
private lemma signatureOpen_markov {X ι : Type*} [MetricSpace X] [Fintype ι] [DecidableEq ι]
    {f : X → X} {ξ β : ℝ} (hf : Continuous f) (hopen : IsOpenMap f) (hβ : 0 < β) (h3β : 3 * β < ξ)
    (hinj : ∀ x : X, InjOn f (Metric.ball x ξ)) {p : ι → X} {C : ι → Set X} {T : ι → ι → Prop}
    (hC_closed : ∀ i, IsClosed (C i)) (hC_cover : ⋃ i : ι, C i = Set.univ)
    (hC_ball : ∀ i, C i ⊆ Metric.ball (p i) β)
    (hC_img : ∀ i, f '' C i = ⋃ (j : ι) (_ : T i j), C j) {S S' : Finset ι}
    (hne : (f '' signatureOpen C S ∩ signatureOpen C S').Nonempty) :
    signatureOpen C S' ⊆ f '' signatureOpen C S := by
  have hball_of_inter : ∀ {i i₀ : ι} {z w : X},
      z ∈ C i → w ∈ C i → w ∈ C i₀ → z ∈ Metric.ball (p i₀) ξ := fun {i i₀ z w} hz hw1 hw2 ↦ by
    rw [Metric.mem_ball]; have h1 := Metric.mem_ball.mp (hC_ball i hz)
    have h2 := Metric.mem_ball.mp (hC_ball i hw1); have h3 := Metric.mem_ball.mp (hC_ball i₀ hw2)
    linarith [dist_triangle z (p i) (p i₀), dist_triangle (p i) w (p i₀), dist_comm (p i) w]
  have hball_sub : ∀ {i : ι} {z : X}, z ∈ C i → z ∈ Metric.ball (p i) ξ := fun {i z} hz ↦
    Metric.ball_subset_ball (by linarith) (hC_ball i hz)
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hy₀⟩ := hne
  have hx₀m := mem_signatureOpen_iff.mp hx₀; have hy₀m := mem_signatureOpen_iff.mp hy₀
  obtain ⟨i₀, hi₀⟩ := nonempty_of_signatureOpen_nonempty hC_cover ⟨x₀, hx₀⟩
  have hpre_in_C : ∀ y ∈ signatureOpen C S', ∃ x : X, f x = y ∧ ∀ i ∈ S, x ∈ C i := fun y hy ↦ by
    have hym := mem_signatureOpen_iff.mp hy
    have hex : ∀ i ∈ S, ∃ xᵢ ∈ C i, f xᵢ = y := fun i hi ↦ by
      have hfy₀ : f x₀ ∈ f '' C i := ⟨x₀, interior_subset (hx₀m.1 i hi), rfl⟩
      rw [hC_img i] at hfy₀; obtain ⟨k, hTik, hk⟩ := by simpa only [mem_iUnion] using hfy₀
      have hy_img : y ∈ f '' C i := (hC_img i).symm ▸ mem_iUnion.mpr ⟨k, mem_iUnion.mpr
        ⟨hTik, interior_subset (hym.1 k (by_contra fun hkn ↦ hy₀m.2 k hkn hk))⟩⟩
      exact hy_img
    obtain ⟨x, hxi₀, hfx⟩ := hex i₀ hi₀; refine ⟨x, hfx, fun i hi ↦ ?_⟩
    obtain ⟨xᵢ, hxᵢ, hfxᵢ⟩ := hex i hi
    exact (hinj (p i₀) (hball_sub hxi₀) (hball_of_inter hxᵢ (interior_subset (hx₀m.1 i hi))
      (interior_subset (hx₀m.1 i₀ hi₀))) (hfx.trans hfxᵢ.symm)) ▸ hxᵢ
  intro y hy; have hym := mem_signatureOpen_iff.mp hy; obtain ⟨x, hfx, hxC⟩ := hpre_in_C y hy
  have hx_not : ∀ j ∉ S, x ∉ C j := fun j hj hxj ↦ by
    have hfy : f x ∈ f '' C j := ⟨x, hxj, rfl⟩
    rw [hfx, hC_img j] at hfy; obtain ⟨l, hTjl, hl⟩ := by simpa only [mem_iUnion] using hfy
    obtain ⟨z, hzj, hfz⟩ : f x₀ ∈ f '' C j := (hC_img j).symm ▸ mem_iUnion.mpr ⟨l, mem_iUnion.mpr
      ⟨hTjl, interior_subset (hy₀m.1 l (by_contra fun hln ↦ hym.2 l hln hl))⟩⟩
    exact hx₀m.2 j hj ((hinj (p i₀) (hball_of_inter hzj hxj (hxC i₀ hi₀))
      (hball_sub (interior_subset (hx₀m.1 i₀ hi₀))) hfz) ▸ hzj)
  have hx_int : ∀ i ∈ S, x ∈ interior (C i) := fun i hi ↦ by
    let W : Set X := Metric.ball (p i₀) ξ ∩ f ⁻¹' (signatureOpen C S' ∩ f '' Metric.ball (p i₀) ξ)
    have hW : IsOpen W := Metric.isOpen_ball.inter
      (((isOpen_signatureOpen hC_closed S').inter (hopen _ Metric.isOpen_ball)).preimage hf)
    refine mem_interior.mpr ⟨W, ?_, hW, hball_sub (hxC i₀ hi₀), hfx.symm ▸ hy, x,
      hball_sub (hxC i₀ hi₀), rfl⟩
    rintro w ⟨hw_ball, hfwU, -⟩; obtain ⟨x', hfx', hx'C⟩ := hpre_in_C (f w) hfwU
    exact (hinj (p i₀) hw_ball (hball_sub (hx'C i₀ hi₀)) hfx'.symm) ▸ hx'C i hi
  exact ⟨x, mem_signatureOpen_iff.mpr ⟨hx_int, hx_not⟩, hfx⟩

private theorem exists_markovPartition_of_closedCover {X ι : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [Finite ι] {f : X → X} {ξ β : ℝ}
    (hf : Continuous f) (hopen : IsOpenMap f) (hβ : 0 < β) (h3β : 3 * β < ξ)
    (hinj : ∀ x : X, InjOn f (Metric.ball x ξ)) {p : ι → X} {C : ι → Set X} {T : ι → ι → Prop}
    (hC_closed : ∀ i, IsClosed (C i)) (hC_cover : ⋃ i : ι, C i = Set.univ)
    (hC_ball : ∀ i, C i ⊆ Metric.ball (p i) β)
    (hC_img : ∀ i, f '' C i = ⋃ (j : ι) (_ : T i j), C j) :
    ∃ (n : ℕ) (A : Fin (n + 1) → Set X),
      IsExpandingMarkovPartition f A ∧ ∀ k : Fin (n + 1), Metric.diam (A k) ≤ 2 * β := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hU_disj : ∀ S₁ S₂ : Finset ι, S₁ ≠ S₂ →
      Disjoint (signatureOpen C S₁) (signatureOpen C S₂) := fun S₁ S₂ hne ↦ by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 := mem_signatureOpen_iff.mp hx₁; have h2 := mem_signatureOpen_iff.mp hx₂
    apply hne; ext i
    exact ⟨fun hi ↦ by_contra fun hi' ↦ h2.2 i hi' (interior_subset (h1.1 i hi)),
      fun hi ↦ by_contra fun hi' ↦ h1.2 i hi' (interior_subset (h2.1 i hi))⟩
  have hU_dense : Dense (⋃ S : Finset ι, signatureOpen C S) := by
    refine (dense_sdiff_biUnion_frontier hC_closed Finset.univ).mono fun x hx ↦ ?_
    simp only [mem_compl_iff, mem_iUnion, Finset.mem_univ, not_exists] at hx
    let S : Finset ι := Finset.univ.filter fun i ↦ x ∈ C i
    refine mem_iUnion.mpr ⟨S, mem_signatureOpen_iff.mpr ⟨fun i hi ↦ ?_, fun j hj hxj ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)⟩⟩
    have hnot : x ∉ C i \ interior (C i) := (IsClosed.frontier_eq (hC_closed i)) ▸ hx i trivial
    exact by_contra fun hni ↦ hnot ⟨(Finset.mem_filter.mp hi).2, hni⟩
  let J : Finset (Finset ι) := Finset.univ.filter fun S ↦ (signatureOpen C S).Nonempty
  have hJ_ne : J.Nonempty := by
    obtain ⟨y, hy⟩ := hU_dense.nonempty; obtain ⟨S, hS⟩ := mem_iUnion.mp hy
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ⟨y, hS⟩⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hJ_ne).ne'
  let e : Fin (n + 1) ≃ {S : Finset ι // S ∈ J} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hn])).symm
  let A : Fin (n + 1) → Set X := fun k ↦ closure (signatureOpen C (e k).1)
  have hsub_C : ∀ k, ∃ i₀ : ι, A k ⊆ C i₀ := fun k ↦ by
    obtain ⟨i₀, hi₀⟩ := nonempty_of_signatureOpen_nonempty hC_cover (Finset.mem_filter.mp (e k).2).2
    exact ⟨i₀, closure_minimal (fun _ hz ↦ interior_subset ((mem_signatureOpen_iff.mp hz).1 i₀ hi₀))
      (hC_closed i₀)⟩
  refine ⟨n, A, ⟨fun k ↦ ((Finset.mem_filter.mp (e k).2).2).mono subset_closure,
    fun k ↦ closure_interior_closure_of_isOpen (isOpen_signatureOpen hC_closed (e k).1),
    fun k₁ k₂ hk ↦ disjoint_interior_closure_of_disjoint (isOpen_signatureOpen hC_closed _)
      (hU_disj _ _ fun h ↦ hk (e.injective (Subtype.ext h))), ?_, ?_⟩, fun k ↦ ?_⟩
  · have hunion : (⋃ k : Fin (n + 1), A k) = ⋃ S : Finset ι, closure (signatureOpen C S) :=
      Subset.antisymm
        (iUnion_subset fun k ↦ subset_iUnion (fun S ↦ closure (signatureOpen C S)) (e k).1)
        (iUnion_subset fun S ↦ by
          by_cases hne : (signatureOpen C S).Nonempty
          · have hSJ : S ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩
            have heq : (e (e.symm ⟨S, hSJ⟩)).1 = S := congrArg Subtype.val (e.apply_symm_apply _)
            exact heq ▸ subset_iUnion A (e.symm ⟨S, hSJ⟩)
          · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne])
    rw [hunion, ← closure_iUnion_of_finite, hU_dense.closure_eq]
  · intro k₁ k₂ hne
    have hsubU := signatureOpen_markov hf hopen hβ h3β hinj hC_closed hC_cover hC_ball hC_img
      (inter_interior_closure_nonempty_imp hf hopen (isOpen_signatureOpen hC_closed _) hne)
    obtain ⟨i₀, hi₀⟩ := hsub_C k₁
    have hsubA : A k₂ ⊆ f '' A k₁ := closure_minimal (hsubU.trans (image_mono subset_closure))
      (isClosed_closure.isCompact.image hf).isClosed
    have hball : A k₁ ⊆ Metric.ball (p i₀) ξ :=
      hi₀.trans ((hC_ball i₀).trans (Metric.ball_subset_ball (by linarith)))
    exact (interior_mono hsubA).trans_eq (interior_image_eq_image_interior_of_injOn hf hopen
      Metric.isOpen_ball hball (hinj (p i₀)))
  · obtain ⟨i₀, hi₀⟩ := hsub_C k
    exact (Metric.diam_mono (hi₀.trans ((hC_ball i₀).trans Metric.ball_subset_closedBall))
      Metric.isBounded_closedBall).trans (Metric.diam_closedBall hβ.le)

/-- Every continuous open distance-expanding self-map `f : X → X` on a nonempty compact metric space
admits a finite expanding Markov partition of mesh strictly less than `ε` for every `ε > 0`. -/
theorem exists_isExpandingMarkovPartition_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {f : X → X} {ξ lam : ℝ} (hf : Continuous f) (hopen : IsOpenMap f)
    (hexp : IsExpandingOnBalls f ξ lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (A : Fin (n + 1) → Set X),
      IsExpandingMarkovPartition f A ∧ partitionMesh A < ε := by
  have hξ : 0 < ξ := hexp.1; let β : ℝ := min (ξ / 8) (ε / 4)
  have hβ_pos : 0 < β := lt_min (by positivity) (by positivity)
  have h2β_lt_ε : 2 * β < ε := by linarith [min_le_right (ξ / 8) (ε / 4)]
  have h3β_lt_ξ : 3 * β < ξ := by linarith [min_le_left (ξ / 8) (ε / 4)]
  obtain ⟨α₀, hα₀, hshadow⟩ :=
    (hexp.isDistanceExpandingAtScale_half.hasShadowingProperty hf hopen) β hβ_pos
  let α : ℝ := min α₀ β; have hα_pos : 0 < α := lt_min hα₀ hβ_pos
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (α / 2) (half_pos hα_pos)
  let γ : ℝ := min (α / 2) δ₁; have hγ_pos : 0 < γ := lt_min (half_pos hα_pos) hδ₁
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x γ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hγ_pos⟩)
  let ι := {x : X // x ∈ t}; let p : ι → X := Subtype.val
  let T : ι → ι → Prop := fun i j ↦ dist (f (p i)) (p j) < α
  let subshift : Set (ℕ → ι) := {u : ℕ → ι | ∀ n : ℕ, T (u n) (u (n + 1))}
  let π : (ℕ → ι) → X := fun u ↦ Classical.epsilon fun x : X ↦ ∀ n : ℕ, dist (f^[n] x) (p (u n)) < β
  have hπ_spec : ∀ {u}, u ∈ subshift → ∀ n : ℕ, dist (f^[n] (π u)) (p (u n)) < β := fun {u} hu ↦
    Classical.epsilon_spec (p := fun x : X ↦ ∀ n : ℕ, dist (f^[n] x) (p (u n)) < β)
      (hshadow (fun n ↦ p (u n)) fun n ↦ (hu n).trans_le (min_le_left _ _))
  have hπ_eq : ∀ {u} {x : X}, (∀ n, dist (f^[n] x) (p (u n)) < β) → π u = x := fun {u x} hx ↦
    eq_of_forall_dist_iterate_le_of_isExpandingOnBalls hexp fun n ↦ by
      have hsp := Classical.epsilon_spec (p := fun z : X ↦ ∀ n : ℕ, dist (f^[n] z) (p (u n)) < β)
        ⟨x, hx⟩ n
      linarith [dist_triangle_right (f^[n] (π u)) (f^[n] x) (p (u n)), hx n]
  have hπ_shift : ∀ {u}, u ∈ subshift → f (π u) = π (oneSidedShift u) := fun hu ↦ (hπ_eq fun n ↦ by
    rw [← Function.iterate_succ_apply, oneSidedShift_apply]; exact hπ_spec hu (n + 1)).symm
  have hπ_surj : ∀ x : X, ∃ u ∈ subshift, π u = x := fun x ↦ by
    choose u hu using fun n : ℕ ↦ show ∃ i : ι, dist (f^[n] x) (p i) < γ by
      obtain ⟨z, hzt, hz⟩ := by simpa only [mem_iUnion] using ht_cover (mem_univ (f^[n] x))
      exact ⟨⟨z, hzt⟩, Metric.mem_ball.mp hz⟩
    have huS : u ∈ subshift := fun n ↦ by
      have h1 := huc (by rw [dist_comm]; exact (hu n).trans_le (min_le_right _ _))
      have h2 : dist (f (f^[n] x)) (p (u (n + 1))) < γ := by
        simpa [Function.iterate_succ_apply'] using hu (n + 1)
      linarith [dist_triangle (f (p (u n))) (f (f^[n] x)) (p (u (n + 1))), min_le_left (α / 2) δ₁]
    exact ⟨u, huS, hπ_eq fun n ↦ lt_trans (hu n)
      ((min_le_left (α / 2) δ₁).trans_lt (by linarith [min_le_right α₀ β]))⟩
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  have hπ_cont : ContinuousOn π subshift :=
    continuousOn_piNat_of_exp hexp (by positivity : 0 < 2 * β) (by linarith)
      fun u hu v hv _ hagree k hk ↦ by
        have h1 := hπ_spec hv k; rw [hagree k hk] at h1
        linarith [dist_triangle_right (f^[k] (π v)) (f^[k] (π u)) (p (u k)), hπ_spec hu k]
  let C : ι → Set X := fun i ↦ π '' (subshift ∩ {u : ℕ → ι | u 0 = i})
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    (((isClosed_piNat_rel T).inter (isClosed_eq (continuous_apply (0 : ℕ)) continuous_const))
      |>.isCompact.image_of_continuousOn (hπ_cont.mono inter_subset_left)).isClosed
  have hC_cover : ⋃ i : ι, C i = Set.univ := eq_univ_of_forall fun x ↦
    let ⟨u, huS, hux⟩ := hπ_surj x; mem_iUnion.mpr ⟨u 0, u, ⟨huS, rfl⟩, hux⟩
  have hC_ball : ∀ i, C i ⊆ Metric.ball (p i) β := fun i _ ⟨u, ⟨huS, hu0⟩, heq⟩ ↦ by
    subst heq; rw [Metric.mem_ball, ← hu0]; simpa using hπ_spec huS 0
  have hC_img : ∀ i, f '' C i = ⋃ (j : ι) (_ : T i j), C j := fun i ↦ by
    ext y; simp only [mem_image, mem_iUnion]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, ⟨huS, hu0⟩, rfl⟩, rfl⟩
      exact ⟨u 1, hu0 ▸ huS 0, oneSidedShift u, ⟨fun n ↦ huS (n + 1), rfl⟩, (hπ_shift huS).symm⟩
    · rintro ⟨j, hTij, v, ⟨hvS, hv0⟩, rfl⟩
      let u : ℕ → ι := fun n ↦ match n with | 0 => i | k + 1 => v k
      have huS : u ∈ subshift := fun n ↦ match n with
        | 0 => by change T i (v 0); rwa [show v 0 = j from hv0]
        | k + 1 => hvS k
      exact ⟨π u, ⟨u, ⟨huS, rfl⟩, rfl⟩, (hπ_shift huS).trans (congrArg π (funext fun _ ↦ rfl))⟩
  obtain ⟨n, A, hA, hdiam⟩ := exists_markovPartition_of_closedCover hf hopen hβ_pos h3β_lt_ξ
    (fun x ↦ Set.injOn_iff_injective.mpr (hexp.2.2.2 x).injective)
    hC_closed hC_cover hC_ball hC_img
  exact ⟨n, A, hA, (partitionMesh_lt_iff A).mpr fun k ↦ (hdiam k).trans_lt h2β_lt_ε⟩
end ExistenceMarkovPartition

/-! ### Canonical binary Cantor shift witness -/

section CantorWitness
/-- Canonical binary one-sided shift space `{0, 1}^ℕ` with `oneSidedShiftMetricSpace (Fin 2)`. -/
def CantorSpace : Type := ℕ → Fin 2

/-- Global `Nonempty` instance on `CantorSpace`. -/
instance instNonemptyCantorSpace : Nonempty CantorSpace := ⟨fun _ ↦ 0⟩

/-- Global `Nontrivial` instance on `CantorSpace`. -/
instance instNontrivialCantorSpace : Nontrivial CantorSpace :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by have := congrFun h 0; exact absurd this (by decide)⟩

/-- Global combinatorial metric space on `CantorSpace`, from `oneSidedShiftMetricSpace (Fin 2)`. -/
noncomputable instance instMetricSpaceCantorSpace : MetricSpace CantorSpace :=
  oneSidedShiftMetricSpace (Fin 2)

/-- `CantorSpace` is compact (its metric topology equals the product topology on `ℕ → Fin 2`). -/
instance instCompactSpaceCantorSpace : CompactSpace CantorSpace :=
  show CompactSpace (ℕ → Fin 2) from inferInstance

/-- Global Borel `MeasurableSpace` on `CantorSpace`. -/
noncomputable instance instMeasurableSpaceCantorSpace : MeasurableSpace CantorSpace := borel _

/-- `CantorSpace` carries its Borel `MeasurableSpace`. -/
instance instBorelSpaceCantorSpace : BorelSpace CantorSpace := ⟨rfl⟩

/-- The one-sided binary left shift `σ : CantorSpace → CantorSpace`, sending `x ↦ (k ↦ x (k+1))`. -/
def cantorShift (x : CantorSpace) : CantorSpace := oneSidedShift x

lemma cantorShift_def (x : CantorSpace) : cantorShift x = oneSidedShift x := rfl

@[simp, grind =] lemma cantorShift_apply (x : CantorSpace) (k : ℕ) :
    cantorShift x k = x (k + 1) := rfl

@[simp] lemma cantorShift_iterate_apply (n : ℕ) (x : CantorSpace) (k : ℕ) :
    cantorShift^[n] x k = x (k + n) := oneSidedShift_iterate_apply n x k

/-- The canonical two-element cylinder partition of `CantorSpace` by initial bit `x 0`. -/
def cantorPartition (i : Fin 2) : Set CantorSpace := {x : CantorSpace | x 0 = i}

lemma cantorPartition_def (i : Fin 2) : cantorPartition i = {x : CantorSpace | x 0 = i} := rfl

@[simp, grind =] lemma mem_cantorPartition_iff {i : Fin 2} {x : CantorSpace} :
    x ∈ cantorPartition i ↔ x 0 = i := Iff.rfl

private lemma cantor_dist_eq_of_ne {x y : CantorSpace} (hxy : x ≠ y) :
    dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x y := by
  change @dist (ℕ → Fin 2) (oneSidedShiftMetricSpace (Fin 2)).toDist x y = _
  let _ : MetricSpace (ℕ → Fin 2) := oneSidedShiftMetricSpace (Fin 2)
  exact PiNat.dist_eq_of_ne hxy

private lemma cantor_firstDiff_eq {x y : CantorSpace} {n : ℕ}
    (hlt : ∀ k < n, x k = y k) (hne : x n ≠ y n) : PiNat.firstDiff x y = n :=
  le_antisymm
    (by by_contra! h; exact hne (PiNat.apply_eq_of_lt_firstDiff (x := x) (y := y) h))
    (by by_contra! h; exact PiNat.apply_firstDiff_ne (fun heq ↦ hne (congrFun heq n)) (hlt _ h))

private lemma dist_eq_one_of_apply_zero_ne_cantor {x y : CantorSpace} (h0 : x 0 ≠ y 0) :
    dist x y = 1 := by
  rw [cantor_dist_eq_of_ne (fun h ↦ h0 (congrFun h 0)),
    cantor_firstDiff_eq (fun _ h ↦ absurd h (Nat.not_lt_zero _)) h0, pow_zero]

/-- Exact distance doubling on pairs sharing their initial symbol `x 0 = y 0`. -/
theorem dist_cantorShift_of_apply_zero_eq {x y : CantorSpace} (h0 : x 0 = y 0) :
    dist (cantorShift x) (cantorShift y) = 2 * dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : cantorShift x ≠ cantorShift y := fun hs ↦ hxy <| funext fun k ↦
      match k with | 0 => h0 | m + 1 => congrFun hs m
    have hfd : PiNat.firstDiff x y = PiNat.firstDiff (cantorShift x) (cantorShift y) + 1 :=
      cantor_firstDiff_eq (fun k hk ↦ match k with
        | 0 => h0
        | m + 1 => PiNat.apply_eq_of_lt_firstDiff (x := cantorShift x) (y := cantorShift y)
            (Nat.succ_lt_succ_iff.mp hk)) (PiNat.apply_firstDiff_ne hne)
    rw [cantor_dist_eq_of_ne hne, cantor_dist_eq_of_ne hxy, hfd, pow_succ]; ring

/-- `cantorShift` is continuous on `CantorSpace`. -/
@[continuity, fun_prop] theorem continuous_cantorShift : Continuous cantorShift :=
  continuous_oneSidedShift (A := Fin 2)

/-- `cantorShift` is an open map on `CantorSpace`. -/
theorem isOpenMap_cantorShift : IsOpenMap cantorShift := by
  intro U hU; rw [Metric.isOpen_iff]; rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨2 * r, by positivity, fun z hz ↦ ?_⟩
  let w : CantorSpace := fun k ↦ match k with | 0 => x 0 | m + 1 => z m
  have hw : cantorShift w = z := funext fun _ ↦ rfl
  have hd : dist z (cantorShift x) = 2 * dist w x := hw ▸ dist_cantorShift_of_apply_zero_eq rfl
  exact ⟨w, hball (Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hz])), hw⟩

/-- For any scale `ξ ∈ Set.Ioo 0 1`, `cantorShift` satisfies `IsExpandingOnBalls` with rate `2`. -/
theorem isExpandingOnBalls_cantorShift_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    IsExpandingOnBalls cantorShift ξ 2 := by
  refine ⟨hξ.1, by norm_num, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have h0 : x 0 = y 0 := by_contra fun hne ↦
      by linarith [dist_eq_one_of_apply_zero_ne_cantor hne, hξ.2]
    rw [dist_cantorShift_of_apply_zero_eq h0]
  · refine (isOpenEmbedding_domRestrict_of_injOn continuous_cantorShift isOpenMap_cantorShift
      Metric.isOpen_ball fun y hy z hz hfyz ↦ funext fun k ↦ ?_).isEmbedding
    cases k with
    | zero =>
      have hy0 : y 0 = x 0 := by_contra fun hne ↦
        by linarith [dist_eq_one_of_apply_zero_ne_cantor hne, Metric.mem_ball.mp hy, hξ.2]
      have hz0 : z 0 = x 0 := by_contra fun hne ↦
        by linarith [dist_eq_one_of_apply_zero_ne_cantor hne, Metric.mem_ball.mp hz, hξ.2]
      exact hy0.trans hz0.symm
    | succ m => exact congrFun hfyz m

/-- `cantorShift` is expanding on balls at scale `1 / 2` with expansion factor `2`. -/
theorem isExpandingOnBalls_cantorShift : IsExpandingOnBalls cantorShift (1 / 2) 2 :=
  isExpandingOnBalls_cantorShift_of_mem_Ioo ⟨by norm_num, by norm_num⟩

/-- `cantorShift` is expanding on balls at scale `3 / 4` (exceeding `partitionMesh = 1 / 2`). -/
theorem isExpandingOnBalls_cantorShift_three_quarters : IsExpandingOnBalls cantorShift (3 / 4) 2 :=
  isExpandingOnBalls_cantorShift_of_mem_Ioo ⟨by norm_num, by norm_num⟩

/-- `cantorShift` is topologically transitive on `CantorSpace`. -/
theorem isTopologicallyTransitive_cantorShift : IsTopologicallyTransitive cantorShift := by
  rw [isTopologicallyTransitive_iff]; intro U V hU ⟨x, hxU⟩ _ ⟨y, hyV⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  let z : CantorSpace := fun k ↦ if k < n then x k else y (k - n)
  have hzU : z ∈ U := hball <| Metric.mem_ball.mpr <| by
    by_cases hzx : z = x
    · rwa [hzx, dist_self]
    · have hle : n ≤ PiNat.firstDiff z x := by
        by_contra! hlt; exact PiNat.apply_firstDiff_ne hzx (by simp [z, hlt])
      rw [cantor_dist_eq_of_ne hzx]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hle).trans_lt hn
  exact ⟨n, y, ⟨z, hzU, funext fun k ↦ by rw [cantorShift_iterate_apply]; simp [z]⟩, hyV⟩

/-- Each cylinder `cantorPartition i` is open in `CantorSpace`. -/
theorem isOpen_cantorPartition (i : Fin 2) : IsOpen (cantorPartition i) :=
  (isOpen_discrete {i}).preimage (continuous_apply (0 : ℕ) : Continuous fun x : ℕ → Fin 2 ↦ x 0)

/-- Each cylinder `cantorPartition i` is closed in `CantorSpace`. -/
theorem isClosed_cantorPartition (i : Fin 2) : IsClosed (cantorPartition i) :=
  (isClosed_discrete {i}).preimage (continuous_apply (0 : ℕ) : Continuous fun x : ℕ → Fin 2 ↦ x 0)

/-- Each cylinder `cantorPartition i` equals its own interior. -/
@[simp] theorem interior_cantorPartition (i : Fin 2) :
    interior (cantorPartition i) = cantorPartition i := (isOpen_cantorPartition i).interior_eq

/-- Under `cantorShift`, each cylinder `cantorPartition i` maps onto all of `CantorSpace`. -/
theorem image_cantorShift_cantorPartition (i : Fin 2) :
    cantorShift '' cantorPartition i = Set.univ :=
  eq_univ_of_forall fun y ↦ ⟨fun k ↦ match k with | 0 => i | m + 1 => y m, rfl, funext fun _ ↦ rfl⟩

/-- Every pair `(i, j)` in `Fin 2` is a valid Markov transition for `cantorPartition`. -/
theorem isMarkovTransition_cantorPartition (i j : Fin 2) :
    IsMarkovTransition cantorShift cantorPartition i j := by
  rw [isMarkovTransition_iff, interior_cantorPartition, interior_cantorPartition,
    image_cantorShift_cantorPartition, univ_inter]; exact ⟨fun _ ↦ j, rfl⟩

/-- Every finite word over `Fin 2` is Markov-admissible for `(cantorShift, cantorPartition)`. -/
theorem isMarkovAdmissibleWord_cantorPartition (w : List (Fin 2)) :
    IsMarkovAdmissibleWord cantorShift cantorPartition w :=
  isMarkovAdmissibleWord_iff_forall_getElem.mpr fun k _ ↦
    isMarkovTransition_cantorPartition w[k] w[k + 1]

/-- `cantorPartition` is an expanding Markov partition for `cantorShift`. -/
theorem isExpandingMarkovPartition_cantorPartition :
    IsExpandingMarkovPartition cantorShift cantorPartition := by
  refine ⟨fun i ↦ ⟨fun _ ↦ i, rfl⟩,
    fun i ↦ by rw [interior_cantorPartition, (isClosed_cantorPartition i).closure_eq],
    fun i j hij ↦ by
      rw [interior_cantorPartition, interior_cantorPartition, Set.disjoint_left]
      exact fun _ hxi hxj ↦ hij (hxi.symm.trans hxj),
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x 0, rfl⟩, fun i j _ ↦ by
      rw [interior_cantorPartition, interior_cantorPartition, image_cantorShift_cantorPartition]
      exact subset_univ _⟩

/-- Exact diameter of each cylinder: `Metric.diam (cantorPartition i) = 1 / 2`. -/
theorem diam_cantorPartition (i : Fin 2) : Metric.diam (cantorPartition i) = 1 / 2 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_) ?_
  · by_cases hxy : x = y
    · simp [hxy]
    · have h1 : 1 ≤ PiNat.firstDiff x y := by
        by_contra! h0; exact PiNat.apply_firstDiff_ne hxy (Nat.lt_one_iff.mp h0 ▸ hx.trans hy.symm)
      rw [cantor_dist_eq_of_ne hxy]
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) h1
  · let x : CantorSpace := fun k ↦ if k = 0 then i else 0
    let y : CantorSpace := fun k ↦ if k = 0 then i else 1
    have hfd : PiNat.firstDiff x y = 1 :=
      cantor_firstDiff_eq (fun k hk ↦ by simp [x, y, Nat.lt_one_iff.mp hk]) (by simp [x, y])
    have hdist : dist x y = 1 / 2 := by
      rw [cantor_dist_eq_of_ne (fun h ↦ by have := congrFun h 1; simp [x, y] at this), hfd, pow_one]
    exact hdist ▸ Metric.dist_le_diam_of_mem (isClosed_cantorPartition i).isCompact.isBounded
      (show x 0 = i from ite_eq_left rfl) (show y 0 = i from ite_eq_left rfl)

/-- Exact mesh of `cantorPartition`: `partitionMesh cantorPartition = 1 / 2`. -/
@[simp] theorem partitionMesh_cantorPartition : partitionMesh cantorPartition = 1 / 2 :=
  le_antisymm ((partitionMesh_le_iff cantorPartition).mpr fun i ↦ (diam_cantorPartition i).le)
    ((diam_cantorPartition 0).symm.le.trans (diam_le_partitionMesh cantorPartition 0))

/-- Negative witness: `id : CantorSpace → CantorSpace` is not expanding on balls. -/
theorem not_isExpandingOnBalls_id_cantor (ξ lam : ℝ) :
    ¬ IsExpandingOnBalls (id : CantorSpace → CantorSpace) ξ lam := by
  rintro ⟨hξ, hlam, hexp, -⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hξ (by norm_num : (1 / 2 : ℝ) < 1)
  let x : CantorSpace := fun _ ↦ 0; let y : CantorSpace := fun k ↦ if k = n then 1 else 0
  have hdist : dist x y = (1 / 2 : ℝ) ^ n := by
    rw [cantor_dist_eq_of_ne (fun h ↦ by have := congrFun h n; simp [x, y] at this),
      cantor_firstDiff_eq (n := n) (fun k hk ↦ by simp [x, y, hk.ne]) (by simp [x, y])]
  have hle : lam * dist x y ≤ dist x y := hexp x y (hdist ▸ hn.le)
  have hpos : 0 < dist x y := hdist ▸ by positivity
  nlinarith

/-- Negative witness: `fun _ : Fin 2 ↦ Set.univ` is not an expanding Markov partition. -/
theorem not_isExpandingMarkovPartition_const_univ_cantor :
    ¬ IsExpandingMarkovPartition cantorShift (fun _ : Fin 2 ↦ (Set.univ : Set CantorSpace)) := by
  intro h; have hd := h.disjoint_interior (by decide : (0 : Fin 2) ≠ 1)
  rw [interior_univ] at hd
  exact Set.disjoint_left.mp hd (mem_univ (fun _ ↦ 0)) (mem_univ (fun _ ↦ 0))

/-- Negative witness: `0 → 1` is not a Markov transition for `id` on `cantorPartition`. -/
theorem not_isMarkovTransition_id_cantorPartition :
    ¬ IsMarkovTransition (id : CantorSpace → CantorSpace) cantorPartition 0 1 := by
  rintro ⟨_, ⟨_, h0, rfl⟩, h1⟩
  rw [interior_cantorPartition] at h0 h1; exact absurd (h0.symm.trans h1) (by decide)

/-- Negative witness: `[0, 1]` is not a Markov-admissible word for `id` on `cantorPartition`. -/
theorem not_isMarkovAdmissibleWord_id_cantorPartition :
    ¬ IsMarkovAdmissibleWord (id : CantorSpace → CantorSpace) cantorPartition [0, 1] := fun h ↦
  not_isMarkovTransition_id_cantorPartition (isMarkovAdmissibleWord_cons_cons.mp h).1
end CantorWitness

end Dynamics
