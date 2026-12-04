/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Chamber
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tope Graphs of Central Hyperplane Arrangements

The *tope graph* `topeGraph A` (often denoted $\mathcal{T}(\mathcal{A})$) of a finite central
hyperplane arrangement `A : Finset (ℙ K (Module.Dual K V))` over a linearly ordered field `K` is
the simple graph on the chamber set `Chamber A` in which two chambers `C` and `D` are adjacent if
and only if their gallery distance `chamberDist C D` equals `1`, i.e., they are separated by a
unique hyperplane of `A`.

We establish the basic adjacency equivalences, pointwise adjacency criteria, antipodal and
linear-equivalence graph isomorphisms, injectivity of the separating-hyperplane map on
neighbors together with the degree formula and upper bound, and concrete non-vacuity and
non-regularity witnesses for the coordinate axes in `ℝ²` and the braid arrangement in `ℝ³`.

## Main declarations

- `topeGraph`, `topeGraph_adj_iff`, `topeGraph_adj_iff_exists_sepSet`,
  `topeGraph_adj_iff_existsUnique_oppSide`, `topeGraph.adj_of_sepSet_eq_singleton`,
  `topeGraph.adj_of_mem_chamber_of_forall`, `topeGraph.adj_of_mem_chamber`
- `instFintypeNeighborSetTopeGraph`, `topeGraph_empty`, `topeGraph_singleton`
- `sepSet_neg_neg`, `chamberDist_neg_neg`, `topeGraph.negIso`, `topeGraph.negIso_apply`,
  `topeGraph.negIso_symm_apply`, `topeGraph.degree_neg`
- `topeGraphMapCentralIso`, `topeGraphMapCentralIso_apply`, `topeGraphMapCentralIso_symm_apply`,
  `topeGraph.degree_chamberEquivMapCentral`
- `topeGraph.neighborSep`, `topeGraph.neighborSep_mem`, `topeGraph.sepSet_neighborSep`,
  `topeGraph.neighborSep_mem_sepSet`, `topeGraph.neighborSep_eq_iff`,
  `topeGraph.neighborSep_injective`, `topeGraph.neighborSepEmbedding`,
  `topeGraph.neighborSepEmbedding_apply`, `topeGraph.range_neighborSep`,
  `topeGraph.image_neighborSep`, `topeGraph.degree_eq_card_flippable`,
  `topeGraph.degree_le_card`, `topeGraph.degree_le_card_of_forall_adj`
- General rank-two cardinality and regularity: `card_chamber_of_card_eq_two`,
  `isRegularOfDegree_topeGraph_of_card_eq_two`
- Witnesses: `card_chamber_coordPlanesCentral`,
  `isRegularOfDegree_topeGraph_coordPlanesCentral`,
  `isRegularOfDegree_topeGraph_braidCentral_three`,
  `degree_topeGraph_braidCentral_three_ne_three`,
  `not_isRegularOfDegree_topeGraph_braidCentral_three`
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual)
open PaperLib.Projectivization (hyperplane hyperplane_injective hyperplane_mk
  mem_hyperplane_iff_rep)

/-! ### 1. Definition and adjacency characterizations -/

section Definition

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- The tope graph of a finite central hyperplane arrangement `A` over a linearly ordered field
`K`: the simple graph on `Chamber A` in which two chambers are adjacent iff their gallery
distance `chamberDist C D` equals `1`. -/
noncomputable def topeGraph (A : Finset (ℙ K (Dual K V))) : SimpleGraph (Chamber A) where
  Adj C D := chamberDist C D = 1
  symm := ⟨fun _ _ h ↦ by rwa [chamberDist_comm]⟩
  loopless := ⟨fun C h ↦ by simp at h⟩

/-- Adjacency in `topeGraph A` is equivalent to gallery distance `1`. -/
@[simp, grind =]
theorem topeGraph_adj_iff {A : Finset (ℙ K (Dual K V))} {C D : Chamber A} :
    (topeGraph A).Adj C D ↔ chamberDist C D = 1 := by
  rfl

/-- Two chambers are adjacent in `topeGraph A` iff their separating set is a singleton `{H}`
with `H ∈ A`. -/
theorem topeGraph_adj_iff_exists_sepSet {A : Finset (ℙ K (Dual K V))} {C D : Chamber A} :
    (topeGraph A).Adj C D ↔ ∃ H ∈ A, sepSet C D = {H} := by
  rw [topeGraph_adj_iff, chamberDist_def, Finset.card_eq_one]
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨H, sepSet_subset C D (hH ▸ Finset.mem_singleton_self H), hH⟩,
    fun ⟨H, _, hH⟩ ↦ ⟨H, hH⟩⟩

/-- Two chambers are adjacent in `topeGraph A` iff there is a unique hyperplane `H ∈ A` placing
their representatives on opposite sides. -/
theorem topeGraph_adj_iff_existsUnique_oppSide {A : Finset (ℙ K (Dual K V))} {C D : Chamber A} :
    (topeGraph A).Adj C D ↔ ∃! H, H ∈ A ∧ oppSide H C.rep D.rep := by
  rw [topeGraph_adj_iff, chamberDist_def, Finset.card_eq_one_iff_existsUnique]
  simp_rw [mem_sepSet_iff]

/-- If `sepSet C D = {H}`, then `C` and `D` are adjacent in `topeGraph A`. -/
theorem topeGraph.adj_of_sepSet_eq_singleton {A : Finset (ℙ K (Dual K V))}
    {C D : Chamber A} {H : ℙ K (Dual K V)} (h : sepSet C D = {H}) :
    (topeGraph A).Adj C D := by
  rw [topeGraph_adj_iff, chamberDist_def, h, Finset.card_singleton]

/-- Pointwise adjacency criterion without decidability assumptions: if `u ∈ C` and
`v ∈ centralComplement A` are separated exclusively by `H₀`, then `chamberAt A hv` is adjacent
to `C` with separating set `{H₀}`. -/
theorem topeGraph.adj_of_mem_chamber_of_forall {A : Finset (ℙ K (Dual K V))} {C : Chamber A}
    {u v : V} {H₀ : ℙ K (Dual K V)} (hu : u ∈ C) (hv : v ∈ centralComplement A)
    (hsep : ∀ H, H ∈ A ∧ oppSide H u v ↔ H = H₀) :
    (topeGraph A).Adj C (chamberAt A hv) ∧ sepSet C (chamberAt A hv) = {H₀} := by
  have hEq : sepSet C (chamberAt A hv) = {H₀} := by
    ext H
    rw [mem_sepSet_iff_of_mem hu (self_mem_chamberAt hv), Finset.mem_singleton, hsep H]
  exact ⟨topeGraph.adj_of_sepSet_eq_singleton hEq, hEq⟩

/-- Pointwise adjacency criterion: if `u ∈ C` and `v ∈ centralComplement A` satisfy
`{H ∈ A | oppSide H u v} = {H₀}`, then `chamberAt A hv` is adjacent to `C` in `topeGraph A`
with separating set `{H₀}`. -/
theorem topeGraph.adj_of_mem_chamber {A : Finset (ℙ K (Dual K V))} {C : Chamber A}
    {u v : V} {H₀ : ℙ K (Dual K V)}
    (hu : u ∈ C) (hv : v ∈ centralComplement A)
    [DecidablePred fun H : ℙ K (Dual K V) ↦ oppSide H u v]
    (hsep : {H ∈ A | oppSide H u v} = {H₀}) :
    (topeGraph A).Adj C (chamberAt A hv) ∧ sepSet C (chamberAt A hv) = {H₀} :=
  topeGraph.adj_of_mem_chamber_of_forall hu hv fun H ↦ by
    simpa [Finset.mem_filter] using Finset.ext_iff.mp hsep H

/-- Every chamber in `topeGraph A` has a finite neighbor set (without `[DecidableRel]`). -/
noncomputable instance instFintypeNeighborSetTopeGraph (A : Finset (ℙ K (Dual K V)))
    (C : Chamber A) : Fintype ((topeGraph A).neighborSet C) :=
  Fintype.ofFinite _

/-- The tope graph of the empty arrangement is the edgeless graph on its unique chamber. -/
@[simp]
theorem topeGraph_empty : topeGraph (∅ : Finset (ℙ K (Dual K V))) = ⊥ := by
  ext C D
  simp only [topeGraph_adj_iff, chamberDist_def, SimpleGraph.bot_adj, iff_false]
  rw [Finset.subset_empty.mp (sepSet_subset C D), Finset.card_empty]
  exact zero_ne_one

/-- The tope graph of a single central hyperplane is the complete graph `K₂` on two chambers. -/
@[simp]
theorem topeGraph_singleton (H : ℙ K (Dual K V)) :
    topeGraph ({H} : Finset (ℙ K (Dual K V))) = ⊤ := by
  ext C D
  rw [topeGraph_adj_iff, SimpleGraph.top_adj]
  refine ⟨fun h heq ↦ by subst heq; simp at h, fun hne ↦ ?_⟩
  have hnon : sepSet C D ≠ ∅ := mt sepSet_eq_empty_iff.mp hne
  have hsep : sepSet C D = {H} :=
    (Finset.subset_singleton_iff.mp (sepSet_subset C D)).resolve_left hnon
  rw [chamberDist_def, hsep, Finset.card_singleton]

end Definition

/-! ### 2. Antipodal and linear-equivalence symmetries -/

section Symmetries

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Antipodal reflection preserves separating sets: `sepSet C.neg D.neg = sepSet C D`. -/
@[simp]
theorem sepSet_neg_neg {A : Finset (ℙ K (Dual K V))} (C D : Chamber A) :
    sepSet C.neg D.neg = sepSet C D := by
  have hC : -C.rep ∈ C.neg := (Chamber.mem_neg_iff C).mpr (by simpa using C.rep_mem)
  have hD : -D.rep ∈ D.neg := (Chamber.mem_neg_iff D).mpr (by simpa using D.rep_mem)
  ext H
  rw [mem_sepSet_iff_of_mem hC hD, mem_sepSet_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [oppSide_neg_right_iff, sameSide_comm, sameSide_neg_right_iff, oppSide_comm]

/-- Antipodal reflection preserves gallery distance between chambers. -/
@[simp]
theorem chamberDist_neg_neg {A : Finset (ℙ K (Dual K V))} (C D : Chamber A) :
    chamberDist C.neg D.neg = chamberDist C D := by
  rw [chamberDist_def, chamberDist_def, sepSet_neg_neg]

/-- The antipodal involution `C ↦ C.neg` is an automorphism of `topeGraph A`. -/
noncomputable def topeGraph.negIso (A : Finset (ℙ K (Dual K V))) :
    topeGraph A ≃g topeGraph A where
  toFun := Chamber.neg
  invFun := Chamber.neg
  left_inv := Chamber.neg_neg
  right_inv := Chamber.neg_neg
  map_rel_iff' := by simp [topeGraph_adj_iff]

@[simp, grind =]
theorem topeGraph.negIso_apply {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    topeGraph.negIso A C = C.neg := by
  rfl

@[simp, grind =]
theorem topeGraph.negIso_symm_apply {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    (topeGraph.negIso A).symm C = C.neg := by
  rfl

/-- Antipodal chambers have the same degree in `topeGraph A`. -/
@[simp]
theorem topeGraph.degree_neg {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    (topeGraph A).degree C.neg = (topeGraph A).degree C := by
  have h := (topeGraph.negIso A).degree_eq C
  rwa [topeGraph.negIso_apply] at h

/-- A linear equivalence `e : V ≃ₗ[K] W` induces a graph isomorphism between `topeGraph A`
and `topeGraph (mapCentral e A)` via `chamberEquivMapCentral e A`. -/
noncomputable def topeGraphMapCentralIso (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    topeGraph A ≃g topeGraph (mapCentral e A) where
  toEquiv := chamberEquivMapCentral e A
  map_rel_iff' := by
    intro C D
    simp only [topeGraph_adj_iff, chamberDist_chamberEquivMapCentral]

@[simp, grind =]
theorem topeGraphMapCentralIso_apply (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (C : Chamber A) :
    topeGraphMapCentralIso e A C = chamberEquivMapCentral e A C := by
  rfl

@[simp, grind =]
theorem topeGraphMapCentralIso_symm_apply (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (C' : Chamber (mapCentral e A)) :
    (topeGraphMapCentralIso e A).symm C' = (chamberEquivMapCentral e A).symm C' := by
  rfl

/-- Linear equivalences preserve vertex degrees in the tope graph. -/
@[simp]
theorem topeGraph.degree_chamberEquivMapCentral (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) (C : Chamber A) :
    (topeGraph (mapCentral e A)).degree (chamberEquivMapCentral e A C) =
      (topeGraph A).degree C := by
  have h := (topeGraphMapCentralIso e A).degree_eq C
  rwa [topeGraphMapCentralIso_apply] at h

end Symmetries

/-! ### 3. Separating hyperplane map on neighbors and degree bounds -/

section NeighborSep

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- The unique separating hyperplane in `A` between `C` and an adjacent chamber
`D : (topeGraph A).neighborSet C`. -/
noncomputable def topeGraph.neighborSep {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    (D : (topeGraph A).neighborSet C) : ℙ K (Dual K V) :=
  (topeGraph_adj_iff_exists_sepSet.mp D.2).choose

/-- `topeGraph.neighborSep C D` belongs to `A`. -/
theorem topeGraph.neighborSep_mem {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    (D : (topeGraph A).neighborSet C) :
    topeGraph.neighborSep C D ∈ A :=
  (topeGraph_adj_iff_exists_sepSet.mp D.2).choose_spec.1

/-- The separating set `sepSet C D.1` is `{topeGraph.neighborSep C D}`. -/
theorem topeGraph.sepSet_neighborSep {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    (D : (topeGraph A).neighborSet C) :
    sepSet C D.1 = {topeGraph.neighborSep C D} :=
  (topeGraph_adj_iff_exists_sepSet.mp D.2).choose_spec.2

/-- `topeGraph.neighborSep C D` lies in `sepSet C D.1`. -/
theorem topeGraph.neighborSep_mem_sepSet {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    (D : (topeGraph A).neighborSet C) :
    topeGraph.neighborSep C D ∈ sepSet C D.1 := by
  rw [topeGraph.sepSet_neighborSep]
  exact Finset.mem_singleton_self _

/-- Characterization of `topeGraph.neighborSep C D = H` via `sepSet C D.1 = {H}`. -/
theorem topeGraph.neighborSep_eq_iff {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    (D : (topeGraph A).neighborSet C) {H : ℙ K (Dual K V)} :
    topeGraph.neighborSep C D = H ↔ sepSet C D.1 = {H} := by
  rw [topeGraph.sepSet_neighborSep C D, Finset.singleton_inj]

/-- Assigning to each neighbor `D` of `C` its unique separating hyperplane is injective. -/
theorem topeGraph.neighborSep_injective {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    Function.Injective (topeGraph.neighborSep C) := by
  classical
  intro D₁ D₂ heq
  have hsep : sepSet C D₁.1 = sepSet C D₂.1 := by
    rw [topeGraph.sepSet_neighborSep, topeGraph.sepSet_neighborSep, heq]
  have h12 : sepSet D₁.1 D₂.1 = ∅ := by
    rw [sepSet_eq_symmDiff D₁.1 C D₂.1, sepSet_comm D₁.1 C, hsep, symmDiff_self,
      Finset.bot_eq_empty]
  exact Subtype.ext (sepSet_eq_empty_iff.mp h12)

/-- The injective embedding `(topeGraph A).neighborSet C ↪ ↥A` sending each neighbor of `C`
to its unique separating hyperplane. -/
noncomputable def topeGraph.neighborSepEmbedding {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    (topeGraph A).neighborSet C ↪ ↥A where
  toFun D := ⟨topeGraph.neighborSep C D, topeGraph.neighborSep_mem C D⟩
  inj' _ _ h := topeGraph.neighborSep_injective C (congrArg Subtype.val h)

@[simp, grind =]
theorem topeGraph.neighborSepEmbedding_apply {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    (D : (topeGraph A).neighborSet C) :
    ((topeGraph.neighborSepEmbedding C D : ↥A) : ℙ K (Dual K V)) =
      topeGraph.neighborSep C D := by
  rfl

/-- The set-theoretic range of `topeGraph.neighborSep C` consists of all hyperplanes in `A`
flippable from `C`. -/
theorem topeGraph.range_neighborSep {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    Set.range (topeGraph.neighborSep C) =
      {H : ℙ K (Dual K V) | H ∈ A ∧ ∃ D : Chamber A, sepSet C D = {H}} := by
  ext H
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨hD ▸ topeGraph.neighborSep_mem C D,
      ⟨D.1, hD ▸ topeGraph.sepSet_neighborSep C D⟩⟩,
    fun ⟨_, D, hsep⟩ ↦ ?_⟩
  exact ⟨⟨D, topeGraph.adj_of_sepSet_eq_singleton hsep⟩,
    (topeGraph.neighborSep_eq_iff C ⟨D, topeGraph.adj_of_sepSet_eq_singleton hsep⟩).mpr hsep⟩

/-- The image of `(topeGraph A).neighborSet C` under `topeGraph.neighborSep C` is the finset of
hyperplanes in `A` that bound a wall of `C`. -/
theorem topeGraph.image_neighborSep {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    [DecidableEq (ℙ K (Dual K V))]
    [DecidablePred fun H : ℙ K (Dual K V) ↦ ∃ D : Chamber A, sepSet C D = {H}] :
    Finset.univ.image (topeGraph.neighborSep C) =
      {H ∈ A | ∃ D : Chamber A, sepSet C D = {H}} := by
  ext H
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨hD ▸ topeGraph.neighborSep_mem C D,
      ⟨D.1, hD ▸ topeGraph.sepSet_neighborSep C D⟩⟩,
    fun ⟨_, D, hsep⟩ ↦ ?_⟩
  exact ⟨⟨D, topeGraph.adj_of_sepSet_eq_singleton hsep⟩,
    (topeGraph.neighborSep_eq_iff C ⟨D, topeGraph.adj_of_sepSet_eq_singleton hsep⟩).mpr hsep⟩

/-- The degree of a chamber `C` in `topeGraph A` equals the number of hyperplanes `H ∈ A` for
which some chamber `D` satisfies `sepSet C D = {H}`. -/
theorem topeGraph.degree_eq_card_flippable {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    [DecidablePred fun H : ℙ K (Dual K V) ↦ ∃ D : Chamber A, sepSet C D = {H}] :
    (topeGraph A).degree C = #{H ∈ A | ∃ D : Chamber A, sepSet C D = {H}} := by
  classical
  have himg : Finset.univ.image (topeGraph.neighborSep C) =
      {H ∈ A | ∃ D : Chamber A, sepSet C D = {H}} := by
    convert topeGraph.image_neighborSep C
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ (topeGraph.neighborSep_injective C), himg]

/-- Every chamber in `topeGraph A` has degree at most `A.card`. -/
theorem topeGraph.degree_le_card {A : Finset (ℙ K (Dual K V))} (C : Chamber A) :
    (topeGraph A).degree C ≤ A.card := by
  classical
  rw [topeGraph.degree_eq_card_flippable]
  exact Finset.card_filter_le _ _

/-- If every neighbor `D` of `C` in `topeGraph A` is separated from `C` by some hyperplane in
`S`, then `(topeGraph A).degree C ≤ S.card`. -/
theorem topeGraph.degree_le_card_of_forall_adj {A : Finset (ℙ K (Dual K V))} (C : Chamber A)
    {S : Finset (ℙ K (Dual K V))}
    (hS : ∀ D, (topeGraph A).Adj C D → ∃ H ∈ S, H ∈ sepSet C D) :
    (topeGraph A).degree C ≤ S.card := by
  classical
  have hsub : Finset.univ.image (topeGraph.neighborSep C) ⊆ S := by
    intro H hH
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨H', hH'S, hH'sep⟩ := hS D.1 D.2
    rw [topeGraph.sepSet_neighborSep, Finset.mem_singleton] at hH'sep
    rwa [← hH'sep]
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ (topeGraph.neighborSep_injective C)]
  exact Finset.card_le_card hsub

end NeighborSep

/-! ### 4. Two-hyperplane regularity and concrete witnesses -/

section TwoHyperplanes

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

private lemma not_hyperplane_le_of_ne {H₁ H₂ : ℙ K (Dual K V)} (hne : H₁ ≠ H₂) :
    ¬ hyperplane H₂ ≤ hyperplane H₁ := by
  intro hle
  obtain ⟨v, hv⟩ : ∃ v : V, H₂.rep v ≠ 0 := by
    by_contra h
    push Not at h
    exact H₂.rep_ne_zero (LinearMap.ext h)
  let c : K := H₁.rep v / H₂.rep v
  have hrep : H₁.rep = c • H₂.rep := by
    ext x
    have hmem₂ : x - (H₂.rep x / H₂.rep v) • v ∈ hyperplane H₂ := by
      rw [mem_hyperplane_iff_rep, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
    have hmem₁ : H₁.rep (x - (H₂.rep x / H₂.rep v) • v) = 0 :=
      mem_hyperplane_iff_rep.mp (hle hmem₂)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem₁
    simp only [LinearMap.smul_apply, smul_eq_mul, c]
    rw [hmem₁]
    ring
  have hc0 : c ≠ 0 := fun h0 ↦ H₁.rep_ne_zero (by rw [hrep, h0, zero_smul])
  apply hne
  apply hyperplane_injective
  ext x
  rw [mem_hyperplane_iff_rep, mem_hyperplane_iff_rep, hrep, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right hc0]

private lemma exists_dual_pair_of_ne {H₁ H₂ : ℙ K (Dual K V)} (hne : H₁ ≠ H₂) :
    ∃ e₁ e₂ : V, H₁.rep e₁ = 1 ∧ H₂.rep e₁ = 0 ∧ H₁.rep e₂ = 0 ∧ H₂.rep e₂ = 1 := by
  have hex : ∀ {P Q : ℙ K (Dual K V)}, P ≠ Q → ∃ e : V, P.rep e = 1 ∧ Q.rep e = 0 := by
    intro P Q hpq
    have hnot : ¬ hyperplane Q ≤ hyperplane P := not_hyperplane_le_of_ne hpq
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨v, hvQ, hvP⟩ := hnot
    rw [mem_hyperplane_iff_rep] at hvQ hvP
    refine ⟨(P.rep v)⁻¹ • v, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hvP]
    · rw [map_smul, smul_eq_mul, hvQ, mul_zero]
  obtain ⟨e₁, h11, h21⟩ := hex hne
  obtain ⟨e₂, h22, h12⟩ := hex hne.symm
  exact ⟨e₁, e₂, h11, h21, h12, h22⟩

/-- Any two-hyperplane central arrangement over a linearly ordered field has exactly `4`
chambers. -/
theorem card_chamber_of_card_eq_two {A : Finset (ℙ K (Dual K V))} (hA : A.card = 2) :
    Fintype.card (Chamber A) = 4 := by
  classical
  obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨e₁, e₂, h11, h21, h12, h22⟩ := exists_dual_pair_of_ne hne
  let φ : Chamber ({H₁, H₂} : Finset (ℙ K (Dual K V))) → Bool × Bool :=
    fun C ↦ (decide (0 < H₁.rep C.rep), decide (0 < H₂.rep C.rep))
  have hinj : Function.Injective φ := by
    intro C D hCD
    have hb1 : 0 < H₁.rep C.rep ↔ 0 < H₁.rep D.rep := by
      simpa [φ] using congrArg Prod.fst hCD
    have hb2 : 0 < H₂.rep C.rep ↔ 0 < H₂.rep D.rep := by
      simpa [φ] using congrArg Prod.snd hCD
    have hs : ∀ {H : ℙ K (Dual K V)}, H ∈ ({H₁, H₂} : Finset (ℙ K (Dual K V))) →
        (0 < H.rep C.rep ↔ 0 < H.rep D.rep) → sameSide H C.rep D.rep := by
      intro H hH hiff
      rw [sameSide_def]
      rcases lt_or_gt_of_ne (mem_hyperplane_iff_rep.not.mp (C.rep_mem_centralComplement H hH))
          with hlt | hgt
      · exact mul_pos_of_neg_of_neg hlt (lt_of_le_of_ne
          (not_lt.mp fun hgtD ↦ (not_lt_of_gt hlt) (hiff.mpr hgtD))
          (mem_hyperplane_iff_rep.not.mp (D.rep_mem_centralComplement H hH)))
      · exact mul_pos hgt (hiff.mp hgt)
    refine Chamber.eq_of_mem_mem C.rep_mem ?_
    rw [← chamberAt_eq_of_mem D.rep_mem, mem_chamberAt_iff]
    intro H hH
    rw [sameSide_comm]
    rcases Finset.mem_insert.mp hH with rfl | hH2
    · exact hs (Finset.mem_insert_self _ _) hb1
    · rw [Finset.mem_singleton] at hH2; subst hH2
      exact hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hb2
  have hsurj : Function.Surjective φ := by
    rintro ⟨b₁, b₂⟩
    let s₁ : K := if b₁ then 1 else -1
    let s₂ : K := if b₂ then 1 else -1
    let v : V := s₁ • e₁ + s₂ • e₂
    have hv1 : H₁.rep v = s₁ := by simp [v, h11, h12]
    have hv2 : H₂.rep v = s₂ := by simp [v, h21, h22]
    have hs1 : s₁ ≠ 0 := by cases b₁ <;> simp [s₁]
    have hs2 : s₂ ≠ 0 := by cases b₂ <;> simp [s₂]
    have hv : v ∈ centralComplement ({H₁, H₂} : Finset (ℙ K (Dual K V))) := by
      intro H hH hm
      rw [mem_hyperplane_iff_rep] at hm
      rcases Finset.mem_insert.mp hH with rfl | hH2
      · exact hs1 (hv1 ▸ hm)
      · rw [Finset.mem_singleton] at hH2; subst hH2; exact hs2 (hv2 ▸ hm)
    let C := chamberAt ({H₁, H₂} : Finset (ℙ K (Dual K V))) hv
    refine ⟨C, Prod.ext ?_ ?_⟩
    · have hs1C : sameSide H₁ v C.rep :=
        C.sameSide_of_mem (self_mem_chamberAt hv) C.rep_mem (Finset.mem_insert_self _ _)
      rw [sameSide_def, hv1] at hs1C
      cases b₁ <;> simp only [s₁, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
        decide_eq_true_eq, not_lt, φ] at hs1C ⊢ <;> nlinarith
    · have hs2C : sameSide H₂ v C.rep :=
        C.sameSide_of_mem (self_mem_chamberAt hv) C.rep_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [sameSide_def, hv2] at hs2C
      cases b₂ <;> simp only [s₂, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
        decide_eq_true_eq, not_lt, φ] at hs2C ⊢ <;> nlinarith
  simpa using Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- The tope graph of any two-hyperplane central arrangement is `2`-regular. -/
theorem isRegularOfDegree_topeGraph_of_card_eq_two {A : Finset (ℙ K (Dual K V))}
    (hA : A.card = 2) :
    (topeGraph A).IsRegularOfDegree 2 := by
  classical
  obtain ⟨H₁, H₂, hne, hAeq⟩ := Finset.card_eq_two.mp hA
  obtain ⟨e₁, e₂, h11, h21, h12, h22⟩ := exists_dual_pair_of_ne hne
  intro C
  let u := C.rep
  have hmem₁ : H₁ ∈ A := hAeq ▸ Finset.mem_insert_self _ _
  have hmem₂ : H₂ ∈ A := hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hu₁ : H₁.rep u ≠ 0 := mem_hyperplane_iff_rep.not.mp (C.rep_mem_centralComplement H₁ hmem₁)
  have hu₂ : H₂.rep u ≠ 0 := mem_hyperplane_iff_rep.not.mp (C.rep_mem_centralComplement H₂ hmem₂)
  let v₁ : V := u - (2 * H₁.rep u) • e₁
  have hv₁_1 : H₁.rep v₁ = -H₁.rep u := by simp [v₁, h11]; ring
  have hv₁_2 : H₂.rep v₁ = H₂.rep u := by simp [v₁, h21]
  have hv₁ : v₁ ∈ centralComplement A := by
    intro H hH hm
    rw [mem_hyperplane_iff_rep] at hm
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact hu₁ (neg_eq_zero.mp (hv₁_1 ▸ hm))
    · exact hu₂ (hv₁_2 ▸ hm)
  have hsep₁ : ∀ H, H ∈ A ∧ oppSide H u v₁ ↔ H = H₁ := fun H ↦ by
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hH, ho⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hH with hEq | hEq
      · exact hEq
      · exfalso
        rw [oppSide_def, hEq, hv₁_2] at ho
        exact (not_lt_of_ge (mul_self_nonneg (H₂.rep u))) ho
    · subst h
      refine ⟨Or.inl rfl, ?_⟩
      rw [oppSide_def, hv₁_1, mul_neg]
      exact neg_lt_zero.mpr (mul_self_pos.mpr hu₁)
  let v₂ : V := u - (2 * H₂.rep u) • e₂
  have hv₂_1 : H₁.rep v₂ = H₁.rep u := by simp [v₂, h12]
  have hv₂_2 : H₂.rep v₂ = -H₂.rep u := by simp [v₂, h22]; ring
  have hv₂ : v₂ ∈ centralComplement A := by
    intro H hH hm
    rw [mem_hyperplane_iff_rep] at hm
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact hu₁ (hv₂_1 ▸ hm)
    · exact hu₂ (neg_eq_zero.mp (hv₂_2 ▸ hm))
  have hsep₂ : ∀ H, H ∈ A ∧ oppSide H u v₂ ↔ H = H₂ := fun H ↦ by
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hH, ho⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hH with hEq | hEq
      · exfalso
        rw [oppSide_def, hEq, hv₂_1] at ho
        exact (not_lt_of_ge (mul_self_nonneg (H₁.rep u))) ho
      · exact hEq
    · subst h
      refine ⟨Or.inr rfl, ?_⟩
      rw [oppSide_def, hv₂_2, mul_neg]
      exact neg_lt_zero.mpr (mul_self_pos.mpr hu₂)
  obtain ⟨_, hD₁⟩ := topeGraph.adj_of_mem_chamber_of_forall C.rep_mem hv₁ hsep₁
  obtain ⟨_, hD₂⟩ := topeGraph.adj_of_mem_chamber_of_forall C.rep_mem hv₂ hsep₂
  rw [topeGraph.degree_eq_card_flippable]
  have hfilter : {H ∈ A | ∃ D : Chamber A, sepSet C D = {H}} = A := by
    ext H
    rw [Finset.mem_filter, and_iff_left_iff_imp]
    intro hH
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact ⟨chamberAt A hv₁, hD₁⟩
    · exact ⟨chamberAt A hv₂, hD₂⟩
  rw [hfilter, hAeq, Finset.card_pair hne]

end TwoHyperplanes

section BraidWitnesses

private lemma mapDual_funCongrLeft_mem_braidCentral {K : Type*} [Field K] {ℓ : ℕ}
    (σ : Equiv.Perm (Fin ℓ)) {H : ℙ K (Dual K (Fin ℓ → K))} (hH : H ∈ braidCentral K ℓ) :
    mapDual (LinearEquiv.funCongrLeft K K σ) H ∈ braidCentral K ℓ := by
  obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH
  have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij.ne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine (mem_braidCentral_iff K).mpr ⟨σ.symm i, σ.symm j, hlt, ?_⟩
    apply hyperplane_injective
    ext y
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_mk, hyperplane_mk,
      LinearMap.mem_ker, LinearMap.mem_ker, braidForm_apply, braidForm_apply]
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  · refine (mem_braidCentral_iff K).mpr ⟨σ.symm j, σ.symm i, hlt, ?_⟩
    apply hyperplane_injective
    ext y
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_mk, hyperplane_mk,
      LinearMap.mem_ker, LinearMap.mem_ker, braidForm_apply, braidForm_apply]
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    rw [sub_eq_zero, sub_eq_zero, eq_comm]

private lemma mapCentral_funCongrLeft_braidCentral (K : Type*) [Field K] (ℓ : ℕ)
    (σ : Equiv.Perm (Fin ℓ)) :
    mapCentral (LinearEquiv.funCongrLeft K K σ) (braidCentral K ℓ) = braidCentral K ℓ := by
  ext H'
  rw [mem_mapCentral_iff_exists]
  refine ⟨fun ⟨H, hH, hEq⟩ ↦ hEq ▸ mapDual_funCongrLeft_mem_braidCentral σ hH, fun hH' ↦ ?_⟩
  refine ⟨mapDual (LinearEquiv.funCongrLeft K K σ).symm H', ?_, ?_⟩
  · rw [LinearEquiv.funCongrLeft_symm]
    exact mapDual_funCongrLeft_mem_braidCentral σ.symm hH'
  · rw [← mapDual_symm, Equiv.apply_symm_apply]

private lemma degree_topeGraph_eq_of_eq_of_mem_mem {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]
    {A B : Finset (ℙ K (Dual K V))} (hAB : A = B) {C : Chamber A} {D : Chamber B}
    {v : V} (hvC : v ∈ C) (hvD : v ∈ D) :
    (topeGraph A).degree C = (topeGraph B).degree D := by
  subst hAB
  rw [Chamber.eq_of_mem_mem hvC hvD]

private lemma braidThree_pt_mem {K : Type*} [Field K]
    {v : Fin 3 → K} (h01 : v 0 ≠ v 1) (h02 : v 0 ≠ v 2) (h12 : v 1 ≠ v 2) :
    v ∈ centralComplement (braidCentral K 3) := by
  intro H hH hm
  obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH
  rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, sub_eq_zero] at hm
  fin_cases i <;> fin_cases j <;> simp at hij <;> contradiction

private lemma braidThree_base_pt_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    (![0, 1, 2] : Fin 3 → K) ∈ centralComplement (braidCentral K 3) :=
  braidThree_pt_mem (by norm_num) (by norm_num) (by norm_num)

private lemma braidThree_base_degree {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    (topeGraph (braidCentral K 3)).degree
      (chamberAt (braidCentral K 3) (braidThree_base_pt_mem (K := K))) = 2 := by
  classical
  let u₀ : Fin 3 → K := ![0, 1, 2]
  have hu₀ : u₀ ∈ centralComplement (braidCentral K 3) := braidThree_base_pt_mem
  let B₀ : Chamber (braidCentral K 3) := chamberAt (braidCentral K 3) hu₀
  let H01 : ℙ K (Dual K (Fin 3 → K)) :=
    Projectivization.mk K (braidForm K 0 1) (braidForm_ne_zero K (by decide))
  let H02 : ℙ K (Dual K (Fin 3 → K)) :=
    Projectivization.mk K (braidForm K 0 2) (braidForm_ne_zero K (by decide))
  let H12 : ℙ K (Dual K (Fin 3 → K)) :=
    Projectivization.mk K (braidForm K 1 2) (braidForm_ne_zero K (by decide))
  have hH01_ne_H02 : H01 ≠ H02 := fun h ↦ by
    have hp := congrArg hyperplane h
    have hm : (![0, 1, 0] : Fin 3 → K) ∈ hyperplane H02 := by
      simp [H02, hyperplane_mk, braidForm_apply]
    rw [← hp, hyperplane_mk, LinearMap.mem_ker, braidForm_apply] at hm
    norm_num at hm
  have hH12_ne_H02 : H12 ≠ H02 := fun h ↦ by
    have hp := congrArg hyperplane h
    have hm : (![1, 0, 0] : Fin 3 → K) ∈ hyperplane H12 := by
      simp [H12, hyperplane_mk, braidForm_apply]
    rw [hp, hyperplane_mk, LinearMap.mem_ker, braidForm_apply] at hm
    norm_num at hm
  have hH01_ne_H12 : H01 ≠ H12 := fun h ↦ by
    have hp := congrArg hyperplane h
    have hm : (![0, 0, 1] : Fin 3 → K) ∈ hyperplane H01 := by
      simp [H01, hyperplane_mk, braidForm_apply]
    rw [hp, hyperplane_mk, LinearMap.mem_ker, braidForm_apply] at hm
    norm_num at hm
  have hH01_mem : H01 ∈ braidCentral K 3 :=
    (mem_braidCentral_iff K).mpr ⟨0, 1, by decide, rfl⟩
  have hH12_mem : H12 ∈ braidCentral K 3 :=
    (mem_braidCentral_iff K).mpr ⟨1, 2, by decide, rfl⟩
  have hle : (topeGraph (braidCentral K 3)).degree B₀ ≤ 2 := by
    refine le_trans (topeGraph.degree_le_card_of_forall_adj B₀ (S := {H01, H12}) fun D hD ↦ ?_)
      Finset.card_le_two
    obtain ⟨H, hHA, hsep⟩ := topeGraph_adj_iff_exists_sepSet.mp hD
    obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hHA
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨H01, Finset.mem_insert_self _ _, hsep ▸ Finset.mem_singleton_self _⟩
    · exfalso
      have hnot01 : H01 ∉ sepSet B₀ D := by
        rw [hsep, Finset.mem_singleton]
        exact hH01_ne_H02
      have hnot12 : H12 ∉ sepSet B₀ D := by
        rw [hsep, Finset.mem_singleton]
        exact hH12_ne_H02
      have hs01 : sameSide H01 u₀ D.rep := by
        rw [mem_sepSet_iff_of_mem (self_mem_chamberAt hu₀) D.rep_mem, not_and] at hnot01
        exact not_not.mp ((oppSide_iff_not_sameSide (hu₀ H01 hH01_mem)
          (D.rep_mem_centralComplement H01 hH01_mem)).not.mp (hnot01 hH01_mem))
      have hs12 : sameSide H12 u₀ D.rep := by
        rw [mem_sepSet_iff_of_mem (self_mem_chamberAt hu₀) D.rep_mem, not_and] at hnot12
        exact not_not.mp ((oppSide_iff_not_sameSide (hu₀ H12 hH12_mem)
          (D.rep_mem_centralComplement H12 hH12_mem)).not.mp (hnot12 hH12_mem))
      have ho02 : oppSide H02 u₀ D.rep :=
        ((mem_sepSet_iff_of_mem (self_mem_chamberAt hu₀) D.rep_mem).mp
          (hsep ▸ Finset.mem_singleton_self H02)).2
      dsimp only [H01, H12, H02, u₀] at hs01 hs12 ho02
      rw [sameSide_mk, braidForm_apply, braidForm_apply] at hs01 hs12
      rw [oppSide_mk, braidForm_apply, braidForm_apply] at ho02
      norm_num at hs01 hs12 ho02
      linarith
    · exact ⟨H12, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hsep ▸ Finset.mem_singleton_self _⟩
  let v₁ : Fin 3 → K := ![1, 0, 2]
  let v₂ : Fin 3 → K := ![0, 2, 1]
  have hv₁ : v₁ ∈ centralComplement (braidCentral K 3) :=
    braidThree_pt_mem (by norm_num [v₁]) (by norm_num [v₁]) (by norm_num [v₁])
  have hv₂ : v₂ ∈ centralComplement (braidCentral K 3) :=
    braidThree_pt_mem (by norm_num [v₂]) (by norm_num [v₂]) (by norm_num [v₂])
  have hsep₁ : ∀ H, H ∈ braidCentral K 3 ∧ oppSide H u₀ v₁ ↔ H = H01 := fun H ↦ by
    refine ⟨fun ⟨hH, ho⟩ ↦ ?_, fun h ↦ h ▸ ⟨hH01_mem, by
      dsimp only [H01, u₀, v₁]
      rw [oppSide_mk, braidForm_apply, braidForm_apply]
      norm_num⟩⟩
    obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH
    fin_cases i <;> fin_cases j <;> simp at hij
    · rfl
    · exfalso
      dsimp only [u₀, v₁] at ho
      rw [oppSide_mk, braidForm_apply, braidForm_apply] at ho
      norm_num at ho
    · exfalso
      dsimp only [u₀, v₁] at ho
      rw [oppSide_mk, braidForm_apply, braidForm_apply] at ho
      norm_num at ho
  have hsep₂ : ∀ H, H ∈ braidCentral K 3 ∧ oppSide H u₀ v₂ ↔ H = H12 := fun H ↦ by
    refine ⟨fun ⟨hH, ho⟩ ↦ ?_, fun h ↦ h ▸ ⟨hH12_mem, by
      dsimp only [H12, u₀, v₂]
      rw [oppSide_mk, braidForm_apply, braidForm_apply]
      norm_num⟩⟩
    obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH
    fin_cases i <;> fin_cases j <;> simp at hij
    · exfalso
      dsimp only [u₀, v₂] at ho
      rw [oppSide_mk, braidForm_apply, braidForm_apply] at ho
      norm_num at ho
    · exfalso
      dsimp only [u₀, v₂] at ho
      rw [oppSide_mk, braidForm_apply, braidForm_apply] at ho
      norm_num at ho
    · rfl
  obtain ⟨hadj₁, hd₁⟩ :=
    topeGraph.adj_of_mem_chamber_of_forall (self_mem_chamberAt hu₀) hv₁ hsep₁
  obtain ⟨hadj₂, hd₂⟩ :=
    topeGraph.adj_of_mem_chamber_of_forall (self_mem_chamberAt hu₀) hv₂ hsep₂
  have hneD : chamberAt (braidCentral K 3) hv₁ ≠ chamberAt (braidCentral K 3) hv₂ := fun h ↦ by
    have hs := congrArg (sepSet B₀) h
    rw [hd₁, hd₂] at hs
    exact hH01_ne_H12 (Finset.singleton_injective hs)
  have hge : 2 ≤ (topeGraph (braidCentral K 3)).degree B₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hneD]
    refine Finset.card_le_card fun D hD ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hD
    rw [SimpleGraph.mem_neighborFinset]
    rcases hD with rfl | rfl
    · exact hadj₁
    · exact hadj₂
  exact le_antisymm hle hge

/-- Over any linearly ordered field `K`, the tope graph of `braidCentral K 3` is `2`-regular. -/
theorem isRegularOfDegree_topeGraph_braidCentral_three_of_ordered (K : Type*)
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (topeGraph (braidCentral K 3)).IsRegularOfDegree 2 := by
  intro C
  let u := C.rep
  have huInj : Function.Injective u := by
    intro i j hij
    have hij' : C.rep i = C.rep j := hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact C.rep_mem_centralComplement _ ((mem_braidCentral_iff K).mpr ⟨i, j, hlt, rfl⟩)
        (by rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, hij', sub_self])
    · exact C.rep_mem_centralComplement _ ((mem_braidCentral_iff K).mpr ⟨j, i, hlt, rfl⟩)
        (by rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, hij'.symm, sub_self])
  let σ := Tuple.sort u
  let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.funCongrLeft K K σ
  have hstrict : StrictMono (e u) :=
    (Tuple.monotone_sort u).strictMono_of_injective (huInj.comp σ.injective)
  have hmemC' : e u ∈ chamberEquivMapCentral e (braidCentral K 3) C := by
    rw [mem_chamberEquivMapCentral_iff, e.symm_apply_apply]
    exact C.rep_mem
  have hmemB₀ : e u ∈ chamberAt (braidCentral K 3) (braidThree_base_pt_mem (K := K)) := by
    rw [mem_chamberAt_iff]
    intro H hH
    obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH
    rw [sameSide_mk, braidForm_apply, braidForm_apply]
    have hlt0 : (![0, 1, 2] : Fin 3 → K) i - (![0, 1, 2] : Fin 3 → K) j < 0 := by
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
    have hlt1 : e u i - e u j < 0 := sub_neg.mpr (hstrict hij)
    exact mul_pos_of_neg_of_neg hlt0 hlt1
  have hdeg := topeGraph.degree_chamberEquivMapCentral e (braidCentral K 3) C
  rw [← hdeg, degree_topeGraph_eq_of_eq_of_mem_mem
    (mapCentral_funCongrLeft_braidCentral K 3 σ) hmemC' hmemB₀, braidThree_base_degree]

end BraidWitnesses

section ConcreteWitnesses

/-- Concrete witness: the coordinate axes arrangement in `ℝ²` has `4` chambers. -/
theorem card_chamber_coordPlanesCentral :
    Fintype.card (Chamber (coordPlanesCentral ℝ)) = 4 :=
  card_chamber_of_card_eq_two (coordPlanesCentral_card ℝ)

/-- Concrete witness: the tope graph of the coordinate axes arrangement in `ℝ²` is `2`-regular. -/
theorem isRegularOfDegree_topeGraph_coordPlanesCentral :
    (topeGraph (coordPlanesCentral ℝ)).IsRegularOfDegree 2 :=
  isRegularOfDegree_topeGraph_of_card_eq_two (coordPlanesCentral_card ℝ)

/-- Concrete witness: the tope graph of the braid arrangement `braidCentral ℝ 3` in `ℝ³` is
`2`-regular. -/
theorem isRegularOfDegree_topeGraph_braidCentral_three :
    (topeGraph (braidCentral ℝ 3)).IsRegularOfDegree 2 :=
  isRegularOfDegree_topeGraph_braidCentral_three_of_ordered ℝ

/-- Concrete witness: every chamber of `braidCentral ℝ 3` has degree `≠ 3` (even though
`(braidCentral ℝ 3).card = 3`). -/
theorem degree_topeGraph_braidCentral_three_ne_three (C : Chamber (braidCentral ℝ 3)) :
    (topeGraph (braidCentral ℝ 3)).degree C ≠ 3 := by
  rw [isRegularOfDegree_topeGraph_braidCentral_three C]
  norm_num

/-- Concrete non-regularity witness: `topeGraph (braidCentral ℝ 3)` is not `3`-regular despite
having `3` hyperplanes. -/
theorem not_isRegularOfDegree_topeGraph_braidCentral_three :
    ¬ (topeGraph (braidCentral ℝ 3)).IsRegularOfDegree 3 := fun h ↦
  degree_topeGraph_braidCentral_three_ne_three
    (Classical.arbitrary (Chamber (braidCentral ℝ 3)))
    (h (Classical.arbitrary (Chamber (braidCentral ℝ 3))))

end ConcreteWitnesses

end HyperplaneArrangement
