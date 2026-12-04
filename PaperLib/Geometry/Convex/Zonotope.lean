module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Polytopes, Zonotopes, and Exposed Faces

This module develops the convex-geometric and subgroup-intersection theory of convex polytopes,
zonotopes, and zero–one subset sums in real vector spaces:

- **Convex polytopes** (`Convex.IsPolytope`): subsets of a real vector space `E` arising as the
  convex hull of a `Finset`, permanence under linear maps, translations, and Minkowski sums,
  compactness and boundedness, non-polytopality of `Set.univ` in nontrivial normed spaces, and
  nontrivial positive and negative witnesses on `Fin 2 → ℝ`.
- **Zero–one subset sums and zonotopes** (`Convex.subsetSums`, `Convex.zonotope`): functorial
  calculus, central symmetry `(∑ i ∈ s, v i) - x ∈ zonotope s v ↔ x ∈ zonotope s v`, disjoint
  Minkowski decomposition `zonotope (s₁ ∪ s₂) v = zonotope s₁ v + zonotope s₂ v`, and the
  convex-hull theorem `zonotope s v = convexHull ℝ (subsetSums s v)`.
- **Exposed faces and subset-sum face reduction** (`Convex.zonotopeZeroIndices`,
  `Convex.zonotopePosIndices`, `Convex.zonotopeNegIndices`, `Convex.zonotopeMaxFace`):
  support-maximum attainment, translation decomposition onto the zero-index subzonotope, bridges to
  `IsExposed ℝ` and `ContinuousLinearMap.toExposed`, and zero–one subset-sum reduction along faces.
- **Generator subgroups and polytope–lattice intersections** (`Convex.generatorSubgroup`,
  `Convex.tfae_subsetSums_eq_polytope_inter_lattice`): equivalence between
  `zonotope s v ∩ generatorSubgroup s v ⊆ subsetSums s v` and representing `subsetSums s v` as
  `P ∩ L` for convex/polytope `P` and additive/discrete subgroup `L`, face obstruction lifting, and
  concrete positive and negative witnesses on `Fin 2 → ℝ` and `ℝ`.

## Main declarations

- `Convex.IsPolytope`: convex polytopes as convex hulls of finite point sets.
- `Convex.subsetSums`, `Convex.zonotope`: zero–one subset sums and `[0, 1]`-weighted zonotopes.
- `Convex.zonotope_eq_convexHull_subsetSums`, `Convex.isPolytope_zonotope`: every zonotope equals
  the convex hull of its zero–one subset sums and is a convex polytope.
- `Convex.zonotopeZeroIndices`, `Convex.zonotopePosIndices`, `Convex.zonotopeNegIndices`,
  `Convex.zonotopeMaxFace`: sign partition of generator indices and maximizing faces of a zonotope.
- `Convex.zonotopeMaxFace_eq_translate`, `Convex.exists_eq_translate_zonotope_of_isExposed`,
  `Convex.add_sum_zonotopePosIndices_mem_subsetSums_iff`: translation decomposition and zero–one
  subset-sum reduction for maximizing and nonempty exposed faces.
- `Convex.generatorSubgroup`, `Convex.exists_convex_inter_addSubgroup_eq_subsetSums_iff`,
  `Convex.exists_isPolytope_inter_addSubgroup_eq_subsetSums_iff`,
  `Convex.exists_isPolytope_inter_discrete_addSubgroup_eq_subsetSums_iff`,
  `Convex.tfae_subsetSums_eq_polytope_inter_lattice`: generator subgroup and four-way
  polytope–subgroup / polytope–lattice intersection characterizations.
-/

@[expose] public section

open Function Set Finset
open scoped Pointwise

namespace Convex

/-! ### Convex polytopes -/

section PolytopeModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `P` of a real vector space `E` is a **convex polytope** if it is the convex hull of a
finite subset `S : Finset E`. -/
def IsPolytope (P : Set E) : Prop := ∃ S : Finset E, convexHull ℝ (S : Set E) = P

/-- Definitional unfolding of `Convex.IsPolytope`. -/
theorem isPolytope_def (P : Set E) :
    IsPolytope P = ∃ S : Finset E, convexHull ℝ (S : Set E) = P := rfl

/-- Characterization of `Convex.IsPolytope` as a `Finset` convex hull. -/
@[simp, grind =]
theorem isPolytope_iff {P : Set E} :
    IsPolytope P ↔ ∃ S : Finset E, convexHull ℝ (S : Set E) = P := Iff.rfl

/-- The empty subset of a real vector space is a convex polytope. -/
theorem isPolytope_empty : IsPolytope (∅ : Set E) := ⟨∅, by simp⟩

/-- Every singleton `{x}` in a real vector space is a convex polytope. -/
theorem isPolytope_singleton (x : E) : IsPolytope ({x} : Set E) := ⟨{x}, by simp⟩

/-- Every closed segment `segment ℝ x y` in a real vector space is a convex polytope. -/
theorem isPolytope_segment (x y : E) : IsPolytope (segment ℝ x y) := by
  classical
  exact ⟨{x, y}, by rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]⟩

/-- The convex hull of any `Finset` in `E` is a convex polytope. -/
theorem isPolytope_convexHull_finset (S : Finset E) : IsPolytope (convexHull ℝ (S : Set E)) :=
  ⟨S, rfl⟩

/-- Every convex polytope in a real vector space is convex. -/
theorem IsPolytope.convex {P : Set E} (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP; exact convex_convexHull ℝ _

/-- The image of a convex polytope under an `ℝ`-linear map is a convex polytope. -/
theorem IsPolytope.image_linearMap {F : Type*} [AddCommGroup F] [Module ℝ F] {P : Set E}
    (hP : IsPolytope P) (f : E →ₗ[ℝ] F) : IsPolytope (f '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image f, by rw [Finset.coe_image, f.image_convexHull]⟩

/-- Every translate `(fun x ↦ x + a) '' P` of a convex polytope `P` is a convex polytope. -/
theorem IsPolytope.translate {P : Set E} (hP : IsPolytope P) (a : E) :
    IsPolytope ((fun x ↦ x + a) '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  have hfun : (fun x : E ↦ x + a) = (a +ᵥ ·) := funext fun x ↦ add_comm x a
  exact ⟨S.image (fun x ↦ x + a), by rw [Finset.coe_image, hfun]; exact convexHull_vadd a _⟩

/-- The Minkowski sum `P + Q` of two convex polytopes in `E` is a convex polytope. -/
theorem IsPolytope.add {P Q : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (P + Q) := by
  classical
  obtain ⟨S, rfl⟩ := hP; obtain ⟨T, rfl⟩ := hQ
  exact ⟨S + T, by rw [Finset.coe_add, convexHull_add]⟩

end PolytopeModule

section PolytopeTopology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- In a real topological vector group with continuous scalar multiplication, every convex polytope
is compact. -/
theorem IsPolytope.isCompact {P : Set E} (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨S, rfl⟩ := hP; exact S.finite_toSet.isCompact_convexHull ℝ

end PolytopeTopology

section PolytopeSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex polytope in a real seminormed space is metrically bounded. -/
theorem IsPolytope.isBounded {P : Set E} (hP : IsPolytope P) : Bornology.IsBounded P :=
  hP.isCompact.isBounded

end PolytopeSeminormed

section PolytopeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In a nontrivial real normed space, the ambient space `Set.univ` is not a convex polytope. -/
theorem not_isPolytope_univ : ¬ IsPolytope (Set.univ : Set E) := by
  intro hP
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hP.isBounded
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (max R 0 + 1) / ‖v‖
  have hc_pos : 0 < c := div_pos (by positivity) hv_pos
  have hmem : ‖c • v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ (c • v))
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hv_pos.ne'] at hmem
  linarith [le_max_left R 0]

end PolytopeNormed

/-- Positive witness on `Fin 2 → ℝ`: there exists a nonempty convex polytope in `Fin 2 → ℝ`. -/
theorem exists_isPolytope_fin_two : ∃ P : Set (Fin 2 → ℝ), P.Nonempty ∧ IsPolytope P :=
  ⟨segment ℝ 0 1, ⟨0, left_mem_segment ℝ 0 1⟩, isPolytope_segment 0 1⟩

/-- Negative witness on `Fin 2 → ℝ`: there exists a subset of `Fin 2 → ℝ` that is not a convex
polytope. -/
theorem exists_not_isPolytope_fin_two : ∃ P : Set (Fin 2 → ℝ), ¬ IsPolytope P :=
  ⟨Set.univ, not_isPolytope_univ⟩

/-! ### Zero–one subset sums and zonotopes -/

section SubsetSums

variable {ι E : Type*} [AddCommGroup E]

/-- The set `subsetSums s v = {∑ i ∈ t, v i | t ⊆ s}` of zero–one subset sums of `v` over `s`. -/
def subsetSums (s : Finset ι) (v : ι → E) : Set E := {x : E | ∃ t ⊆ s, ∑ i ∈ t, v i = x}

/-- Definitional unfolding of `Convex.subsetSums`. -/
theorem subsetSums_def (s : Finset ι) (v : ι → E) :
    subsetSums s v = {x : E | ∃ t ⊆ s, ∑ i ∈ t, v i = x} := rfl

/-- Membership criterion for `Convex.subsetSums`. -/
@[simp, grind =]
theorem mem_subsetSums_iff {s : Finset ι} {v : ι → E} {x : E} :
    x ∈ subsetSums s v ↔ ∃ t ⊆ s, ∑ i ∈ t, v i = x := Iff.rfl

/-- `subsetSums s v` is the image of `s.powerset` under `t ↦ ∑ i ∈ t, v i`. -/
theorem subsetSums_eq_image_powerset (s : Finset ι) (v : ι → E) :
    subsetSums s v = (fun t : Finset ι ↦ ∑ i ∈ t, v i) '' (s.powerset : Set (Finset ι)) := by
  ext x; simp

/-- The zero–one subset sums over the empty index set form the singleton `{0}`. -/
@[simp]
theorem subsetSums_empty (v : ι → E) : subsetSums (∅ : Finset ι) v = {0} := by
  ext x; simp [Finset.subset_empty, eq_comm]

/-- The zero vector belongs to `subsetSums s v` via the empty subset. -/
theorem zero_mem_subsetSums (s : Finset ι) (v : ι → E) : (0 : E) ∈ subsetSums s v :=
  ⟨∅, Finset.empty_subset s, Finset.sum_empty⟩

/-- The full sum `∑ i ∈ s, v i` belongs to `subsetSums s v`. -/
theorem sum_mem_subsetSums (s : Finset ι) (v : ι → E) : ∑ i ∈ s, v i ∈ subsetSums s v :=
  ⟨s, Finset.Subset.rfl, rfl⟩

/-- Every generator `v i` (`i ∈ s`) belongs to `subsetSums s v`. -/
theorem apply_mem_subsetSums {s : Finset ι} {v : ι → E} {i : ι} (hi : i ∈ s) :
    v i ∈ subsetSums s v :=
  ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.sum_singleton v i⟩

/-- Monotonicity of `subsetSums` with respect to index-set inclusion. -/
theorem subsetSums_mono {s₁ s₂ : Finset ι} {v : ι → E} (h : s₁ ⊆ s₂) :
    subsetSums s₁ v ⊆ subsetSums s₂ v := by
  rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht.trans h, rfl⟩

/-- Congruence of `subsetSums` when index sets agree and generators agree on the index set. -/
theorem subsetSums_congr {s₁ s₂ : Finset ι} {v₁ v₂ : ι → E} (hs : s₁ = s₂)
    (hv : ∀ i ∈ s₁, v₁ i = v₂ i) : subsetSums s₁ v₁ = subsetSums s₂ v₂ := by
  subst hs; ext x; simp only [mem_subsetSums_iff]
  exact exists_congr fun t ↦ and_congr_right fun ht ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ hv i (ht hi)]

/-- Reindexing invariance of `subsetSums` along an embedding `e : ι₁ ↪ ι₂`. -/
theorem subsetSums_map {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (s : Finset ι₁) (v : ι₂ → E) :
    subsetSums (s.map e) v = subsetSums s (v ∘ e) := by
  ext x; simp only [mem_subsetSums_iff, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht
    exact ⟨u, hu, (Finset.sum_map u e v).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.map e, Finset.map_subset_map.mpr hu, Finset.sum_map u e v⟩

end SubsetSums

section Zonotope

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **zonotope** `zonotope s v = {∑ i ∈ s, c i • v i | ∀ i ∈ s, 0 ≤ c i ≤ 1}` generated by a
vector family `v : ι → E` over a finite index set `s`. -/
def zonotope (s : Finset ι) (v : ι → E) : Set E :=
  {x : E | ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i ∈ s, c i • v i = x}

/-- Definitional unfolding of `Convex.zonotope`. -/
theorem zonotope_def (s : Finset ι) (v : ι → E) :
    zonotope s v =
      {x : E | ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i ∈ s, c i • v i = x} := rfl

/-- Membership criterion for `Convex.zonotope`. -/
@[simp, grind =]
theorem mem_zonotope_iff {s : Finset ι} {v : ι → E} {x : E} :
    x ∈ zonotope s v ↔
      ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i ∈ s, c i • v i = x := Iff.rfl

/-- The zonotope generated by the empty index set is the singleton `{0}`. -/
@[simp]
theorem zonotope_empty (v : ι → E) : zonotope (∅ : Finset ι) v = {0} := by
  ext x
  simp only [mem_zonotope_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    Finset.sum_empty, true_and, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩

/-- Every zero–one subset sum belongs to the corresponding zonotope. -/
theorem subsetSums_subset_zonotope (s : Finset ι) (v : ι → E) :
    subsetSums s v ⊆ zonotope s v := by
  classical
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨fun i ↦ if i ∈ t then 1 else 0, fun i _ ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]

/-- The zero vector belongs to every zonotope `zonotope s v`. -/
theorem zero_mem_zonotope (s : Finset ι) (v : ι → E) : (0 : E) ∈ zonotope s v :=
  subsetSums_subset_zonotope s v (zero_mem_subsetSums s v)

/-- The full generator sum `∑ i ∈ s, v i` belongs to `zonotope s v`. -/
theorem sum_mem_zonotope (s : Finset ι) (v : ι → E) : ∑ i ∈ s, v i ∈ zonotope s v :=
  subsetSums_subset_zonotope s v (sum_mem_subsetSums s v)

/-- Every generator `v i` (`i ∈ s`) belongs to `zonotope s v`. -/
theorem apply_mem_zonotope {s : Finset ι} {v : ι → E} {i : ι} (hi : i ∈ s) :
    v i ∈ zonotope s v :=
  subsetSums_subset_zonotope s v (apply_mem_subsetSums hi)

/-- The zonotope of a singleton `{i}` is the closed segment `segment ℝ 0 (v i)`. -/
theorem zonotope_singleton (i : ι) (v : ι → E) : zonotope {i} v = segment ℝ 0 (v i) := by
  ext x
  simp only [mem_zonotope_iff, Finset.mem_singleton, forall_eq, Finset.sum_singleton,
    segment_eq_image, smul_zero, zero_add, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c i, hc, hx⟩, fun ⟨t, ht, hx⟩ ↦ ⟨fun _ ↦ t, ht, hx⟩⟩

/-- Monotonicity of `zonotope` with respect to index-set inclusion. -/
theorem zonotope_mono {s₁ s₂ : Finset ι} {v : ι → E} (h : s₁ ⊆ s₂) :
    zonotope s₁ v ⊆ zonotope s₂ v := by
  classical
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨fun i ↦ if i ∈ s₁ then c i else 0, fun i _ ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hi₁
    · exact hc i hi₁
    · exact ⟨le_rfl, zero_le_one⟩
  · simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]

/-- Congruence of `zonotope` when index sets agree and generators agree on the index set. -/
theorem zonotope_congr {s₁ s₂ : Finset ι} {v₁ v₂ : ι → E} (hs : s₁ = s₂)
    (hv : ∀ i ∈ s₁, v₁ i = v₂ i) : zonotope s₁ v₁ = zonotope s₂ v₂ := by
  subst hs; ext x; simp only [mem_zonotope_iff]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi]]

/-- Reindexing invariance of `zonotope` along an embedding `e : ι₁ ↪ ι₂`. -/
theorem zonotope_map {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (s : Finset ι₁) (v : ι₂ → E) :
    zonotope (s.map e) v = zonotope s (v ∘ e) := by
  classical
  ext x
  simp only [mem_zonotope_iff, Finset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.sum_map, Function.comp_apply]
  refine ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c ∘ e, hc, hx⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  let c' : ι₂ → ℝ := Function.extend e c 0
  have hc' : ∀ i, c' (e i) = c i := e.injective.extend_apply c 0
  exact ⟨c', fun i hi ↦ by rw [hc' i]; exact hc i hi,
    Finset.sum_congr rfl fun i _ ↦ by rw [hc' i]⟩

/-- Minkowski-sum decomposition of a zonotope over a disjoint union of index sets. -/
theorem zonotope_union [DecidableEq ι] {s₁ s₂ : Finset ι} {v : ι → E} (h : Disjoint s₁ s₂) :
    zonotope (s₁ ∪ s₂) v = zonotope s₁ v + zonotope s₂ v := by
  ext x; simp only [Set.mem_add, mem_zonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨∑ i ∈ s₁, c i • v i, ⟨c, fun i hi ↦ hc i (Finset.mem_union_left s₂ hi), rfl⟩,
      ∑ i ∈ s₂, c i • v i, ⟨c, fun i hi ↦ hc i (Finset.mem_union_right s₁ hi), rfl⟩,
      (Finset.sum_union h).symm⟩
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, rfl⟩
    refine ⟨fun i ↦ if i ∈ s₁ then c₁ i else c₂ i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · simp only [hi₁, ↓reduceIte]; exact hc₁ i hi₁
      · simp only [Finset.disjoint_right.mp h hi₂, ↓reduceIte]; exact hc₂ i hi₂
    · rw [Finset.sum_union h]; congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.disjoint_right.mp h hi]

private lemma sub_mem_zonotope_of_mem {s : Finset ι} {v : ι → E} {x : E} (hx : x ∈ zonotope s v) :
    (∑ i ∈ s, v i) - x ∈ zonotope s v := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun i ↦ 1 - c i, fun i hi ↦ ⟨sub_nonneg.mpr (hc i hi).2, sub_le_self 1 (hc i hi).1⟩, ?_⟩
  simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib]

/-- Central symmetry of `zonotope s v`: `(∑ i ∈ s, v i) - x ∈ zonotope s v ↔ x ∈ zonotope s v`. -/
theorem sub_mem_zonotope_iff {s : Finset ι} {v : ι → E} {x : E} :
    (∑ i ∈ s, v i) - x ∈ zonotope s v ↔ x ∈ zonotope s v :=
  ⟨fun h ↦ sub_sub_cancel (∑ i ∈ s, v i) x ▸ sub_mem_zonotope_of_mem h, sub_mem_zonotope_of_mem⟩

/-- Covariance of `zonotope` under an `ℝ`-linear map `f : E →ₗ[ℝ] F`. -/
theorem image_linearMap_zonotope {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    (s : Finset ι) (v : ι → E) : f '' zonotope s v = zonotope s (f ∘ v) := by
  ext y; simp only [Set.mem_image, mem_zonotope_iff, Function.comp_apply]; constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, by simp [map_sum, map_smul]⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨∑ i ∈ s, c i • v i, ⟨c, hc, rfl⟩, by simp [map_sum, map_smul]⟩

/-- Covariance of `subsetSums` under an `ℝ`-linear map `f : E →ₗ[ℝ] F`. -/
theorem image_linearMap_subsetSums {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    (s : Finset ι) (v : ι → E) : f '' subsetSums s v = subsetSums s (f ∘ v) := by
  ext y; simp only [Set.mem_image, mem_subsetSums_iff, Function.comp_apply]; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (map_sum f v t).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨∑ i ∈ t, v i, ⟨t, ht, rfl⟩, map_sum f v t⟩

/-- Every zonotope `zonotope s v` is convex. -/
theorem convex_zonotope (s : Finset ι) (v : ι → E) : Convex ℝ (zonotope s v) := by
  rintro _ ⟨cx, hcx, rfl⟩ _ ⟨cy, hcy, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a * cx i + b * cy i, fun i hi ↦ ?_, ?_⟩
  · refine ⟨add_nonneg (mul_nonneg ha (hcx i hi).1) (mul_nonneg hb (hcy i hi).1), ?_⟩
    calc a * cx i + b * cy i
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hcx i hi).2 ha)
          (mul_le_mul_of_nonneg_left (hcy i hi).2 hb)
      _ = 1 := by linarith
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- **Convex-hull theorem for zonotopes**: every zonotope `zonotope s v` equals the convex hull of
its zero–one subset sums `subsetSums s v`. -/
theorem zonotope_eq_convexHull_subsetSums (s : Finset ι) (v : ι → E) :
    zonotope s v = convexHull ℝ (subsetSums s v) := by
  refine Set.Subset.antisymm ?_
    (convexHull_min (subsetSums_subset_zonotope s v) (convex_zonotope s v))
  classical
  induction s using Finset.induction_on with
  | empty => rw [zonotope_empty, subsetSums_empty, convexHull_singleton]
  | insert a s₀ ha ih =>
    rintro x ⟨c, hc, rfl⟩
    rw [Finset.sum_insert ha]
    set y : E := ∑ i ∈ s₀, c i • v i
    have hy : y ∈ convexHull ℝ (subsetSums s₀ v) :=
      ih ⟨c, fun i hi ↦ hc i (Finset.mem_insert_of_mem hi), rfl⟩
    have hy1 : y ∈ convexHull ℝ (subsetSums (insert a s₀) v) :=
      convexHull_mono (subsetSums_mono (Finset.subset_insert a s₀)) hy
    have hvadd : v a +ᵥ subsetSums s₀ v ⊆ subsetSums (insert a s₀) v := by
      rintro _ ⟨z, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨insert a t, Finset.insert_subset_insert a ht, Finset.sum_insert fun h ↦ ha (ht h)⟩
    have hy2 : v a + y ∈ convexHull ℝ (subsetSums (insert a s₀) v) := by
      have hmem : v a + y ∈ v a +ᵥ convexHull ℝ (subsetSums s₀ v) := ⟨y, hy, rfl⟩
      rw [← convexHull_vadd] at hmem
      exact convexHull_mono hvadd hmem
    obtain ⟨hca0, hca1⟩ := hc a (Finset.mem_insert_self a s₀)
    have hx_eq : (1 - c a) • y + c a • (v a + y) = c a • v a + y := by
      rw [sub_smul, one_smul, smul_add]; abel
    rw [← hx_eq]
    exact (convex_convexHull ℝ (subsetSums (insert a s₀) v)) hy1 hy2
      (sub_nonneg.mpr hca1) hca0 (sub_add_cancel 1 (c a))

/-- Every zonotope is a convex polytope. -/
theorem isPolytope_zonotope (s : Finset ι) (v : ι → E) : IsPolytope (zonotope s v) := by
  classical
  refine ⟨s.powerset.image (fun t ↦ ∑ i ∈ t, v i), ?_⟩
  rw [Finset.coe_image, ← subsetSums_eq_image_powerset, zonotope_eq_convexHull_subsetSums]

/-- A zonotope is contained in any convex set containing its zero–one subset sums. -/
theorem zonotope_subset_of_convex {s : Finset ι} {v : ι → E} {P : Set E} (hP : Convex ℝ P)
    (hsub : subsetSums s v ⊆ P) : zonotope s v ⊆ P := by
  rw [zonotope_eq_convexHull_subsetSums]; exact convexHull_min hsub hP

/-- A zonotope is contained in any convex polytope containing its zero–one subset sums. -/
theorem zonotope_subset_of_isPolytope {s : Finset ι} {v : ι → E} {P : Set E} (hP : IsPolytope P)
    (hsub : subsetSums s v ⊆ P) : zonotope s v ⊆ P :=
  zonotope_subset_of_convex hP.convex hsub

end Zonotope

/-! ### Exposed faces of zonotopes and subset-sum face reduction -/

section ExposedFaces

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Indices in `s` on which the linear functional `φ` vanishes at `v i`. -/
noncomputable def zonotopeZeroIndices (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    Finset ι := s.filter fun i ↦ φ (v i) = 0

/-- Definitional unfolding of `Convex.zonotopeZeroIndices`. -/
theorem zonotopeZeroIndices_def (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopeZeroIndices s v φ = s.filter fun i ↦ φ (v i) = 0 := rfl

/-- Membership criterion for `Convex.zonotopeZeroIndices`: `i` lies in `zonotopeZeroIndices s v φ`
if and only if `i ∈ s` and `φ (v i) = 0`. -/
@[simp, grind =]
theorem mem_zonotopeZeroIndices_iff {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E} {i : ι} :
    i ∈ zonotopeZeroIndices s v φ ↔ i ∈ s ∧ φ (v i) = 0 := Finset.mem_filter

/-- Indices in `s` on which the linear functional `φ` is strictly positive at `v i`. -/
noncomputable def zonotopePosIndices (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    Finset ι := s.filter fun i ↦ 0 < φ (v i)

/-- Definitional unfolding of `Convex.zonotopePosIndices`. -/
theorem zonotopePosIndices_def (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopePosIndices s v φ = s.filter fun i ↦ 0 < φ (v i) := rfl

/-- Membership criterion for `Convex.zonotopePosIndices`: `i` lies in `zonotopePosIndices s v φ` if
and only if `i ∈ s` and `0 < φ (v i)`. -/
@[simp, grind =]
theorem mem_zonotopePosIndices_iff {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E} {i : ι} :
    i ∈ zonotopePosIndices s v φ ↔ i ∈ s ∧ 0 < φ (v i) := Finset.mem_filter

/-- Indices in `s` on which the linear functional `φ` is strictly negative at `v i`. -/
noncomputable def zonotopeNegIndices (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    Finset ι := s.filter fun i ↦ φ (v i) < 0

/-- Definitional unfolding of `Convex.zonotopeNegIndices`. -/
theorem zonotopeNegIndices_def (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopeNegIndices s v φ = s.filter fun i ↦ φ (v i) < 0 := rfl

/-- Membership criterion for `Convex.zonotopeNegIndices`: `i` lies in `zonotopeNegIndices s v φ` if
and only if `i ∈ s` and `φ (v i) < 0`. -/
@[simp, grind =]
theorem mem_zonotopeNegIndices_iff {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E} {i : ι} :
    i ∈ zonotopeNegIndices s v φ ↔ i ∈ s ∧ φ (v i) < 0 := Finset.mem_filter

/-- The face `zonotopeMaxFace s v φ` of points in `zonotope s v` maximizing `φ`. -/
def zonotopeMaxFace (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) : Set E :=
  {x ∈ zonotope s v | ∀ y ∈ zonotope s v, φ y ≤ φ x}

/-- Definitional unfolding of `Convex.zonotopeMaxFace`. -/
theorem zonotopeMaxFace_def (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopeMaxFace s v φ = {x ∈ zonotope s v | ∀ y ∈ zonotope s v, φ y ≤ φ x} := rfl

/-- Membership criterion for `Convex.zonotopeMaxFace`: `x` lies in `zonotopeMaxFace s v φ` if and
only if `x ∈ zonotope s v` and `φ y ≤ φ x` for all `y ∈ zonotope s v`. -/
@[simp, grind =]
theorem mem_zonotopeMaxFace_iff {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E} {x : E} :
    x ∈ zonotopeMaxFace s v φ ↔ x ∈ zonotope s v ∧ ∀ y ∈ zonotope s v, φ y ≤ φ x := Iff.rfl

/-- `zonotopeZeroIndices s v φ` is a subset of `s`. -/
theorem zonotopeZeroIndices_subset (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopeZeroIndices s v φ ⊆ s := Finset.filter_subset _ s

/-- `zonotopePosIndices s v φ` is a subset of `s`. -/
theorem zonotopePosIndices_subset (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopePosIndices s v φ ⊆ s := Finset.filter_subset _ s

/-- `zonotopeNegIndices s v φ` is a subset of `s`. -/
theorem zonotopeNegIndices_subset (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopeNegIndices s v φ ⊆ s := Finset.filter_subset _ s

/-- The zero-index and positive-index subsets of `s` for `φ` are disjoint. -/
theorem disjoint_zonotopeZeroIndices_zonotopePosIndices (s : Finset ι) (v : ι → E)
    (φ : Module.Dual ℝ E) : Disjoint (zonotopeZeroIndices s v φ) (zonotopePosIndices s v φ) := by
  rw [Finset.disjoint_left]; intro i hi0 hipos
  linarith [(mem_zonotopeZeroIndices_iff.mp hi0).2, (mem_zonotopePosIndices_iff.mp hipos).2]

private lemma mul_apply_le_posTerm {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) {i : ι} (hi : i ∈ s) :
    c i * φ (v i) ≤ if 0 < φ (v i) then φ (v i) else 0 := by
  split_ifs with hpos
  · exact (mul_le_mul_of_nonneg_right (hc i hi).2 hpos.le).trans_eq (one_mul _)
  · exact mul_nonpos_of_nonneg_of_nonpos (hc i hi).1 (le_of_not_gt hpos)

private lemma eq_one_and_eq_zero_of_sum_mul_eq {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1)
    (hsum : ∑ i ∈ s, c i * φ (v i) = ∑ i ∈ zonotopePosIndices s v φ, φ (v i)) :
    (∀ i ∈ zonotopePosIndices s v φ, c i = 1) ∧
      (∀ i ∈ zonotopeNegIndices s v φ, c i = 0) := by
  rw [zonotopePosIndices_def, Finset.sum_filter] at hsum
  have heq : ∀ i ∈ s, c i * φ (v i) = if 0 < φ (v i) then φ (v i) else 0 :=
    (Finset.sum_eq_sum_iff_of_le fun i hi ↦ mul_apply_le_posTerm hc hi).mp hsum
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨his, hpos⟩ := mem_zonotopePosIndices_iff.mp hi
    have h := heq i his; simp only [hpos, ↓reduceIte] at h
    exact mul_right_cancel₀ hpos.ne' (h.trans (one_mul _).symm)
  · obtain ⟨his, hneg⟩ := mem_zonotopeNegIndices_iff.mp hi
    have h := heq i his; simp only [not_lt.mpr hneg.le, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right hneg.ne

private lemma sum_zonotopeIndices_add {M : Type*} [AddCommMonoid M] (s : Finset ι) (v : ι → E)
    (φ : Module.Dual ℝ E) (g : ι → M) :
    (∑ i ∈ zonotopeZeroIndices s v φ, g i) + (∑ i ∈ zonotopePosIndices s v φ, g i) +
      (∑ i ∈ zonotopeNegIndices s v φ, g i) = ∑ i ∈ s, g i := by
  rw [zonotopeZeroIndices_def, zonotopePosIndices_def, zonotopeNegIndices_def,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (φ (v i)) 0 with hlt | heq | hgt
  · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
  · simp [heq]
  · simp [hgt, hgt.ne', not_lt.mpr hgt.le]

/-- Upper bound on `φ x` over `zonotope s v`: every point `x ∈ zonotope s v` satisfies
`φ x ≤ ∑ i ∈ zonotopePosIndices s v φ, φ (v i)`. -/
theorem apply_le_sum_zonotopePosIndices_of_mem_zonotope {s : Finset ι} {v : ι → E}
    (φ : Module.Dual ℝ E) {x : E} (hx : x ∈ zonotope s v) :
    φ x ≤ ∑ i ∈ zonotopePosIndices s v φ, φ (v i) := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [map_sum, zonotopePosIndices_def, Finset.sum_filter]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa only [map_smul, smul_eq_mul] using mul_apply_le_posTerm hc hi

/-- Every point of `zonotope (zonotopeZeroIndices s v φ) v` lies in the kernel of `φ`. -/
theorem apply_eq_zero_of_mem_zonotope_zonotopeZeroIndices {s : Finset ι} {v : ι → E}
    {φ : Module.Dual ℝ E} {p : E} (hp : p ∈ zonotope (zonotopeZeroIndices s v φ) v) :
    φ p = 0 := by
  obtain ⟨c, -, rfl⟩ := hp; rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [map_smul, smul_eq_mul, (mem_zonotopeZeroIndices_iff.mp hi).2, mul_zero]

/-- The positive-index generator sum `∑ i ∈ zonotopePosIndices s v φ, v i` belongs to
`zonotopeMaxFace s v φ`. -/
theorem sum_zonotopePosIndices_mem_zonotopeMaxFace (s : Finset ι) (v : ι → E)
    (φ : Module.Dual ℝ E) : ∑ i ∈ zonotopePosIndices s v φ, v i ∈ zonotopeMaxFace s v φ := by
  refine ⟨subsetSums_subset_zonotope s v ⟨zonotopePosIndices s v φ,
    zonotopePosIndices_subset s v φ, rfl⟩, fun y hy ↦ ?_⟩
  rw [map_sum]; exact apply_le_sum_zonotopePosIndices_of_mem_zonotope φ hy

/-- For every linear functional `φ`, the maximizing face `zonotopeMaxFace s v φ` is nonempty. -/
theorem zonotopeMaxFace_nonempty (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    (zonotopeMaxFace s v φ).Nonempty :=
  ⟨_, sum_zonotopePosIndices_mem_zonotopeMaxFace s v φ⟩

/-- A point `x` lies in `zonotopeMaxFace s v φ` if and only if `x ∈ zonotope s v` and `φ x` attains
`∑ i ∈ zonotopePosIndices s v φ, φ (v i)`. -/
theorem mem_zonotopeMaxFace_iff_apply_eq {s : Finset ι} {v : ι → E} {φ : Module.Dual ℝ E}
    {x : E} :
    x ∈ zonotopeMaxFace s v φ ↔
      x ∈ zonotope s v ∧ φ x = ∑ i ∈ zonotopePosIndices s v φ, φ (v i) := by
  refine ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, le_antisymm (apply_le_sum_zonotopePosIndices_of_mem_zonotope φ hx)
    ?_⟩, fun ⟨hx, heq⟩ ↦ ⟨hx, fun y hy ↦
      (apply_le_sum_zonotopePosIndices_of_mem_zonotope φ hy).trans heq.symm.le⟩⟩
  simpa only [map_sum] using hmax _ (sum_zonotopePosIndices_mem_zonotopeMaxFace s v φ).1

/-- **Exposed-face translation decomposition**: `zonotopeMaxFace s v φ` equals the translate of
`zonotope (zonotopeZeroIndices s v φ) v` by `∑ i ∈ zonotopePosIndices s v φ, v i`. -/
theorem zonotopeMaxFace_eq_translate (s : Finset ι) (v : ι → E) (φ : Module.Dual ℝ E) :
    zonotopeMaxFace s v φ =
      (fun x ↦ x + ∑ i ∈ zonotopePosIndices s v φ, v i) ''
        zonotope (zonotopeZeroIndices s v φ) v := by
  classical
  ext x; simp only [Set.mem_image]
  constructor
  · intro hx; obtain ⟨⟨c, hc, rfl⟩, hφx⟩ := mem_zonotopeMaxFace_iff_apply_eq.mp hx
    have hsum : ∑ i ∈ s, c i * φ (v i) = ∑ i ∈ zonotopePosIndices s v φ, φ (v i) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using hφx
    obtain ⟨hpos1, hneg0⟩ := eq_one_and_eq_zero_of_sum_mul_eq hc hsum
    refine ⟨∑ i ∈ zonotopeZeroIndices s v φ, c i • v i,
      ⟨c, fun i hi ↦ hc i (zonotopeZeroIndices_subset s v φ hi), rfl⟩, ?_⟩
    rw [← sum_zonotopeIndices_add s v φ (fun i ↦ c i • v i)]
    have hpos_eq : ∑ i ∈ zonotopePosIndices s v φ, c i • v i =
        ∑ i ∈ zonotopePosIndices s v φ, v i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hpos1 i hi, one_smul]
    have hneg_eq : ∑ i ∈ zonotopeNegIndices s v φ, c i • v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hneg0 i hi, zero_smul]
    rw [hpos_eq, hneg_eq, add_zero]
  · rintro ⟨p, hp, rfl⟩
    have hdisj := disjoint_zonotopeZeroIndices_zonotopePosIndices s v φ
    have hmem_union : p + ∑ i ∈ zonotopePosIndices s v φ, v i ∈
        zonotope (zonotopeZeroIndices s v φ ∪ zonotopePosIndices s v φ) v := by
      rw [zonotope_union hdisj]; exact ⟨p, hp, _, sum_mem_zonotope _ v, rfl⟩
    have hsub : zonotopeZeroIndices s v φ ∪ zonotopePosIndices s v φ ⊆ s :=
      Finset.union_subset (zonotopeZeroIndices_subset s v φ) (zonotopePosIndices_subset s v φ)
    refine mem_zonotopeMaxFace_iff_apply_eq.mpr ⟨zonotope_mono hsub hmem_union, ?_⟩
    rw [map_add, apply_eq_zero_of_mem_zonotope_zonotopeZeroIndices hp, zero_add, map_sum]

/-- **Zero–one subset-sum face reduction**: for any `p ∈ zonotope (zonotopeZeroIndices s v φ) v`,
`p + ∑ i ∈ zonotopePosIndices s v φ, v i ∈ subsetSums s v` holds if and only if
`p ∈ subsetSums (zonotopeZeroIndices s v φ) v`. -/
theorem add_sum_zonotopePosIndices_mem_subsetSums_iff {s : Finset ι} {v : ι → E}
    {φ : Module.Dual ℝ E} {p : E} (hp : p ∈ zonotope (zonotopeZeroIndices s v φ) v) :
    p + ∑ i ∈ zonotopePosIndices s v φ, v i ∈ subsetSums s v ↔
      p ∈ subsetSums (zonotopeZeroIndices s v φ) v := by
  classical
  constructor
  · rintro ⟨t, hts, ht_eq⟩
    have hφt : ∑ i ∈ t, φ (v i) = ∑ i ∈ zonotopePosIndices s v φ, φ (v i) := by
      have h := congrArg φ ht_eq
      rwa [map_sum, map_add, apply_eq_zero_of_mem_zonotope_zonotopeZeroIndices hp, zero_add,
        map_sum] at h
    let c : ι → ℝ := fun i ↦ if i ∈ t then 1 else 0
    have hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1 := fun i _ ↦ by
      dsimp only [c]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hcsum : ∑ i ∈ s, c i * φ (v i) = ∑ i ∈ zonotopePosIndices s v φ, φ (v i) := by
      rw [← hφt]; simp [c, ite_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    obtain ⟨hpos1, hneg0⟩ := eq_one_and_eq_zero_of_sum_mul_eq hc hcsum
    have hpos_eq : zonotopePosIndices s v φ = zonotopePosIndices t v φ := by
      ext i; simp only [mem_zonotopePosIndices_iff]
      refine ⟨fun ⟨his, hpos⟩ ↦ ⟨?_, hpos⟩, fun ⟨hit, hpos⟩ ↦ ⟨hts hit, hpos⟩⟩
      have h1 : c i = 1 := hpos1 i (mem_zonotopePosIndices_iff.mpr ⟨his, hpos⟩)
      by_contra hnot; simp [c, hnot] at h1
    have hneg_empty : zonotopeNegIndices t v φ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      obtain ⟨hit, hneg⟩ := mem_zonotopeNegIndices_iff.mp hi
      have h0 : c i = 0 := hneg0 i (mem_zonotopeNegIndices_iff.mpr ⟨hts hit, hneg⟩)
      simp [c, hit] at h0
    have ht_decomp := sum_zonotopeIndices_add t v φ v
    rw [← hpos_eq, hneg_empty, Finset.sum_empty, add_zero, ht_eq] at ht_decomp
    refine ⟨zonotopeZeroIndices t v φ, fun i hi ↦ ?_, add_right_cancel ht_decomp⟩
    obtain ⟨hit, h0⟩ := mem_zonotopeZeroIndices_iff.mp hi
    exact mem_zonotopeZeroIndices_iff.mpr ⟨hts hit, h0⟩
  · rintro ⟨t₀, ht₀, rfl⟩
    have hdisj : Disjoint t₀ (zonotopePosIndices s v φ) :=
      Disjoint.mono_left ht₀ (disjoint_zonotopeZeroIndices_zonotopePosIndices s v φ)
    exact ⟨t₀ ∪ zonotopePosIndices s v φ,
      Finset.union_subset (ht₀.trans (zonotopeZeroIndices_subset s v φ))
        (zonotopePosIndices_subset s v φ),
      Finset.sum_union hdisj⟩

end ExposedFaces

section ExposedTopology

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- For a continuous linear functional `l : StrongDual ℝ E`, `l.toExposed (zonotope s v)` coincides
with `zonotopeMaxFace s v l.toLinearMap`. -/
theorem toExposed_zonotope (s : Finset ι) (v : ι → E) (l : StrongDual ℝ E) :
    l.toExposed (zonotope s v) = zonotopeMaxFace s v l.toLinearMap := rfl

/-- Every continuous linear functional `φ` exposes `zonotopeMaxFace s v φ` inside `zonotope s v`. -/
theorem isExposed_zonotopeMaxFace_of_continuous (s : Finset ι) (v : ι → E) {φ : Module.Dual ℝ E}
    (hφ : Continuous φ) : IsExposed ℝ (zonotope s v) (zonotopeMaxFace s v φ) := by
  let l : StrongDual ℝ E := { φ with cont := hφ }
  exact toExposed_zonotope s v l ▸ ContinuousLinearMap.toExposed.isExposed

/-- Every nonempty exposed subset `F` of `zonotope s v` is a translate of
`zonotope (zonotopeZeroIndices s v φ) v` by `∑ i ∈ zonotopePosIndices s v φ, v i` for some linear
functional `φ : Module.Dual ℝ E`. -/
theorem exists_eq_translate_zonotope_of_isExposed {s : Finset ι} {v : ι → E} {F : Set E}
    (hF : IsExposed ℝ (zonotope s v) F) (hne : F.Nonempty) :
    ∃ φ : Module.Dual ℝ E,
      F = (fun x ↦ x + ∑ i ∈ zonotopePosIndices s v φ, v i) ''
        zonotope (zonotopeZeroIndices s v φ) v := by
  obtain ⟨l, rfl⟩ := hF hne
  exact ⟨l.toLinearMap, zonotopeMaxFace_eq_translate s v l.toLinearMap⟩

end ExposedTopology

/-! ### Generator subgroups and polytope–lattice intersection characterizations -/

section GeneratorSubgroup

variable {ι E : Type*} [AddCommGroup E]

/-- The additive subgroup `generatorSubgroup s v = AddSubgroup.closure (v '' s)` generated by
`{v i | i ∈ s}`. -/
def generatorSubgroup (s : Finset ι) (v : ι → E) : AddSubgroup E :=
  AddSubgroup.closure (v '' (s : Set ι))

/-- Definitional unfolding of `Convex.generatorSubgroup`. -/
theorem generatorSubgroup_def (s : Finset ι) (v : ι → E) :
    generatorSubgroup s v = AddSubgroup.closure (v '' (s : Set ι)) := rfl

/-- Every generator `v i` (`i ∈ s`) belongs to `generatorSubgroup s v`. -/
theorem apply_mem_generatorSubgroup {s : Finset ι} {v : ι → E} {i : ι} (hi : i ∈ s) :
    v i ∈ generatorSubgroup s v := AddSubgroup.subset_closure ⟨i, hi, rfl⟩

/-- Every subset sum `∑ i ∈ t, v i` (`t ⊆ s`) belongs to `generatorSubgroup s v`. -/
theorem sum_mem_generatorSubgroup {s t : Finset ι} {v : ι → E} (ht : t ⊆ s) :
    ∑ i ∈ t, v i ∈ generatorSubgroup s v :=
  (generatorSubgroup s v).sum_mem fun _ hi ↦ apply_mem_generatorSubgroup (ht hi)

/-- Every zero–one subset sum of `(s, v)` lies in `generatorSubgroup s v`. -/
theorem subsetSums_subset_generatorSubgroup (s : Finset ι) (v : ι → E) :
    subsetSums s v ⊆ (generatorSubgroup s v : Set E) := by
  rintro _ ⟨t, ht, rfl⟩; exact sum_mem_generatorSubgroup ht

/-- Monotonicity of `generatorSubgroup` with respect to index-set inclusion. -/
theorem generatorSubgroup_mono {s₁ s₂ : Finset ι} {v : ι → E} (h : s₁ ⊆ s₂) :
    generatorSubgroup s₁ v ≤ generatorSubgroup s₂ v :=
  AddSubgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- Reindexing invariance of `generatorSubgroup` along an embedding `e : ι₁ ↪ ι₂`. -/
theorem generatorSubgroup_map {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (s : Finset ι₁) (v : ι₂ → E) :
    generatorSubgroup (s.map e) v = generatorSubgroup s (v ∘ e) := by
  rw [generatorSubgroup_def, generatorSubgroup_def, Finset.coe_map, Set.image_image]; rfl

/-- Functoriality of `generatorSubgroup` under an additive group homomorphism `f : E →+ F`. -/
theorem map_generatorSubgroup {F : Type*} [AddCommGroup F] (f : E →+ F) (s : Finset ι)
    (v : ι → E) : (generatorSubgroup s v).map f = generatorSubgroup s (f ∘ v) := by
  rw [generatorSubgroup_def, generatorSubgroup_def, AddMonoidHom.map_closure, Set.image_image]; rfl

/-- `generatorSubgroup s v` is contained in an additive subgroup `L` if and only if every zero–one
subset sum belongs to `L`. -/
theorem generatorSubgroup_le_iff_subsetSums_subset {s : Finset ι} {v : ι → E}
    {L : AddSubgroup E} :
    generatorSubgroup s v ≤ L ↔ subsetSums s v ⊆ (L : Set E) := by
  refine ⟨fun h ↦ (subsetSums_subset_generatorSubgroup s v).trans h, fun h ↦ ?_⟩
  rw [generatorSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩; exact h (apply_mem_subsetSums (Finset.mem_coe.mp hi))

end GeneratorSubgroup

section PolytopeLatticeIntersection

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Face obstruction equivalence**: when `∑ i ∈ zonotopePosIndices s v φ, v i ∈ L`,
`zonotopeMaxFace s v φ ∩ L` contains a point outside `subsetSums s v` if and only if
`zonotope (zonotopeZeroIndices s v φ) v ∩ L` contains a point outside
`subsetSums (zonotopeZeroIndices s v φ) v`. -/
theorem exists_mem_zonotopeMaxFace_inter_not_mem_subsetSums_iff {s : Finset ι} {v : ι → E}
    {φ : Module.Dual ℝ E} {L : AddSubgroup E}
    (hpos : ∑ i ∈ zonotopePosIndices s v φ, v i ∈ L) :
    (∃ x ∈ zonotopeMaxFace s v φ ∩ (L : Set E), x ∉ subsetSums s v) ↔
      (∃ p ∈ zonotope (zonotopeZeroIndices s v φ) v ∩ (L : Set E),
        p ∉ subsetSums (zonotopeZeroIndices s v φ) v) := by
  constructor
  · rintro ⟨x, ⟨hxF, hxL⟩, hxNot⟩
    rw [zonotopeMaxFace_eq_translate] at hxF; obtain ⟨p, hpZ, rfl⟩ := hxF
    have hpL : p ∈ L := by simpa only [add_sub_cancel_right] using L.sub_mem hxL hpos
    exact ⟨p, ⟨hpZ, hpL⟩, fun hpSub ↦
      hxNot ((add_sum_zonotopePosIndices_mem_subsetSums_iff hpZ).mpr hpSub)⟩
  · rintro ⟨p, ⟨hpZ, hpL⟩, hpNot⟩
    refine ⟨p + ∑ i ∈ zonotopePosIndices s v φ, v i, ⟨?_, L.add_mem hpL hpos⟩, fun hxSub ↦
      hpNot ((add_sum_zonotopePosIndices_mem_subsetSums_iff hpZ).mp hxSub)⟩
    rw [zonotopeMaxFace_eq_translate]; exact ⟨p, hpZ, rfl⟩

/-- **Upward lifting of face obstructions**: when `∑ i ∈ zonotopePosIndices s v φ, v i ∈ L`, any
point `p ∈ zonotope (zonotopeZeroIndices s v φ) v ∩ L` outside
`subsetSums (zonotopeZeroIndices s v φ) v` lifts to `zonotope s v ∩ L \ subsetSums s v`. -/
theorem exists_mem_zonotope_inter_not_mem_subsetSums_of_zeroIndices {s : Finset ι} {v : ι → E}
    {φ : Module.Dual ℝ E} {L : AddSubgroup E}
    (hpos : ∑ i ∈ zonotopePosIndices s v φ, v i ∈ L) {p : E}
    (hpZ : p ∈ zonotope (zonotopeZeroIndices s v φ) v) (hpL : p ∈ L)
    (hpNot : p ∉ subsetSums (zonotopeZeroIndices s v φ) v) :
    ∃ x ∈ zonotope s v ∩ (L : Set E), x ∉ subsetSums s v := by
  obtain ⟨x, ⟨hxF, hxL⟩, hxNot⟩ :=
    (exists_mem_zonotopeMaxFace_inter_not_mem_subsetSums_iff hpos).mpr ⟨p, ⟨hpZ, hpL⟩, hpNot⟩
  exact ⟨x, ⟨hxF.1, hxL⟩, hxNot⟩

/-- **Convex–subgroup intersection characterization**: `subsetSums s v = P ∩ L` for some convex set
`P ⊆ E` and additive subgroup `L ≤ E` if and only if
`zonotope s v ∩ generatorSubgroup s v ⊆ subsetSums s v`. -/
theorem exists_convex_inter_addSubgroup_eq_subsetSums_iff (s : Finset ι) (v : ι → E) :
    (∃ (P : Set E) (L : AddSubgroup E), Convex ℝ P ∧ subsetSums s v = P ∩ (L : Set E)) ↔
      zonotope s v ∩ (generatorSubgroup s v : Set E) ⊆ subsetSums s v := by
  constructor
  · rintro ⟨P, L, hP, hEq⟩
    have hZ : zonotope s v ⊆ P := zonotope_subset_of_convex hP (hEq ▸ Set.inter_subset_left)
    have hG : (generatorSubgroup s v : Set E) ⊆ (L : Set E) :=
      generatorSubgroup_le_iff_subsetSums_subset.mpr (hEq ▸ Set.inter_subset_right)
    exact (Set.inter_subset_inter hZ hG).trans hEq.symm.subset
  · intro hsub
    exact ⟨zonotope s v, generatorSubgroup s v, convex_zonotope s v, Set.Subset.antisymm
      (Set.subset_inter (subsetSums_subset_zonotope s v) (subsetSums_subset_generatorSubgroup s v))
      hsub⟩

/-- **Polytope–subgroup intersection characterization**: `subsetSums s v = P ∩ L` for some convex
polytope `P ⊆ E` and additive subgroup `L ≤ E` if and only if
`zonotope s v ∩ generatorSubgroup s v ⊆ subsetSums s v`. -/
theorem exists_isPolytope_inter_addSubgroup_eq_subsetSums_iff (s : Finset ι) (v : ι → E) :
    (∃ (P : Set E) (L : AddSubgroup E), IsPolytope P ∧ subsetSums s v = P ∩ (L : Set E)) ↔
      zonotope s v ∩ (generatorSubgroup s v : Set E) ⊆ subsetSums s v := by
  constructor
  · rintro ⟨P, L, hP, hEq⟩
    exact (exists_convex_inter_addSubgroup_eq_subsetSums_iff s v).mp ⟨P, L, hP.convex, hEq⟩
  · intro hsub
    exact ⟨zonotope s v, generatorSubgroup s v, isPolytope_zonotope s v, Set.Subset.antisymm
      (Set.subset_inter (subsetSums_subset_zonotope s v) (subsetSums_subset_generatorSubgroup s v))
      hsub⟩

/-- **Polytope–discrete-subgroup intersection characterization**: when `generatorSubgroup s v`
carries the discrete subspace topology, `subsetSums s v = P ∩ L` for some convex polytope `P ⊆ E`
and discrete additive subgroup `L ≤ E` if and only if
`zonotope s v ∩ generatorSubgroup s v ⊆ subsetSums s v`. -/
theorem exists_isPolytope_inter_discrete_addSubgroup_eq_subsetSums_iff [TopologicalSpace E]
    {s : Finset ι} {v : ι → E} (hdisc : DiscreteTopology (generatorSubgroup s v)) :
    (∃ (P : Set E) (L : AddSubgroup E),
      IsPolytope P ∧ DiscreteTopology L ∧ subsetSums s v = P ∩ (L : Set E)) ↔
      zonotope s v ∩ (generatorSubgroup s v : Set E) ⊆ subsetSums s v := by
  constructor
  · rintro ⟨P, L, hP, -, hEq⟩
    exact (exists_isPolytope_inter_addSubgroup_eq_subsetSums_iff s v).mp ⟨P, L, hP, hEq⟩
  · intro hsub
    exact ⟨zonotope s v, generatorSubgroup s v, isPolytope_zonotope s v, hdisc, Set.Subset.antisymm
      (Set.subset_inter (subsetSums_subset_zonotope s v) (subsetSums_subset_generatorSubgroup s v))
      hsub⟩

/-- **Four-way polytope–lattice intersection `TFAE`**: when `generatorSubgroup s v` is discrete in
`E`, `zonotope s v ∩ generatorSubgroup s v ⊆ subsetSums s v` is equivalent to representing
`subsetSums s v` as `P ∩ L` for a convex polytope and discrete subgroup, a convex polytope and
additive subgroup, or a convex set and additive subgroup. -/
theorem tfae_subsetSums_eq_polytope_inter_lattice [TopologicalSpace E] {s : Finset ι} {v : ι → E}
    (hdisc : DiscreteTopology (generatorSubgroup s v)) :
    List.TFAE
      [zonotope s v ∩ (generatorSubgroup s v : Set E) ⊆ subsetSums s v,
        ∃ (P : Set E) (L : AddSubgroup E),
          IsPolytope P ∧ DiscreteTopology L ∧ subsetSums s v = P ∩ (L : Set E),
        ∃ (P : Set E) (L : AddSubgroup E), IsPolytope P ∧ subsetSums s v = P ∩ (L : Set E),
        ∃ (P : Set E) (L : AddSubgroup E), Convex ℝ P ∧ subsetSums s v = P ∩ (L : Set E)] := by
  tfae_have 1 → 2 := (exists_isPolytope_inter_discrete_addSubgroup_eq_subsetSums_iff hdisc).mpr
  tfae_have 2 → 3 := fun ⟨P, L, hP, _, hEq⟩ ↦ ⟨P, L, hP, hEq⟩
  tfae_have 3 → 4 := fun ⟨P, L, hP, hEq⟩ ↦ ⟨P, L, hP.convex, hEq⟩
  tfae_have 4 → 1 := (exists_convex_inter_addSubgroup_eq_subsetSums_iff s v).mp
  tfae_finish

/-- Fixed-subgroup obstruction: if `x ∈ zonotope s v ∩ L` does not belong to `subsetSums s v`, then
no convex set `P` satisfies `subsetSums s v = P ∩ L`. -/
theorem not_exists_convex_inter_eq_subsetSums_of_mem_sdiff {s : Finset ι} {v : ι → E}
    {L : AddSubgroup E} {x : E} (hxZ : x ∈ zonotope s v) (hxL : x ∈ L)
    (hxNot : x ∉ subsetSums s v) :
    ¬ ∃ P : Set E, Convex ℝ P ∧ subsetSums s v = P ∩ (L : Set E) := by
  rintro ⟨P, hP, hEq⟩
  exact hxNot (hEq ▸ ⟨zonotope_subset_of_convex hP (hEq ▸ Set.inter_subset_left) hxZ, hxL⟩)

/-- Universal subgroup obstruction: if `L ≤ generatorSubgroup s v` and `x ∈ zonotope s v ∩ L` lies
outside `subsetSums s v`, then `subsetSums s v` is not of the form `P ∩ M` for any convex set `P`
and any additive subgroup `M ≤ E`. -/
theorem not_exists_convex_inter_addSubgroup_of_mem_sdiff {s : Finset ι} {v : ι → E}
    {L : AddSubgroup E} (hL : L ≤ generatorSubgroup s v) {x : E} (hxZ : x ∈ zonotope s v)
    (hxL : x ∈ L) (hxNot : x ∉ subsetSums s v) :
    ¬ ∃ (P : Set E) (M : AddSubgroup E), Convex ℝ P ∧ subsetSums s v = P ∩ (M : Set E) :=
  fun hex ↦ hxNot ((exists_convex_inter_addSubgroup_eq_subsetSums_iff s v).mp hex ⟨hxZ, hL hxL⟩)

/-- Universal polytope–lattice obstruction: if `L ≤ generatorSubgroup s v` and
`x ∈ zonotope s v ∩ L` lies outside `subsetSums s v`, then `subsetSums s v` is not of the form
`P ∩ M` for any convex polytope `P` and any discrete additive subgroup `M ≤ E`. -/
theorem not_exists_isPolytope_inter_discrete_addSubgroup_of_mem_sdiff [TopologicalSpace E]
    {s : Finset ι} {v : ι → E} {L : AddSubgroup E} (hL : L ≤ generatorSubgroup s v) {x : E}
    (hxZ : x ∈ zonotope s v) (hxL : x ∈ L) (hxNot : x ∉ subsetSums s v) :
    ¬ ∃ (P : Set E) (M : AddSubgroup E),
      IsPolytope P ∧ DiscreteTopology M ∧ subsetSums s v = P ∩ (M : Set E) := by
  rintro ⟨P, M, hP, -, hEq⟩
  exact not_exists_convex_inter_addSubgroup_of_mem_sdiff hL hxZ hxL hxNot ⟨P, M, hP.convex, hEq⟩

end PolytopeLatticeIntersection

/-! ### Concrete positive and negative witnesses -/

/-- Positive witness on `Fin 2 → ℝ`: for the standard basis family on `Finset.univ`, every point in
`zonotope Finset.univ v ∩ generatorSubgroup Finset.univ v` is a zero–one subset sum. -/
theorem zonotope_inter_generatorSubgroup_subset_subsetSums_fin_two :
    zonotope Finset.univ (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) ∩
      (generatorSubgroup Finset.univ
        (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) : Set (Fin 2 → ℝ)) ⊆
      subsetSums Finset.univ (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) := by
  set e : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then (1 : ℝ) else 0
  let intLat : AddSubgroup (Fin 2 → ℝ) :=
    { carrier := {x | ∀ j : Fin 2, ∃ k : ℤ, x j = k}
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      add_mem' := by
        intro x y hx hy j; obtain ⟨kx, hkx⟩ := hx j; obtain ⟨ky, hky⟩ := hy j
        exact ⟨kx + ky, by simp [hkx, hky]⟩
      neg_mem' := by intro x hx j; obtain ⟨kx, hkx⟩ := hx j; exact ⟨-kx, by simp [hkx]⟩ }
  have hgen_le : generatorSubgroup Finset.univ e ≤ intLat := by
    rw [generatorSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨i, -, rfl⟩ j
    by_cases hij : i = j <;> [exact ⟨1, by simp [e, hij]⟩; exact ⟨0, by simp [e, hij]⟩]
  rintro x ⟨⟨c, hc, rfl⟩, hxG⟩
  have hce : ∀ j : Fin 2, (∑ i : Fin 2, c i • e i) j = c j := fun j ↦ by
    rw [Finset.sum_apply, Fin.sum_univ_two]; fin_cases j <;> simp [e]
  have hint : ∀ j : Fin 2, ∃ k : ℤ, (∑ i : Fin 2, c i • e i) j = k := hgen_le hxG
  have hc01 : ∀ j : Fin 2, c j = 0 ∨ c j = 1 := fun j ↦ by
    obtain ⟨k, hk⟩ := hint j; rw [hce j] at hk
    obtain ⟨hc0, hc1⟩ := hc j (Finset.mem_univ j); rw [hk] at hc0 hc1
    have hk0 : 0 ≤ k := by exact_mod_cast hc0
    have hk1 : k ≤ 1 := by exact_mod_cast hc1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (by simpa using hk)
  refine ⟨Finset.univ.filter fun i : Fin 2 ↦ c i = 1, Finset.filter_subset _ _, ?_⟩
  ext j
  rw [hce j, Finset.sum_apply, Finset.sum_filter]
  rcases hc01 j with hj0 | hj1
  · rw [hj0, Finset.sum_eq_zero]; intro i _
    by_cases hij : i = j
    · subst hij; simp [hj0]
    · simp [e, hij]
  · rw [hj1, Fin.sum_univ_two]
    by_cases hj : j = 0
    · subst hj; simp [e, hj1]
    · have hj' : j = 1 := by omega
      subst hj'; simp [e, hj1]

/-- Negative witness on `ℝ`: there exists a two-element generator family in `ℝ` whose zonotope
intersects its generator subgroup outside `subsetSums`, and hence whose zero–one subset sums do not
equal `P ∩ M` for any convex set `P ⊆ ℝ` and any additive subgroup `M ≤ ℝ`. -/
theorem exists_not_zonotope_inter_generatorSubgroup_subset_subsetSums_real :
    ∃ v : Fin 2 → ℝ,
      ¬ (zonotope Finset.univ v ∩ (generatorSubgroup Finset.univ v : Set ℝ) ⊆
          subsetSums Finset.univ v) ∧
        ¬ ∃ (P : Set ℝ) (M : AddSubgroup ℝ),
            Convex ℝ P ∧ subsetSums Finset.univ v = P ∩ (M : Set ℝ) := by
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  have h2Z : (2 : ℝ) ∈ zonotope Finset.univ v := by
    refine ⟨fun i ↦ if i = 0 then 1 else 1 / 3, fun i _ ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num [v]
  have h2G : (2 : ℝ) ∈ generatorSubgroup Finset.univ v := by
    have h1 : (1 : ℝ) ∈ generatorSubgroup Finset.univ v := by
      simpa [v] using apply_mem_generatorSubgroup (v := v) (Finset.mem_univ (0 : Fin 2))
    simpa [one_add_one_eq_two] using add_mem h1 h1
  have h2Not : (2 : ℝ) ∉ subsetSums Finset.univ v := by
    rintro ⟨t, -, ht⟩
    have hsub : t = Finset.univ.filter (fun i : Fin 2 ↦ i ∈ t) := by ext i; simp
    rw [hsub, Finset.sum_filter, Fin.sum_univ_two] at ht
    by_cases h0 : (0 : Fin 2) ∈ t <;> by_cases h1 : (1 : Fin 2) ∈ t <;> norm_num [v, h0, h1] at ht
  exact ⟨v, fun hsub ↦ h2Not (hsub ⟨h2Z, h2G⟩),
    not_exists_convex_inter_addSubgroup_of_mem_sdiff le_rfl h2Z h2G h2Not⟩

end Convex
