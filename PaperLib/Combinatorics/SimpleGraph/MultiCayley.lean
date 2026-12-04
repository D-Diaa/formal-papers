module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Order.Group.Action.End

/-!
# m-Cayley Graphs, Bi-Cayley Graphs, and Semiregular Automorphism Actions

This module develops the foundational theory of $m$-Cayley graphs, bi-Cayley graphs, and
left-multiplication Cayley graphs over arbitrary groups `H` and index types `ι`:

* **Constructions and adjacency APIs** (`SimpleGraph.multiCayley`, `SimpleGraph.biCayley`,
  `SimpleGraph.leftMulCayley`): $m$-Cayley graphs on `H × ι` with fiber-indexed connection sets
  `T : ι → ι → Set H`, bi-Cayley graphs on `H × Fin 2`, and left-multiplication Cayley graphs on
  `H`, together with decidable adjacency, symmetry-reduced adjacency and neighbor-set
  characterizations, abelian identity (`SimpleGraph.leftMulCayley_eq_mulCayley`), functoriality
  (`SimpleGraph.multiCayleyIsoOfMulEquiv`), and canonical isomorphisms
  (`SimpleGraph.leftMulCayleyIsoMulCayley`, `SimpleGraph.leftMulCayleyIsoMulCayleySymm`,
  `SimpleGraph.multiCayleyInduceFiberIso`, `SimpleGraph.multiCayleyInduceFiberIsoMulCayley`)
  identifying left-multiplication Cayley graphs and induced fibers with Mathlib's
  `SimpleGraph.mulCayley`.
* **Group-theoretic $m$-Cayley property** (`SimpleGraph.IsMultiCayley`): existence of a
  semiregular subgroup `K ≤ (G ≃g G)` isomorphic to `H` having `m` vertex orbits, invariance
  under graph isomorphism (`SimpleGraph.Iso.isMultiCayley_iff`,
  `SimpleGraph.isVertexTransitive_iff_of_iso`) and group isomorphism
  (`SimpleGraph.isMultiCayley_iff_of_mulEquiv`), and vertex-transitivity of $1$-Cayley graphs
  (`SimpleGraph.isVertexTransitive_of_isMultiCayley_one`).
* **Right-multiplication automorphism bridge and converse realization**
  (`SimpleGraph.multiCayleyRightMulHom`, `SimpleGraph.multiCayley_isMultiCayley`,
  `SimpleGraph.IsMultiCayley.exists_iso_multiCayley`): the canonical group homomorphism
  `H →* (multiCayley T ≃g multiCayley T)` acting by `(h, i) ↦ (h * x⁻¹, i)`, its injectivity on
  nonempty `ι`, semiregularity of its range, orbit-space identification with `ι`, specializations
  to bi-Cayley, Cayley, and left-multiplication Cayley graphs
  (`SimpleGraph.biCayley_isMultiCayley`, `SimpleGraph.mulCayley_isMultiCayley`,
  `SimpleGraph.leftMulCayley_isMultiCayley`, `SimpleGraph.isVertexTransitive_leftMulCayley`,
  `SimpleGraph.isVertexTransitive_mulCayley`, `SimpleGraph.isMultiCayley_of_iso_multiCayley`), and
  the converse orbit-representative theorem realizing every $m$-Cayley graph of `H` as
  `multiCayley T` for symmetric irreflexive `T : Fin m → Fin m → Set H`.
* **Nontrivial witnesses**: `cycleGraph 4` as a $1$-Cayley graph of
  `Multiplicative (ZMod 4)`, non-$1$-Cayleyness of `pathGraph 3`, `pathGraph 4` as a connected
  non-vertex-transitive bi-Cayley graph over `Multiplicative (ZMod 2)`
  (`SimpleGraph.biCayleyZmodTwoIsoPathGraphFour`,
  `SimpleGraph.isMultiCayley_pathGraph_four_zmod_two`), and the $6$-vertex $3$-sunlet over
  `Multiplicative (ZMod 3)` (`SimpleGraph.biCayley_not_isVertexTransitive_witness`).

## Main declarations

* `SimpleGraph.multiCayley`, `SimpleGraph.multiCayley_def`, `SimpleGraph.multiCayley_adj`,
  `SimpleGraph.multiCayley_adj_of_symm`, `SimpleGraph.multiCayley_adj_iff_exists`,
  `SimpleGraph.neighborSet_multiCayley_of_symm`, `SimpleGraph.multiCayleyIsoOfMulEquiv`:
  $m$-Cayley graphs, adjacency/neighborhood characterizations, and functoriality.
* `SimpleGraph.biCayley`, `SimpleGraph.biCayley_def`, `SimpleGraph.biCayley_adj`,
  `SimpleGraph.biCayley_adj_zero_zero`, `SimpleGraph.biCayley_adj_one_one`,
  `SimpleGraph.biCayley_adj_zero_one`, `SimpleGraph.biCayley_adj_one_zero`: bi-Cayley graphs and
  fiberwise adjacency characterizations.
* `SimpleGraph.leftMulCayley`, `SimpleGraph.leftMulCayley_def`, `SimpleGraph.leftMulCayley_adj`,
  `SimpleGraph.leftMulCayley_adj_of_symm`, `SimpleGraph.leftMulCayley_eq_mulCayley`,
  `SimpleGraph.leftMulCayleyIsoMulCayley`, `SimpleGraph.leftMulCayleyIsoMulCayleySymm`,
  `SimpleGraph.multiCayleyInduceFiberIso`, `SimpleGraph.multiCayleyInduceFiberIsoMulCayley`:
  left-multiplication Cayley graphs, Mathlib `mulCayley` bridges, and induced-fiber
  identifications.
* `SimpleGraph.IsMultiCayley`, `SimpleGraph.isMultiCayley_def`, `SimpleGraph.isMultiCayley_iff`,
  `SimpleGraph.Iso.isMultiCayley_iff`, `SimpleGraph.isMultiCayley_iff_of_mulEquiv`,
  `SimpleGraph.isVertexTransitive_iff_of_iso`,
  `SimpleGraph.isVertexTransitive_of_isMultiCayley_one`:
  abstract $m$-Cayley graphs via semiregular automorphism subgroups.
* `SimpleGraph.multiCayleyRightMulHom`, `SimpleGraph.multiCayleyRightMulHom_injective`,
  `SimpleGraph.isSemiregular_range_multiCayleyRightMulHom`,
  `SimpleGraph.multiCayleyOrbitQuotientEquiv`, `SimpleGraph.multiCayley_isMultiCayley`,
  `SimpleGraph.biCayley_isMultiCayley`, `SimpleGraph.mulCayley_isMultiCayley`,
  `SimpleGraph.leftMulCayley_isMultiCayley`, `SimpleGraph.isVertexTransitive_leftMulCayley`,
  `SimpleGraph.isVertexTransitive_mulCayley`, `SimpleGraph.isMultiCayley_of_iso_multiCayley`,
  `SimpleGraph.IsMultiCayley.exists_iso_multiCayley`:
  both directions of the bridge between combinatorial $m$-Cayley graphs and semiregular
  automorphism actions.
* `SimpleGraph.isMultiCayley_cycleGraph_four_zmod_four`,
  `SimpleGraph.not_isMultiCayley_pathGraph_three_one`,
  `SimpleGraph.biCayleyZmodTwoIsoPathGraphFour`,
  `SimpleGraph.isMultiCayley_pathGraph_four_zmod_two`,
  `SimpleGraph.biCayley_not_isVertexTransitive_witness`: concrete nontrivial positive and negative
  witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Combinatorial m-Cayley, Bi-Cayley, and Left-Multiplication Cayley Graphs -/

section MultiCayleyDef

variable {H : Type*} [Group H] {ι : Type*}

/-- The combinatorial $m$-Cayley graph over a group `H` and index type `ι` with connection-set
family `T : ι → ι → Set H`: distinct vertices `(h, i)` and `(g, j)` are adjacent when
`g * h⁻¹ ∈ T i j` or `h * g⁻¹ ∈ T j i`. -/
def multiCayley (T : ι → ι → Set H) : SimpleGraph (H × ι) where
  Adj u v := u ≠ v ∧ (v.1 * u.1⁻¹ ∈ T u.2 v.2 ∨ u.1 * v.1⁻¹ ∈ T v.2 u.2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `SimpleGraph.multiCayley`. -/
theorem multiCayley_def (T : ι → ι → Set H) (u v : H × ι) :
    (multiCayley T).Adj u v =
      (u ≠ v ∧ (v.1 * u.1⁻¹ ∈ T u.2 v.2 ∨ u.1 * v.1⁻¹ ∈ T v.2 u.2)) := rfl

/-- Logical characterization of adjacency in `SimpleGraph.multiCayley`. -/
@[simp, grind =]
theorem multiCayley_adj (T : ι → ι → Set H) (u v : H × ι) :
    (multiCayley T).Adj u v ↔
      u ≠ v ∧ (v.1 * u.1⁻¹ ∈ T u.2 v.2 ∨ u.1 * v.1⁻¹ ∈ T v.2 u.2) := Iff.rfl

/-- Decidable adjacency on `SimpleGraph.multiCayley` when equality and membership in each `T i j`
are decidable. -/
instance instDecidableRelMultiCayleyAdj (T : ι → ι → Set H) [DecidableEq H] [DecidableEq ι]
    [∀ i j, DecidablePred (· ∈ T i j)] :
    DecidableRel (multiCayley T).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (v.1 * u.1⁻¹ ∈ T u.2 v.2 ∨ u.1 * v.1⁻¹ ∈ T v.2 u.2))
    (multiCayley_adj T u v).symm

/-- Simplified adjacency criterion for `SimpleGraph.multiCayley` when `T` is symmetric
(`(T i j)⁻¹ = T j i`) and irreflexive (`1 ∉ T i i`). -/
theorem multiCayley_adj_of_symm {T : ι → ι → Set H}
    (hsymm : ∀ i j, (T i j)⁻¹ = T j i) (hirr : ∀ i, (1 : H) ∉ T i i)
    (h g : H) (i j : ι) :
    (multiCayley T).Adj (h, i) (g, j) ↔ g * h⁻¹ ∈ T i j := by
  rw [multiCayley_adj]
  constructor
  · rintro ⟨_, hmem | hmem⟩
    · exact hmem
    · rw [← hsymm i j, Set.mem_inv, mul_inv_rev, inv_inv] at hmem
      exact hmem
  · intro hmem
    refine ⟨?_, Or.inl hmem⟩
    rintro hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [mul_inv_cancel] at hmem
    exact hirr i hmem

/-- Existential adjacency characterization for `SimpleGraph.multiCayley` under symmetry and
irreflexivity of `T`. -/
theorem multiCayley_adj_iff_exists {T : ι → ι → Set H}
    (hsymm : ∀ i j, (T i j)⁻¹ = T j i) (hirr : ∀ i, (1 : H) ∉ T i i)
    (h g : H) (i j : ι) :
    (multiCayley T).Adj (h, i) (g, j) ↔ ∃ t ∈ T i j, g = t * h := by
  rw [multiCayley_adj_of_symm hsymm hirr]
  refine ⟨fun hmem ↦ ⟨g * h⁻¹, hmem, by simp⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  simpa using ht

/-- Neighborhood decomposition of `(h, i)` in `SimpleGraph.multiCayley` under symmetry and
irreflexivity of `T`. -/
theorem neighborSet_multiCayley_of_symm {T : ι → ι → Set H}
    (hsymm : ∀ i j, (T i j)⁻¹ = T j i) (hirr : ∀ i, (1 : H) ∉ T i i)
    (h : H) (i : ι) :
    (multiCayley T).neighborSet (h, i) = ⋃ j : ι, (fun t ↦ (t * h, j)) '' T i j := by
  ext ⟨g, j⟩
  simp only [mem_neighborSet, multiCayley_adj_iff_exists hsymm hirr, Set.mem_iUnion,
    Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨j, t, ht, rfl, rfl⟩
  · rintro ⟨j', t, ht, hg, rfl⟩
    exact ⟨t, ht, hg.symm⟩

/-- Bi-Cayley graph over `H` determined by intra-fiber sets `T₁₁`, `T₂₂` and cross-fiber set
`T₁₂`, defined via `SimpleGraph.multiCayley` on `H × Fin 2`. -/
def biCayley (T₁₁ T₂₂ T₁₂ : Set H) : SimpleGraph (H × Fin 2) :=
  multiCayley fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then T₁₁ else T₁₂)
    else (if j = 0 then T₁₂⁻¹ else T₂₂)

/-- Definitional characterization of `SimpleGraph.biCayley` in terms of
`SimpleGraph.multiCayley`. -/
theorem biCayley_def (T₁₁ T₂₂ T₁₂ : Set H) :
    biCayley T₁₁ T₂₂ T₁₂ =
      multiCayley fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then T₁₁ else T₁₂)
        else (if j = 0 then T₁₂⁻¹ else T₂₂) := rfl

/-- General logical characterization of adjacency in `SimpleGraph.biCayley`. -/
@[grind =]
theorem biCayley_adj (T₁₁ T₂₂ T₁₂ : Set H) (u v : H × Fin 2) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj u v ↔
      u ≠ v ∧
        (v.1 * u.1⁻¹ ∈ (if u.2 = 0 then (if v.2 = 0 then T₁₁ else T₁₂)
          else (if v.2 = 0 then T₁₂⁻¹ else T₂₂)) ∨
         u.1 * v.1⁻¹ ∈ (if v.2 = 0 then (if u.2 = 0 then T₁₁ else T₁₂)
          else (if u.2 = 0 then T₁₂⁻¹ else T₂₂))) := Iff.rfl

/-- Decidable adjacency on `SimpleGraph.biCayley` when equality on `H` and membership in
`T₁₁`, `T₂₂`, and `T₁₂` are decidable. -/
instance instDecidableRelBiCayleyAdj (T₁₁ T₂₂ T₁₂ : Set H) [DecidableEq H]
    [DecidablePred (· ∈ T₁₁)] [DecidablePred (· ∈ T₂₂)] [DecidablePred (· ∈ T₁₂)] :
    DecidableRel (biCayley T₁₁ T₂₂ T₁₂).Adj := fun u v ↦ by
  let hdec : ∀ i j : Fin 2,
      DecidablePred (· ∈ (if i = 0 then (if j = 0 then T₁₁ else T₁₂)
        else (if j = 0 then T₁₂⁻¹ else T₂₂))) := fun i j x ↦
    if hi : i = 0 then
      if hj : j = 0 then decidable_of_iff (x ∈ T₁₁) (by simp [hi, hj])
      else decidable_of_iff (x ∈ T₁₂) (by simp [hi, hj])
    else
      if hj : j = 0 then decidable_of_iff (x⁻¹ ∈ T₁₂) (by simp [hi, hj])
      else decidable_of_iff (x ∈ T₂₂) (by simp [hi, hj])
  exact decidable_of_iff
    (u ≠ v ∧
      (v.1 * u.1⁻¹ ∈ (if u.2 = 0 then (if v.2 = 0 then T₁₁ else T₁₂)
        else (if v.2 = 0 then T₁₂⁻¹ else T₂₂)) ∨
       u.1 * v.1⁻¹ ∈ (if v.2 = 0 then (if u.2 = 0 then T₁₁ else T₁₂)
        else (if u.2 = 0 then T₁₂⁻¹ else T₂₂))))
    (biCayley_adj T₁₁ T₂₂ T₁₂ u v).symm

/-- Adjacency in `SimpleGraph.biCayley` within fiber `0`. -/
@[simp, grind =]
theorem biCayley_adj_zero_zero (T₁₁ T₂₂ T₁₂ : Set H) (h g : H) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj (h, 0) (g, 0) ↔
      h ≠ g ∧ (g * h⁻¹ ∈ T₁₁ ∨ h * g⁻¹ ∈ T₁₁) := by
  simp [biCayley_def]

/-- Adjacency in `SimpleGraph.biCayley` within fiber `1`. -/
@[simp, grind =]
theorem biCayley_adj_one_one (T₁₁ T₂₂ T₁₂ : Set H) (h g : H) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj (h, 1) (g, 1) ↔
      h ≠ g ∧ (g * h⁻¹ ∈ T₂₂ ∨ h * g⁻¹ ∈ T₂₂) := by
  simp [biCayley_def]

/-- Adjacency in `SimpleGraph.biCayley` from fiber `0` to fiber `1`. -/
@[simp, grind =]
theorem biCayley_adj_zero_one (T₁₁ T₂₂ T₁₂ : Set H) (h g : H) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj (h, 0) (g, 1) ↔ g * h⁻¹ ∈ T₁₂ := by
  simp [biCayley_def, (by decide : (0 : Fin 2) ≠ 1), or_self]

/-- Adjacency in `SimpleGraph.biCayley` from fiber `1` to fiber `0`. -/
@[simp, grind =]
theorem biCayley_adj_one_zero (T₁₁ T₂₂ T₁₂ : Set H) (h g : H) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj (h, 1) (g, 0) ↔ h * g⁻¹ ∈ T₁₂ := by
  simp [biCayley_def, (by decide : (1 : Fin 2) ≠ 0), or_self]

/-- Simplified adjacency within fiber `0` of `SimpleGraph.biCayley` when `T₁₁` is symmetric and
excludes `1`. -/
theorem biCayley_adj_zero_zero_of_symm {T₁₁ : Set H} (T₂₂ T₁₂ : Set H)
    (h11 : T₁₁⁻¹ = T₁₁) (hirr : (1 : H) ∉ T₁₁) (h g : H) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj (h, 0) (g, 0) ↔ g * h⁻¹ ∈ T₁₁ := by
  rw [biCayley_adj_zero_zero]
  refine ⟨?_, fun hm ↦ ⟨fun hEq ↦ hirr (by subst hEq; simpa using hm), Or.inl hm⟩⟩
  rintro ⟨_, hm | hm⟩
  · exact hm
  · rwa [← h11, Set.mem_inv, mul_inv_rev, inv_inv] at hm

/-- Simplified adjacency within fiber `1` of `SimpleGraph.biCayley` when `T₂₂` is symmetric and
excludes `1`. -/
theorem biCayley_adj_one_one_of_symm (T₁₁ : Set H) {T₂₂ : Set H} (T₁₂ : Set H)
    (h22 : T₂₂⁻¹ = T₂₂) (hirr : (1 : H) ∉ T₂₂) (h g : H) :
    (biCayley T₁₁ T₂₂ T₁₂).Adj (h, 1) (g, 1) ↔ g * h⁻¹ ∈ T₂₂ := by
  rw [biCayley_adj_one_one]
  refine ⟨?_, fun hm ↦ ⟨fun hEq ↦ hirr (by subst hEq; simpa using hm), Or.inl hm⟩⟩
  rintro ⟨_, hm | hm⟩
  · exact hm
  · rwa [← h22, Set.mem_inv, mul_inv_rev, inv_inv] at hm

/-- Left-multiplication Cayley graph over a group `H` with connection set `S : Set H`: distinct
vertices `u` and `v` are adjacent when `v * u⁻¹ ∈ S` or `u * v⁻¹ ∈ S`. -/
def leftMulCayley (S : Set H) : SimpleGraph H where
  Adj u v := u ≠ v ∧ (v * u⁻¹ ∈ S ∨ u * v⁻¹ ∈ S)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `SimpleGraph.leftMulCayley`. -/
theorem leftMulCayley_def (S : Set H) (u v : H) :
    (leftMulCayley S).Adj u v = (u ≠ v ∧ (v * u⁻¹ ∈ S ∨ u * v⁻¹ ∈ S)) := rfl

/-- Logical characterization of adjacency in `SimpleGraph.leftMulCayley`. -/
@[simp, grind =]
theorem leftMulCayley_adj (S : Set H) (u v : H) :
    (leftMulCayley S).Adj u v ↔ u ≠ v ∧ (v * u⁻¹ ∈ S ∨ u * v⁻¹ ∈ S) := Iff.rfl

/-- Decidable adjacency on `SimpleGraph.leftMulCayley` when equality and membership in `S` are
decidable. -/
instance instDecidableRelLeftMulCayleyAdj (S : Set H) [DecidableEq H]
    [DecidablePred (· ∈ S)] :
    DecidableRel (leftMulCayley S).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (v * u⁻¹ ∈ S ∨ u * v⁻¹ ∈ S)) (leftMulCayley_adj S u v).symm

/-- Simplified adjacency criterion for `SimpleGraph.leftMulCayley` when `S⁻¹ = S` and `1 ∉ S`. -/
theorem leftMulCayley_adj_of_symm {S : Set H} (hS : S⁻¹ = S) (hirr : (1 : H) ∉ S)
    (u v : H) :
    (leftMulCayley S).Adj u v ↔ v * u⁻¹ ∈ S := by
  rw [leftMulCayley_adj]
  refine ⟨?_, fun hm ↦ ⟨fun hEq ↦ hirr (by subst hEq; simpa using hm), Or.inl hm⟩⟩
  rintro ⟨_, hm | hm⟩
  · exact hm
  · rwa [← hS, Set.mem_inv, mul_inv_rev, inv_inv] at hm

/-- Canonical isomorphism `leftMulCayley S ≃g mulCayley S⁻¹` given by group inversion `g ↦ g⁻¹`.
-/
def leftMulCayleyIsoMulCayley (S : Set H) : leftMulCayley S ≃g mulCayley S⁻¹ where
  toEquiv := Equiv.inv H
  map_rel_iff' {u v} := by
    change (mulCayley S⁻¹).Adj u⁻¹ v⁻¹ ↔ (leftMulCayley S).Adj u v
    simp [mulCayley_adj, or_comm]

/-- Forward evaluation of `SimpleGraph.leftMulCayleyIsoMulCayley`. -/
@[simp, grind =]
theorem leftMulCayleyIsoMulCayley_apply (S : Set H) (g : H) :
    leftMulCayleyIsoMulCayley S g = g⁻¹ := rfl

/-- Inverse evaluation of `SimpleGraph.leftMulCayleyIsoMulCayley`. -/
@[simp, grind =]
theorem leftMulCayleyIsoMulCayley_symm_apply (S : Set H) (g : H) :
    (leftMulCayleyIsoMulCayley S).symm g = g⁻¹ := rfl

/-- Canonical isomorphism `leftMulCayley S ≃g mulCayley S` when `S⁻¹ = S`, given by `g ↦ g⁻¹`.
-/
def leftMulCayleyIsoMulCayleySymm {S : Set H} (hS : S⁻¹ = S) :
    leftMulCayley S ≃g mulCayley S where
  toEquiv := Equiv.inv H
  map_rel_iff' {u v} := by
    change (mulCayley S).Adj u⁻¹ v⁻¹ ↔ (leftMulCayley S).Adj u v
    rw [← hS]
    simp [mulCayley_adj, or_comm]

/-- Forward evaluation of `SimpleGraph.leftMulCayleyIsoMulCayleySymm`. -/
@[simp, grind =]
theorem leftMulCayleyIsoMulCayleySymm_apply {S : Set H} (hS : S⁻¹ = S) (g : H) :
    leftMulCayleyIsoMulCayleySymm hS g = g⁻¹ := rfl

/-- Inverse evaluation of `SimpleGraph.leftMulCayleyIsoMulCayleySymm`. -/
@[simp, grind =]
theorem leftMulCayleyIsoMulCayleySymm_symm_apply {S : Set H} (hS : S⁻¹ = S) (g : H) :
    (leftMulCayleyIsoMulCayleySymm hS).symm g = g⁻¹ := rfl

/-- Canonical isomorphism between `leftMulCayley S` and the `Unit`-indexed $1$-Cayley graph
`multiCayley (fun _ _ : Unit ↦ S)`. -/
def leftMulCayleyIsoMultiCayley (S : Set H) :
    leftMulCayley S ≃g multiCayley (fun _ _ : Unit ↦ S) where
  toFun h := (h, ())
  invFun p := p.1
  left_inv _ := rfl
  right_inv | (_, ()) => rfl
  map_rel_iff' {u v} := by simp

/-- Forward evaluation of `SimpleGraph.leftMulCayleyIsoMultiCayley`. -/
@[simp, grind =]
theorem leftMulCayleyIsoMultiCayley_apply (S : Set H) (h : H) :
    leftMulCayleyIsoMultiCayley S h = (h, ()) := rfl

/-- Inverse evaluation of `SimpleGraph.leftMulCayleyIsoMultiCayley`. -/
@[simp, grind =]
theorem leftMulCayleyIsoMultiCayley_symm_apply (S : Set H) (p : H × Unit) :
    (leftMulCayleyIsoMultiCayley S).symm p = p.1 := rfl

/-- Each fiber `{v : H × ι | v.2 = i}` of `multiCayley T` induces a subgraph isomorphic to
`leftMulCayley (T i i)`. -/
def multiCayleyInduceFiberIso (T : ι → ι → Set H) (i : ι) :
    (multiCayley T).induce {v : H × ι | v.2 = i} ≃g leftMulCayley (T i i) where
  toEquiv :=
    { toFun := fun v ↦ v.1.1
      invFun := fun h ↦ ⟨(h, i), rfl⟩
      left_inv := fun ⟨⟨h, j⟩, hj⟩ ↦ by
        change j = i at hj
        subst hj
        rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    rcases u with ⟨⟨h, iu⟩, hiu⟩
    rcases v with ⟨⟨g, jv⟩, hjv⟩
    change iu = i at hiu
    change jv = i at hjv
    subst hiu hjv
    simp

/-- Forward evaluation of `SimpleGraph.multiCayleyInduceFiberIso`. -/
@[simp, grind =]
theorem multiCayleyInduceFiberIso_apply (T : ι → ι → Set H) (i : ι)
    (v : {v : H × ι | v.2 = i}) :
    multiCayleyInduceFiberIso T i v = v.1.1 := rfl

/-- Inverse evaluation of `SimpleGraph.multiCayleyInduceFiberIso`. -/
@[simp, grind =]
theorem multiCayleyInduceFiberIso_symm_apply (T : ι → ι → Set H) (i : ι) (h : H) :
    (multiCayleyInduceFiberIso T i).symm h = ⟨(h, i), rfl⟩ := rfl

/-- Each fiber `{v : H × ι | v.2 = i}` of `multiCayley T` induces a subgraph isomorphic to
Mathlib's Cayley graph `mulCayley (T i i)`. -/
def multiCayleyInduceFiberIsoMulCayley (T : ι → ι → Set H) (i : ι) :
    (multiCayley T).induce {v : H × ι | v.2 = i} ≃g mulCayley (T i i) where
  toEquiv :=
    { toFun := fun v ↦ v.1.1⁻¹
      invFun := fun h ↦ ⟨(h⁻¹, i), rfl⟩
      left_inv := fun ⟨⟨h, j⟩, hj⟩ ↦ by
        change j = i at hj
        subst hj
        simp
      right_inv := fun h ↦ inv_inv h }
  map_rel_iff' {u v} := by
    rcases u with ⟨⟨h, iu⟩, hiu⟩
    rcases v with ⟨⟨g, jv⟩, hjv⟩
    change iu = i at hiu
    change jv = i at hjv
    subst hiu hjv
    simp [mulCayley_adj, or_comm]

/-- Forward evaluation of `SimpleGraph.multiCayleyInduceFiberIsoMulCayley`. -/
@[simp, grind =]
theorem multiCayleyInduceFiberIsoMulCayley_apply (T : ι → ι → Set H) (i : ι)
    (v : {v : H × ι | v.2 = i}) :
    multiCayleyInduceFiberIsoMulCayley T i v = v.1.1⁻¹ := rfl

/-- Inverse evaluation of `SimpleGraph.multiCayleyInduceFiberIsoMulCayley`. -/
@[simp, grind =]
theorem multiCayleyInduceFiberIsoMulCayley_symm_apply (T : ι → ι → Set H) (i : ι) (h : H) :
    (multiCayleyInduceFiberIsoMulCayley T i).symm h = ⟨(h⁻¹, i), rfl⟩ := rfl

end MultiCayleyDef

/-- Over an abelian group `H`, `SimpleGraph.leftMulCayley S` coincides identically with
`SimpleGraph.mulCayley S`. -/
theorem leftMulCayley_eq_mulCayley {H : Type*} [CommGroup H] (S : Set H) :
    leftMulCayley S = mulCayley S := by
  ext u v
  simp [leftMulCayley_adj, mulCayley_adj, mul_comm]

/-- Functoriality of `SimpleGraph.multiCayley`: a group isomorphism `f : H ≃* H'` and index
equivalence `π : ι ≃ ι'` induce a graph isomorphism `(h, i) ↦ (f h, π i)` onto the transported
connection-set family. -/
def multiCayleyIsoOfMulEquiv {H H' : Type*} [Group H] [Group H'] {ι ι' : Type*}
    (f : H ≃* H') (π : ι ≃ ι') (T : ι → ι → Set H) :
    multiCayley T ≃g multiCayley (fun i' j' ↦ f '' T (π.symm i') (π.symm j')) where
  toEquiv := Equiv.prodCongr f.toEquiv π
  map_rel_iff' {u v} := by
    rcases u with ⟨h, i⟩
    rcases v with ⟨g, j⟩
    change (multiCayley _).Adj (f h, π i) (f g, π j) ↔ (multiCayley T).Adj (h, i) (g, j)
    have himg : ∀ (x : H) (A : Set H), f x ∈ f '' A ↔ x ∈ A := fun x A ↦
      ⟨fun ⟨y, hy, hfy⟩ ↦ f.injective hfy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    simp [multiCayley_adj, f.injective.eq_iff, π.injective.eq_iff, ← map_inv, ← map_mul, himg]

/-- Forward evaluation of `SimpleGraph.multiCayleyIsoOfMulEquiv`. -/
@[simp, grind =]
theorem multiCayleyIsoOfMulEquiv_apply {H H' : Type*} [Group H] [Group H'] {ι ι' : Type*}
    (f : H ≃* H') (π : ι ≃ ι') (T : ι → ι → Set H) (p : H × ι) :
    multiCayleyIsoOfMulEquiv f π T p = (f p.1, π p.2) := rfl

/-- Inverse evaluation of `SimpleGraph.multiCayleyIsoOfMulEquiv`. -/
@[simp, grind =]
theorem multiCayleyIsoOfMulEquiv_symm_apply {H H' : Type*} [Group H] [Group H'] {ι ι' : Type*}
    (f : H ≃* H') (π : ι ≃ ι') (T : ι → ι → Set H) (q : H' × ι') :
    (multiCayleyIsoOfMulEquiv f π T).symm q = (f.symm q.1, π.symm q.2) := rfl

/-! ### 2. Abstract m-Cayley Graphs via Semiregular Automorphism Subgroups -/

section IsMultiCayley

/-- A simple graph `G` on `V` is an *$m$-Cayley graph* of a group `H` if `G ≃g G` admits a
subgroup `K` isomorphic to `H` acting semiregularly on `V` with a finite orbit space of exact
cardinality `m`. -/
def IsMultiCayley {V : Type*} (G : SimpleGraph V) (H : Type*) [Group H] (m : ℕ) : Prop :=
  ∃ K : Subgroup (G ≃g G),
    Nonempty (K ≃* H) ∧ MulAction.IsSemiregular K V ∧
      Finite (MulAction.orbitRel.Quotient K V) ∧
      Nat.card (MulAction.orbitRel.Quotient K V) = m

/-- Definitional equality for `SimpleGraph.IsMultiCayley`. -/
theorem isMultiCayley_def {V : Type*} (G : SimpleGraph V) (H : Type*) [Group H] (m : ℕ) :
    G.IsMultiCayley H m =
      (∃ K : Subgroup (G ≃g G),
        Nonempty (K ≃* H) ∧ MulAction.IsSemiregular K V ∧
          Finite (MulAction.orbitRel.Quotient K V) ∧
          Nat.card (MulAction.orbitRel.Quotient K V) = m) := rfl

/-- Logical characterization of `SimpleGraph.IsMultiCayley`. -/
@[grind =]
theorem isMultiCayley_iff {V : Type*} {G : SimpleGraph V} {H : Type*} [Group H] {m : ℕ} :
    G.IsMultiCayley H m ↔
      ∃ K : Subgroup (G ≃g G),
        Nonempty (K ≃* H) ∧ MulAction.IsSemiregular K V ∧
          Finite (MulAction.orbitRel.Quotient K V) ∧
          Nat.card (MulAction.orbitRel.Quotient K V) = m := Iff.rfl

private def autConjMulEquiv {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : (G ≃g G) ≃* (G' ≃g G') where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := RelIso.ext fun v ↦ by simp
  right_inv ψ := RelIso.ext fun w ↦ by simp
  map_mul' φ₁ φ₂ := RelIso.ext fun w ↦ by simp [RelIso.mul_apply]

private lemma isMultiCayley_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {H : Type*} [Group H] {m : ℕ} (hG : G.IsMultiCayley H m) :
    G'.IsMultiCayley H m := by
  obtain ⟨K, ⟨eKH⟩, hsemi, hfin, hcard⟩ := hG
  let c := autConjMulEquiv e
  let K' : Subgroup (G' ≃g G') := K.map c.toMonoidHom
  refine ⟨K', ⟨(K.equivMapOfInjective c.toMonoidHom c.injective).symm.trans eKH⟩, ?_, ?_⟩
  · rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq] at hsemi ⊢
    rintro ⟨ψ, φ, hφ, rfl⟩ w hfix
    have hfixV : (⟨φ, hφ⟩ : K) • e.symm w = e.symm w := by
      change φ (e.symm w) = e.symm w
      exact e.injective (by simpa [c, autConjMulEquiv] using hfix)
    have h1 : (⟨φ, hφ⟩ : K) = 1 := hsemi ⟨φ, hφ⟩ (e.symm w) hfixV
    have hφ1 : φ = 1 := congrArg Subtype.val h1
    exact Subtype.ext (by simp [hφ1])
  · let qEquiv : MulAction.orbitRel.Quotient K V ≃ MulAction.orbitRel.Quotient K' W :=
      { toFun := Quotient.lift (fun v ↦ ⟦e v⟧) fun a b ⟨⟨φ, hφ⟩, h⟩ ↦ Quotient.sound
          ⟨⟨c φ, φ, hφ, rfl⟩, by
            change e (φ (e.symm (e b))) = e a
            simpa using congrArg e h⟩
        invFun := Quotient.lift (fun w ↦ ⟦e.symm w⟧) fun a b ⟨⟨ψ, φ, hφ, hψ⟩, h⟩ ↦
          Quotient.sound ⟨⟨φ, hφ⟩, by
            change φ (e.symm b) = e.symm a
            change ψ b = a at h
            rw [← show c φ = ψ from hψ] at h
            exact e.injective (by simpa [c, autConjMulEquiv] using h)⟩
        left_inv := Quotient.ind fun v ↦ by simp
        right_inv := Quotient.ind fun w ↦ by simp }
    refine ⟨Finite.of_equiv _ qEquiv, ?_⟩
    rw [← Nat.card_congr qEquiv]
    exact hcard

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsMultiCayley`. -/
theorem Iso.isMultiCayley_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {H : Type*} [Group H] {m : ℕ} :
    G.IsMultiCayley H m ↔ G'.IsMultiCayley H m :=
  ⟨isMultiCayley_of_iso e, isMultiCayley_of_iso e.symm⟩

/-- Group isomorphisms preserve and reflect `SimpleGraph.IsMultiCayley`. -/
theorem isMultiCayley_iff_of_mulEquiv {V : Type*} {G : SimpleGraph V} {H H' : Type*}
    [Group H] [Group H'] (e : H ≃* H') {m : ℕ} :
    G.IsMultiCayley H m ↔ G.IsMultiCayley H' m := by
  refine ⟨fun ⟨K, ⟨eKH⟩, hs, hf, hc⟩ ↦ ⟨K, ⟨eKH.trans e⟩, hs, hf, hc⟩,
    fun ⟨K, ⟨eKH'⟩, hs, hf, hc⟩ ↦ ⟨K, ⟨eKH'.trans e.symm⟩, hs, hf, hc⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsVertexTransitive`. -/
theorem isVertexTransitive_iff_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.IsVertexTransitive ↔ G'.IsVertexTransitive := by
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := h (e.symm u) (e.symm v)
    exact ⟨(e.symm.trans φ).trans e, by change e (φ (e.symm u)) = v; rw [hφ, e.apply_symm_apply]⟩
  · obtain ⟨ψ, hψ⟩ := h (e u) (e v)
    exact ⟨(e.trans ψ).trans e.symm, by change e.symm (ψ (e u)) = v; rw [hψ, e.symm_apply_apply]⟩

/-- Every $1$-Cayley graph is vertex-transitive. -/
theorem isVertexTransitive_of_isMultiCayley_one {V : Type*} {G : SimpleGraph V} {H : Type*}
    [Group H] (hG : G.IsMultiCayley H 1) : G.IsVertexTransitive := by
  obtain ⟨K, _, _, _, hcard⟩ := hG
  have hsub : Subsingleton (MulAction.orbitRel.Quotient K V) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  intro u v
  have hq : (⟦v⟧ : MulAction.orbitRel.Quotient K V) = ⟦u⟧ := Subsingleton.elim _ _
  obtain ⟨φ, hφ⟩ := Quotient.exact hq
  exact ⟨φ.1, hφ⟩

end IsMultiCayley

/-! ### 3. Right-Multiplication Automorphism Action and Bridge Theorems -/

section RightMulAction

variable {H : Type*} [Group H] {ι : Type*}

/-- Canonical group homomorphism `H →* (multiCayley T ≃g multiCayley T)` acting on vertices by
right multiplication with the inverse: `(x : H) ↦ ((h, i) ↦ (h * x⁻¹, i))`. -/
def multiCayleyRightMulHom (T : ι → ι → Set H) :
    H →* (multiCayley T ≃g multiCayley T) where
  toFun x :=
    { toFun := fun p ↦ (p.1 * x⁻¹, p.2)
      invFun := fun p ↦ (p.1 * x, p.2)
      left_inv := fun ⟨h, i⟩ ↦ by simp
      right_inv := fun ⟨h, i⟩ ↦ by simp
      map_rel_iff' := fun {u v} ↦ by
        change (multiCayley T).Adj (u.1 * x⁻¹, u.2) (v.1 * x⁻¹, v.2) ↔ (multiCayley T).Adj u v
        simp only [multiCayley_adj, ne_eq, Prod.ext_iff, mul_left_inj, mul_inv_rev, inv_inv,
          mul_assoc, inv_mul_cancel_left] }
  map_one' := RelIso.ext fun ⟨h, i⟩ ↦ by simp
  map_mul' x y := RelIso.ext fun ⟨h, i⟩ ↦ by
    change (h * (x * y)⁻¹, i) = ((h * y⁻¹) * x⁻¹, i)
    simp [mul_inv_rev, mul_assoc]

/-- Forward evaluation of `SimpleGraph.multiCayleyRightMulHom`. -/
@[simp, grind =]
theorem multiCayleyRightMulHom_apply (T : ι → ι → Set H) (x : H) (p : H × ι) :
    multiCayleyRightMulHom T x p = (p.1 * x⁻¹, p.2) := rfl

/-- Inverse evaluation of `SimpleGraph.multiCayleyRightMulHom`. -/
@[simp, grind =]
theorem multiCayleyRightMulHom_symm_apply (T : ι → ι → Set H) (x : H) (p : H × ι) :
    (multiCayleyRightMulHom T x).symm p = (p.1 * x, p.2) := rfl

/-- On any nonempty index type `ι`, `SimpleGraph.multiCayleyRightMulHom T` is injective. -/
theorem multiCayleyRightMulHom_injective [Nonempty ι] (T : ι → ι → Set H) :
    Function.Injective (multiCayleyRightMulHom T) := fun x y hxy ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := congrArg Prod.fst (DFunLike.congr_fun hxy (1, i₀))
  simp only [multiCayleyRightMulHom_apply, one_mul, inv_inj] at h
  exact h

/-- The image of `SimpleGraph.multiCayleyRightMulHom T` acts semiregularly on `H × ι`. -/
theorem isSemiregular_range_multiCayleyRightMulHom (T : ι → ι → Set H) :
    MulAction.IsSemiregular (multiCayleyRightMulHom T).range (H × ι) := by
  rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
  rintro ⟨φ, x, rfl⟩ ⟨h, i⟩ hfix
  have hf : h * x⁻¹ = h := congrArg Prod.fst hfix
  have hx1 : x = 1 := inv_eq_one.mp (mul_eq_left.mp hf)
  exact Subtype.ext (by simp [hx1])

/-- Canonical bijection between the orbit space of `(multiCayleyRightMulHom T).range` on `H × ι`
and the index type `ι`. -/
def multiCayleyOrbitQuotientEquiv (T : ι → ι → Set H) :
    MulAction.orbitRel.Quotient (multiCayleyRightMulHom T).range (H × ι) ≃ ι where
  toFun := Quotient.lift (fun p ↦ p.2) fun a b ⟨⟨_, x, rfl⟩, h⟩ ↦ by
    have hsnd := congrArg Prod.snd h
    exact hsnd.symm
  invFun i := ⟦(1, i)⟧
  left_inv := Quotient.ind fun ⟨h, i⟩ ↦ Quotient.sound
    ⟨⟨multiCayleyRightMulHom T h, h, rfl⟩, by
      change ((h * h⁻¹, i) : H × ι) = (1, i)
      simp⟩
  right_inv _ := rfl

/-- Evaluation of `SimpleGraph.multiCayleyOrbitQuotientEquiv` on a quotient class. -/
@[simp, grind =]
theorem multiCayleyOrbitQuotientEquiv_mk (T : ι → ι → Set H) (p : H × ι) :
    multiCayleyOrbitQuotientEquiv T ⟦p⟧ = p.2 := rfl

/-- Inverse evaluation of `SimpleGraph.multiCayleyOrbitQuotientEquiv`. -/
@[simp, grind =]
theorem multiCayleyOrbitQuotientEquiv_symm_apply (T : ι → ι → Set H) (i : ι) :
    (multiCayleyOrbitQuotientEquiv T).symm i = ⟦(1, i)⟧ := rfl

/-- Fundamental bridge theorem: for a finite nonempty index type `ι`, `multiCayley T` is an
`(Nat.card ι)`-Cayley graph of `H`. -/
theorem multiCayley_isMultiCayley [Finite ι] [Nonempty ι] (T : ι → ι → Set H) :
    (multiCayley T).IsMultiCayley H (Nat.card ι) := by
  let K := (multiCayleyRightMulHom T).range
  have hfinι : Fintype ι := Fintype.ofFinite ι
  have hfinQ : Fintype (MulAction.orbitRel.Quotient K (H × ι)) :=
    Fintype.ofEquiv ι (multiCayleyOrbitQuotientEquiv T).symm
  refine ⟨K, ⟨(MonoidHom.ofInjective (multiCayleyRightMulHom_injective T)).symm⟩,
    isSemiregular_range_multiCayleyRightMulHom T, @Finite.of_fintype _ hfinQ, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (multiCayleyOrbitQuotientEquiv T)

/-- Every bi-Cayley graph `biCayley T₁₁ T₂₂ T₁₂` over `H` is a $2$-Cayley graph of `H`. -/
theorem biCayley_isMultiCayley (T₁₁ T₂₂ T₁₂ : Set H) :
    (biCayley T₁₁ T₂₂ T₁₂).IsMultiCayley H 2 := by
  simpa [biCayley_def] using
    multiCayley_isMultiCayley (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then T₁₁ else T₁₂)
      else (if j = 0 then T₁₂⁻¹ else T₂₂))

/-- Every left-multiplication Cayley graph `leftMulCayley S` over `H` is a $1$-Cayley graph of
`H`. -/
theorem leftMulCayley_isMultiCayley (S : Set H) :
    (leftMulCayley S).IsMultiCayley H 1 :=
  (leftMulCayleyIsoMultiCayley S).isMultiCayley_iff.mpr <| by
    simpa using multiCayley_isMultiCayley (fun _ _ : Unit ↦ S)

/-- Every Mathlib Cayley graph `mulCayley S` over `H` is a $1$-Cayley graph of `H`. -/
theorem mulCayley_isMultiCayley (S : Set H) :
    (mulCayley S).IsMultiCayley H 1 := by
  have h := (leftMulCayleyIsoMulCayley S).isMultiCayley_iff.mp (leftMulCayley_isMultiCayley S)
  rwa [mulCayley_inv] at h

/-- Every left-multiplication Cayley graph `leftMulCayley S` over `H` is vertex-transitive. -/
theorem isVertexTransitive_leftMulCayley (S : Set H) :
    (leftMulCayley S).IsVertexTransitive :=
  isVertexTransitive_of_isMultiCayley_one (leftMulCayley_isMultiCayley S)

/-- Every Mathlib Cayley graph `mulCayley S` over `H` is vertex-transitive. -/
theorem isVertexTransitive_mulCayley (S : Set H) :
    (mulCayley S).IsVertexTransitive :=
  isVertexTransitive_of_isMultiCayley_one (mulCayley_isMultiCayley S)

end RightMulAction

/-- Any simple graph isomorphic to `multiCayley T` (for finite nonempty `ι`) is an
`(Nat.card ι)`-Cayley graph of `H`. -/
theorem isMultiCayley_of_iso_multiCayley {V : Type*} {G : SimpleGraph V} {H : Type*} [Group H]
    {ι : Type*} [Finite ι] [Nonempty ι] {T : ι → ι → Set H} (e : G ≃g multiCayley T) :
    G.IsMultiCayley H (Nat.card ι) :=
  e.isMultiCayley_iff.mpr (multiCayley_isMultiCayley T)

/-- Converse orbit-representative realization: every $m$-Cayley graph `G` of a group `H` is
isomorphic to `multiCayley T` for a symmetric, irreflexive connection-set family
`T : Fin m → Fin m → Set H`. -/
theorem IsMultiCayley.exists_iso_multiCayley {V : Type*} {G : SimpleGraph V} {H : Type*}
    [Group H] {m : ℕ} (hG : G.IsMultiCayley H m) :
    ∃ T : Fin m → Fin m → Set H,
      (∀ i, (1 : H) ∉ T i i) ∧ (∀ i j, (T i j)⁻¹ = T j i) ∧
        Nonempty (G ≃g multiCayley T) := by
  classical
  obtain ⟨K, ⟨eKH⟩, hsemi, hfin, hcard⟩ := hG
  rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq] at hsemi
  let θ : H ≃* K := eKH.symm
  let _ : Fintype (MulAction.orbitRel.Quotient K V) := @Fintype.ofFinite _ hfin
  have hcard' : Fintype.card (MulAction.orbitRel.Quotient K V) = m := by
    rwa [← Nat.card_eq_fintype_card]
  let eQ : MulAction.orbitRel.Quotient K V ≃ Fin m := Fintype.equivFinOfCardEq hcard'
  let rep : Fin m → V := fun i ↦ (eQ.symm i).out
  have hrep : ∀ i : Fin m, (⟦rep i⟧ : MulAction.orbitRel.Quotient K V) = eQ.symm i :=
    fun i ↦ Quotient.out_eq (eQ.symm i)
  let Ψ : H × Fin m → V := fun p ↦ (θ p.1⁻¹ : K) • rep p.2
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ hEq
    have horb : (⟦Ψ (h₁, i₁)⟧ : MulAction.orbitRel.Quotient K V) = ⟦Ψ (h₂, i₂)⟧ :=
      congrArg Quotient.mk'' hEq
    have hmk : ∀ (h : H) (i : Fin m),
        (⟦Ψ (h, i)⟧ : MulAction.orbitRel.Quotient K V) = eQ.symm i := fun h i ↦ by
      have hrel : MulAction.orbitRel K V (Ψ (h, i)) (rep i) := ⟨θ h⁻¹, rfl⟩
      exact (Quotient.sound hrel).trans (hrep i)
    rw [hmk, hmk] at horb
    obtain rfl : i₁ = i₂ := eQ.symm.injective horb
    have hfix : ((θ h₂⁻¹)⁻¹ * θ h₁⁻¹) • rep i₁ = rep i₁ := by
      rw [mul_smul, inv_smul_eq_iff]; exact hEq
    have h1 : (θ h₂⁻¹)⁻¹ * θ h₁⁻¹ = 1 := hsemi _ (rep i₁) hfix
    exact Prod.ext (inv_inj.mp (θ.injective (inv_mul_eq_one.mp h1).symm)) rfl
  have hΨ_surj : Function.Surjective Ψ := fun v ↦ by
    let i : Fin m := eQ ⟦v⟧
    have hv : (⟦v⟧ : MulAction.orbitRel.Quotient K V) = ⟦rep i⟧ := by
      rw [hrep i]; exact (eQ.symm_apply_apply ⟦v⟧).symm
    obtain ⟨k, hk⟩ := Quotient.exact hv
    refine ⟨((θ.symm k)⁻¹, i), ?_⟩
    change (θ ((θ.symm k)⁻¹)⁻¹ : K) • rep i = v
    rw [inv_inv, θ.apply_symm_apply]
    exact hk
  let T : Fin m → Fin m → Set H := fun i j ↦ {t : H | G.Adj ((θ t : K) • rep i) (rep j)}
  have hirr : ∀ i : Fin m, (1 : H) ∉ T i i := fun i h1 ↦ by
    change G.Adj ((θ 1 : K) • rep i) (rep i) at h1
    rw [map_one, one_smul] at h1
    exact G.loopless.irrefl (rep i) h1
  have hsymm : ∀ i j : Fin m, (T i j)⁻¹ = T j i := fun i j ↦ by
    ext x
    simp only [Set.mem_inv, T, Set.mem_ofPred_eq]
    have hsmul : ∀ (k : K) (u w : V), G.Adj (k • u) (k • w) ↔ G.Adj u w :=
      fun k u w ↦ k.1.map_adj_iff
    rw [← hsmul (θ x), ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, adj_comm]
  let iso : multiCayley T ≃g G :=
    { toEquiv := Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨h, i⟩
        rcases q with ⟨g, j⟩
        change G.Adj ((θ h⁻¹ : K) • rep i) ((θ g⁻¹ : K) • rep j) ↔
          (multiCayley T).Adj (h, i) (g, j)
        rw [multiCayley_adj_of_symm hsymm hirr]
        have hsmul : ∀ (k : K) (u w : V), G.Adj (k • u) (k • w) ↔ G.Adj u w :=
          fun k u w ↦ k.1.map_adj_iff
        rw [← hsmul (θ g), ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_inv_cancel,
          map_one, one_smul]
        rfl }
  exact ⟨T, hirr, hsymm, ⟨iso.symm⟩⟩

/-! ### 4. Concrete Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Nontrivial positive $1$-Cayley witness: `cycleGraph 4` is a $1$-Cayley graph of
`Multiplicative (ZMod 4)`. -/
theorem isMultiCayley_cycleGraph_four_zmod_four :
    (cycleGraph 4).IsMultiCayley (Multiplicative (ZMod 4)) 1 := by
  let e : cycleGraph 4 ≃g mulCayley ({Multiplicative.ofAdd (1 : ZMod 4)} :
      Set (Multiplicative (ZMod 4))) :=
    { toEquiv := Multiplicative.ofAdd
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> decide }
  exact e.isMultiCayley_iff.mpr (mulCayley_isMultiCayley _)

/-- Nontrivial negative $1$-Cayley witness: `pathGraph 3` is not a $1$-Cayley graph of any group,
since it is not vertex-transitive. -/
theorem not_isMultiCayley_pathGraph_three_one (H : Type*) [Group H] :
    ¬ (pathGraph 3).IsMultiCayley H 1 := by
  intro hmc
  have hvt : (pathGraph 3).IsVertexTransitive := isVertexTransitive_of_isMultiCayley_one hmc
  obtain ⟨φ, hφ⟩ := hvt 1 0
  have hdeg := φ.degree_eq 1
  rw [hφ] at hdeg
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  omega

/-- Graph isomorphism `pathGraph 4 ≃g biCayley {ofAdd 1} ∅ {1}` over `Multiplicative (ZMod 2)`
via `0 ↦ (1, 1)`, `1 ↦ (1, 0)`, `2 ↦ (ofAdd 1, 0)`, `3 ↦ (ofAdd 1, 1)`. -/
def biCayleyZmodTwoIsoPathGraphFour :
    pathGraph 4 ≃g
      biCayley ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) ∅ {1} where
  toFun
    | 0 => (1, 1)
    | 1 => (1, 0)
    | 2 => (Multiplicative.ofAdd 1, 0)
    | 3 => (Multiplicative.ofAdd 1, 1)
  invFun p :=
    if p.1 = 1 then (if p.2 = 1 then 0 else 1) else (if p.2 = 0 then 2 else 3)
  left_inv x := by fin_cases x <;> decide
  right_inv := fun ⟨h, i⟩ ↦ by fin_cases h <;> fin_cases i <;> decide
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- Minimal connected non-vertex-transitive bi-Cayley witness: `pathGraph 4` is a $2$-Cayley graph
of `Multiplicative (ZMod 2)`, yet is neither vertex-transitive nor $1$-Cayley over any group. -/
theorem isMultiCayley_pathGraph_four_zmod_two :
    (pathGraph 4).IsMultiCayley (Multiplicative (ZMod 2)) 2 ∧
      ¬ (pathGraph 4).IsVertexTransitive ∧
      ∀ (H : Type*) [Group H], ¬ (pathGraph 4).IsMultiCayley H 1 := by
  have hnvt : ¬ (pathGraph 4).IsVertexTransitive := fun hvt ↦ by
    obtain ⟨φ, hφ⟩ := hvt 1 0
    have hdeg := φ.degree_eq 1
    rw [hφ] at hdeg
    have h0 : (pathGraph 4).degree 0 = 1 := by decide
    have h1 : (pathGraph 4).degree 1 = 2 := by decide
    omega
  exact ⟨biCayleyZmodTwoIsoPathGraphFour.isMultiCayley_iff.mpr (biCayley_isMultiCayley _ _ _),
    hnvt, fun H _ hmc ↦ hnvt (isVertexTransitive_of_isMultiCayley_one hmc)⟩

/-- Odd-order $3$-sunlet witness: `biCayley {ofAdd 1, ofAdd 2} ∅ {1}` over
`Multiplicative (ZMod 3)` (triangle `K₃` on fiber `0`, edgeless on fiber `1`) is neither edgeless
nor complete, is a $2$-Cayley graph of `Multiplicative (ZMod 3)`, and is neither vertex-transitive
nor $1$-Cayley over any group. -/
theorem biCayley_not_isVertexTransitive_witness :
    let G := biCayley
      ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} : Set (Multiplicative (ZMod 3))) ∅ {1}
    G ≠ ⊥ ∧ G ≠ ⊤ ∧ ¬ G.IsVertexTransitive ∧ G.IsMultiCayley (Multiplicative (ZMod 3)) 2 ∧
      ∀ (H : Type*) [Group H], ¬ G.IsMultiCayley H 1 := by
  intro G
  have hnvt : ¬ G.IsVertexTransitive := fun hvt ↦ by
    obtain ⟨φ, hφ⟩ := hvt (1, 0) (1, 1)
    have h1 : G.Adj (1, 0) (1, 1) := by simp [G]
    have h2 : G.Adj (1, 0) (Multiplicative.ofAdd 1, 0) := by
      refine (biCayley_adj_zero_zero _ _ _ _ _).mpr ⟨by decide, Or.inl ?_⟩
      simp
    have h1' : G.Adj (1, 1) (φ (1, 1)) := by nth_rw 1 [← hφ]; exact φ.map_adj_iff.mpr h1
    have h2' : G.Adj (1, 1) (φ (Multiplicative.ofAdd 1, 0)) := by
      rw [← hφ]; exact φ.map_adj_iff.mpr h2
    have huniq : ∀ v : Multiplicative (ZMod 3) × Fin 2, G.Adj (1, 1) v → v = (1, 0) := by
      rintro ⟨h, i⟩ hv
      fin_cases i
      · change G.Adj (1, 1) (h, 0) at hv
        simp only [G, biCayley_adj_one_zero, one_mul, Set.mem_singleton_iff, inv_eq_one] at hv
        simp [hv]
      · simp [G] at hv
    have hinj := φ.injective ((huniq _ h1').trans (huniq _ h2').symm)
    exact (by decide : ((1, 1) : Multiplicative (ZMod 3) × Fin 2) ≠
      (Multiplicative.ofAdd 1, 0)) hinj
  refine ⟨?_, ?_, hnvt, biCayley_isMultiCayley _ _ _,
    fun H _ hmc ↦ hnvt (isVertexTransitive_of_isMultiCayley_one hmc)⟩
  · intro h
    have hadj : G.Adj (1, 0) (1, 1) := by simp [G]
    rw [h] at hadj; exact hadj
  · intro h
    have hadj : G.Adj (1, 1) (Multiplicative.ofAdd 1, 1) := by
      rw [h]; simp [(by decide : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1)]
    simp [G] at hadj

end Witnesses

end SimpleGraph
