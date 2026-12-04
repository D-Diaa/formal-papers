module

public import PaperLib.AlgebraicTopology.Cellular.CubicalSet.Defs

import Mathlib.Topology.Connected.Clopen

/-!
# Cubical Sets in Euclidean Space: Closure, Canonical Cube Sets, and Connectedness

This module develops cubical sets (`PaperLib.IsCubicalSet`) as finite unions of elementary cubes in
`EuclideanSpace ℝ ι`, proving:

1. **Boolean closure and topological regularity**: `PaperLib.isCubicalSet_empty`,
   `PaperLib.isCubicalSet_elementaryCube`, `PaperLib.IsCubicalSet.union`,
   `PaperLib.IsCubicalSet.inter`, `PaperLib.isCubicalSet_biUnion`, compactness
   (`PaperLib.IsCubicalSet.isCompact`), and closedness (`PaperLib.IsCubicalSet.isClosed`).
2. **Canonical cube collection and midpoint splitting**: `PaperLib.IsCubicalSet.cubes`
   (`Q ∈ hX.cubes ↔ (Q : Set _) ⊆ X`), `PaperLib.IsCubicalSet.midpoint_mem_iff`,
   `PaperLib.IsCubicalSet.subset_union_iff`, `PaperLib.IsCubicalSet.cubes_union`, and
   `PaperLib.IsCubicalSet.cubes_inter`.
3. **Topological connectedness and cube-intersection chaining**: for any cubical set `X`,
   topological connectedness coincides with path-connectedness
   (`PaperLib.IsCubicalSet.isPathConnected_iff_isConnected`) and with reachability in the
   cube-intersection graph (`PaperLib.IsCubicalSet.cubeChainRel_of_isConnected`).

## Main definitions

* `PaperLib.IsCubicalSet`, `PaperLib.IsCubicalSet.cubes`, `PaperLib.IsCubicalSet.CubeChainRel`.

## Main results

* `PaperLib.isCubicalSet_def`, `PaperLib.isCubicalSet_empty`,
  `PaperLib.isCubicalSet_elementaryCube`, `PaperLib.IsCubicalSet.union`,
  `PaperLib.IsCubicalSet.inter`, `PaperLib.isCubicalSet_biUnion`.
* `PaperLib.IsCubicalSet.isCompact`, `PaperLib.IsCubicalSet.isClosed`,
  `PaperLib.IsCubicalSet.midpoint_mem_iff`, `PaperLib.IsCubicalSet.subset_union_iff`,
  `PaperLib.IsCubicalSet.mem_cubes_iff`, `PaperLib.IsCubicalSet.biUnion_cubes`,
  `PaperLib.IsCubicalSet.cubes_union`, `PaperLib.IsCubicalSet.cubes_inter`,
  `PaperLib.IsCubicalSet.exists_vertex_mem`.
* `PaperLib.IsCubicalSet.cubeChainRel_of_isConnected`,
  `PaperLib.IsCubicalSet.isPathConnected_iff_isConnected`.

## References

* Tomasz Kaczyński, Konstantin Mischaikow, and Marian Mrozek, *Computational Homology*,
  Applied Mathematical Sciences, vol. 157, Springer, 2004, doi:10.1007/b97315.
* James R. Munkres, *Topology*, Prentice Hall, 2000, ISBN 978-0-13-181629-9.
-/

public section

namespace PaperLib

open Set

/-! ### 1. Basic Closure and Topological Properties -/

section BasicClosure

variable {ι : Type*}

/-- A subset `X : Set (EuclideanSpace ℝ ι)` is a **cubical set** if it is a union of finitely
many elementary cubes. -/
@[expose] def IsCubicalSet (X : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∃ S : Finset (ElementaryCube ι), X = ⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι))

/-- Definitional expansion of `IsCubicalSet`. -/
lemma isCubicalSet_def (X : Set (EuclideanSpace ℝ ι)) :
    IsCubicalSet X =
      (∃ S : Finset (ElementaryCube ι), X = ⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι))) := rfl

/-- The empty set `∅` is a cubical set. -/
theorem isCubicalSet_empty : IsCubicalSet (∅ : Set (EuclideanSpace ℝ ι)) :=
  ⟨∅, by simp⟩

/-- Every elementary cube `Q` forms a cubical set. -/
theorem isCubicalSet_elementaryCube (Q : ElementaryCube ι) :
    IsCubicalSet (Q : Set (EuclideanSpace ℝ ι)) :=
  ⟨{Q}, by simp⟩

/-- The union of two cubical sets is a cubical set. -/
theorem IsCubicalSet.union {X Y : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (hY : IsCubicalSet Y) : IsCubicalSet (X ∪ Y) := by
  classical
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  refine ⟨S ∪ T, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion, Finset.mem_union]
  constructor
  · rintro (⟨Q, hQ, hx⟩ | ⟨Q, hQ, hx⟩)
    · exact ⟨Q, Or.inl hQ, hx⟩
    · exact ⟨Q, Or.inr hQ, hx⟩
  · rintro ⟨Q, hQ | hQ, hx⟩
    · exact Or.inl ⟨Q, hQ, hx⟩
    · exact Or.inr ⟨Q, hQ, hx⟩

/-- **Midpoint characterization for cubical sets**: for a cubical set `X` and any elementary
cube `Q`, `Q.midpoint ∈ X` if and only if `(Q : Set _) ⊆ X`. -/
theorem IsCubicalSet.midpoint_mem_iff {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (Q : ElementaryCube ι) :
    Q.midpoint ∈ X ↔ (Q : Set (EuclideanSpace ℝ ι)) ⊆ X := by
  obtain ⟨S, rfl⟩ := hX
  constructor
  · intro hm x hx
    rw [mem_iUnion₂] at hm ⊢
    obtain ⟨P, hPS, hPm⟩ := hm
    exact ⟨P, hPS, ElementaryCube.midpoint_mem_iff.mp hPm hx⟩
  · intro hsub
    exact hsub Q.midpoint_mem

/-- **Union splitting property for cubical sets**: an elementary cube `Q` is contained in `X ∪ Y`
if and only if it is contained in `X` or in `Y`. -/
theorem IsCubicalSet.subset_union_iff {X Y : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (hY : IsCubicalSet Y) (Q : ElementaryCube ι) :
    (Q : Set (EuclideanSpace ℝ ι)) ⊆ X ∪ Y ↔
      (Q : Set (EuclideanSpace ℝ ι)) ⊆ X ∨ (Q : Set (EuclideanSpace ℝ ι)) ⊆ Y := by
  rw [← (hX.union hY).midpoint_mem_iff, ← hX.midpoint_mem_iff, ← hY.midpoint_mem_iff, mem_union]

/-- Any finite union of cubical sets is a cubical set. -/
theorem isCubicalSet_biUnion {α : Type*} (s : Finset α) {f : α → Set (EuclideanSpace ℝ ι)}
    (hf : ∀ a ∈ s, IsCubicalSet (f a)) : IsCubicalSet (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCubicalSet_empty
  | insert a t _hat ih =>
    have hrec : IsCubicalSet (⋃ b ∈ t, f b) := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have ha : IsCubicalSet (f a) := hf a (Finset.mem_insert_self a t)
    have heq : (⋃ b ∈ insert a t, f b) = f a ∪ ⋃ b ∈ t, f b := by
      ext x; simp
    rw [heq]
    exact ha.union hrec

/-- Every cubical set is compact in `EuclideanSpace ℝ ι`. -/
theorem IsCubicalSet.isCompact {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) :
    IsCompact X := by
  obtain ⟨S, rfl⟩ := hX
  exact S.isCompact_biUnion fun Q _ ↦ Q.isCompact

/-- Every cubical set is closed in `EuclideanSpace ℝ ι`. -/
theorem IsCubicalSet.isClosed {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) :
    IsClosed X :=
  hX.isCompact.isClosed

end BasicClosure

/-! ### 2. Finite-Index Intersections and Canonical Cube Collections -/

section FiniteIndexProps

variable {ι : Type*} [Finite ι]

/-- The intersection of two cubical sets in `EuclideanSpace ℝ ι` (`[Finite ι]`) is a cubical
set. -/
theorem IsCubicalSet.inter {X Y : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (hY : IsCubicalSet Y) : IsCubicalSet (X ∩ Y) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  let ST : Finset (ElementaryCube ι) :=
    (S ×ˢ T).biUnion fun p ↦ (p.1.inter? p.2).toFinset
  refine ⟨ST, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, ST, Finset.mem_biUnion, Finset.mem_product,
    Option.mem_toFinset]
  constructor
  · rintro ⟨⟨Q, hQS, hxQ⟩, ⟨P, hPT, hxP⟩⟩
    have hcoe := Q.coe_inter? P
    have hmem : x ∈ (Q.inter? P).elim (∅ : Set (EuclideanSpace ℝ ι))
        (fun K ↦ (K : Set (EuclideanSpace ℝ ι))) := hcoe ▸ ⟨hxQ, hxP⟩
    cases hqp : Q.inter? P with
    | none => rw [hqp, Option.elim_none] at hmem; exact hmem.elim
    | some K =>
      rw [hqp, Option.elim_some] at hmem
      exact ⟨K, ⟨(Q, P), ⟨hQS, hPT⟩, hqp⟩, hmem⟩
  · rintro ⟨K, ⟨⟨Q, P⟩, ⟨hQS, hPT⟩, hqp⟩, hxK⟩
    have hcoe := Q.coe_inter? P
    rw [hqp, Option.elim_some] at hcoe
    have hxQP : x ∈ (Q : Set (EuclideanSpace ℝ ι)) ∩ (P : Set (EuclideanSpace ℝ ι)) := hcoe ▸ hxK
    exact ⟨⟨Q, hQS, hxQP.1⟩, ⟨P, hPT, hxQP.2⟩⟩

/-- Canonical finite set of all elementary cubes contained in a cubical set `X`. -/
@[expose] noncomputable def IsCubicalSet.cubes {X : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) : Finset (ElementaryCube ι) := by
  classical
  exact hX.choose.biUnion ElementaryCube.facesFinset

/-- Membership characterization for `IsCubicalSet.cubes`: `Q ∈ hX.cubes ↔ (Q : Set _) ⊆ X`. -/
@[simp, grind =]
theorem IsCubicalSet.mem_cubes_iff {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    {Q : ElementaryCube ι} : Q ∈ hX.cubes ↔ (Q : Set (EuclideanSpace ℝ ι)) ⊆ X := by
  classical
  have hS : X = ⋃ P ∈ hX.choose, (P : Set (EuclideanSpace ℝ ι)) := hX.choose_spec
  rw [IsCubicalSet.cubes, Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hPS, hQP⟩
    rw [ElementaryCube.mem_facesFinset_iff, ElementaryCube.le_iff_subset] at hQP
    exact hQP.trans (fun x hx ↦ hS ▸ mem_iUnion₂.mpr ⟨P, hPS, hx⟩)
  · intro hsub
    have hmid : Q.midpoint ∈ ⋃ P ∈ hX.choose, (P : Set (EuclideanSpace ℝ ι)) :=
      hS ▸ hsub Q.midpoint_mem
    rw [mem_iUnion₂] at hmid
    obtain ⟨P, hPS, hmP⟩ := hmid
    exact ⟨P, hPS, ElementaryCube.mem_facesFinset_iff.mpr
      (ElementaryCube.le_iff_midpoint_mem.mpr hmP)⟩

/-- `X` equals the union of all cubes in `hX.cubes`. -/
theorem IsCubicalSet.biUnion_cubes {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) :
    ⋃ Q ∈ hX.cubes, (Q : Set (EuclideanSpace ℝ ι)) = X := by
  ext x
  simp only [mem_iUnion, exists_prop, hX.mem_cubes_iff]
  constructor
  · rintro ⟨Q, hQ, hxQ⟩; exact hQ hxQ
  · intro hx
    obtain ⟨S, hS⟩ := hX
    have hxS : x ∈ ⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι)) := hS ▸ hx
    rw [mem_iUnion₂] at hxS
    obtain ⟨Q, hQS, hxQ⟩ := hxS
    exact ⟨Q, fun y hy ↦ hS ▸ mem_iUnion₂.mpr ⟨Q, hQS, hy⟩, hxQ⟩

/-- `IsCubicalSet.cubes` of a union is the union of the cube collections. -/
theorem IsCubicalSet.cubes_union {X Y : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (hY : IsCubicalSet Y) [DecidableEq (ElementaryCube ι)] :
    (hX.union hY).cubes = hX.cubes ∪ hY.cubes := by
  ext Q
  simp only [Finset.mem_union, IsCubicalSet.mem_cubes_iff]
  exact hX.subset_union_iff hY Q

/-- `IsCubicalSet.cubes` of an intersection is the intersection of the cube collections. -/
theorem IsCubicalSet.cubes_inter {X Y : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (hY : IsCubicalSet Y) [DecidableEq (ElementaryCube ι)] :
    (hX.inter hY).cubes = hX.cubes ∩ hY.cubes := by
  ext Q
  simp only [Finset.mem_inter, IsCubicalSet.mem_cubes_iff, subset_inter_iff]

/-! ### 3. Connectedness and Cube-Intersection Chaining -/

/-- Reachability by finite chains of intersecting cubes inside a cubical set `X`. -/
@[expose] def IsCubicalSet.CubeChainRel (X : Set (EuclideanSpace ℝ ι)) :
    ElementaryCube ι → ElementaryCube ι → Prop :=
  Relation.ReflTransGen fun Q P ↦
    (Q : Set (EuclideanSpace ℝ ι)) ⊆ X ∧ (P : Set (EuclideanSpace ℝ ι)) ⊆ X ∧
      ((Q : Set (EuclideanSpace ℝ ι)) ∩ (P : Set (EuclideanSpace ℝ ι))).Nonempty

/-- Every pair of elementary cubes contained in a connected cubical set `X` is joined by a finite
chain of pairwise-intersecting elementary cubes inside `X`. -/
theorem IsCubicalSet.cubeChainRel_of_isConnected {X : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) (hconn : IsConnected X) {Q P : ElementaryCube ι}
    (hQ : (Q : Set (EuclideanSpace ℝ ι)) ⊆ X) (hP : (P : Set (EuclideanSpace ℝ ι)) ⊆ X) :
    IsCubicalSet.CubeChainRel X Q P := by
  classical
  let S₁ : Finset (ElementaryCube ι) := hX.cubes.filter fun R ↦ IsCubicalSet.CubeChainRel X Q R
  let S₂ : Finset (ElementaryCube ι) := hX.cubes \ S₁
  let U₁ : Set (EuclideanSpace ℝ ι) := ⋃ R ∈ S₁, (R : Set (EuclideanSpace ℝ ι))
  let U₂ : Set (EuclideanSpace ℝ ι) := ⋃ R ∈ S₂, (R : Set (EuclideanSpace ℝ ι))
  have hU₁_closed : IsClosed U₁ := S₁.finite_toSet.isClosed_biUnion fun R _ ↦ R.isClosed
  have hU₂_closed : IsClosed U₂ := S₂.finite_toSet.isClosed_biUnion fun R _ ↦ R.isClosed
  have hcov : X ⊆ U₁ ∪ U₂ := by
    intro x hx
    rw [← hX.biUnion_cubes, mem_iUnion₂] at hx
    obtain ⟨R, hR, hxR⟩ := hx
    by_cases hRS₁ : R ∈ S₁
    · exact Or.inl (mem_iUnion₂.mpr ⟨R, hRS₁, hxR⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨R, Finset.mem_sdiff.mpr ⟨hR, hRS₁⟩, hxR⟩)
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_iUnion₂] at hx₁ hx₂
    obtain ⟨R₁, hR₁, hxR₁⟩ := hx₁
    obtain ⟨R₂, hR₂, hxR₂⟩ := hx₂
    rw [Finset.mem_filter, hX.mem_cubes_iff] at hR₁
    rw [Finset.mem_sdiff, Finset.mem_filter, hX.mem_cubes_iff] at hR₂
    have hrel : IsCubicalSet.CubeChainRel X Q R₂ :=
      hR₁.2.tail ⟨hR₁.1, hR₂.1, ⟨x, hxR₁, hxR₂⟩⟩
    exact hR₂.2 ⟨hR₂.1, hrel⟩
  have hQ_S₁ : Q ∈ S₁ :=
    Finset.mem_filter.mpr ⟨hX.mem_cubes_iff.mpr hQ, Relation.ReflTransGen.refl⟩
  have hne₁ : (X ∩ U₁).Nonempty :=
    ⟨Q.midpoint, hQ Q.midpoint_mem, mem_iUnion₂.mpr ⟨Q, hQ_S₁, Q.midpoint_mem⟩⟩
  have h_sub_or := (isPreconnected_iff_subset_of_fully_disjoint_closed hX.isClosed).mp
    hconn.isPreconnected U₁ U₂ hU₁_closed hU₂_closed hcov hdisj
  have hXU₁ : X ⊆ U₁ := by
    rcases h_sub_or with hXU₁ | hXU₂
    · exact hXU₁
    · exfalso
      obtain ⟨y, hyX, hyU₁⟩ := hne₁
      have hyU₂ : y ∈ U₂ := hXU₂ hyX
      exact Set.disjoint_left.mp hdisj hyU₁ hyU₂
  have hP_mid : P.midpoint ∈ U₁ := hXU₁ (hP P.midpoint_mem)
  rw [mem_iUnion₂] at hP_mid
  obtain ⟨R, hR, hmR⟩ := hP_mid
  rw [Finset.mem_filter, hX.mem_cubes_iff] at hR
  exact hR.2.tail ⟨hR.1, hP, ⟨P.midpoint, hmR, P.midpoint_mem⟩⟩

/-- For a cubical set `X` in `EuclideanSpace ℝ ι`, `IsPathConnected X ↔ IsConnected X`. -/
theorem IsCubicalSet.isPathConnected_iff_isConnected {X : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) : IsPathConnected X ↔ IsConnected X := by
  refine ⟨IsPathConnected.isConnected, fun hconn ↦ ?_⟩
  let _ := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := hconn.nonempty
  rw [← hX.biUnion_cubes, mem_iUnion₂] at hx
  obtain ⟨Q₀, hQ₀, _⟩ := hx
  rw [hX.mem_cubes_iff] at hQ₀
  let v₀ : ElementaryCube ι := Q₀.lowerVertex
  have hv₀ : (v₀ : Set (EuclideanSpace ℝ ι)) ⊆ X :=
    (ElementaryCube.le_iff_subset.mp Q₀.lowerVertex_le).trans hQ₀
  refine ⟨v₀.midpoint, hv₀ v₀.midpoint_mem, fun {y} hy ↦ ?_⟩
  have hy' := hy
  rw [← hX.biUnion_cubes, mem_iUnion₂] at hy'
  obtain ⟨P, hP, hyP⟩ := hy'
  rw [hX.mem_cubes_iff] at hP
  have hchain : IsCubicalSet.CubeChainRel X v₀ P := hX.cubeChainRel_of_isConnected hconn hv₀ hP
  have hjoin : ∀ {A B : ElementaryCube ι}, (A : Set (EuclideanSpace ℝ ι)) ⊆ X →
      IsCubicalSet.CubeChainRel X A B → JoinedIn X A.midpoint B.midpoint := by
    intro A B hA hAB
    induction hAB with
    | refl => exact JoinedIn.refl (hA A.midpoint_mem)
    | @tail B C _ hBC ih =>
      obtain ⟨hB, hC, z, hzB, hzC⟩ := hBC
      have h1 : JoinedIn X B.midpoint z :=
        (B.isPathConnected.joinedIn B.midpoint B.midpoint_mem z hzB).mono hB
      have h2 : JoinedIn X z C.midpoint :=
        (C.isPathConnected.joinedIn z hzC C.midpoint C.midpoint_mem).mono hC
      exact ih.trans (h1.trans h2)
  exact (hjoin hv₀ hchain).trans
    ((P.isPathConnected.joinedIn P.midpoint P.midpoint_mem y hyP).mono hP)

end FiniteIndexProps

section FintypeIndexProps

variable {ι : Type*} [Fintype ι]

/-- Every nonempty cubical set contains at least one `0`-dimensional vertex cube. -/
theorem IsCubicalSet.exists_vertex_mem {X : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) (hne : X.Nonempty) :
    ∃ v : ElementaryCube ι, (v : Set (EuclideanSpace ℝ ι)) ⊆ X ∧ v.dim = 0 := by
  obtain ⟨x, hx⟩ := hne
  rw [← hX.biUnion_cubes, mem_iUnion₂] at hx
  obtain ⟨Q, hQ, _⟩ := hx
  rw [hX.mem_cubes_iff] at hQ
  exact ⟨Q.lowerVertex, (ElementaryCube.le_iff_subset.mp Q.lowerVertex_le).trans hQ,
    Q.dim_lowerVertex⟩

end FintypeIndexProps

end PaperLib
