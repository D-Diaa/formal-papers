module

public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import Mathlib.Condensed.Functors
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.RingTheory.Int.Basic
import Mathlib.Topology.Category.CompHaus.EffectiveEpi
import Mathlib.Topology.Category.CompHausLike.Limits
import Mathlib.Topology.Category.Profinite.EffectiveEpi
import Mathlib.Topology.Category.Profinite.Limits
import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import Mathlib.Topology.Category.Stonean.Adjunctions
import Mathlib.Topology.Category.Stonean.EffectiveEpi
import Mathlib.Topology.Category.Stonean.Limits
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Closeds
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Extremally Disconnected Profinite Covers, Gleason Covers, and Condensed Test Sites

This module develops the topological, Stone-duality, and site-theoretic foundations of
extremally disconnected profinite (`Stonean`) test objects in condensed mathematics.

## Main declarations

* `Condensed.ProfiniteAnalytic.IsExtremallyDisconnectedProfinite`: predicate packaging compact
  Hausdorff totally disconnected extremally disconnected (`Stonean`) spaces, together with
  homeomorphism invariance, Gleason's projectivity characterization, finite disjoint unions,
  Stone-Čech compactifications, and Gleason covers.
* `Condensed.ProfiniteAnalytic.FiniteClopenDecomposition`: clopen partitions of profinite and
  Stonean spaces, Stone-duality correspondence with locally constant maps, categorical coproduct
  decompositions in `Profinite` and `Stonean`, and order-completeness of the dual clopen Boolean
  algebra on extremally disconnected profinite spaces.
* `Condensed.ProfiniteAnalytic.projectiveLift_continuousSurjection`: projective lifting along
  continuous surjections between compact Hausdorff spaces and splitting of continuous surjections
  onto extremally disconnected profinite spaces.
* Stone-Čech presentation (`isExtremallyDisconnectedProfinite_retract_stoneCech_iff`,
  `minimal_stoneCech_subspace_homeomorph_gleasonCover`,
  `gleasonCoverHomeomorphOverOfIsIrreducibleMap`): Stone-Čech retracts, universal homeomorphism
  of minimal closed surjective subsets of `Ultrafilter X` to `GleasonCover X`, and rigidity.
* `Condensed.ProfiniteAnalytic.finiteDisjointUnion_sheafCondition_iff`,
  `Condensed.ProfiniteAnalytic.extensiveSheafStonean_iff_preservesFiniteProducts`,
  `Condensed.ProfiniteAnalytic.coherentSheafStonean_iff_extensiveSheaf`,
  `Condensed.ProfiniteAnalytic.coherentSheafStonean_iff_preservesFiniteProducts`: Clausen–Scholze
  simplification equating coherent sheaves, extensive sheaves, finite-product-preserving
  presheaves, and presheaves converting finite disjoint unions into finite products on `Stonean`.
* `Condensed.ProfiniteAnalytic.profinite_cech_exact`, `profinite_cech_splitting`: profinite Čech
  exactness and Nöbeling/PID contracting homotopy on `LocallyConstant _ ℤ`.
-/

public section

universe u v w

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace Condensed.ProfiniteAnalytic

/-! ### 1. Extremally Disconnected Profinite Spaces and Gleason Projectivity -/

/-- Predicate characterizing extremally disconnected profinite (`Stonean`) spaces: compact,
Hausdorff, totally disconnected, and extremally disconnected (every open set has open closure). -/
@[mk_iff]
structure IsExtremallyDisconnectedProfinite (X : Type*) [TopologicalSpace X] : Prop where
  /-- The underlying space is compact. -/
  compact : CompactSpace X
  /-- The underlying space is Hausdorff. -/
  t2 : T2Space X
  /-- The underlying space is totally disconnected. -/
  totallyDisconnected : TotallyDisconnectedSpace X
  /-- The closure of every open set is open. -/
  extremallyDisconnected : ExtremallyDisconnected X

/-- Any extremally disconnected compact Hausdorff space is automatically totally disconnected
(hence extremally disconnected profinite). -/
theorem isExtremallyDisconnectedProfinite_of_extremallyDisconnected
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ExtremallyDisconnected X] :
    IsExtremallyDisconnectedProfinite X where
  compact := inferInstance
  t2 := inferInstance
  totallyDisconnected := inferInstance
  extremallyDisconnected := inferInstance

/-- On a compact Hausdorff space, `IsExtremallyDisconnectedProfinite X` is equivalent to
`ExtremallyDisconnected X`. -/
theorem isExtremallyDisconnectedProfinite_iff_extremallyDisconnected
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsExtremallyDisconnectedProfinite X ↔ ExtremallyDisconnected X :=
  ⟨fun h ↦ h.extremallyDisconnected, fun h ↦
    @isExtremallyDisconnectedProfinite_of_extremallyDisconnected X _ _ _ h⟩

/-- Extremal disconnectedness of profinite spaces is preserved under homeomorphisms. -/
theorem isExtremallyDisconnectedProfinite_of_homeo
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsExtremallyDisconnectedProfinite X) (e : X ≃ₜ Y) :
    IsExtremallyDisconnectedProfinite Y where
  compact := have := hX.compact; e.compactSpace
  t2 := have := hX.t2; e.t2Space
  totallyDisconnected :=
    have := hX.t2
    have := hX.extremallyDisconnected
    have : ExtremallyDisconnected Y := extremallyDisconnected_of_homeo e
    have : T2Space Y := e.t2Space
    inferInstance
  extremallyDisconnected := have := hX.extremallyDisconnected; extremallyDisconnected_of_homeo e

/-- Extremal disconnectedness of profinite spaces is invariant under homeomorphisms. -/
theorem isExtremallyDisconnectedProfinite_iff_of_homeo
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsExtremallyDisconnectedProfinite X ↔ IsExtremallyDisconnectedProfinite Y :=
  ⟨fun hX ↦ isExtremallyDisconnectedProfinite_of_homeo hX e,
   fun hY ↦ isExtremallyDisconnectedProfinite_of_homeo hY e.symm⟩

/-- Every object `S : Stonean` satisfies `IsExtremallyDisconnectedProfinite S`. -/
theorem stonean_isExtremallyDisconnectedProfinite (S : Stonean.{u}) :
    IsExtremallyDisconnectedProfinite S :=
  isExtremallyDisconnectedProfinite_of_extremallyDisconnected S

/-- Package a topological space satisfying `IsExtremallyDisconnectedProfinite` as a `Stonean`
object. -/
@[expose] def toStoneanOfIsExtremallyDisconnected
    (X : Type u) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X) :
    Stonean.{u} :=
  @Stonean.of X _ hX.compact hX.t2 hX.extremallyDisconnected

@[simp]
lemma coe_toStoneanOfIsExtremallyDisconnected
    (X : Type u) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X) :
    (toStoneanOfIsExtremallyDisconnected X hX : Type u) = X := rfl

/-- Package a topological space satisfying `IsExtremallyDisconnectedProfinite` as a `Profinite`
object. -/
@[expose] def toProfiniteOfIsExtremallyDisconnected
    (X : Type u) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X) :
    Profinite.{u} :=
  @Profinite.of X _ hX.compact hX.t2 hX.totallyDisconnected

@[simp]
lemma coe_toProfiniteOfIsExtremallyDisconnected
    (X : Type u) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X) :
    (toProfiniteOfIsExtremallyDisconnected X hX : Type u) = X := rfl

/-- Gleason's characterization: an object `X : CompHaus` satisfies
`IsExtremallyDisconnectedProfinite X` if and only if `X` is projective in `CompHaus`. -/
theorem isExtremallyDisconnectedProfinite_iff_projective (X : CompHaus.{u}) :
    IsExtremallyDisconnectedProfinite X ↔ Projective X := by
  rw [isExtremallyDisconnectedProfinite_iff_extremallyDisconnected, CompHaus.Gleason]

/-- Finite disjoint unions of extremally disconnected profinite spaces are extremally
disconnected profinite. -/
theorem isExtremallyDisconnectedProfinite_sigma
    {ι : Type*} [Finite ι] (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsExtremallyDisconnectedProfinite (X i)) :
    IsExtremallyDisconnectedProfinite (Σ i, X i) := by
  have : ∀ i, CompactSpace (X i) := fun i ↦ (hX i).compact
  have : ∀ i, T2Space (X i) := fun i ↦ (hX i).t2
  have : ∀ i, ExtremallyDisconnected (X i) := fun i ↦ (hX i).extremallyDisconnected
  exact isExtremallyDisconnectedProfinite_of_extremallyDisconnected (Σ i, X i)

/-- Every finite discrete topological space is extremally disconnected profinite. -/
theorem isExtremallyDisconnectedProfinite_finite_discrete
    (X : Type*) [Finite X] [TopologicalSpace X] [DiscreteTopology X] :
    IsExtremallyDisconnectedProfinite X := by
  have : ExtremallyDisconnected X := ⟨fun U _ ↦ isOpen_discrete (closure U)⟩
  exact isExtremallyDisconnectedProfinite_of_extremallyDisconnected X

/-- For any type `X`, its ultrafilter Stone-Čech compactification `Ultrafilter X` is
extremally disconnected profinite. -/
theorem isExtremallyDisconnectedProfinite_ultrafilter (X : Type u) :
    IsExtremallyDisconnectedProfinite (Ultrafilter X) := by
  have : Projective (CompHaus.of (Ultrafilter X)) := CompHaus.projective_ultrafilter X
  have : ExtremallyDisconnected (Ultrafilter X) :=
    (CompHaus.Gleason (CompHaus.of (Ultrafilter X))).mp this
  exact isExtremallyDisconnectedProfinite_of_extremallyDisconnected (Ultrafilter X)

/-- For any topological space `X`, its Gleason cover `TopologicalSpace.GleasonCover X` is
extremally disconnected profinite. -/
theorem isExtremallyDisconnectedProfinite_gleasonCover
    (X : Type*) [TopologicalSpace X] :
    IsExtremallyDisconnectedProfinite (GleasonCover X) :=
  isExtremallyDisconnectedProfinite_of_extremallyDisconnected (GleasonCover X)

/-- `Ultrafilter ℕ` is a nontrivial, non-discrete extremally disconnected profinite space. -/
theorem ultrafilterNat_nontrivial_nonDiscrete :
    IsExtremallyDisconnectedProfinite (Ultrafilter ℕ) ∧
      Nontrivial (Ultrafilter ℕ) ∧ ¬ DiscreteTopology (Ultrafilter ℕ) := by
  refine ⟨isExtremallyDisconnectedProfinite_ultrafilter ℕ,
    ⟨⟨(pure 0 : Ultrafilter ℕ), (pure 1 : Ultrafilter ℕ),
      fun h ↦ by injection (Ultrafilter.pure_injective h)⟩⟩,
    fun hdisc ↦ ?_⟩
  have hfin : Finite (Ultrafilter ℕ) := finite_of_compact_of_discrete
  exact False.elim (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
    (Finite.of_injective (pure : ℕ → Ultrafilter ℕ) Ultrafilter.pure_injective))

/-! ### 2. Stone Duality Properties of Finite-Clopen Profinite Decompositions -/

/-- A clopen decomposition of a topological space `X` indexed by `ι` consists of pairwise
disjoint clopen subsets whose union is `Set.univ`. Finiteness of `ι` is not bundled here and
is supplied via `[Finite ι]` or `[Fintype ι]` where required. -/
@[ext]
structure FiniteClopenDecomposition (X : Type*) [TopologicalSpace X] (ι : Type*) where
  /-- The indexed family of clopen pieces covering `X`. -/
  part : ι → Clopens X
  /-- Distinct pieces are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (part i : Set X) (part j : Set X))
  /-- The pieces cover the entire space `X`. -/
  iUnion_eq_univ : (⋃ i, (part i : Set X)) = Set.univ

namespace FiniteClopenDecomposition

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Any point `x : X` belongs to at most one piece of a clopen decomposition. -/
lemma mem_part_unique (D : FiniteClopenDecomposition X ι) {x : X} {i j : ι}
    (hi : x ∈ D.part i) (hj : x ∈ D.part j) : i = j := by
  by_contra hne
  exact (Set.disjoint_left.mp (D.pairwise_disjoint hne)) hi hj

/-- Every point `x : X` belongs to a unique piece of a clopen decomposition. -/
theorem existsUnique_mem (D : FiniteClopenDecomposition X ι) (x : X) :
    ∃! i : ι, x ∈ D.part i := by
  have hx : x ∈ (⋃ i, (D.part i : Set X)) := D.iUnion_eq_univ ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i, hi, fun j hj ↦ D.mem_part_unique hj hi⟩

/-- The canonical index map `X → ι` sending each point to its unique clopen component. -/
@[expose] noncomputable def indexOf (D : FiniteClopenDecomposition X ι) (x : X) : ι :=
  (D.existsUnique_mem x).choose

lemma indexOf_def (D : FiniteClopenDecomposition X ι) (x : X) :
    D.indexOf x = (D.existsUnique_mem x).choose := rfl

@[simp]
lemma mem_part_indexOf (D : FiniteClopenDecomposition X ι) (x : X) :
    x ∈ D.part (D.indexOf x) :=
  (D.existsUnique_mem x).choose_spec.1

@[simp]
lemma indexOf_eq_iff (D : FiniteClopenDecomposition X ι) {x : X} {i : ι} :
    D.indexOf x = i ↔ x ∈ D.part i :=
  ⟨fun h ↦ h ▸ D.mem_part_indexOf x,
   fun hi ↦ ((D.existsUnique_mem x).choose_spec.2 i hi).symm⟩

lemma preimage_indexOf_singleton (D : FiniteClopenDecomposition X ι) (i : ι) :
    D.indexOf ⁻¹' {i} = (D.part i : Set X) := by
  ext x
  simp

/-- The index map `X → ι` is continuous for any topological space `ι`. -/
theorem continuous_indexOf (D : FiniteClopenDecomposition X ι) [TopologicalSpace ι] :
    Continuous D.indexOf := by
  rw [continuous_def]
  intro s _
  have hs : D.indexOf ⁻¹' s = ⋃ i ∈ s, (D.part i : Set X) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    exact ⟨fun h ↦ ⟨D.indexOf x, h, D.mem_part_indexOf x⟩,
      fun ⟨i, hi, hx⟩ ↦ (D.indexOf_eq_iff.mpr hx) ▸ hi⟩
  rw [hs]
  exact isOpen_biUnion fun i _ ↦ (D.part i).isOpen

/-- The locally constant map `X → ι` induced by a clopen decomposition. -/
@[expose] noncomputable def toLocallyConstant (D : FiniteClopenDecomposition X ι) :
    LocallyConstant X ι where
  toFun := D.indexOf
  isLocallyConstant s := by
    have hs : D.indexOf ⁻¹' s = ⋃ i ∈ s, (D.part i : Set X) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨fun hx ↦ ⟨D.indexOf x, hx, D.mem_part_indexOf x⟩,
        fun ⟨i, hi, hx⟩ ↦ (D.indexOf_eq_iff.mpr hx) ▸ hi⟩
    rw [hs]
    exact isOpen_biUnion fun i _ ↦ (D.part i).isOpen

@[simp]
lemma toLocallyConstant_apply (D : FiniteClopenDecomposition X ι) (x : X) :
    D.toLocallyConstant x = D.indexOf x := rfl

/-- The clopen decomposition into fibers of a locally constant map `f : LocallyConstant X ι`. -/
@[expose] def ofLocallyConstant (f : LocallyConstant X ι) :
    FiniteClopenDecomposition X ι where
  part i := ⟨f ⁻¹' {i}, by
    change IsClopen {x | f.toFun x = i}
    exact f.isLocallyConstant.isClopen_fiber i⟩
  pairwise_disjoint i j hij := by
    dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hij (Eq.trans (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hxi)).symm
      (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hxj)))
  iUnion_eq_univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨f x, ?_⟩
    change x ∈ f ⁻¹' {f x}
    rfl

@[simp]
lemma coe_ofLocallyConstant_part (f : LocallyConstant X ι) (i : ι) :
    ((ofLocallyConstant f).part i : Set X) = f ⁻¹' {i} := rfl

/-- Stone-duality bijection between clopen decompositions of `X` indexed by `ι` and
locally constant functions `X → ι`. -/
@[expose] noncomputable def equivLocallyConstant :
    FiniteClopenDecomposition X ι ≃ LocallyConstant X ι where
  toFun := toLocallyConstant
  invFun := ofLocallyConstant
  left_inv D := by
    ext i x
    rw [coe_ofLocallyConstant_part, Set.mem_preimage, Set.mem_singleton_iff,
      toLocallyConstant_apply, D.indexOf_eq_iff, SetLike.mem_coe]
  right_inv f := by
    ext x
    change (ofLocallyConstant f).indexOf x = f x
    rw [indexOf_eq_iff, ← SetLike.mem_coe, coe_ofLocallyConstant_part,
      Set.mem_preimage, Set.mem_singleton_iff]

@[simp]
lemma equivLocallyConstant_apply (D : FiniteClopenDecomposition X ι) :
    equivLocallyConstant D = D.toLocallyConstant := rfl

@[simp]
lemma equivLocallyConstant_symm_apply (f : LocallyConstant X ι) :
    equivLocallyConstant.symm f = ofLocallyConstant f := rfl

/-- Any clopen subset `U : Clopens X` induces a canonical two-piece `Bool`-indexed clopen
decomposition `(U, Uᶜ)`. -/
@[expose] def ofClopen (U : Clopens X) : FiniteClopenDecomposition X Bool where
  part b := if b then U else Uᶜ
  pairwise_disjoint b₁ b₂ h := by
    cases b₁ <;> cases b₂
    · exact False.elim (h rfl)
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact False.elim (h rfl)
  iUnion_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    cases em (x ∈ U) with
    | inl h => exact ⟨true, h⟩
    | inr h => exact ⟨false, h⟩

@[simp]
lemma ofClopen_part_true (U : Clopens X) :
    (ofClopen U).part true = U := rfl

@[simp]
lemma ofClopen_part_false (U : Clopens X) :
    (ofClopen U).part false = Uᶜ := rfl

end FiniteClopenDecomposition

section ProfiniteStoneDuality

/-- In a compact Hausdorff totally disconnected space, distinct points are separated by a clopen
set. -/
theorem profinite_exists_isClopen_mem_notMem
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {x y : X} (hxy : x ≠ y) :
    ∃ U : Clopens X, x ∈ U ∧ y ∉ U := by
  obtain ⟨s, hs, hxs, hys⟩ := exists_isClopen_of_totally_separated hxy
  exact ⟨⟨s, hs⟩, hxs, hys⟩

/-- In a compact Hausdorff totally disconnected space, every open neighborhood of a point
contains a clopen neighborhood. -/
theorem profinite_exists_isClopen_subset_of_mem_isOpen
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {x : X} {W : Set X} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ U : Clopens X, x ∈ U ∧ (U : Set X) ⊆ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hx hW
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private noncomputable def disjointifyClopens {X : Type*} [TopologicalSpace X]
    (n : ℕ) (U : Fin n → Clopens X) : Fin n → Clopens X
  | ⟨0, _⟩ => U ⟨0, by omega⟩
  | ⟨k + 1, hk⟩ =>
    U ⟨k + 1, hk⟩ \
      (Finset.univ.sup fun j : Fin (k + 1) ↦ U ⟨j.1, by omega⟩)

private lemma disjointifyClopens_le {X : Type*} [TopologicalSpace X]
    (n : ℕ) (U : Fin n → Clopens X) (i : Fin n) :
    disjointifyClopens n U i ≤ U i := by
  rcases i with ⟨_ | k, hk⟩
  · exact le_rfl
  · exact sdiff_le

private lemma mem_disjointifyClopens_iff {X : Type*} [TopologicalSpace X]
    (n : ℕ) (U : Fin n → Clopens X) (i : Fin n) (x : X) :
    x ∈ disjointifyClopens n U i ↔ x ∈ U i ∧ ∀ j : Fin n, j < i → x ∉ U j := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    refine ⟨fun h ↦ ⟨h, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ k _ =>
    change x ∈ (U ⟨k + 1, hk⟩ : Set X) \
        ((Finset.univ.sup fun j : Fin (k + 1) ↦ U ⟨j.1, by omega⟩ : Clopens X) : Set X) ↔
      x ∈ U ⟨k + 1, hk⟩ ∧ ∀ j : Fin n, j < ⟨k + 1, hk⟩ → x ∉ U j
    rw [Set.mem_sdiff, Clopens.coe_finset_sup, Set.mem_iUnion]
    simp only [Finset.mem_univ, Set.iUnion_true, not_exists, SetLike.mem_coe]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ ?_⟩⟩
    · have hj' : j.1 < k + 1 := hj
      convert h2 ⟨j.1, hj'⟩ using 2
    · exact h2 ⟨j.1, by omega⟩ j.2

/-- Every open cover of a compact Hausdorff totally disconnected space refines to a finite
clopen decomposition. -/
theorem profinite_openCover_refines_finiteClopenDecomposition
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {α : Type*} (W : α → Set X) (hW_open : ∀ a, IsOpen (W a))
    (hW_cover : (⋃ a, W a) = Set.univ) :
    ∃ (n : ℕ) (D : FiniteClopenDecomposition X (Fin n)),
      ∀ i : Fin n, ∃ a : α, (D.part i : Set X) ⊆ W a := by
  have hpoint : ∀ x : X, ∃ (U : Clopens X) (a : α), x ∈ U ∧ (U : Set X) ⊆ W a := by
    intro x
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hW_cover ▸ Set.mem_univ x)
    obtain ⟨U, hxU, hUW⟩ := profinite_exists_isClopen_subset_of_mem_isOpen (hW_open a) ha
    exact ⟨U, a, hxU, hUW⟩
  choose U a hxU hUW using hpoint
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  classical
  let e : Fin t.card ≃ t := t.equivFin.symm
  let U' : Fin t.card → Clopens X := fun i ↦ U (e i).1
  let V : Fin t.card → Clopens X := disjointifyClopens t.card U'
  have hV_disj : Pairwise (fun i j ↦ Disjoint (V i : Set X) (V j : Set X)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    change x ∈ disjointifyClopens t.card U' i at hxi
    change x ∈ disjointifyClopens t.card U' j at hxj
    rw [mem_disjointifyClopens_iff] at hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 i hlt hxi.1
    · exact hij rfl
    · exact hxi.2 j hgt hxj.1
  have hV_univ : (⋃ i, (V i : Set X)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx0 : x ∈ (⋃ y ∈ t, (U y : Set X)) := ht (Set.mem_univ x)
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx0
    have hex : ∃ k : ℕ, ∃ hk : k < t.card, x ∈ U' ⟨k, hk⟩ :=
      ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, by simpa [U'] using hxy⟩
    let k₀ := Nat.find hex
    obtain ⟨hk₀, hxk₀⟩ := Nat.find_spec hex
    refine ⟨⟨k₀, hk₀⟩, (mem_disjointifyClopens_iff t.card U' ⟨k₀, hk₀⟩ x).2 ⟨hxk₀, ?_⟩⟩
    intro j hj
    exact fun hxj ↦ Nat.find_min hex hj ⟨j.2, hxj⟩
  refine ⟨t.card, ⟨V, hV_disj, hV_univ⟩, fun i ↦ ⟨a (e i).1, ?_⟩⟩
  exact Set.Subset.trans (disjointifyClopens_le t.card U' i) (hUW (e i).1)

/-- Categorical finite coproduct decomposition in `Profinite`: any finite clopen decomposition
`D` of `X : Profinite` exhibits `X` as the finite coproduct of its clopen pieces. -/
noncomputable def profiniteIsoCoproductOfClopenDecomposition
    (X : Profinite.{u}) {ι : Type} [Fintype ι] (D : FiniteClopenDecomposition X ι) :
    X ≅ ∐ (fun i : ι ↦
      @Profinite.of (D.part i) _
        (isCompact_iff_compactSpace.mp (D.part i).isClosed.isCompact)
        inferInstance
        inferInstance) := by
  let Y : ι → Profinite.{u} := fun i ↦
    @Profinite.of (D.part i) _
      (isCompact_iff_compactSpace.mp (D.part i).isClosed.isCompact)
      inferInstance
      inferInstance
  let incl : ∀ i : ι, Y i ⟶ X := fun i ↦
    ConcreteCategory.ofHom (C := Profinite.{u}) ⟨Subtype.val, continuous_subtype_val⟩
  let descMap : CompHausLike.finiteCoproduct Y ⟶ X :=
    CompHausLike.finiteCoproduct.desc Y incl
  have hbij : Function.Bijective descMap := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨x, hxi⟩⟩ ⟨j, ⟨y, hyj⟩⟩ hxy
      have hxy' : x = y := by
        simpa [descMap, CompHausLike.finiteCoproduct.desc, incl] using hxy
      subst hxy'
      have hij : i = j := D.mem_part_unique hxi hyj
      subst hij
      rfl
    · intro x
      refine ⟨⟨D.indexOf x, ⟨x, D.mem_part_indexOf x⟩⟩, ?_⟩
      simp [descMap, CompHausLike.finiteCoproduct.desc, incl]
  let hHomeo : CompHausLike.finiteCoproduct Y ≃ₜ X :=
    @Continuous.homeoOfEquivCompactToT2 _ _ _ _
      (CompHausLike.finiteCoproduct Y).is_compact _
      (Equiv.ofBijective descMap hbij) descMap.hom.hom.continuous
  let invMap : X ⟶ CompHausLike.finiteCoproduct Y :=
    ConcreteCategory.ofHom (C := Profinite.{u}) ⟨hHomeo.symm, hHomeo.symm.continuous⟩
  have hhom_inv : descMap ≫ invMap = 𝟙 (CompHausLike.finiteCoproduct Y) := by
    apply ConcreteCategory.hom_ext
    intro z
    exact hHomeo.left_inv z
  have hinv_hom : invMap ≫ descMap = 𝟙 X := by
    apply ConcreteCategory.hom_ext
    intro x
    exact hHomeo.right_inv x
  let descIso : CompHausLike.finiteCoproduct Y ≅ X :=
    ⟨descMap, invMap, hhom_inv, hinv_hom⟩
  exact descIso.symm ≪≫
    (CompHausLike.finiteCoproduct.isColimit Y).coconePointUniqueUpToIso
      (colimit.isColimit (Discrete.functor Y))

/-- Open subspaces of extremally disconnected spaces are extremally disconnected. -/
theorem extremallyDisconnected_of_isOpen_subtype
    {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X]
    {U : Set X} (hU : IsOpen U) :
    ExtremallyDisconnected U := by
  refine ⟨fun V hV ↦ ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  exact (ExtremallyDisconnected.open_closure _ (hU.isOpenMap_subtype_val V hV)).preimage
    continuous_subtype_val

/-- Categorical finite coproduct decomposition in `Stonean`: any finite clopen decomposition
`D` of `S : Stonean` exhibits `S` as the finite coproduct of its clopen pieces in `Stonean`. -/
noncomputable def stoneanIsoCoproductOfClopenDecomposition
    (S : Stonean.{u}) {ι : Type} [Fintype ι] (D : FiniteClopenDecomposition S ι) :
    S ≅ ∐ (fun i : ι ↦
      @Stonean.of (D.part i) _
        (isCompact_iff_compactSpace.mp (D.part i).isClosed.isCompact)
        inferInstance
        (extremallyDisconnected_of_isOpen_subtype (D.part i).isOpen)) := by
  let Y : ι → Stonean.{u} := fun i ↦
    @Stonean.of (D.part i) _
      (isCompact_iff_compactSpace.mp (D.part i).isClosed.isCompact)
      inferInstance
      (extremallyDisconnected_of_isOpen_subtype (D.part i).isOpen)
  let incl : ∀ i : ι, Y i ⟶ S := fun i ↦
    ConcreteCategory.ofHom (C := Stonean.{u}) ⟨Subtype.val, continuous_subtype_val⟩
  let descMap : CompHausLike.finiteCoproduct Y ⟶ S :=
    CompHausLike.finiteCoproduct.desc Y incl
  have hbij : Function.Bijective descMap := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨x, hxi⟩⟩ ⟨j, ⟨y, hyj⟩⟩ hxy
      have hxy' : x = y := by
        simpa [descMap, CompHausLike.finiteCoproduct.desc, incl] using hxy
      subst hxy'
      have hij : i = j := D.mem_part_unique hxi hyj
      subst hij
      rfl
    · intro x
      refine ⟨⟨D.indexOf x, ⟨x, D.mem_part_indexOf x⟩⟩, ?_⟩
      simp [descMap, CompHausLike.finiteCoproduct.desc, incl]
  let hHomeo : CompHausLike.finiteCoproduct Y ≃ₜ S :=
    @Continuous.homeoOfEquivCompactToT2 _ _ _ _
      (CompHausLike.finiteCoproduct Y).is_compact _
      (Equiv.ofBijective descMap hbij) descMap.hom.hom.continuous
  let invMap : S ⟶ CompHausLike.finiteCoproduct Y :=
    ConcreteCategory.ofHom (C := Stonean.{u}) ⟨hHomeo.symm, hHomeo.symm.continuous⟩
  have hhom_inv : descMap ≫ invMap = 𝟙 (CompHausLike.finiteCoproduct Y) := by
    apply ConcreteCategory.hom_ext
    intro z
    exact hHomeo.left_inv z
  have hinv_hom : invMap ≫ descMap = 𝟙 S := by
    apply ConcreteCategory.hom_ext
    intro x
    exact hHomeo.right_inv x
  let descIso : CompHausLike.finiteCoproduct Y ≅ S :=
    ⟨descMap, invMap, hhom_inv, hinv_hom⟩
  exact descIso.symm ≪≫
    (CompHausLike.finiteCoproduct.isColimit Y).coconePointUniqueUpToIso
      (colimit.isColimit (Discrete.functor Y))

end ProfiniteStoneDuality

section StoneDualityCompleteness

/-- In an extremally disconnected profinite space, the closure of any open set is clopen. -/
theorem isClopen_closure_of_isOpen
    {X : Type*} [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X)
    {W : Set X} (hW : IsOpen W) :
    IsClopen (closure W) :=
  ⟨isClosed_closure, hX.extremallyDisconnected.open_closure W hW⟩

/-- In an extremally disconnected profinite space, disjoint open sets have disjoint closures. -/
theorem disjoint_closure_of_disjoint_isOpen
    {X : Type*} [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X)
    {U V : Set X} (hUV : Disjoint U V) (hU : IsOpen U) (hV : IsOpen V) :
    Disjoint (closure U) (closure V) :=
  have := hX.extremallyDisconnected
  ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hUV hU hV

/-- For an extremally disconnected profinite space `X`, `Clopens X` is order-isomorphic to
`RegularOpen X`. -/
@[expose] def clopensOrderIsoRegularOpen
    (X : Type*) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X) :
    Clopens X ≃o RegularOpen X where
  toFun := Clopens.toRegularOpen X
  invFun U := ⟨closure (U : Set X), isClopen_closure_of_isOpen hX U.isOpen⟩
  left_inv C := by
    ext x
    change x ∈ closure ((Clopens.toRegularOpen X C : RegularOpen X) : Set X) ↔ x ∈ (C : Set X)
    rw [Clopens.coe_toRegularOpen, C.isClosed.closure_eq]
  right_inv U := by
    ext x
    have hcl : IsClopen (closure (U : Set X)) := isClopen_closure_of_isOpen hX U.isOpen
    have hmem :
        x ∈ ((Clopens.toRegularOpen X ⟨closure (U : Set X), hcl⟩ : RegularOpen X) : Set X) ↔
          x ∈ closure (U : Set X) :=
      Set.ext_iff.mp (Clopens.coe_toRegularOpen ⟨closure (U : Set X), hcl⟩) x
    have heq : closure (U : Set X) = U := by
      rw [← hcl.isOpen.interior_eq, U.interior_closure_coe]
    exact hmem.trans (by rw [heq])
  map_rel_iff' {C₁ C₂} := by
    change ((Clopens.toRegularOpen X C₁ : RegularOpen X) : Set X) ⊆
        ((Clopens.toRegularOpen X C₂ : RegularOpen X) : Set X) ↔ C₁ ≤ C₂
    rw [Clopens.coe_toRegularOpen, Clopens.coe_toRegularOpen, SetLike.coe_subset_coe]

@[simp]
lemma clopensOrderIsoRegularOpen_apply
    (X : Type*) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X) (C : Clopens X) :
    ((clopensOrderIsoRegularOpen X hX C : RegularOpen X) : Set X) = C := by
  change ((Clopens.toRegularOpen X C : RegularOpen X) : Set X) = C
  exact Clopens.coe_toRegularOpen C

@[simp]
lemma clopensOrderIsoRegularOpen_symm_apply
    (X : Type*) [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X)
    (U : RegularOpen X) :
    ((clopensOrderIsoRegularOpen X hX).symm U : Set X) = closure (U : Set X) := rfl

/-- Stone-duality order completeness: for an extremally disconnected profinite space `X`,
every family `ℱ : Set (Clopens X)` admits a least upper bound in `Clopens X` (given by
`closure (⋃ U ∈ ℱ, (U : Set X))`). -/
theorem exists_isLUB_clopens
    {X : Type*} [TopologicalSpace X] (hX : IsExtremallyDisconnectedProfinite X)
    (ℱ : Set (Clopens X)) :
    ∃ U : Clopens X, IsLUB ℱ U := by
  let W : Set X := ⋃ V ∈ ℱ, (V : Set X)
  have hW_open : IsOpen W := isOpen_biUnion fun V _ ↦ V.isOpen
  refine ⟨⟨closure W, isClopen_closure_of_isOpen hX hW_open⟩, ?_, ?_⟩
  · intro V hV
    rw [← SetLike.coe_subset_coe]
    exact (Set.subset_biUnion_of_mem hV).trans subset_closure
  · intro C hC
    rw [← SetLike.coe_subset_coe]
    exact closure_minimal (Set.iUnion₂_subset fun V hV ↦ (SetLike.coe_subset_coe.mpr (hC hV)))
      C.isClosed

/-- Converse Stone duality for profinite spaces: if `X` is compact Hausdorff totally
disconnected and every subset of `Clopens X` has a least upper bound, then `X` is extremally
disconnected profinite. -/
theorem isExtremallyDisconnectedProfinite_of_clopens_isLUB
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (hlub : ∀ ℱ : Set (Clopens X), ∃ U : Clopens X, IsLUB ℱ U) :
    IsExtremallyDisconnectedProfinite X := by
  have : ExtremallyDisconnected X := ⟨fun W hW ↦ by
    let ℱ : Set (Clopens X) := {U : Clopens X | (U : Set X) ⊆ W}
    obtain ⟨M, hM_lub⟩ := hlub ℱ
    have hWM : W ⊆ (M : Set X) := by
      intro x hx
      obtain ⟨U, hxU, hUW⟩ := profinite_exists_isClopen_subset_of_mem_isOpen hW hx
      exact hM_lub.1 hUW hxU
    have hMW : (M : Set X) ⊆ closure W := by
      by_contra hnot
      obtain ⟨x, hxM, hxcl⟩ := Set.not_subset.mp hnot
      obtain ⟨V, hxV, hVW⟩ :=
        profinite_exists_isClopen_subset_of_mem_isOpen isClosed_closure.isOpen_compl hxcl
      have hM_le : M ≤ M ⊓ Vᶜ := by
        refine hM_lub.2 fun U (hU : (U : Set X) ⊆ W) ↦ le_inf (hM_lub.1 hU) ?_
        rw [← SetLike.coe_subset_coe, Clopens.coe_compl, Set.subset_compl_iff_disjoint_right]
        exact Set.disjoint_left.mpr fun y hyU hyV ↦ hVW hyV (subset_closure (hU hyU))
      have hxMV : x ∈ (M ⊓ Vᶜ : Clopens X) := hM_le hxM
      exact hxMV.2 hxV
    have hcl_eq : closure W = (M : Set X) :=
      Set.Subset.antisymm (closure_minimal hWM M.isClosed) hMW
    rw [hcl_eq]
    exact M.isOpen⟩
  exact isExtremallyDisconnectedProfinite_of_extremallyDisconnected X

/-- Stone-duality equivalence for profinite spaces: a compact Hausdorff totally disconnected
space `X` is extremally disconnected if and only if its clopen Boolean algebra `Clopens X`
has all least upper bounds. -/
theorem isExtremallyDisconnectedProfinite_iff_clopens_isLUB
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    IsExtremallyDisconnectedProfinite X ↔
      ∀ ℱ : Set (Clopens X), ∃ U : Clopens X, IsLUB ℱ U :=
  ⟨fun hX ↦ exists_isLUB_clopens hX,
    fun hlub ↦ isExtremallyDisconnectedProfinite_of_clopens_isLUB hlub⟩

end StoneDualityCompleteness

/-! ### 3. Projective Lifting Along Continuous Surjections Between Compact Hausdorff Spaces -/

section ProjectiveLifting

/-- Projective lifting property: if `P` is extremally disconnected profinite and `π : C(X, Y)`
is a continuous surjection between compact Hausdorff spaces, every continuous map `f : C(P, Y)`
lifts to a continuous map `g : C(P, X)` with `π.comp g = f`. -/
theorem projectiveLift_continuousSurjection
    {P : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    (hP : IsExtremallyDisconnectedProfinite P)
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : C(P, Y)) (π : C(X, Y)) (hπ : Function.Surjective π) :
    ∃ g : C(P, X), π.comp g = f := by
  have : CompactSpace P := hP.compact
  have : T2Space P := hP.t2
  have : ExtremallyDisconnected P := hP.extremallyDisconnected
  let eP : ULift.{max v w} P ≃ₜ P := Homeomorph.ulift
  let eX : ULift.{max u w} X ≃ₜ X := Homeomorph.ulift
  let eY : ULift.{max u v} Y ≃ₜ Y := Homeomorph.ulift
  have : ExtremallyDisconnected (ULift.{max v w} P) := extremallyDisconnected_of_homeo eP.symm
  let f' : ULift.{max v w} P → ULift.{max u v} Y := fun p ↦ ULift.up (f (eP p))
  let π' : ULift.{max u w} X → ULift.{max u v} Y := fun x ↦ ULift.up (π (eX x))
  have hf' : Continuous f' := continuous_uliftUp.comp (f.continuous.comp eP.continuous)
  have hπ' : Continuous π' := continuous_uliftUp.comp (π.continuous.comp eX.continuous)
  have hπ'_surj : Function.Surjective π' := by
    rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨ULift.up x, rfl⟩
  obtain ⟨g', hg'_cont, hg'_eq⟩ := CompactT2.ExtremallyDisconnected.projective hf' hπ' hπ'_surj
  let g : C(P, X) :=
    { toFun := fun p ↦ eX (g' (eP.symm p))
      continuous_toFun := eX.continuous.comp (hg'_cont.comp eP.symm.continuous) }
  refine ⟨g, ?_⟩
  ext p
  have h := congr_arg ULift.down (congr_fun hg'_eq (eP.symm p))
  simpa [g, π', f', eX, eP] using h

/-- Pointwise form of projective lifting along a continuous surjection between compact
Hausdorff spaces. -/
theorem projectiveLift_continuousSurjection_apply
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    (hP : IsExtremallyDisconnectedProfinite P)
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : C(P, Y)) (π : C(X, Y)) (hπ : Function.Surjective π) :
    ∃ g : C(P, X), ∀ p : P, π (g p) = f p := by
  obtain ⟨g, hg⟩ := projectiveLift_continuousSurjection hP f π hπ
  exact ⟨g, fun p ↦ DFunLike.congr_fun hg p⟩

/-- Every continuous surjection `π : C(X, P)` from a compact Hausdorff space `X` onto an
extremally disconnected profinite space `P` admits a continuous section `s : C(P, X)`. -/
theorem exists_continuous_section_of_surjective
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (hP : IsExtremallyDisconnectedProfinite P)
    [CompactSpace X] [T2Space X]
    (π : C(X, P)) (hπ : Function.Surjective π) :
    ∃ s : C(P, X), π.comp s = ContinuousMap.id P := by
  have : CompactSpace P := hP.compact
  have : T2Space P := hP.t2
  exact projectiveLift_continuousSurjection hP (ContinuousMap.id P) π hπ

/-- Gleason's lifting characterization: a compact Hausdorff space `P` is extremally
disconnected profinite if and only if every continuous map from `P` into the target of a
continuous surjection between compact Hausdorff spaces admits a continuous lift. -/
theorem isExtremallyDisconnectedProfinite_iff_projectiveLift
    (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P] :
    IsExtremallyDisconnectedProfinite P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
        [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
        (f : C(P, Y)) (π : C(X, Y)), Function.Surjective π →
          ∃ g : C(P, X), π.comp g = f := by
  refine ⟨fun hP X Y _ _ _ _ _ _ f π hπ ↦ projectiveLift_continuousSurjection hP f π hπ,
    fun hLift ↦ ?_⟩
  rw [isExtremallyDisconnectedProfinite_iff_extremallyDisconnected]
  refine CompactT2.Projective.extremallyDisconnected ?_
  intro X Y _ _ _ _ _ _ f g hf hg hsurj
  let f' : C(P, Y) := ⟨f, hf⟩
  let π' : C(X, Y) := ⟨g, hg⟩
  obtain ⟨h, hh⟩ := hLift f' π' hsurj
  exact ⟨h, h.continuous, DFunLike.ext'_iff.mp hh⟩

/-- Categorical projective lifting in `CompHaus`: any morphism from an extremally disconnected
profinite space `P` to `Y` lifts along an epimorphism `π : X ⟶ Y` in `CompHaus`. -/
noncomputable def compHausLiftOfIsExtremallyDisconnected
    {P X Y : CompHaus.{u}} (hP : IsExtremallyDisconnectedProfinite P)
    (e : P ⟶ Y) (π : X ⟶ Y) [Epi π] :
    P ⟶ X :=
  CompHaus.lift (Z := toStoneanOfIsExtremallyDisconnected P hP) e π

@[simp, reassoc]
lemma compHausLiftOfIsExtremallyDisconnected_comp
    {P X Y : CompHaus.{u}} (hP : IsExtremallyDisconnectedProfinite P)
    (e : P ⟶ Y) (π : X ⟶ Y) [Epi π] :
    compHausLiftOfIsExtremallyDisconnected hP e π ≫ π = e :=
  CompHaus.lift_lifts (Z := toStoneanOfIsExtremallyDisconnected P hP) e π

/-- Categorical projective lifting in `Profinite`: any morphism from an extremally disconnected
profinite space `P` to `Y` lifts along an epimorphism `π : X ⟶ Y` in `Profinite`. -/
noncomputable def profiniteLiftOfIsExtremallyDisconnected
    {P X Y : Profinite.{u}} (hP : IsExtremallyDisconnectedProfinite P)
    (e : P ⟶ Y) (π : X ⟶ Y) [Epi π] :
    P ⟶ X :=
  Profinite.lift (Z := toStoneanOfIsExtremallyDisconnected P hP) e π

@[simp, reassoc]
lemma profiniteLiftOfIsExtremallyDisconnected_comp
    {P X Y : Profinite.{u}} (hP : IsExtremallyDisconnectedProfinite P)
    (e : P ⟶ Y) (π : X ⟶ Y) [Epi π] :
    profiniteLiftOfIsExtremallyDisconnected hP e π ≫ π = e :=
  Profinite.lift_lifts (Z := toStoneanOfIsExtremallyDisconnected P hP) e π

end ProjectiveLifting

/-! ### 4. Stone-Čech Presentation of Gleason Covers -/

section StoneCechGleasonPresentation

/-- The canonical continuous map `Ultrafilter X → X` from the Stone-Čech compactification of
discrete `X` onto a compact Hausdorff space `X`. -/
@[expose] noncomputable def stoneCechSurjection
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    C(Ultrafilter X, X) where
  toFun := Ultrafilter.extend id
  continuous_toFun := continuous_ultrafilter_extend id

lemma stoneCechSurjection_def
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (stoneCechSurjection X : Ultrafilter X → X) = Ultrafilter.extend id := rfl

@[simp]
lemma stoneCechSurjection_apply
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (u : Ultrafilter X) :
    stoneCechSurjection X u = Ultrafilter.extend id u := rfl

lemma stoneCechSurjection_pure
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (x : X) :
    stoneCechSurjection X (pure x) = x :=
  congr_fun (ultrafilter_extend_extends (𝟙 X)) x

/-- The Stone-Čech presentation map `Ultrafilter X → X` is surjective for every compact
Hausdorff space `X`. -/
theorem surjective_stoneCechSurjection
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Function.Surjective (stoneCechSurjection X) :=
  fun x ↦ ⟨pure x, stoneCechSurjection_pure X x⟩

/-- Every extremally disconnected profinite space `P` is a continuous retract of its
Stone-Čech compactification `Ultrafilter P`. -/
theorem isExtremallyDisconnectedProfinite_retract_of_stoneCech
    (P : Type u) [TopologicalSpace P] (hP : IsExtremallyDisconnectedProfinite P) :
    ∃ s : C(P, Ultrafilter P),
      (@stoneCechSurjection P _ hP.compact hP.t2).comp s = ContinuousMap.id P := by
  have : CompactSpace P := hP.compact; have : T2Space P := hP.t2
  exact exists_continuous_section_of_surjective hP (stoneCechSurjection P)
    (surjective_stoneCechSurjection P)

/-- A compact Hausdorff space `X` is extremally disconnected profinite if and only if it is a
continuous retract of its Stone-Čech compactification `Ultrafilter X` along
`stoneCechSurjection X`. -/
theorem isExtremallyDisconnectedProfinite_retract_stoneCech_iff
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsExtremallyDisconnectedProfinite X ↔
      ∃ s : C(X, Ultrafilter X), (stoneCechSurjection X).comp s = ContinuousMap.id X := by
  refine ⟨fun hX ↦ isExtremallyDisconnectedProfinite_retract_of_stoneCech X hX, ?_⟩
  rintro ⟨s, hs⟩
  have hret : ∀ x : X, stoneCechSurjection X (s x) = x := fun x ↦ DFunLike.congr_fun hs x
  have hPre := (isExtremallyDisconnectedProfinite_ultrafilter X).extremallyDisconnected
  have _ : ExtremallyDisconnected X := ⟨fun U hU ↦ by
    let V : Set (Ultrafilter X) := stoneCechSurjection X ⁻¹' U
    have hclV : IsOpen (closure V) :=
      hPre.open_closure V (hU.preimage (stoneCechSurjection X).continuous)
    have hEq : closure U = s ⁻¹' closure V := Set.Subset.antisymm
      (closure_minimal (fun x hx ↦ subset_closure
        (by change stoneCechSurjection X (s x) ∈ U; rwa [hret x]))
        (isClosed_closure.preimage s.continuous))
      (fun x hx ↦ by
        have him : stoneCechSurjection X (s x) ∈ stoneCechSurjection X '' closure V :=
          Set.mem_image_of_mem _ hx
        rw [hret x] at him
        exact ((image_closure_subset_closure_image (stoneCechSurjection X).continuous).trans
          (closure_mono (Set.image_preimage_subset (stoneCechSurjection X) U))) him)
    rw [hEq]; exact hclV.preimage s.continuous⟩
  exact isExtremallyDisconnectedProfinite_of_extremallyDisconnected X

/-- Every Gleason cover `GleasonCover X` is a continuous retract of its Stone-Čech
compactification `Ultrafilter (GleasonCover X)`. -/
theorem gleasonCover_retract_of_stoneCech (X : Type u) [TopologicalSpace X] :
    ∃ s : C(GleasonCover X, Ultrafilter (GleasonCover X)),
      (stoneCechSurjection (GleasonCover X)).comp s = ContinuousMap.id (GleasonCover X) :=
  isExtremallyDisconnectedProfinite_retract_of_stoneCech (GleasonCover X)
    (isExtremallyDisconnectedProfinite_gleasonCover X)

/-- Mutual factorization between the Stone-Čech presentation `Ultrafilter X → X` and the
Gleason cover `GleasonCover X → X`: `stoneCechSurjection X` factors surjectively through
`gleasonCoverMap X`, and `gleasonCoverMap X` lifts to `Ultrafilter X`. Moreover, `GleasonCover X`
embeds as a topological retract of `Ultrafilter X` over `X` (`q ∘ s = id`). -/
theorem gleasonCover_factors_stoneCechPresentation
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (∃ q : C(Ultrafilter X, GleasonCover X),
      (∀ u : Ultrafilter X, gleasonCoverMap X (q u) = stoneCechSurjection X u) ∧
        Function.Surjective q) ∧
    (∃ s : C(GleasonCover X, Ultrafilter X),
      ∀ p : GleasonCover X, stoneCechSurjection X (s p) = gleasonCoverMap X p) ∧
    (∃ (q : C(Ultrafilter X, GleasonCover X)) (s : C(GleasonCover X, Ultrafilter X)),
      (∀ u : Ultrafilter X, gleasonCoverMap X (q u) = stoneCechSurjection X u) ∧
      (∀ p : GleasonCover X, stoneCechSurjection X (s p) = gleasonCoverMap X p) ∧
      q.comp s = ContinuousMap.id (GleasonCover X)) := by
  have hUltra := isExtremallyDisconnectedProfinite_ultrafilter X
  have hGleason := isExtremallyDisconnectedProfinite_gleasonCover X
  obtain ⟨q, hq⟩ := projectiveLift_continuousSurjection_apply hUltra (stoneCechSurjection X)
    ⟨gleasonCoverMap X, continuous_gleasonCoverMap⟩ surjective_gleasonCoverMap
  have hq_surj : Function.Surjective q := by
    have him : IsClosed (q '' Set.univ) := (isCompact_univ.image q.continuous).isClosed
    have hpi : gleasonCoverMap X '' (q '' Set.univ) = Set.univ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and, iff_true]
      obtain ⟨u, rfl⟩ := surjective_stoneCechSurjection X x; exact ⟨u, hq u⟩
    have huniv : q '' Set.univ = Set.univ :=
      isIrreducibleMap_gleasonCoverMap.eq_univ_of_isClosed_of_image_eq_univ him hpi
    rwa [Set.image_univ, Set.range_eq_univ] at huniv
  obtain ⟨s, hs⟩ := projectiveLift_continuousSurjection_apply hGleason
    ⟨gleasonCoverMap X, continuous_gleasonCoverMap⟩ (stoneCechSurjection X)
    (surjective_stoneCechSurjection X)
  have hret : q.comp s = ContinuousMap.id (GleasonCover X) := by
    refine ContinuousMap.ext fun p ↦ ?_
    have hqs : ∀ r : GleasonCover X, gleasonCoverMap X (q (s r)) = gleasonCoverMap X r :=
      fun r ↦ (hq (s r)).trans (hs r)
    have hl := (isIrreducibleMap_gleasonCoverMap (X := X)).eq_gleasonCoverLift_of_comp
      (q.comp s).continuous hqs
    have hr := (isIrreducibleMap_gleasonCoverMap (X := X)).eq_gleasonCoverLift_of_comp
      continuous_id (fun _ ↦ rfl)
    exact congrFun (hl.trans hr.symm) p
  exact ⟨⟨q, hq, hq_surj⟩, ⟨s, hs⟩, ⟨q, s, hq, hs, hret⟩⟩

/-- Every minimal closed surjective subset `K ⊆ Ultrafilter X` for `stoneCechSurjection X`
is canonically homeomorphic over `X` to `TopologicalSpace.GleasonCover X`. -/
theorem minimal_stoneCech_subspace_homeomorph_gleasonCover
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (K : Set (Ultrafilter X)) (hK_closed : IsClosed K)
    (hK_univ : stoneCechSurjection X '' K = Set.univ)
    (hK_min : ∀ K₀ : Set K, K₀ ≠ Set.univ → IsClosed K₀ →
      (K.domRestrict (stoneCechSurjection X) '' K₀ ≠ Set.univ)) :
    ∃ e : K ≃ₜ GleasonCover X,
      ∀ x : K, gleasonCoverMap X (e x) = stoneCechSurjection X x.1 := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have hUltra := isExtremallyDisconnectedProfinite_ultrafilter X
  obtain ⟨q, hq⟩ := projectiveLift_continuousSurjection_apply hUltra (stoneCechSurjection X)
    ⟨gleasonCoverMap X, continuous_gleasonCoverMap⟩ surjective_gleasonCoverMap
  let ρ : K → GleasonCover X := fun x ↦ q x.1
  have hρ_cont : Continuous ρ := q.continuous.comp continuous_subtype_val
  have hρ_surj : Function.Surjective ρ := by
    have him : IsClosed (ρ '' Set.univ) := (isCompact_univ.image hρ_cont).isClosed
    have hpi : gleasonCoverMap X '' (ρ '' Set.univ) = Set.univ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and, iff_true, ρ]
      obtain ⟨u, huK, rfl⟩ := hK_univ ▸ Set.mem_univ x; exact ⟨⟨u, huK⟩, hq u⟩
    have huniv : ρ '' Set.univ = Set.univ :=
      isIrreducibleMap_gleasonCoverMap.eq_univ_of_isClosed_of_image_eq_univ him hpi
    rwa [Set.image_univ, Set.range_eq_univ] at huniv
  have hρ_min : ∀ K₀ : Set K, K₀ ≠ Set.univ → IsClosed K₀ → ρ '' K₀ ≠ Set.univ := by
    intro K₀ hne hclosed him; apply hK_min K₀ hne hclosed
    ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
    have hx : x ∈ gleasonCoverMap X '' (ρ '' K₀) := by
      rw [him, Set.image_univ, Set.range_eq_univ.mpr surjective_gleasonCoverMap]
      exact Set.mem_univ x
    obtain ⟨_, ⟨y, hyK₀, rfl⟩, rfl⟩ := hx; exact ⟨y, hyK₀, (hq y.1).symm⟩
  exact ⟨ExtremallyDisconnected.homeoCompactToT2 hρ_cont hρ_surj hρ_min, fun x ↦ hq x.1⟩

/-- Rainwater–Gleason Stone-Čech presentation theorem: for every compact Hausdorff space `X`,
there exists a minimal closed surjective subset `E ⊆ Ultrafilter X` for `stoneCechSurjection X`,
and `E` is canonically homeomorphic over `X` to `TopologicalSpace.GleasonCover X`. -/
theorem exists_minimal_stoneCech_subspace_homeomorph_gleasonCover
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ (E : Set (Ultrafilter X)), IsClosed E ∧ (stoneCechSurjection X '' E = Set.univ) ∧
      (∀ E₀ : Set E, E₀ ≠ Set.univ → IsClosed E₀ →
        (E.domRestrict (stoneCechSurjection X) '' E₀ ≠ Set.univ)) ∧
      ∃ e : E ≃ₜ GleasonCover X,
        ∀ x : E, gleasonCoverMap X (e x) = stoneCechSurjection X x.1 := by
  obtain ⟨E, hE_compact, hE_univ, hE_min⟩ :=
    exists_compact_surjective_zorn_subset (stoneCechSurjection X).continuous
      (surjective_stoneCechSurjection X)
  have : CompactSpace E := hE_compact
  have hE_closed : IsClosed E := isCompact_iff_compactSpace.mpr hE_compact |>.isClosed
  obtain ⟨e, he⟩ := minimal_stoneCech_subspace_homeomorph_gleasonCover X E hE_closed hE_univ hE_min
  exact ⟨E, hE_closed, hE_univ, hE_min, e, he⟩

/-- Universal minimality of the Gleason cover: every continuous surjection `π : C(P, X)` from an
extremally disconnected profinite space `P` onto a compact Hausdorff space `X` factors
surjectively through `gleasonCoverMap X : GleasonCover X → X`. -/
theorem gleasonCover_universal_minimal_cover
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (hP : IsExtremallyDisconnectedProfinite P) [CompactSpace X] [T2Space X]
    (π : C(P, X)) (hπ : Function.Surjective π) :
    ∃ q : C(P, GleasonCover X),
      (∀ p : P, gleasonCoverMap X (q p) = π p) ∧ Function.Surjective q := by
  have : CompactSpace P := hP.compact
  obtain ⟨q, hq⟩ := projectiveLift_continuousSurjection_apply hP π
    ⟨gleasonCoverMap X, continuous_gleasonCoverMap⟩ surjective_gleasonCoverMap
  refine ⟨q, hq, ?_⟩
  have him : IsClosed (q '' Set.univ) := (isCompact_univ.image q.continuous).isClosed
  have hpi : gleasonCoverMap X '' (q '' Set.univ) = Set.univ := by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and, iff_true]
    obtain ⟨p, rfl⟩ := hπ x; exact ⟨p, hq p⟩
  have huniv : q '' Set.univ = Set.univ :=
    isIrreducibleMap_gleasonCoverMap.eq_univ_of_isClosed_of_image_eq_univ him hpi
  rwa [Set.image_univ, Set.range_eq_univ] at huniv

/-- Any irreducible continuous surjection `π : P → X` from an extremally disconnected profinite
space `P` onto a compact Hausdorff space `X` induces a homeomorphism `P ≃ₜ GleasonCover X`
intertwining `gleasonCoverMap X` and `π`. -/
noncomputable def gleasonCoverHomeomorphOverOfIsIrreducibleMap
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (hP : IsExtremallyDisconnectedProfinite P) [T2Space X]
    (π : C(P, X)) (hπ : IsIrreducibleMap π) : P ≃ₜ GleasonCover X :=
  have _ := hP.compact; have _ := hP.t2; have _ := hP.extremallyDisconnected
  (gleasonCoverHomeomorphOfExtremallyDisconnected (X := P)).symm.trans hπ.gleasonCoverHomeomorph

/-- Fiberwise compatibility of `gleasonCoverHomeomorphOverOfIsIrreducibleMap` with `π`. -/
lemma gleasonCoverHomeomorphOverOfIsIrreducibleMap_spec
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (hP : IsExtremallyDisconnectedProfinite P) [CompactSpace X] [T2Space X]
    (π : C(P, X)) (hπ : IsIrreducibleMap π) (p : P) :
    gleasonCoverMap X (gleasonCoverHomeomorphOverOfIsIrreducibleMap hP π hπ p) = π p := by
  have _ := hP.compact; have _ := hP.t2; have _ := hP.extremallyDisconnected
  change gleasonCoverMap X
    (hπ.gleasonCoverHomeomorph ((gleasonCoverHomeomorphOfExtremallyDisconnected (X := P)).symm p)) =
    π p
  rw [hπ.gleasonCoverMap_gleasonCoverHomeomorph]
  have h1 : gleasonCoverMap P ((gleasonCoverHomeomorphOfExtremallyDisconnected (X := P)).symm p) =
      p := by
    have h0 := gleasonCoverHomeomorphOfExtremallyDisconnected_apply
      ((gleasonCoverHomeomorphOfExtremallyDisconnected (X := P)).symm p)
    simpa only [Homeomorph.apply_symm_apply] using h0.symm
  rw [h1]

end StoneCechGleasonPresentation

/-! ### 5. The Clausen–Scholze Sheaf Simplification on `Stonean` -/

section ClausenScholzeSimplification

/-- A presheaf `F : Stonean.{u}ᵒᵖ ⥤ A` is a sheaf for the extensive topology on `Stonean` if
and only if `F` preserves finite products. -/
theorem extensiveSheafStonean_iff_preservesFiniteProducts
    {A : Type*} [Category* A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (extensiveTopology Stonean.{u}) F ↔ PreservesFiniteProducts F :=
  Presheaf.isSheaf_iff_preservesFiniteProducts F

/-- A presheaf `F : Stonean.{u}ᵒᵖ ⥤ A` is a sheaf for the coherent topology on `Stonean` if and
only if it is a sheaf for the extensive topology on `Stonean`. -/
theorem coherentSheafStonean_iff_extensiveSheaf
    {A : Type*} [Category* A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      Presheaf.IsSheaf (extensiveTopology Stonean.{u}) F :=
  (Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F).trans
    (extensiveSheafStonean_iff_preservesFiniteProducts F).symm

/-- A presheaf `F : Stonean.{u}ᵒᵖ ⥤ A` is a sheaf for the coherent topology on `Stonean` if and
only if `F` preserves finite products. -/
theorem coherentSheafStonean_iff_preservesFiniteProducts
    {A : Type*} [Category* A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔ PreservesFiniteProducts F :=
  (coherentSheafStonean_iff_extensiveSheaf F).trans
    (extensiveSheafStonean_iff_preservesFiniteProducts F)

private noncomputable def opCoproductCone {C : Type*} [Category* C]
    {n : ℕ} (S : Fin n → C) [HasCoproduct S] :
    Cone (Discrete.functor (fun i : Fin n ↦ op (S i))) where
  pt := op (∐ S)
  π :=
    { app := fun ⟨i⟩ ↦ (Sigma.ι S i).op
      naturality := fun {j k} f ↦ by
        rcases j with ⟨j⟩; rcases k with ⟨k⟩
        obtain rfl : j = k := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp }

private noncomputable def isLimitOpCoproductCone {C : Type*} [Category* C]
    {n : ℕ} (S : Fin n → C) [HasCoproduct S] :
    IsLimit (opCoproductCone S) :=
  IsLimit.mk (fun s ↦ (Sigma.desc fun i ↦ (s.π.app ⟨i⟩).unop).op)
    (fun s ⟨i⟩ ↦ Quiver.Hom.unop_inj (Sigma.ι_comp_desc _ i))
    (fun s m hm ↦ Quiver.Hom.unop_inj (Sigma.hom_ext (g₁ := m.unop)
      (g₂ := Sigma.desc fun i ↦ (s.π.app ⟨i⟩).unop) fun i ↦ by
        have h : (Sigma.ι S i ≫ m.unop).op = (s.π.app ⟨i⟩).unop.op := hm ⟨i⟩
        rw [Sigma.ι_comp_desc]; exact Quiver.Hom.op_inj h))

/-- A presheaf `F : Stonean.{u}ᵒᵖ ⥤ A` preserves all finite products if and only if for every
`n : ℕ` and `S : Fin n → Stonean.{u}`, the restriction cone on `F(∐ S)` is a product fan. -/
theorem preservesFiniteProducts_iff_finiteDisjointUnion
    {A : Type*} [Category* A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    PreservesFiniteProducts F ↔
      ∀ (n : ℕ) (S : Fin n → Stonean.{u}),
        Nonempty (IsLimit (Fan.mk (F.obj ⟨∐ S⟩) (fun i ↦ F.map (Sigma.ι S i).op))) := by
  refine ⟨fun h n S ↦ ?_, fun h ↦ ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩⟩
  · have hc : IsLimit (F.mapCone (opCoproductCone S)) :=
      isLimitOfPreserves F (isLimitOpCoproductCone S)
    let eF : Discrete.functor (fun i : Fin n ↦ op (S i)) ⋙ F ≅
        Discrete.functor (fun i : Fin n ↦ F.obj ⟨S i⟩) := Discrete.natIso fun ⟨i⟩ ↦ Iso.refl _
    let c' := (Cone.postcompose eF.hom).obj (F.mapCone (opCoproductCone S))
    have hc' : IsLimit c' := (IsLimit.postcomposeHomEquiv eF _).2 hc
    let iso : c' ≅ Fan.mk (F.obj ⟨∐ S⟩) (fun i ↦ F.map (Sigma.ι S i).op) :=
      Cone.ext (Iso.refl _) fun ⟨i⟩ ↦ by simp [c', opCoproductCone, eF]
    exact ⟨IsLimit.ofIsoLimit hc' iso⟩
  · let S : Fin n → Stonean.{u} := fun i ↦ (K.obj ⟨i⟩).unop
    obtain ⟨hlim⟩ := h n S
    let eF : Discrete.functor (fun i : Fin n ↦ op (S i)) ⋙ F ≅
        Discrete.functor (fun i : Fin n ↦ F.obj ⟨S i⟩) := Discrete.natIso fun ⟨i⟩ ↦ Iso.refl _
    let c' := (Cone.postcompose eF.hom).obj (F.mapCone (opCoproductCone S))
    let iso : Fan.mk (F.obj ⟨∐ S⟩) (fun i ↦ F.map (Sigma.ι S i).op) ≅ c' :=
      Cone.ext (Iso.refl _) fun ⟨i⟩ ↦ by simp [c', opCoproductCone, eF]
    have hc : IsLimit (F.mapCone (opCoproductCone S)) :=
      (IsLimit.postcomposeHomEquiv eF _).1 (IsLimit.ofIsoLimit hlim iso)
    have : PreservesLimit (Discrete.functor (fun i : Fin n ↦ op (S i))) F :=
      preservesLimit_of_preserves_limit_cone (isLimitOpCoproductCone S) hc
    let eK : Discrete.functor (fun i : Fin n ↦ op (S i)) ≅ K :=
      Discrete.natIso fun ⟨i⟩ ↦ Iso.refl _
    exact preservesLimit_of_iso_diagram F eK

/-- Clausen–Scholze simplification: a presheaf `F : Stonean.{u}ᵒᵖ ⥤ A` is a sheaf for the
coherent Grothendieck topology on `Stonean` if and only if `F` sends every finite coproduct
(disjoint union) `∐ S` in `Stonean` to a product limit fan in `A`. -/
theorem finiteDisjointUnion_sheafCondition_iff
    {A : Type*} [Category* A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      ∀ (n : ℕ) (S : Fin n → Stonean.{u}),
        Nonempty (IsLimit (Fan.mk (F.obj ⟨∐ S⟩) (fun i ↦ F.map (Sigma.ι S i).op))) :=
  (coherentSheafStonean_iff_preservesFiniteProducts F).trans
    (preservesFiniteProducts_iff_finiteDisjointUnion F)

/-- Type-valued Clausen–Scholze simplification: a presheaf of sets `F : Stonean.{u}ᵒᵖ ⥤ Type v`
is a coherent sheaf on `Stonean` if and only if for every finite family `S : Fin n → Stonean.{u}`,
restriction along the coproduct inclusions induces a bijection `F(∐ S) ≃ Π i, F(S i)`. -/
theorem finiteDisjointUnion_sheafCondition_types_iff
    (F : Stonean.{u}ᵒᵖ ⥤ Type v) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      ∀ (n : ℕ) (S : Fin n → Stonean.{u}),
        Function.Bijective (fun (x : F.obj ⟨∐ S⟩) (i : Fin n) ↦ F.map (Sigma.ι S i).op x) := by
  rw [finiteDisjointUnion_sheafCondition_iff]
  refine forall₂_congr fun n S ↦ ?_
  let fan := Fan.mk (F.obj ⟨∐ S⟩) (fun i ↦ F.map (Sigma.ι S i).op)
  rw [Types.isLimit_iff_bijective_sectionOfCone fan]
  let e : (Discrete.functor (fun i : Fin n ↦ F.obj ⟨S i⟩)).sections ≃
      (∀ i : Fin n, F.obj ⟨S i⟩) :=
    { toFun := fun s i ↦ s.1 ⟨i⟩
      invFun := fun g ↦ ⟨fun ⟨i⟩ ↦ g i, fun {j k} f ↦ by
        rcases j with ⟨j⟩; rcases k with ⟨k⟩
        have hjk : j = k := Discrete.eq_of_hom f; subst hjk
        have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp⟩
      left_inv := fun s ↦ by ext ⟨i⟩; rfl
      right_inv := fun g ↦ rfl }
  have hcomp : (fun (x : F.obj ⟨∐ S⟩) (i : Fin n) ↦ F.map (Sigma.ι S i).op x) =
      e ∘ Types.sectionOfCone fan := rfl
  rw [hcomp]
  exact (Function.Bijective.of_comp_iff' e.bijective (Types.sectionOfCone fan)).symm

/-- Equivalence between condensed objects in `A` (`Condensed.{u} A`) and extensive sheaves on
`Stonean.{u}` (presheaves turning finite disjoint unions into finite products). -/
noncomputable def condensedEquivStoneanExtensiveSheaf
    (A : Type*) [Category* A]
    [∀ X : CompHaus.{u}ᵒᵖ, HasLimitsOfShape (StructuredArrow X Stonean.toCompHaus.op) A] :
    Condensed.{u} A ≌ Sheaf (extensiveTopology Stonean.{u}) A :=
  (Condensed.StoneanCompHaus.equivalence A).symm.trans Presheaf.coherentExtensiveEquivalence

/-- Non-vacuity witness for the Clausen–Scholze simplification: for every `T : Stonean.{u}`,
the restricted Yoneda presheaf `Stonean.toCompHaus.op ⋙ T.toCondensed.obj` sends finite
disjoint unions in `Stonean` to product limit fans. -/
theorem stoneanYoneda_finiteDisjointUnion_witness (T : Stonean.{u}) :
    ∀ (n : ℕ) (S : Fin n → Stonean.{u}),
      Nonempty (IsLimit (Fan.mk ((Stonean.toCompHaus.op ⋙ T.toCondensed.obj).obj ⟨∐ S⟩)
        (fun i ↦ (Stonean.toCompHaus.op ⋙ T.toCondensed.obj).map (Sigma.ι S i).op))) := by
  rw [← finiteDisjointUnion_sheafCondition_iff]
  exact Condensed.isSheafStonean T.toCondensed

end ClausenScholzeSimplification

/-! ### 6. Profinite Čech Exactness and Nöbeling Splitting on `LocallyConstant _ ℤ` -/

section ProfiniteCechSplitting

/-- Pullback of `ℤ`-valued locally constant functions along a morphism of profinite spaces. -/
@[expose] def profiniteLocallyConstantComap {X Y : Profinite.{u}} (f : X ⟶ Y) :
    LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant X ℤ where
  toFun g := ⟨fun x ↦ g (f x), g.isLocallyConstant.comp_continuous f.hom.hom.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma profiniteLocallyConstantComap_apply {X Y : Profinite.{u}} (f : X ⟶ Y)
    (g : LocallyConstant Y ℤ) (x : X) :
    profiniteLocallyConstantComap f g x = g (f x) := rfl

/-- Exactness of the degree-1 Čech complex of `ℤ`-valued locally constant functions along any
continuous surjection `π : S ⟶ X` of profinite spaces. -/
theorem profinite_cech_exact {S X : Profinite.{u}} (π : S ⟶ X)
    (hπ : Function.Surjective π)
    (h : LocallyConstant { p : S × S // π p.1 = π p.2 } ℤ)
    (hcocycle : ∀ (s₁ s₂ s₃ : S) (h12 : π s₁ = π s₂) (h23 : π s₂ = π s₃),
      h ⟨(s₁, s₂), h12⟩ + h ⟨(s₂, s₃), h23⟩ = h ⟨(s₁, s₃), h12.trans h23⟩) :
    ∃ f : LocallyConstant S ℤ, ∀ (s₁ s₂ : S) (h12 : π s₁ = π s₂),
      f s₁ - f s₂ = h ⟨(s₁, s₂), h12⟩ := by
  classical
  let P := { p : S × S // π p.1 = π p.2 }
  have hPclosed : IsClosed { p : S × S | π p.1 = π p.2 } :=
    isClosed_eq (π.hom.hom.continuous.comp continuous_fst)
      (π.hom.hom.continuous.comp continuous_snd)
  have _ : CompactSpace P := isCompact_iff_compactSpace.mp hPclosed.isCompact
  have hbox (p : P) : ∃ (U W : Clopens S), p.1.1 ∈ U ∧ p.1.2 ∈ W ∧
      ∀ q : P, q.1.1 ∈ U → q.1.2 ∈ W → h q = h p := by
    obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp (h.isLocallyConstant.isOpen_fiber (h p))
    have hpO : p.1 ∈ O := (Set.ext_iff.mp hOeq p).mpr rfl
    obtain ⟨O₁, O₂, hO₁, hO₂, hp1, hp2, hsub⟩ := isOpen_prod_iff.mp hOopen p.1.1 p.1.2 hpO
    obtain ⟨U, hpU, hUO₁⟩ := profinite_exists_isClopen_subset_of_mem_isOpen hO₁ hp1
    obtain ⟨W, hpW, hWO₂⟩ := profinite_exists_isClopen_subset_of_mem_isOpen hO₂ hp2
    refine ⟨U, W, hpU, hpW, fun q hq1 hq2 ↦ ?_⟩
    have hqO : q.1 ∈ O := hsub ⟨hUO₁ hq1, hWO₂ hq2⟩
    have hqmem : q ∈ {x | h.toFun x = h p} := hOeq ▸ hqO
    exact hqmem
  choose U W hUmem hWmem hconst using hbox
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : P ↦ { q : P | q.1.1 ∈ U p ∧ q.1.2 ∈ W p })
    (fun p ↦ ((U p).isOpen.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((W p).isOpen.preimage (continuous_snd.comp continuous_subtype_val)))
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hUmem p, hWmem p⟩)
  let ι := (F → Bool) × (F → Bool); let _ : Fintype ι := inferInstance
  let φ : S → ι := fun s ↦ (fun p ↦ decide (s ∈ U p.1), fun p ↦ decide (s ∈ W p.1))
  have hφ_lc : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_isOpen_fiber]; intro a
    have hEq : φ ⁻¹' {a} =
        (⋂ p : F, if a.1 p then (U p.1 : Set S) else (U p.1 : Set S)ᶜ) ∩
        (⋂ p : F, if a.2 p then (W p.1 : Set S) else (W p.1 : Set S)ᶜ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, φ]
      rw [Prod.ext_iff, funext_iff, funext_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p ↦ by
          have hp := h1 p; dsimp only at hp; cases ha : a.1 p <;> simpa [ha] using hp,
        fun p ↦ by
          have hp := h2 p; dsimp only at hp; cases ha : a.2 p <;> simpa [ha] using hp⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun p ↦ by have hp := h1 p; cases ha : a.1 p <;> simpa [ha] using hp,
          fun p ↦ by have hp := h2 p; cases ha : a.2 p <;> simpa [ha] using hp⟩⟩
    rw [hEq]
    exact (isOpen_iInter_of_finite fun p ↦ by
      split_ifs <;> first | exact (U p.1).isOpen | exact (U p.1).isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite fun p ↦ by
        split_ifs <;> first | exact (W p.1).isOpen | exact (W p.1).isClosed.isOpen_compl)
  have hφ_const : ∀ {s₁ s₂ t₁ t₂ : S} (hs : π s₁ = π s₂) (ht : π t₁ = π t₂),
      φ s₁ = φ t₁ → φ s₂ = φ t₂ → h ⟨(s₁, s₂), hs⟩ = h ⟨(t₁, t₂), ht⟩ := by
    intro s₁ s₂ t₁ t₂ hs ht h1 h2
    have hmem := hFcov (Set.mem_univ (⟨(s₁, s₂), hs⟩ : P))
    simp only [Set.mem_iUnion] at hmem; obtain ⟨p, hpF, hs1, hs2⟩ := hmem
    have ht1 : t₁ ∈ U p := by simpa [φ, hs1] using (congrArg (fun a : ι ↦ a.1 ⟨p, hpF⟩) h1).symm
    have ht2 : t₂ ∈ W p := by simpa [φ, hs2] using (congrArg (fun a : ι ↦ a.2 ⟨p, hpF⟩) h2).symm
    exact (hconst p ⟨(s₁, s₂), hs⟩ hs1 hs2).trans (hconst p ⟨(t₁, t₂), ht⟩ ht1 ht2).symm
  let img (a : ι) : Set X := π '' (φ ⁻¹' {a})
  have himg_closed (a : ι) : IsClosed (img a) :=
    ((isClosed_singleton.preimage hφ_lc.continuous).isCompact.image π.hom.hom.continuous).isClosed
  let O (x : X) : Set X := (⋃ (a : ι) (_ : x ∉ img a), img a)ᶜ
  have hO_open (x : X) : IsOpen (O x) :=
    (isClosed_iUnion_of_finite fun a ↦ isClosed_iUnion_of_finite fun _ ↦ himg_closed a).isOpen_compl
  have hO_cover : (⋃ x : X, O x) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨x, by
      simp only [O, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact fun a h ha ↦ h ha⟩
  obtain ⟨r, D, hDref_ex⟩ :=
    profinite_openCover_refines_finiteClopenDecomposition O hO_open hO_cover
  choose xOf hDref using hDref_ex; choose s₀ hs₀ using fun c : Fin r ↦ hπ (xOf c)
  let val (c : Fin r) (a : ι) : ℤ :=
    if hca : ∃ t : S, φ t = a ∧ π t = xOf c then
      h ⟨(hca.choose, s₀ c), hca.choose_spec.2.trans (hs₀ c).symm⟩
    else 0
  refine ⟨⟨fun s ↦ val (D.indexOf (π s)) (φ s), ?_⟩, fun s₁ s₂ h12 ↦ ?_⟩
  · have hD_lc : IsLocallyConstant (fun s : S ↦ D.indexOf (π s)) :=
      D.toLocallyConstant.isLocallyConstant.comp_continuous π.hom.hom.continuous
    exact (hD_lc.prodMk hφ_lc).comp (fun p : Fin r × ι ↦ val p.1 p.2)
  · dsimp; let c := D.indexOf (π s₁); rw [congrArg D.indexOf h12.symm]
    have hmem_O : π s₁ ∈ O (xOf c) := hDref c (D.mem_part_indexOf (π s₁))
    have hex1 : ∃ t : S, φ t = φ s₁ ∧ π t = xOf c := by
      by_contra hno; exact hmem_O (Set.mem_iUnion.mpr ⟨φ s₁, Set.mem_iUnion.mpr
        ⟨fun ⟨t, ht, hπt⟩ ↦ hno ⟨t, ht, hπt⟩, ⟨s₁, rfl, rfl⟩⟩⟩)
    have hex2 : ∃ t : S, φ t = φ s₂ ∧ π t = xOf c := by
      by_contra hno; exact hmem_O (Set.mem_iUnion.mpr ⟨φ s₂, Set.mem_iUnion.mpr
        ⟨fun ⟨t, ht, hπt⟩ ↦ hno ⟨t, ht, hπt⟩, ⟨s₂, rfl, h12.symm⟩⟩⟩)
    have hv1 : val c (φ s₁) = h ⟨(hex1.choose, s₀ c), hex1.choose_spec.2.trans (hs₀ c).symm⟩ := by
      simp only [val, hex1, ↓reduceDIte]
    have hv2 : val c (φ s₂) = h ⟨(hex2.choose, s₀ c), hex2.choose_spec.2.trans (hs₀ c).symm⟩ := by
      simp only [val, hex2, ↓reduceDIte]
    change val c (φ s₁) - val c (φ s₂) = _; rw [hv1, hv2]
    have ht1 := hex1.choose_spec; have ht2 := hex2.choose_spec
    have hEq := hφ_const h12 (ht1.2.trans ht2.2.symm) ht1.1.symm ht2.1.symm
    have hcoc := hcocycle hex1.choose hex2.choose (s₀ c) (ht1.2.trans ht2.2.symm)
      (ht2.2.trans (hs₀ c).symm)
    rw [hEq]; omega

private lemma profinite_locallyConstant_descend {S X : Profinite.{u}} (π : S ⟶ X)
    (hπ : Function.Surjective π) (w : LocallyConstant S ℤ)
    (hw : ∀ b₁ b₂ : S, π b₁ = π b₂ → w b₁ = w b₂) :
    ∃ g : LocallyConstant X ℤ, profiniteLocallyConstantComap π g = w := by
  have hw_lc : IsLocallyConstant (fun x : X ↦ w (hπ x).choose) := by
    rw [IsLocallyConstant.iff_isOpen_fiber]; intro z
    have hcl : IsClosed (π '' (w ⁻¹' {z}ᶜ)) :=
      (((isClosed_discrete ({z}ᶜ : Set ℤ)).preimage w.isLocallyConstant.continuous).isCompact.image
        π.hom.hom.continuous).isClosed
    have hEq : (fun x : X ↦ w (hπ x).choose) ⁻¹' {z} = (π '' (w ⁻¹' {z}ᶜ))ᶜ := by
      ext x; obtain ⟨b, rfl⟩ := hπ x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_image]
      rw [hw _ b (hπ (π b)).choose_spec]
      exact ⟨fun h ⟨c, hc, hcb⟩ ↦ hc ((hw c b hcb).trans h),
        fun hno ↦ by_contra fun hne ↦ hno ⟨b, hne, rfl⟩⟩
    rw [hEq]; exact hcl.isOpen_compl
  refine ⟨⟨fun x ↦ w (hπ x).choose, hw_lc⟩, ?_⟩
  ext b; rw [profiniteLocallyConstantComap_apply]; exact hw _ b (hπ (π b)).choose_spec

private lemma profinite_comap_retraction {S X : Profinite.{u}} (π : S ⟶ X)
    (hπ : Function.Surjective π) :
    ∃ r : LocallyConstant S ℤ →ₗ[ℤ] LocallyConstant X ℤ,
      r.comp (profiniteLocallyConstantComap π) = LinearMap.id := by
  let _ : CompactSpace { p : S × S // π p.1 = π p.2 } := isCompact_iff_compactSpace.mp
    (isClosed_eq (π.hom.hom.continuous.comp continuous_fst)
      (π.hom.hom.continuous.comp continuous_snd)).isCompact
  let P : Profinite.{u} := Profinite.of { p : S × S // π p.1 = π p.2 }
  let p₁ : P ⟶ S := CompHausLike.ofHom _ ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let p₂ : P ⟶ S := CompHausLike.ofHom _ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩
  let d := profiniteLocallyConstantComap p₁ - profiniteLocallyConstantComap p₂
  have _ : Module.Free ℤ (LocallyConstant P ℤ) := LocallyConstant.freeOfProfinite P
  have _ : Module.Free ℤ (LinearMap.range d) := Submodule.free_of_isPrincipalIdealRing _
  have _ : Module.Projective ℤ (LinearMap.range d) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
  have hπ_inj : Function.Injective (profiniteLocallyConstantComap π) := fun g₁ g₂ hg ↦ by
    ext x; obtain ⟨a, rfl⟩ := hπ x
    simpa [profiniteLocallyConstantComap_apply] using DFunLike.congr_fun hg a
  have hdesc (f : LocallyConstant S ℤ) : ∃ g : LocallyConstant X ℤ,
      profiniteLocallyConstantComap π g = f - s (d.rangeRestrict f) :=
    profinite_locallyConstant_descend π hπ (f - s (d.rangeRestrict f)) fun b₁ b₂ hEq ↦ by
      have hds : d (s (d.rangeRestrict f)) = d f :=
        congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict f))
      have hd0 : d (f - s (d.rangeRestrict f)) = 0 := by rw [map_sub, hds, sub_self]
      have h0 := DFunLike.congr_fun hd0 ⟨(b₁, b₂), hEq⟩
      simp only [d, LinearMap.sub_apply, LocallyConstant.coe_sub, LocallyConstant.coe_zero,
        Pi.sub_apply, Pi.zero_apply, profiniteLocallyConstantComap_apply] at h0
      exact sub_eq_zero.mp h0
  choose rFun hrFun using hdesc
  refine ⟨{ toFun := rFun
            map_add' := fun f₁ f₂ ↦ hπ_inj (by
              rw [map_add, hrFun, hrFun, hrFun, map_add, map_add]; abel)
            map_smul' := fun c f ↦ hπ_inj (by
              rw [map_zsmul, hrFun, hrFun, map_zsmul, map_zsmul, smul_sub]; rfl) }, ?_⟩
  apply LinearMap.ext; intro g; apply hπ_inj
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change profiniteLocallyConstantComap π (rFun (profiniteLocallyConstantComap π g)) = _; rw [hrFun]
  have hd0 : d.rangeRestrict (profiniteLocallyConstantComap π g) = 0 := by
    apply Subtype.ext; ext ⟨⟨a₁, a₂⟩, hEq⟩
    simp only [d, LinearMap.codRestrict_apply, LinearMap.sub_apply, LocallyConstant.coe_sub,
      Pi.sub_apply, profiniteLocallyConstantComap_apply, ZeroMemClass.coe_zero,
      LocallyConstant.coe_zero, Pi.zero_apply]
    change g (π a₁) - g (π a₂) = 0; rw [hEq, sub_self]
  rw [hd0, map_zero, sub_zero]

/-- Contracting homotopy for the Čech resolution of `LocallyConstant _ ℤ` along a profinite
presentation `T ⇉ S ↠ X`: by Nöbeling's theorem and freeness of submodules over `ℤ`, there exist
`ℤ`-linear retractions `r : C(S, ℤ) → C(X, ℤ)` and `t : C(T, ℤ) → C(S, ℤ)` satisfying
`r ∘ π* = id` and `t ∘ (p₁* - p₂*) = id - π* ∘ r`. -/
theorem profinite_cech_splitting {S T X : Profinite.{u}} (π : S ⟶ X)
    (hπ : Function.Surjective π)
    (p₁ p₂ : T ⟶ S) (hp : p₁ ≫ π = p₂ ≫ π)
    (hT : ∀ s₁ s₂ : S, π s₁ = π s₂ → ∃ t : T, p₁ t = s₁ ∧ p₂ t = s₂) :
    ∃ (r : LocallyConstant S ℤ →ₗ[ℤ] LocallyConstant X ℤ)
      (t : LocallyConstant T ℤ →ₗ[ℤ] LocallyConstant S ℤ),
      r.comp (profiniteLocallyConstantComap π) = LinearMap.id ∧
      t.comp (profiniteLocallyConstantComap p₁ - profiniteLocallyConstantComap p₂) =
        LinearMap.id - (profiniteLocallyConstantComap π).comp r := by
  let _ : CompactSpace { p : S × S // π p.1 = π p.2 } := isCompact_iff_compactSpace.mp
    (isClosed_eq (π.hom.hom.continuous.comp continuous_fst)
      (π.hom.hom.continuous.comp continuous_snd)).isCompact
  let _ : CompactSpace { p : S × (S × S) // π p.1 = π p.2.1 ∧ π p.2.1 = π p.2.2 } :=
    isCompact_iff_compactSpace.mp ((isClosed_eq (π.hom.hom.continuous.comp continuous_fst)
      (π.hom.hom.continuous.comp (continuous_fst.comp continuous_snd))).inter
      (isClosed_eq (π.hom.hom.continuous.comp (continuous_fst.comp continuous_snd))
        (π.hom.hom.continuous.comp (continuous_snd.comp continuous_snd)))).isCompact
  let _ : T2Space { p : S × (S × S) // π p.1 = π p.2.1 ∧ π p.2.1 = π p.2.2 } := inferInstance
  let _ : TotallyDisconnectedSpace
      { p : S × (S × S) // π p.1 = π p.2.1 ∧ π p.2.1 = π p.2.2 } := inferInstance
  let P : Profinite.{u} := Profinite.of { p : S × S // π p.1 = π p.2 }
  let P3 : Profinite.{u} :=
    Profinite.of { p : S × (S × S) // π p.1 = π p.2.1 ∧ π p.2.1 = π p.2.2 }
  let q₁ : P ⟶ S := CompHausLike.ofHom _ ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let q₂ : P ⟶ S := CompHausLike.ofHom _ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩
  let ρ : T ⟶ P := CompHausLike.ofHom _
    ⟨fun t ↦ ⟨(p₁ t, p₂ t), congrArg (fun φ : T ⟶ X ↦ φ t) hp⟩,
      Continuous.subtype_mk (p₁.hom.hom.continuous.prodMk p₂.hom.hom.continuous) _⟩
  have hρ_surj : Function.Surjective ρ := fun ⟨⟨s₁, s₂⟩, hEq⟩ ↦ by
    obtain ⟨t, ht1, ht2⟩ := hT s₁ s₂ hEq; exact ⟨t, Subtype.ext (Prod.ext ht1 ht2)⟩
  let d := profiniteLocallyConstantComap q₁ - profiniteLocallyConstantComap q₂
  let πStar := profiniteLocallyConstantComap π; let K := LinearMap.range d
  have _ : Module.Free ℤ (LocallyConstant P ℤ) := LocallyConstant.freeOfProfinite P
  have _ : Module.Free ℤ (LocallyConstant P3 ℤ) := LocallyConstant.freeOfProfinite P3
  have _ : Module.Free ℤ K := Submodule.free_of_isPrincipalIdealRing K
  have _ : Module.Projective ℤ K := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
  obtain ⟨r₀, hr₀⟩ := profinite_comap_retraction π hπ
  let r := r₀.comp (LinearMap.id - s.comp d.rangeRestrict)
  have hr_id : r.comp πStar = LinearMap.id := by
    ext g a
    have hd0 : d.rangeRestrict (πStar g) = 0 := by
      apply Subtype.ext; ext ⟨⟨a₁, a₂⟩, hEq⟩
      simp only [d, πStar, LinearMap.codRestrict_apply, LinearMap.sub_apply,
        LocallyConstant.coe_sub, Pi.sub_apply, profiniteLocallyConstantComap_apply,
        ZeroMemClass.coe_zero, LocallyConstant.coe_zero, Pi.zero_apply]
      change g (π a₁) - g (π a₂) = 0; rw [hEq, sub_self]
    change (r₀ (πStar g - s (d.rangeRestrict (πStar g)))) a = g a
    rw [hd0, map_zero, sub_zero]; exact DFunLike.congr_fun (LinearMap.congr_fun hr₀ g) a
  have hsplit : πStar.comp r + s.comp d.rangeRestrict = LinearMap.id := by
    ext f a
    have hds : d (s (d.rangeRestrict f)) = d f :=
      congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict f))
    have hd0 : d (f - s (d.rangeRestrict f)) = 0 := by rw [map_sub, hds, sub_self]
    obtain ⟨g, hg⟩ := profinite_locallyConstant_descend π hπ (f - s (d.rangeRestrict f))
      fun b₁ b₂ hEq ↦ by
        have h0 := DFunLike.congr_fun hd0 ⟨(b₁, b₂), hEq⟩
        simp only [d, LinearMap.sub_apply, LocallyConstant.coe_sub, LocallyConstant.coe_zero,
          Pi.sub_apply, Pi.zero_apply, profiniteLocallyConstantComap_apply] at h0
        exact sub_eq_zero.mp h0
    have hrg : r f = g := by
      change r₀ (f - s (d.rangeRestrict f)) = g; rw [← hg]; exact LinearMap.congr_fun hr₀ g
    change (πStar (r f)) a + (s (d.rangeRestrict f)) a = f a
    rw [hrg, hg]; simp only [LocallyConstant.coe_sub, Pi.sub_apply]; omega
  let f12 : P3 ⟶ P := CompHausLike.ofHom _ ⟨fun p ↦ ⟨(p.1.1, p.1.2.1), p.2.1⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  let f23 : P3 ⟶ P := CompHausLike.ofHom _ ⟨fun p ↦ ⟨(p.1.2.1, p.1.2.2), p.2.2⟩,
    Continuous.subtype_mk ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  let f13 : P3 ⟶ P := CompHausLike.ofHom _ ⟨fun p ↦ ⟨(p.1.1, p.1.2.2), p.2.1.trans p.2.2⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  let δ := profiniteLocallyConstantComap f12 + profiniteLocallyConstantComap f23 -
    profiniteLocallyConstantComap f13
  have hker : LinearMap.ker δ = K := by
    ext h; constructor
    · intro hδ
      obtain ⟨f, hf⟩ := profinite_cech_exact π hπ h fun s₁ s₂ s₃ h12 h23 ↦ by
        have h0 := DFunLike.congr_fun hδ ⟨(s₁, s₂, s₃), h12, h23⟩
        simp only [δ, LinearMap.sub_apply, LinearMap.add_apply, LocallyConstant.coe_sub,
          LocallyConstant.coe_add, LocallyConstant.coe_zero, Pi.sub_apply, Pi.add_apply,
          Pi.zero_apply, profiniteLocallyConstantComap_apply] at h0
        exact sub_eq_zero.mp h0
      refine ⟨f, ?_⟩; ext ⟨⟨s₁, s₂⟩, h12⟩
      simp only [d, LinearMap.sub_apply, LocallyConstant.coe_sub, Pi.sub_apply,
        profiniteLocallyConstantComap_apply]; exact hf s₁ s₂ h12
    · rintro ⟨f, rfl⟩; ext ⟨⟨s₁, s₂, s₃⟩, h12, h23⟩
      simp only [δ, d, LinearMap.sub_apply, LinearMap.add_apply, LocallyConstant.coe_sub,
        LocallyConstant.coe_add, LocallyConstant.coe_zero, Pi.sub_apply, Pi.add_apply,
        Pi.zero_apply, profiniteLocallyConstantComap_apply]
      change (f s₁ - f s₂) + (f s₂ - f s₃) - (f s₁ - f s₃) = 0; omega
  let eQuot := (Submodule.quotEquivOfEq K (LinearMap.ker δ) hker.symm).trans δ.quotKerEquivRange
  have _ : Module.Free ℤ (LinearMap.range δ) := Submodule.free_of_isPrincipalIdealRing _
  have _ : Module.Free ℤ (LocallyConstant P ℤ ⧸ K) := Module.Free.of_equiv eQuot.symm
  have _ : Module.Projective ℤ (LocallyConstant P ℤ ⧸ K) := Module.Projective.of_free
  obtain ⟨σQ, hσQ⟩ :=
    Module.projective_lifting_property K.mkQ LinearMap.id (Submodule.mkQ_surjective K)
  have hmemK (h : LocallyConstant P ℤ) : h - σQ (K.mkQ h) ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have hsec : K.mkQ (σQ (K.mkQ h)) = K.mkQ h := LinearMap.congr_fun hσQ (K.mkQ h)
    change K.mkQ (h - σQ (K.mkQ h)) = 0; rw [map_sub, hsec, sub_self]
  let qK : LocallyConstant P ℤ →ₗ[ℤ] K :=
    { toFun := fun h ↦ ⟨h - σQ (K.mkQ h), hmemK h⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c h ↦ Subtype.ext (by
        change c • h - σQ (K.mkQ (c • h)) =
          c • (h - σQ (K.mkQ h)); rw [map_smul, map_smul, smul_sub]) }
  have hqK_sub (k : K) : qK k.1 = k := by
    apply Subtype.ext; change k.1 - σQ (Submodule.Quotient.mk k.1) = k.1
    rw [(Submodule.Quotient.mk_eq_zero K).mpr k.2, map_zero, sub_zero]
  obtain ⟨qP, hqP⟩ := profinite_comap_retraction ρ hρ_surj
  refine ⟨r, s.comp (qK.comp qP), hr_id, ?_⟩
  ext f a
  have hcomp_d : (profiniteLocallyConstantComap p₁ - profiniteLocallyConstantComap p₂) f =
      profiniteLocallyConstantComap ρ (d f) := by
    ext t; simp only [d, LinearMap.sub_apply, LocallyConstant.coe_sub, Pi.sub_apply,
      profiniteLocallyConstantComap_apply]; rfl
  have hqP_df : qP (profiniteLocallyConstantComap ρ (d f)) = d f := LinearMap.congr_fun hqP (d f)
  change (s (qK (qP ((profiniteLocallyConstantComap p₁ - profiniteLocallyConstantComap p₂) f)))) a =
    (f - πStar (r f)) a
  rw [hcomp_d, hqP_df]; change (s (qK (d.rangeRestrict f : K).1)) a = (f - πStar (r f)) a
  rw [hqK_sub (d.rangeRestrict f)]
  have h2 := DFunLike.congr_fun (LinearMap.congr_fun hsplit f) a
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LocallyConstant.coe_add, LocallyConstant.coe_sub, Pi.add_apply, Pi.sub_apply] at h2 ⊢; omega

end ProfiniteCechSplitting
end Condensed.ProfiniteAnalytic
