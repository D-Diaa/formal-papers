/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Lineability.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.UnitInterval
import PaperLib.Topology.Metrizable.TychonoffCube
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions

/-!
# Dense Lineability, Strong Algebrability, and Somewhere-Dense Sets

Foundational definitions and general topological-algebraic lemmas for dense lineability, maximal
dense-lineability, strong algebrability, dense strong algebrability, somewhere-dense sets, and
continuum-indexed families in `[0, 1]^ℕ` with dense finite projections.

## Main definitions

* `PaperLib.Set.IsDenseLineable`, `PaperLib.Set.IsMaximalDenseLineable`: dense `κ`-lineability and
  maximal dense-lineability of subsets of a topological vector space.
* `PaperLib.Set.IsStronglyAlgebrable`, `PaperLib.Set.IsDenselyStronglyAlgebrable`: strong
  `κ`-algebrability and dense strong `κ`-algebrability of subsets of a commutative-scalar algebra
  via algebraically independent generating sets of cardinality `κ`.
* `PaperLib.Set.IsSomewhereDense`: predicate that the closure of a subset has nonempty interior.

## Main results

* `PaperLib.Set.IsDenseLineable.mono`, `PaperLib.Set.IsDenseLineable.isLineable`,
  `PaperLib.Set.IsMaximalDenseLineable.mono`,
  `PaperLib.Set.IsMaximalDenseLineable.isDenseLineable`,
  `PaperLib.Set.IsMaximalDenseLineable.isLineable`: monotonicity and hierarchy implications for
  dense lineability and maximal dense-lineability.
* `PaperLib.Set.IsStronglyAlgebrable.mono`, `PaperLib.Set.IsDenselyStronglyAlgebrable.mono`,
  `PaperLib.Set.IsDenselyStronglyAlgebrable.isStronglyAlgebrable`: monotonicity and implication
  between dense strong algebrability and strong algebrability.
* `PaperLib.Set.IsSomewhereDense.mono`, `PaperLib.Set.IsSomewhereDense.image_homeomorph`,
  `PaperLib.Set.IsSomewhereDense.of_union`, `PaperLib.Set.IsSomewhereDense.of_finset_biUnion`:
  monotonicity, homeomorphism transfer, and finite-union pigeonhole for somewhere-dense sets.
* `PaperLib.TopologicalSpace.exists_continuum_dense_fin_tuple_unitInterval`: existence of a family
  of sequences `ℕ → unitInterval` indexed by any type of cardinality at most `𝔠` whose finite
  injective coordinate tuples have dense range in `Fin k → unitInterval`.

## References

* L. Bernal-González, D. Pellegrino, and J. Seoane-Sepúlveda, *Linear subsets of nonlinear sets in
  topological vector spaces*, Bulletin of the American Mathematical Society 51 (2013), no. 1,
  71–130, DOI: 10.1090/s0273-0979-2013-01421-6.
* A. Bartoszewicz and S. Głąb, *Strong algebrability of sets of sequences and functions*,
  Proceedings of the American Mathematical Society 141 (2013), no. 3, 827–835,
  DOI: 10.1090/s0002-9939-2012-11377-2.
* M. Balcerzak, A. Bartoszewicz, and M. Filipczak, *Nonseparable spaceability and strong
  algebrability of sets of continuous singular functions*, Journal of Mathematical Analysis and
  Applications 407 (2013), no. 2, 263–269, DOI: 10.1016/j.jmaa.2013.05.019.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, DOI: 10.1007/978-1-4419-7515-7.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0603-3.
-/

public section

universe u v

open scoped Cardinal

/-! ### Dense lineability and strong algebrability -/

namespace PaperLib.Set

section DenseLineability

/-- A subset `A` of a topological `𝕜`-vector space `V` is densely `κ`-lineable if `A ∪ {0}`
contains a dense `𝕜`-subspace of algebraic dimension `κ`. -/
def IsDenseLineable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (A : _root_.Set V) (κ : Cardinal) : Prop :=
  ∃ W : Submodule 𝕜 V, Dense (W : _root_.Set V) ∧ Module.rank 𝕜 W = κ ∧
    (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a topological `𝕜`-vector space `V` is maximal dense-lineable if `A ∪ {0}`
contains a dense `𝕜`-subspace of algebraic dimension equal to `Module.rank 𝕜 V`. -/
def IsMaximalDenseLineable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (A : _root_.Set V) : Prop :=
  IsDenseLineable 𝕜 A (Module.rank 𝕜 V)

variable {𝕜 : Type*} [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V]

/-- Characterization of `PaperLib.Set.IsDenseLineable`. -/
theorem isDenseLineable_iff {A : _root_.Set V} {κ : Cardinal} :
    IsDenseLineable 𝕜 A κ ↔
      ∃ W : Submodule 𝕜 V, Dense (W : _root_.Set V) ∧ Module.rank 𝕜 W = κ ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsMaximalDenseLineable`. -/
theorem isMaximalDenseLineable_iff {A : _root_.Set V} :
    IsMaximalDenseLineable 𝕜 A ↔ IsDenseLineable 𝕜 A (Module.rank 𝕜 V) := by
  rfl

/-- Dense lineability is monotone in the ambient set. -/
theorem IsDenseLineable.mono {A B : _root_.Set V} {κ : Cardinal} (hA : IsDenseLineable 𝕜 A κ)
    (hAB : A ⊆ B) : IsDenseLineable 𝕜 B κ := by
  rcases hA with ⟨W, hdense, hrank, hWA⟩
  exact ⟨W, hdense, hrank, hWA.trans (_root_.Set.union_subset_union_left {0} hAB)⟩

/-- Every densely `κ`-lineable set is `κ`-lineable. -/
theorem IsDenseLineable.isLineable {A : _root_.Set V} {κ : Cardinal}
    (hA : IsDenseLineable 𝕜 A κ) : IsLineable 𝕜 A κ := by
  rcases hA with ⟨W, _, hrank, hWA⟩
  exact isLineable_iff.mpr ⟨W, hrank, hWA⟩

/-- Maximal dense-lineability is monotone in the ambient set. -/
theorem IsMaximalDenseLineable.mono {A B : _root_.Set V} (hA : IsMaximalDenseLineable 𝕜 A)
    (hAB : A ⊆ B) : IsMaximalDenseLineable 𝕜 B :=
  IsDenseLineable.mono hA hAB

/-- Every maximal dense-lineable set is densely `Module.rank 𝕜 V`-lineable. -/
theorem IsMaximalDenseLineable.isDenseLineable {A : _root_.Set V}
    (hA : IsMaximalDenseLineable 𝕜 A) : IsDenseLineable 𝕜 A (Module.rank 𝕜 V) :=
  hA

/-- Every maximal dense-lineable set is `Module.rank 𝕜 V`-lineable. -/
theorem IsMaximalDenseLineable.isLineable {A : _root_.Set V} (hA : IsMaximalDenseLineable 𝕜 A) :
    IsLineable 𝕜 A (Module.rank 𝕜 V) :=
  hA.isDenseLineable.isLineable

end DenseLineability

section StrongAlgebrability

/-- A subset `M` of a `𝕜`-algebra `A` is strongly `κ`-algebrable if `M ∪ {0}` contains a
(non-unital) `𝕜`-subalgebra generated by an algebraically independent family of cardinality `κ`. -/
def IsStronglyAlgebrable (𝕜 : Type*) [CommRing 𝕜] {A : Type v} [CommRing A] [Algebra 𝕜 A]
    (M : _root_.Set A) (κ : Cardinal.{v}) : Prop :=
  ∃ (ι : Type v) (g : ι → A), #ι = κ ∧ AlgebraicIndependent 𝕜 g ∧
    ((NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range g) : NonUnitalSubalgebra 𝕜 A) : _root_.Set A) ⊆
      M ∪ {0}

/-- A subset `M` of a topological `𝕜`-algebra `A` is densely strongly `κ`-algebrable if `M ∪ {0}`
contains a dense (non-unital) `𝕜`-subalgebra generated by an algebraically independent family of
cardinality `κ`. -/
def IsDenselyStronglyAlgebrable (𝕜 : Type*) [CommRing 𝕜] {A : Type v} [CommRing A] [Algebra 𝕜 A]
    [TopologicalSpace A] (M : _root_.Set A) (κ : Cardinal.{v}) : Prop :=
  ∃ (ι : Type v) (g : ι → A), #ι = κ ∧ AlgebraicIndependent 𝕜 g ∧
    Dense ((NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range g) : NonUnitalSubalgebra 𝕜 A) :
      _root_.Set A) ∧
    ((NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range g) : NonUnitalSubalgebra 𝕜 A) : _root_.Set A) ⊆
      M ∪ {0}

/-- Characterization of `PaperLib.Set.IsStronglyAlgebrable`. -/
theorem isStronglyAlgebrable_iff {𝕜 : Type*} [CommRing 𝕜] {A : Type v} [CommRing A] [Algebra 𝕜 A]
    {M : _root_.Set A} {κ : Cardinal.{v}} :
    IsStronglyAlgebrable 𝕜 M κ ↔
      ∃ (ι : Type v) (g : ι → A), #ι = κ ∧ AlgebraicIndependent 𝕜 g ∧
        ((NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range g) : NonUnitalSubalgebra 𝕜 A) :
          _root_.Set A) ⊆ M ∪ {0} :=
  Iff.rfl

/-- Characterization of `PaperLib.Set.IsDenselyStronglyAlgebrable`. -/
theorem isDenselyStronglyAlgebrable_iff {𝕜 : Type*} [CommRing 𝕜] {A : Type v} [CommRing A]
    [Algebra 𝕜 A] [TopologicalSpace A] {M : _root_.Set A} {κ : Cardinal.{v}} :
    IsDenselyStronglyAlgebrable 𝕜 M κ ↔
      ∃ (ι : Type v) (g : ι → A), #ι = κ ∧ AlgebraicIndependent 𝕜 g ∧
        Dense ((NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range g) : NonUnitalSubalgebra 𝕜 A) :
          _root_.Set A) ∧
        ((NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range g) : NonUnitalSubalgebra 𝕜 A) :
          _root_.Set A) ⊆ M ∪ {0} :=
  Iff.rfl

/-- Strong algebrability is monotone in the ambient set. -/
theorem IsStronglyAlgebrable.mono {𝕜 : Type*} [CommRing 𝕜] {A : Type v} [CommRing A] [Algebra 𝕜 A]
    {M N : _root_.Set A} {κ : Cardinal.{v}} (hM : IsStronglyAlgebrable 𝕜 M κ) (hMN : M ⊆ N) :
    IsStronglyAlgebrable 𝕜 N κ := by
  rcases hM with ⟨ι, g, hcard, hind, hadj⟩
  exact ⟨ι, g, hcard, hind, hadj.trans (_root_.Set.union_subset_union_left {0} hMN)⟩

/-- Dense strong algebrability is monotone in the ambient set. -/
theorem IsDenselyStronglyAlgebrable.mono {𝕜 : Type*} [CommRing 𝕜] {A : Type v} [CommRing A]
    [Algebra 𝕜 A] [TopologicalSpace A] {M N : _root_.Set A} {κ : Cardinal.{v}}
    (hM : IsDenselyStronglyAlgebrable 𝕜 M κ) (hMN : M ⊆ N) :
    IsDenselyStronglyAlgebrable 𝕜 N κ := by
  rcases hM with ⟨ι, g, hcard, hind, hdense, hadj⟩
  exact ⟨ι, g, hcard, hind, hdense, hadj.trans (_root_.Set.union_subset_union_left {0} hMN)⟩

/-- Every densely strongly `κ`-algebrable set is strongly `κ`-algebrable. -/
theorem IsDenselyStronglyAlgebrable.isStronglyAlgebrable {𝕜 : Type*} [CommRing 𝕜] {A : Type v}
    [CommRing A] [Algebra 𝕜 A] [TopologicalSpace A] {M : _root_.Set A} {κ : Cardinal.{v}}
    (hM : IsDenselyStronglyAlgebrable 𝕜 M κ) : IsStronglyAlgebrable 𝕜 M κ := by
  rcases hM with ⟨ι, g, hcard, hind, _, hadj⟩
  exact ⟨ι, g, hcard, hind, hadj⟩

end StrongAlgebrability

/-! ### Somewhere-dense sets and finite-union pigeonhole -/

section SomewhereDense

/-- A subset `s` of a topological space `X` is somewhere dense if its closure has nonempty
interior. -/
def IsSomewhereDense {X : Type*} [TopologicalSpace X] (s : _root_.Set X) : Prop :=
  (interior (closure s)).Nonempty

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of `PaperLib.Set.IsSomewhereDense`. -/
@[simp]
theorem isSomewhereDense_iff {s : _root_.Set X} :
    IsSomewhereDense s ↔ (interior (closure s)).Nonempty := by
  rfl

/-- Somewhere-density is monotone under set inclusion. -/
theorem IsSomewhereDense.mono {s t : _root_.Set X} (hs : IsSomewhereDense s) (hst : s ⊆ t) :
    IsSomewhereDense t :=
  _root_.Set.Nonempty.mono (interior_mono (closure_mono hst)) hs

/-- Homeomorphisms preserve somewhere-density. -/
theorem IsSomewhereDense.image_homeomorph (e : X ≃ₜ Y) {s : _root_.Set X}
    (hs : IsSomewhereDense s) : IsSomewhereDense (e '' s) := by
  rcases hs with ⟨x, hx⟩
  refine ⟨e x, ?_⟩
  rw [← e.image_closure, ← e.image_interior]
  exact ⟨x, hx, rfl⟩

/-- If `s ∪ t` is somewhere dense, then either `s` is somewhere dense or `t` is somewhere dense. -/
theorem IsSomewhereDense.of_union {s t : _root_.Set X} (hst : IsSomewhereDense (s ∪ t)) :
    IsSomewhereDense s ∨ IsSomewhereDense t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hs, ht⟩
  rw [isSomewhereDense_iff, _root_.Set.not_nonempty_iff_eq_empty] at hs ht
  have hsub1 : interior (closure (s ∪ t)) \ closure s ⊆ closure t := by
    rintro x ⟨hx, hxs⟩
    have hxcl : x ∈ closure s ∪ closure t := by
      rw [← closure_union]
      exact interior_subset hx
    exact hxcl.resolve_left hxs
  have hemp1 : interior (closure (s ∪ t)) \ closure s = ∅ := by
    have hopen : IsOpen (interior (closure (s ∪ t)) \ closure s) :=
      isOpen_interior.sdiff isClosed_closure
    exact _root_.Set.eq_empty_of_subset_empty ((interior_maximal hsub1 hopen).trans ht.subset)
  have hsub2 : interior (closure (s ∪ t)) ⊆ closure s := by
    intro x hx
    by_contra hxs
    have : x ∈ interior (closure (s ∪ t)) \ closure s := ⟨hx, hxs⟩
    rw [hemp1] at this
    exact this
  have hemp2 : interior (closure (s ∪ t)) = ∅ :=
    _root_.Set.eq_empty_of_subset_empty ((interior_maximal hsub2 isOpen_interior).trans hs.subset)
  rcases hst with ⟨x, hx⟩
  rw [hemp2] at hx
  exact hx

/-- If a finite union indexed by `F : Finset ι` is somewhere dense, then at least one member of the
union is somewhere dense. -/
theorem IsSomewhereDense.of_finset_biUnion {ι : Type*} (F : Finset ι) (f : ι → _root_.Set X)
    (hF : IsSomewhereDense (⋃ i ∈ F, f i)) : ∃ i ∈ F, IsSomewhereDense (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rcases hF with ⟨x, hx⟩
    simp at hx
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hF
    rcases IsSomewhereDense.of_union hF with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · rcases ih hs' with ⟨i, his, hi⟩
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

end SomewhereDense

end PaperLib.Set

/-! ### Separability of the Tychonoff cube and dense finite coordinate projections -/

namespace PaperLib.TopologicalSpace

/-- For any index type `ι` of cardinality at most `𝔠`, there exists a family
`(f_γ)_{γ ∈ ι}` of sequences `ℕ → unitInterval` such that for every `k : ℕ` and every injective
tuple `γ : Fin k → ι`, the sequence of `k`-tuples `n ↦ (f_{γ(0)}(n), ..., f_{γ(k-1)}(n))` has
dense range in `Fin k → unitInterval`. -/
theorem exists_continuum_dense_fin_tuple_unitInterval {ι : Type u}
    (hι : #ι ≤ (𝔠 : Cardinal.{u})) :
    ∃ f : ι → ℕ → unitInterval,
      ∀ (k : ℕ) (γ : Fin k → ι), Function.Injective γ →
        DenseRange (fun n : ℕ ↦ fun i : Fin k ↦ f (γ i) n) := by
  classical
  have : _root_.TopologicalSpace.SeparableSpace (ι → unitInterval) :=
    _root_.TopologicalSpace.separableSpace_pi_unitInterval_of_le_continuum hι
  rcases _root_.TopologicalSpace.exists_dense_seq (ι → unitInterval) with ⟨x, hx⟩
  refine ⟨fun γ n ↦ x n γ, fun k γ hγ ↦ ?_⟩
  let π : (ι → unitInterval) → (Fin k → unitInterval) := fun z i ↦ z (γ i)
  have hπ_cont : Continuous π := continuous_pi fun i ↦ continuous_apply (γ i)
  have hπ_surj : Function.Surjective π := by
    intro w
    refine ⟨fun j ↦ if h : ∃ i : Fin k, γ i = j then w h.choose else 0, ?_⟩
    ext i
    have hex : ∃ i' : Fin k, γ i' = γ i := ⟨i, rfl⟩
    have hchoose : hex.choose = i := hγ hex.choose_spec
    simp only [π, hex, ↓reduceDIte, hchoose]
  exact hπ_surj.denseRange.comp hx hπ_cont

end PaperLib.TopologicalSpace
