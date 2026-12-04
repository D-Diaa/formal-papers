/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Pure Shellability of Joins and Björner–Wachs Non-Pure Shellability

Develops Björner–Wachs non-pure shelling orders and non-pure shellable simplicial precomplexes and
abstract simplicial complexes (1996), facet enumeration and the characterization of pure
shellability as purity plus non-pure shellability, invariance under injective vertex relabelings,
`SimplicialEquiv`, and `vertexComplex`, shellability of simplicial joins via lexicographic facet
orders (with degenerate `⊥` joins), Björner–Wachs link inheritance, the disjoint
maximum-cardinality facets obstruction, and separation witnesses between purity and non-pure
shellability, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PreAbstractSimplicialComplex.IsNonPureShellingOrder`,
  `PreAbstractSimplicialComplex.IsNonPureShellable`,
  `AbstractSimplicialComplex.IsNonPureShellable`: Björner–Wachs non-pure shelling orders and
  non-pure shellability.
- `PreAbstractSimplicialComplex.edgePlusVertex`: non-pure shellable separation witness on `Fin 3`.

## Main results

- **Facet enumeration and pure specialization**:
  `PreAbstractSimplicialComplex.IsNonPureShellingOrder.injective`,
  `PreAbstractSimplicialComplex.IsNonPureShellingOrder.maximal_mem_ofFacets_iff`,
  `PreAbstractSimplicialComplex.IsShellingOrder.isNonPureShellingOrder`,
  `PreAbstractSimplicialComplex.IsShellable.isNonPureShellable`,
  `PreAbstractSimplicialComplex.isShellable_iff_isPure_and_isNonPureShellable`,
  `AbstractSimplicialComplex.isShellable_iff_isPure_and_isNonPureShellable`.
- **Transport and invariance**:
  `PreAbstractSimplicialComplex.IsNonPureShellingOrder.image`,
  `PreAbstractSimplicialComplex.isNonPureShellable_map_iff`,
  `PreAbstractSimplicialComplex.SimplicialEquiv.isShellable_iff`,
  `PreAbstractSimplicialComplex.SimplicialEquiv.isNonPureShellable_iff`,
  `PreAbstractSimplicialComplex.vertexComplex_isShellable_iff`,
  `PreAbstractSimplicialComplex.vertexComplex_isNonPureShellable_iff`.
- **Shellability of simplicial joins**:
  `PreAbstractSimplicialComplex.IsShellable.join`, `IsShellable.join_bot`, `IsShellable.bot_join`,
  `PreAbstractSimplicialComplex.IsNonPureShellable.join`, `IsNonPureShellable.join_bot`,
  `IsNonPureShellable.bot_join`, `AbstractSimplicialComplex.IsShellable.join`,
  `AbstractSimplicialComplex.IsNonPureShellable.join`.
- **Link inheritance, obstructions, and separation witnesses**:
  `PreAbstractSimplicialComplex.IsNonPureShellable.link`,
  `PreAbstractSimplicialComplex.not_isNonPureShellable_of_disjoint_max_facets`,
  `PreAbstractSimplicialComplex.isNonPureShellable_edgePlusVertex`,
  `PreAbstractSimplicialComplex.not_isPure_edgePlusVertex`,
  `PreAbstractSimplicialComplex.not_isNonPureShellable_disjointTwoEdges`.

## References

- A. Björner and M. L. Wachs, *Shellable Nonpure Complexes and Posets. I*, Transactions of the
  American Mathematical Society **348** (1996), no. 4, 1299–1327,
  `doi:10.1090/s0002-9947-96-01534-6`.
- A. Björner and M. L. Wachs, *Shellable nonpure complexes and posets. II*, Transactions of the
  American Mathematical Society **349** (1997), no. 10, 3945–3975,
  `doi:10.1090/s0002-9947-97-01838-2`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5`.
- R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics **41**,
  Birkhäuser Boston, 1996, `doi:10.1007/b139094`.

## Tags

simplicial complex, non-pure shellability, Björner–Wachs, join, link
-/

public section

/-! ### 1. Björner–Wachs non-pure shelling orders and non-pure shellable complexes -/

namespace PreAbstractSimplicialComplex
section Definitions

variable {ι : Type*}

/-- `F` is a Björner–Wachs non-pure shelling order if every `F j` is nonempty, `F` is an inclusion
antichain (`F i ⊆ F j → i = j`), and for all `i < j` there exist `k < j` and `x ∈ F j` with
`F i ∩ F j ⊆ F k ∩ F j = F j \ {x}`. -/
def IsNonPureShellingOrder {m : ℕ} (F : Fin m → Finset ι) : Prop :=
  (∀ j : Fin m, (F j).Nonempty) ∧ (∀ ⦃i j : Fin m⦄, F i ⊆ F j → i = j) ∧
    ∀ ⦃i j : Fin m⦄, i < j →
      ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
        ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
        ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x})

/-- Definitional characterization of `IsNonPureShellingOrder F`. -/
theorem isNonPureShellingOrder_def {m : ℕ} (F : Fin m → Finset ι) :
    IsNonPureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧ (∀ ⦃i j : Fin m⦄, F i ⊆ F j → i = j) ∧
        ∀ ⦃i j : Fin m⦄, i < j →
          ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
            ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
            ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := Iff.rfl

/-- Explicit-quantifier characterization of `IsNonPureShellingOrder F`. -/
theorem isNonPureShellingOrder_iff {m : ℕ} {F : Fin m → Finset ι} :
    IsNonPureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧ (∀ i j : Fin m, F i ⊆ F j → i = j) ∧
        ∀ i j : Fin m, i < j →
          ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
            ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
            ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by
  rw [isNonPureShellingOrder_def]

/-- Under `[DecidableEq ι]`, `IsNonPureShellingOrder F` is characterized via `Finset` intersections
and `Finset.erase`. -/
theorem isNonPureShellingOrder_iff_finset [DecidableEq ι] {m : ℕ} {F : Fin m → Finset ι} :
    IsNonPureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧ (∀ i j : Fin m, F i ⊆ F j → i = j) ∧
        ∀ i j : Fin m, i < j →
          ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
            F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x := by
  rw [isNonPureShellingOrder_iff]
  refine and_congr_right' (and_congr_right' <|
    forall₃_congr fun _ _ _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_)
  refine and_congr_right' (and_congr_right' ?_)
  rw [← Finset.coe_inter, ← Finset.coe_inter, Finset.coe_subset, ← Finset.coe_erase,
    Finset.coe_inj]

/-- An empty tuple of facets is vacuously a non-pure shelling order. -/
@[simp]
theorem isNonPureShellingOrder_zero (F : Fin 0 → Finset ι) : IsNonPureShellingOrder F :=
  ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A simplicial precomplex `K` is non-pure shellable if `K = ofFacets F` for some non-pure
shelling order `F : Fin m → Finset ι`. -/
def IsNonPureShellable (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonPureShellingOrder F ∧ K = ofFacets F

/-- Definitional characterization of `K.IsNonPureShellable`. -/
theorem isNonPureShellable_def (K : PreAbstractSimplicialComplex ι) :
    K.IsNonPureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonPureShellingOrder F ∧ K = ofFacets F := Iff.rfl

/-- Unfolding equivalence for `K.IsNonPureShellable`. -/
theorem isNonPureShellable_iff {K : PreAbstractSimplicialComplex ι} :
    K.IsNonPureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonPureShellingOrder F ∧ K = ofFacets F := Iff.rfl

/-- The void simplicial precomplex `⊥` is non-pure shellable via the empty facet tuple. -/
@[simp]
theorem isNonPureShellable_bot : (⊥ : PreAbstractSimplicialComplex ι).IsNonPureShellable :=
  ⟨0, Fin.elim0, isNonPureShellingOrder_zero Fin.elim0, (ofFacets_zero Fin.elim0).symm⟩

/-- Every nonempty finite simplex `simplex V` is non-pure shellable. -/
theorem isNonPureShellable_simplex {V : Finset ι} (hV : V.Nonempty) :
    (simplex V).IsNonPureShellable :=
  ⟨1, fun _ ↦ V, ⟨fun _ ↦ hV, fun i j _ ↦ Fin.ext (by have := i.2; have := j.2; omega),
    fun i j hij ↦ absurd hij (by have := i.2; have := j.2; omega)⟩,
    (ofFacets_singleton V).symm⟩

/-- Every non-pure shellable precomplex has finitely many faces. -/
theorem IsNonPureShellable.finite_faces {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsNonPureShellable) : K.faces.Finite := by
  obtain ⟨_, F, _, rfl⟩ := isNonPureShellable_iff.mp hK; exact finite_faces_ofFacets F

end Definitions
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- An abstract simplicial complex `K` is non-pure shellable if its underlying simplicial
precomplex is non-pure shellable. -/
def IsNonPureShellable (K : AbstractSimplicialComplex ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsNonPureShellable

/-- Definitional bridge from `AbstractSimplicialComplex.IsNonPureShellable` to
`PreAbstractSimplicialComplex.IsNonPureShellable`. -/
theorem isNonPureShellable_def (K : AbstractSimplicialComplex ι) :
    K.IsNonPureShellable ↔ K.toPreAbstractSimplicialComplex.IsNonPureShellable := Iff.rfl

/-- Explicit non-pure shelling-order characterization of `K.IsNonPureShellable`. -/
theorem isNonPureShellable_iff {K : AbstractSimplicialComplex ι} :
    K.IsNonPureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι),
        PreAbstractSimplicialComplex.IsNonPureShellingOrder F ∧
        K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets F := by
  rw [isNonPureShellable_def, PreAbstractSimplicialComplex.isNonPureShellable_iff]

/-- The underlying precomplex of `K` is non-pure shellable iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isNonPureShellable_iff {K : AbstractSimplicialComplex ι} :
    K.toPreAbstractSimplicialComplex.IsNonPureShellable ↔ K.IsNonPureShellable := Iff.rfl

end AbstractSimplicialComplex

/-! ### 2. Facet enumeration and pure specialization -/

namespace PreAbstractSimplicialComplex
section PureSpecialization

variable {ι : Type*}

/-- Every non-pure shelling order `F : Fin m → Finset ι` is injective. -/
theorem IsNonPureShellingOrder.injective {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonPureShellingOrder F) : Function.Injective F :=
  fun _ _ heq ↦ (isNonPureShellingOrder_def F |>.mp hF).2.1 heq.subset

/-- Every facet `F j` in a non-pure shelling order belongs to `ofFacets F`. -/
theorem IsNonPureShellingOrder.mem_ofFacets {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonPureShellingOrder F) (j : Fin m) : F j ∈ ofFacets F :=
  mem_ofFacets_iff.mpr ⟨(isNonPureShellingOrder_def F |>.mp hF).1 j, j, Finset.Subset.rfl⟩

/-- In any non-pure shelling order `F`, the inclusion-maximal faces of `ofFacets F` are precisely
the sets `F j` (`j : Fin m`). -/
theorem IsNonPureShellingOrder.maximal_mem_ofFacets_iff {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonPureShellingOrder F) {τ : Finset ι} :
    Maximal (· ∈ ofFacets F) τ ↔ ∃ j : Fin m, τ = F j := by
  obtain ⟨_, hanti, _⟩ := isNonPureShellingOrder_def F |>.mp hF
  refine ⟨fun hτ ↦ ?_, ?_⟩
  · obtain ⟨_, j, hτj⟩ := mem_ofFacets_iff.mp hτ.prop
    exact ⟨j, Finset.Subset.antisymm hτj (hτ.2 (hF.mem_ofFacets j) hτj)⟩
  · rintro ⟨j, rfl⟩
    refine ⟨hF.mem_ofFacets j, fun σ hσ hsub ↦ ?_⟩
    obtain ⟨_, i, hσi⟩ := mem_ofFacets_iff.mp hσ
    exact hanti (hsub.trans hσi) ▸ hσi

/-- Every pure shelling order of dimension `d` is a non-pure shelling order. -/
theorem IsShellingOrder.isNonPureShellingOrder {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) : IsNonPureShellingOrder F := by
  obtain ⟨hcard, hshell⟩ := isShellingOrder_def d F |>.mp hF
  refine isNonPureShellingOrder_def F |>.mpr
    ⟨fun j ↦ Finset.card_pos.mp (by rw [hcard j]; omega), fun i j hsub ↦ ?_, hshell⟩
  exact hF.injective (Finset.eq_of_subset_of_card_le hsub (by rw [hcard i, hcard j]))

/-- Every precomplex that is pure shellable of dimension `d` is non-pure shellable. -/
theorem IsShellable.isNonPureShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonPureShellable := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hK; exact ⟨m, F, hF.isNonPureShellingOrder, rfl⟩

/-- A simplicial precomplex `K` is pure shellable of dimension `d` iff `K` is pure of dimension `d`
and non-pure shellable. -/
theorem isShellable_iff_isPure_and_isNonPureShellable {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} : K.IsShellable d ↔ K.IsPure d ∧ K.IsNonPureShellable := by
  refine ⟨fun hK ↦ ⟨hK.isPure, hK.isNonPureShellable⟩, ?_⟩
  rintro ⟨hpure, m, F, hF, rfl⟩
  refine isShellable_iff.mpr ⟨m, F, isShellingOrder_def d F |>.mpr ⟨fun j ↦
    hpure.card_eq_of_maximal (hF.maximal_mem_ofFacets_iff.mpr ⟨j, rfl⟩),
    (isNonPureShellingOrder_def F |>.mp hF).2.2⟩, rfl⟩

end PureSpecialization
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Every abstract simplicial complex that is pure shellable of dimension `d` is non-pure
shellable. -/
theorem IsShellable.isNonPureShellable {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonPureShellable :=
  PreAbstractSimplicialComplex.IsShellable.isNonPureShellable (isShellable_def K d |>.mp hK)

/-- An abstract simplicial complex `K` is pure shellable of dimension `d` iff its underlying
precomplex is pure of dimension `d` and `K` is non-pure shellable. -/
theorem isShellable_iff_isPure_and_isNonPureShellable {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsShellable d ↔ K.toPreAbstractSimplicialComplex.IsPure d ∧ K.IsNonPureShellable := by
  rw [isShellable_def, isNonPureShellable_def,
    PreAbstractSimplicialComplex.isShellable_iff_isPure_and_isNonPureShellable]

end AbstractSimplicialComplex

/-! ### 3. Relabeling, isomorphism, `vertexComplex` invariance, and shellability of joins -/

namespace PreAbstractSimplicialComplex
section TransportAndJoin

variable {α β : Type*}

/-- Pushing a non-pure shelling order forward along an injective map `f : α → β` yields a non-pure
shelling order. -/
theorem IsNonPureShellingOrder.image [DecidableEq β] {m : ℕ} {F : Fin m → Finset α}
    (hF : IsNonPureShellingOrder F) {f : α → β} (hf : Function.Injective f) :
    IsNonPureShellingOrder (fun j ↦ (F j).image f) := by
  classical
  obtain ⟨hne, hanti, hshell⟩ := isNonPureShellingOrder_iff_finset.mp hF
  refine isNonPureShellingOrder_iff_finset.mpr ⟨fun j ↦ (hne j).image f,
    fun i j hsub ↦ hanti i j ((Finset.image_subset_image_iff hf).mp hsub), fun i j hij ↦ ?_⟩
  obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
  exact ⟨k, f x, hkj, Finset.mem_image_of_mem f hxj,
    by rw [← Finset.image_inter _ _ hf, ← Finset.image_inter _ _ hf]
       exact Finset.image_subset_image hsub,
    by rw [← Finset.image_inter _ _ hf, hker, Finset.image_erase hf]⟩

private theorem ofFacets_image_eq [DecidableEq β] {m : ℕ} (F : Fin m → Finset α) (f : α → β) :
    (ofFacets F).map f = ofFacets (fun j ↦ (F j).image f) := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_ofFacets_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ let ⟨hσne, j, hσj⟩ := mem_ofFacets_iff.mp hσ
      ⟨hEq ▸ hσne.image f, j, hEq ▸ Finset.image_subset_image hσj⟩,
    fun ⟨hτne, j, hτj⟩ ↦ ?_⟩
  let σ : Finset α := (F j).filter fun x ↦ f x ∈ τ
  have himg : σ.image f = τ := by
    ext y; simp only [σ, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy, fun hy ↦ by
      obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hτj hy); exact ⟨x, ⟨hxFj, hy⟩, rfl⟩⟩
  obtain ⟨y, hy⟩ := hτne; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
  exact ⟨σ, mem_ofFacets_iff.mpr ⟨⟨x, hx⟩, j, Finset.filter_subset _ _⟩, himg⟩

/-- Injective vertex relabeling preserves and reflects non-pure shellability. -/
@[simp]
theorem isNonPureShellable_map_iff [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {f : α → β} (hf : Function.Injective f) :
    (K.map f).IsNonPureShellable ↔ K.IsNonPureShellable := by
  classical
  rw [isNonPureShellable_iff, isNonPureShellable_iff]
  refine ⟨fun ⟨m, G, hG, hEq⟩ ↦ ?_,
    fun ⟨m, F, hF, hEq⟩ ↦ ⟨m, fun j ↦ (F j).image f, hF.image hf, hEq ▸ ofFacets_image_eq F f⟩⟩
  obtain ⟨hne, hanti, hshell⟩ := isNonPureShellingOrder_iff_finset.mp hG
  choose F hFK hFimg using fun j : Fin m ↦ mem_map_iff.mp (hEq ▸ mem_ofFacets_iff.mpr
    ⟨hne j, j, Finset.Subset.rfl⟩)
  have hFshell : IsNonPureShellingOrder F := by
    refine isNonPureShellingOrder_iff_finset.mpr ⟨fun j ↦ (K.isRelLowerSet_faces (hFK j)).1,
      fun i j hsub ↦ hanti i j (by rw [← hFimg i, ← hFimg j]; exact Finset.image_subset_image hsub),
      fun i j hij ↦ ?_⟩
    obtain ⟨k, y, hkj, hyj, hsub, hker⟩ := hshell i j hij
    obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hFimg j ▸ hyj)
    refine ⟨k, x, hkj, hxFj, ?_, Finset.image_injective hf ?_⟩
    · rw [← Finset.image_subset_image_iff hf, Finset.image_inter _ _ hf,
        Finset.image_inter _ _ hf, hFimg i, hFimg j, hFimg k]; exact hsub
    · rw [Finset.image_inter _ _ hf, Finset.image_erase hf, hFimg k, hFimg j]; exact hker
  have hmap : K.map f = (ofFacets F).map f := by rw [hEq, ofFacets_image_eq]; simp only [hFimg]
  refine ⟨m, F, hFshell, SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap.symm ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'

private theorem map_simplicialEquiv_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : SimplicialEquiv K L) : K.map e = L := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ (e.image_mem_iff σ).mpr hσ,
    fun hτ ↦ ⟨τ.image e.symm, (e.image_mem_iff _).mp ?_, by ext y; simp⟩⟩
  have hid : (τ.image e.symm).image e = τ := by ext y; simp
  rwa [hid]

/-- Non-pure shellability is invariant under simplicial equivalences. -/
theorem SimplicialEquiv.isNonPureShellable_iff {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (e : SimplicialEquiv K L) :
    K.IsNonPureShellable ↔ L.IsNonPureShellable := by
  classical
  rw [← map_simplicialEquiv_eq e, isNonPureShellable_map_iff (EquivLike.injective e)]

/-- Pure shellability of dimension `d` is invariant under simplicial equivalences. -/
theorem SimplicialEquiv.isShellable_iff {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (e : SimplicialEquiv K L) {d : ℕ} :
    K.IsShellable d ↔ L.IsShellable d := by
  classical
  rw [isShellable_iff_isPure_and_isNonPureShellable,
    isShellable_iff_isPure_and_isNonPureShellable, e.isNonPureShellable_iff,
    ← map_simplicialEquiv_eq e, isPure_map_iff e (EquivLike.injective e)]

private theorem map_subtype_vertexComplex [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    K.vertexComplex.toPreAbstractSimplicialComplex.map Subtype.val = K := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ mem_vertexComplex.mp hσ, fun hτ ↦ ?_⟩
  let σ : Finset K.vertices := τ.subtype (· ∈ K.vertices)
  have himg : σ.image Subtype.val = τ := by
    simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
      Finset.subtype_map_of_mem (s := τ) (p := (· ∈ K.vertices))
        (fun _ hv ↦ mem_vertices_of_mem hτ hv)
  exact ⟨σ, mem_vertexComplex.mpr (himg.symm ▸ hτ), himg⟩

/-- Passing to the active-vertex abstract complex `K.vertexComplex` preserves and reflects non-pure
shellability. -/
@[simp, grind =]
theorem vertexComplex_isNonPureShellable_iff [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} :
    K.vertexComplex.IsNonPureShellable ↔ K.IsNonPureShellable := by
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isNonPureShellable_iff,
    ← isNonPureShellable_map_iff Subtype.val_injective, map_subtype_vertexComplex]

/-- Passing to the active-vertex abstract complex `K.vertexComplex` preserves and reflects pure
shellability of dimension `d`. -/
@[simp, grind =]
theorem vertexComplex_isShellable_iff [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    {d : ℕ} : K.vertexComplex.IsShellable d ↔ K.IsShellable d := by
  rw [AbstractSimplicialComplex.isShellable_iff_isPure_and_isNonPureShellable,
    isShellable_iff_isPure_and_isNonPureShellable, vertexComplex_isNonPureShellable_iff,
    ← isPure_map_iff Subtype.val Subtype.val_injective, map_subtype_vertexComplex]

private lemma divNat_finProdFinEquiv {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

private lemma modNat_finProdFinEquiv {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

private lemma divNat_modNat_lt_of_lt {m₁ m₂ : ℕ} {q₁ q₂ : Fin (m₁ * m₂)} (hq : q₁ < q₂) :
    q₁.divNat < q₂.divNat ∨ (q₁.divNat = q₂.divNat ∧ q₁.modNat < q₂.modNat) := by
  have h₁ : q₁.modNat.1 + m₂ * q₁.divNat.1 = q₁.1 :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q₁)
  have h₂ : q₂.modNat.1 + m₂ * q₂.divNat.1 = q₂.1 :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q₂)
  rcases lt_trichotomy q₁.divNat q₂.divNat with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Fin.lt_def.mpr (by rw [heq] at h₁; omega)⟩
  · exfalso
    have hmul : m₂ * (q₂.divNat.1 + 1) ≤ m₂ * q₁.divNat.1 := Nat.mul_le_mul_left m₂ hgt
    have hj₂ : q₂.modNat.1 < m₂ := q₂.modNat.2
    rw [Nat.mul_succ] at hmul
    omega

private theorem join_ofFacets_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (F : Fin m₁ → Finset α) (G : Fin m₂ → Finset β) :
    (ofFacets F).join (ofFacets G) =
      ofFacets (fun q : Fin (m₁ * m₂) ↦ (F q.divNat).disjSum (G q.modNat)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacets_iff, mem_join_iff]
  constructor
  · rintro ⟨hσne, hL, hR⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin m₁, σ.toLeft ⊆ F i :=
      hL.elim (fun h ↦ ⟨⟨0, hm₁⟩, h ▸ Finset.empty_subset _⟩) fun h ↦ (mem_ofFacets_iff.mp h).2
    obtain ⟨j, hj⟩ : ∃ j : Fin m₂, σ.toRight ⊆ G j :=
      hR.elim (fun h ↦ ⟨⟨0, hm₂⟩, h ▸ Finset.empty_subset _⟩) fun h ↦ (mem_ofFacets_iff.mp h).2
    refine ⟨hσne, finProdFinEquiv (i, j), ?_⟩
    rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv]
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := σ)]
    rintro (a | b) hz
    · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, hi (by simpa using hz), rfl⟩)
    · exact Finset.mem_disjSum.mpr (Or.inr ⟨b, hj (by simpa using hz), rfl⟩)
  · rintro ⟨hσne, q, hsub⟩
    refine ⟨hσne, ?_, ?_⟩
    · by_cases hl : σ.toLeft = ∅
      · exact Or.inl hl
      · exact Or.inr <| mem_ofFacets_iff.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hl, q.divNat,
          by simpa only [Finset.toLeft_disjSum] using Finset.toLeft_subset_toLeft hsub⟩
    · by_cases hr : σ.toRight = ∅
      · exact Or.inl hr
      · exact Or.inr <| mem_ofFacets_iff.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hr, q.modNat,
          by simpa only [Finset.toRight_disjSum] using Finset.toRight_subset_toRight hsub⟩

private theorem joinLex_shelling_step [DecidableEq α] [DecidableEq β]
    {m₁ m₂ : ℕ} (hm₂ : 0 < m₂) {F : Fin m₁ → Finset α} {G : Fin m₂ → Finset β}
    (hF : ∀ i₁ i₂ : Fin m₁, i₁ < i₂ → ∃ (k : Fin m₁) (x : α), k < i₂ ∧ x ∈ F i₂ ∧
      F i₁ ∩ F i₂ ⊆ F k ∩ F i₂ ∧ F k ∩ F i₂ = (F i₂).erase x)
    (hG : ∀ j₁ j₂ : Fin m₂, j₁ < j₂ → ∃ (k : Fin m₂) (y : β), k < j₂ ∧ y ∈ G j₂ ∧
      G j₁ ∩ G j₂ ⊆ G k ∩ G j₂ ∧ G k ∩ G j₂ = (G j₂).erase y) :
    let H : Fin (m₁ * m₂) → Finset (α ⊕ β) :=
      fun q ↦ (F q.divNat).disjSum (G q.modNat)
    ∀ q₁ q₂ : Fin (m₁ * m₂), q₁ < q₂ → ∃ (k : Fin (m₁ * m₂)) (z : α ⊕ β),
      k < q₂ ∧ z ∈ H q₂ ∧ H q₁ ∩ H q₂ ⊆ H k ∩ H q₂ ∧ H k ∩ H q₂ = (H q₂).erase z := by
  intro H q₁ q₂ hq
  have hinter (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) :
      (s₁.disjSum t₁) ∩ (s₂.disjSum t₂) = (s₁ ∩ s₂).disjSum (t₁ ∩ t₂) := by ext (a | b) <;> simp
  have hq₂_val : q₂.modNat.1 + m₂ * q₂.divNat.1 = q₂.1 :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q₂)
  rcases divNat_modNat_lt_of_lt hq with hlt | ⟨heq, hlt⟩
  · -- Step 1: First coordinate strictly increases; pull back along a shelling step in `F`.
    obtain ⟨k₁, x, hk₁, hx, hsub, hker⟩ := hF q₁.divNat q₂.divNat hlt
    refine ⟨finProdFinEquiv (k₁, q₂.modNat), Sum.inl x, ?_,
      Finset.mem_disjSum.mpr (Or.inl ⟨x, hx, rfl⟩), ?_, ?_⟩
    · exact Fin.lt_def.mpr (by
        change q₂.modNat.1 + m₂ * k₁.1 < q₂.1
        rw [← hq₂_val]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk₁ hm₂) _)
    · dsimp only [H]
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hinter, Finset.inter_self]
      rintro (a | b) hz
      · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, hsub (by simpa using hz), rfl⟩)
      · exact Finset.mem_disjSum.mpr
          (Or.inr ⟨b, Finset.inter_subset_right (by simpa using hz), rfl⟩)
    · dsimp only [H]
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hker, Finset.inter_self]
      ext (a | b) <;> simp
  · -- Step 2: First coordinates agree and second increases; pull back along a shelling step in `G`.
    obtain ⟨k₂, y, hk₂, hy, hsub, hker⟩ := hG q₁.modNat q₂.modNat hlt
    refine ⟨finProdFinEquiv (q₂.divNat, k₂), Sum.inr y, ?_,
      Finset.mem_disjSum.mpr (Or.inr ⟨y, hy, rfl⟩), ?_, ?_⟩
    · exact Fin.lt_def.mpr (by
        change k₂.1 + m₂ * q₂.divNat.1 < q₂.1
        rw [← hq₂_val]
        exact Nat.add_lt_add_right hk₂ _)
    · dsimp only [H]
      rw [heq, divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hinter, Finset.inter_self]
      rintro (a | b) hz
      · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, by simpa using hz, rfl⟩)
      · exact Finset.mem_disjSum.mpr (Or.inr ⟨b, hsub (by simpa using hz), rfl⟩)
    · dsimp only [H]
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hker, Finset.inter_self]
      ext (a | b) <;> simp

/-- If `K` and `L` are nonvoid simplicial precomplexes that are pure shellable of dimensions `d₁`
and `d₂`, then their join `K.join L` is pure shellable of dimension `d₁ + d₂ + 1`. -/
theorem IsShellable.join {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsShellable d₁) (hL : L.IsShellable d₂) (hK_ne : K ≠ ⊥) (hL_ne : L ≠ ⊥) :
    (K.join L).IsShellable (d₁ + d₂ + 1) := by
  classical
  obtain ⟨m₁, F, hF, rfl⟩ := isShellable_iff.mp hK
  obtain ⟨m₂, G, hG, rfl⟩ := isShellable_iff.mp hL
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁; · exact absurd (ofFacets_zero F) hK_ne
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂; · exact absurd (ofFacets_zero G) hL_ne
  obtain ⟨hFcard, hFshell⟩ := isShellingOrder_iff_finset.mp hF
  obtain ⟨hGcard, hGshell⟩ := isShellingOrder_iff_finset.mp hG
  refine isShellable_iff.mpr ⟨m₁ * m₂,
    fun q ↦ (F q.divNat).disjSum (G q.modNat),
    isShellingOrder_iff_finset.mpr ⟨fun q ↦ ?_, joinLex_shelling_step hm₂ hFshell hGshell⟩,
    join_ofFacets_eq hm₁ hm₂ F G⟩
  rw [Finset.card_disjSum, hFcard, hGcard]; omega

/-- If `K` and `L` are nonvoid non-pure shellable precomplexes, then their join `K.join L` is
non-pure shellable. -/
theorem IsNonPureShellable.join {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β}
    (hK : K.IsNonPureShellable) (hL : L.IsNonPureShellable) (hK_ne : K ≠ ⊥) (hL_ne : L ≠ ⊥) :
    (K.join L).IsNonPureShellable := by
  classical
  obtain ⟨m₁, F, hF, rfl⟩ := isNonPureShellable_iff.mp hK
  obtain ⟨m₂, G, hG, rfl⟩ := isNonPureShellable_iff.mp hL
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁; · exact absurd (ofFacets_zero F) hK_ne
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂; · exact absurd (ofFacets_zero G) hL_ne
  obtain ⟨hFne, hFanti, hFshell⟩ := isNonPureShellingOrder_iff_finset.mp hF
  obtain ⟨_, hGanti, hGshell⟩ := isNonPureShellingOrder_iff_finset.mp hG
  refine isNonPureShellable_iff.mpr ⟨m₁ * m₂,
    fun q ↦ (F q.divNat).disjSum (G q.modNat),
    isNonPureShellingOrder_iff_finset.mpr ⟨fun q ↦ ?_, fun q₁ q₂ hsub ↦ ?_,
      joinLex_shelling_step hm₂ hFshell hGshell⟩,
    join_ofFacets_eq hm₁ hm₂ F G⟩
  · obtain ⟨a, ha⟩ := hFne q.divNat
    exact ⟨Sum.inl a, Finset.mem_disjSum.mpr (Or.inl ⟨a, ha, rfl⟩)⟩
  · have h₁ := hFanti _ _
      (by simpa only [Finset.toLeft_disjSum] using Finset.toLeft_subset_toLeft hsub)
    have h₂ := hGanti _ _
      (by simpa only [Finset.toRight_disjSum] using Finset.toRight_subset_toRight hsub)
    rw [← finProdFinEquiv.apply_symm_apply q₁, ← finProdFinEquiv.apply_symm_apply q₂,
      finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply, h₁, h₂]

private theorem join_bot_eq_map_inl [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) :
    K.join (⊥ : PreAbstractSimplicialComplex β) = K.map Sum.inl := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_map_iff]
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · obtain ⟨hσne, hL, hR⟩ := mem_join_iff.mp hσ
    have hR0 : σ.toRight = ∅ := hR.resolve_right False.elim
    have hLne : σ.toLeft ≠ ∅ := fun hL0 ↦ hσne.ne_empty <| by
      rw [← Finset.toLeft_disjSum_toRight (u := σ), hL0, hR0, Finset.empty_disjSum]; rfl
    refine ⟨σ.toLeft, hL.resolve_left hLne, ?_⟩
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := σ), hR0, Finset.disjSum_empty]
    rw [Finset.map_eq_image]; rfl
  · rintro ⟨s, hs, rfl⟩
    have hmap : s.image (Sum.inl : α → α ⊕ β) = s.map Function.Embedding.inl := by
      rw [Finset.map_eq_image]; rfl
    rw [hmap]; exact map_inl_mem_join hs

private theorem bot_join_eq_map_inr [DecidableEq α] [DecidableEq β]
    (L : PreAbstractSimplicialComplex β) :
    (⊥ : PreAbstractSimplicialComplex α).join L = L.map Sum.inr := by
  rw [← map_join_swap, join_bot_eq_map_inl, map_map]
  exact congrArg L.map (funext fun _ ↦ rfl)

/-- Joining a `d₁`-shellable precomplex `K` on the right with `⊥` preserves `d₁`-shellability. -/
theorem IsShellable.join_bot {K : PreAbstractSimplicialComplex α} {d₁ : ℕ}
    (hK : K.IsShellable d₁) :
    (K.join (⊥ : PreAbstractSimplicialComplex β)).IsShellable d₁ := by
  classical
  rwa [join_bot_eq_map_inl, isShellable_iff_isPure_and_isNonPureShellable,
    isPure_map_iff Sum.inl Sum.inl_injective, isNonPureShellable_map_iff Sum.inl_injective,
    ← isShellable_iff_isPure_and_isNonPureShellable]

/-- Joining `⊥` on the left with a `d₂`-shellable precomplex `L` preserves `d₂`-shellability. -/
theorem IsShellable.bot_join {L : PreAbstractSimplicialComplex β} {d₂ : ℕ}
    (hL : L.IsShellable d₂) :
    ((⊥ : PreAbstractSimplicialComplex α).join L).IsShellable d₂ := by
  classical
  rwa [bot_join_eq_map_inr, isShellable_iff_isPure_and_isNonPureShellable,
    isPure_map_iff Sum.inr Sum.inr_injective, isNonPureShellable_map_iff Sum.inr_injective,
    ← isShellable_iff_isPure_and_isNonPureShellable]

/-- Joining a non-pure shellable precomplex `K` on the right with `⊥` preserves non-pure
shellability. -/
theorem IsNonPureShellable.join_bot {K : PreAbstractSimplicialComplex α}
    (hK : K.IsNonPureShellable) :
    (K.join (⊥ : PreAbstractSimplicialComplex β)).IsNonPureShellable := by
  classical rwa [join_bot_eq_map_inl, isNonPureShellable_map_iff Sum.inl_injective]

/-- Joining `⊥` on the left with a non-pure shellable precomplex `L` preserves non-pure
shellability. -/
theorem IsNonPureShellable.bot_join {L : PreAbstractSimplicialComplex β}
    (hL : L.IsNonPureShellable) :
    ((⊥ : PreAbstractSimplicialComplex α).join L).IsNonPureShellable := by
  classical rwa [bot_join_eq_map_inr, isNonPureShellable_map_iff Sum.inr_injective]

end TransportAndJoin
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {α β : Type*}

private theorem toPre_ne_bot {γ : Type*} [Nonempty γ] (K : AbstractSimplicialComplex γ) :
    K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
  obtain ⟨c⟩ := ‹Nonempty γ›
  have hmem : ({c} : Finset γ) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem c
  rw [hbot] at hmem; exact hmem.elim

/-- On nonempty vertex types, the join of abstract simplicial complexes that are pure shellable of
dimensions `d₁` and `d₂` is pure shellable of dimension `d₁ + d₂ + 1`. -/
theorem IsShellable.join [Nonempty α] [Nonempty β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsShellable d₁) (hL : L.IsShellable d₂) :
    (K.join L).IsShellable (d₁ + d₂ + 1) := by
  rw [isShellable_def, join_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.IsShellable.join (isShellable_def K d₁ |>.mp hK)
    (isShellable_def L d₂ |>.mp hL) (toPre_ne_bot K) (toPre_ne_bot L)

/-- The join of any two non-pure shellable abstract simplicial complexes is non-pure shellable. -/
theorem IsNonPureShellable.join
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (hK : K.IsNonPureShellable) (hL : L.IsNonPureShellable) :
    (K.join L).IsNonPureShellable := by
  rw [isNonPureShellable_def, join_toPreAbstractSimplicialComplex]
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · exact PreAbstractSimplicialComplex.IsNonPureShellable.join
        (isNonPureShellable_def K |>.mp hK) (isNonPureShellable_def L |>.mp hL)
        (toPre_ne_bot K) (toPre_ne_bot L)
    · have hLbot : L.toPreAbstractSimplicialComplex = ⊥ :=
        eq_bot_iff.mpr fun σ hσ ↦ hβ ⟨(L.isRelLowerSet_faces hσ).1.choose⟩
      rw [hLbot]; exact (isNonPureShellable_def K |>.mp hK).join_bot
  · have hKbot : K.toPreAbstractSimplicialComplex = ⊥ :=
      eq_bot_iff.mpr fun σ hσ ↦ hα ⟨(K.isRelLowerSet_faces hσ).1.choose⟩
    rw [hKbot]; exact (isNonPureShellable_def L |>.mp hL).bot_join

end AbstractSimplicialComplex

/-! ### 4. Björner–Wachs link inheritance and disjoint top-facet obstruction -/

namespace PreAbstractSimplicialComplex
section LinkAndObstruction

variable {ι : Type*}

/-- **Björner–Wachs link inheritance (1996)**: every link `K.link σ` of a non-pure shellable
simplicial precomplex `K` is non-pure shellable. -/
theorem IsNonPureShellable.link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsNonPureShellable) (σ : Finset ι) : (K.link σ).IsNonPureShellable := by
  obtain ⟨m, F, hF, rfl⟩ := isNonPureShellable_iff.mp hK
  obtain ⟨_, hFanti, hFshell⟩ := isNonPureShellingOrder_iff_finset.mp hF
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ σ ⊂ F j
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let G : Fin S.card → Finset ι := fun r ↦ F (e r).1 \ σ
  have hsubF (r : Fin S.card) : σ ⊂ F (e r).1 := (Finset.mem_filter.mp (e r).2).2
  -- Step 1: Verify the induced facet ordering `G r = F (e r) \ σ` is a non-pure shelling order.
  have hGshell : IsNonPureShellingOrder G := by
    refine isNonPureShellingOrder_iff_finset.mpr ⟨fun r ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨x, hxF, hxσ⟩ := Finset.exists_of_ssubset (hsubF r)
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxF, hxσ⟩⟩
    · have hFab : F (e a).1 ⊆ F (e b).1 := by
        rw [← Finset.sdiff_union_of_subset (hsubF a).subset,
          ← Finset.sdiff_union_of_subset (hsubF b).subset]
        exact Finset.union_subset_union hab Finset.Subset.rfl
      exact e.injective (Subtype.ext (hFanti _ _ hFab))
    · obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hFshell (e a).1 (e b).1 (e.strictMono hab)
      have hσ_inter : σ ⊆ F (e a).1 ∩ F (e b).1 :=
        Finset.subset_inter (hsubF a).subset (hsubF b).subset
      have hσ_er : σ ⊆ (F (e b).1).erase x := hker ▸ hσ_inter.trans hsub
      have hxσ : x ∉ σ := fun hx ↦ Finset.notMem_erase x (F (e b).1) (hσ_er hx)
      have hσk : σ ⊂ F k := Finset.ssubset_iff_subset_ne.mpr
        ⟨(hσ_inter.trans hsub).trans Finset.inter_subset_left,
          fun heq ↦ hkj.ne (hFanti _ _ (heq ▸ (hsubF b).subset))⟩
      let c : Fin S.card := e.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hσk⟩⟩
      have hFc_val : (e c).1 = k := congrArg Subtype.val (e.apply_symm_apply _)
      have hcb : c < b := e.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr (hFc_val ▸ hkj))
      refine ⟨c, x, hcb, Finset.mem_sdiff.mpr ⟨hxj, hxσ⟩, ?_, ?_⟩
      · intro y hy; dsimp only [G] at hy ⊢; rw [congrArg F hFc_val]
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hy ⊢
        exact ⟨⟨(Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨hy.1.1, hy.2.1⟩))).1,
          hy.1.2⟩, hy.2⟩
      · dsimp only [G]; rw [congrArg F hFc_val]; ext y
        have hmem_er := congrArg (y ∈ ·) hker
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase] at hmem_er ⊢; tauto
  -- Step 2: Identify the link `K.link σ` with `ofFacets G`.
  refine isNonPureShellable_iff.mpr ⟨S.card, G, hGshell, SetLike.ext fun τ ↦ ?_⟩
  rw [mem_ofFacets_iff, mem_link_nonempty]
  refine ⟨?_, fun ⟨hτne, r, hτr⟩ ↦ ⟨hτne, Finset.sdiff_disjoint.mono_left hτr,
    mem_ofFacets_iff.mpr ⟨hτne.mono Finset.subset_union_left, (e r).1,
      Finset.union_subset (hτr.trans Finset.sdiff_subset) (hsubF r).subset⟩⟩⟩
  rintro ⟨hτne, hdis, hmem⟩
  obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hmem
  have ⟨y, hy⟩ := hτne
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right.trans hj,
      fun heq ↦ Finset.disjoint_left.mp hdis hy (heq ▸ hj (Finset.mem_union_left σ hy))⟩⟩
  refine ⟨hτne, e.symm ⟨j, hjS⟩, ?_⟩
  dsimp only [G]
  rw [show (e (e.symm ⟨j, hjS⟩)).1 = j from congrArg Subtype.val (e.apply_symm_apply _)]
  exact Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hj, hdis⟩

private theorem disjoint_max_facets_lt_false {m c : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonPureShellingOrder F) {i j : Fin m} (hij : i < j) (hc : 2 ≤ c)
    (hBc : (F j).card = c) (hdisj : Disjoint (F i) (F j))
    (hother : ∀ C : Finset ι, Maximal (· ∈ ofFacets F) C → C ≠ F i → C ≠ F j → C.card < c) :
    False := by
  classical
  obtain ⟨_, hanti, hshell⟩ := isNonPureShellingOrder_iff_finset.mp hF
  obtain ⟨k, x, hkj, hx, _, hker⟩ := hshell i j hij
  have hcard_inter : (F k ∩ F j).card = c - 1 := by rw [hker, Finset.card_erase_of_mem hx, hBc]
  have hFk_ne_i : F k ≠ F i := fun heq ↦ by
    rw [heq, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard_inter; omega
  have hFk_lt : (F k).card < c := hother (F k) (hF.maximal_mem_ofFacets_iff.mpr ⟨k, rfl⟩)
    hFk_ne_i (fun heq ↦ hkj.ne (hF.injective heq))
  have hFk_eq : F k ∩ F j = F k :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hkj.ne (hanti k j (hFk_eq ▸ Finset.inter_subset_right))

/-- **Disjoint maximum-cardinality facets obstruction**: if `K` has two disjoint inclusion-maximal
faces `A` and `B` of cardinality `c ≥ 2` and every other inclusion-maximal face of `K` has
cardinality strictly less than `c`, then `K` is not non-pure shellable. -/
theorem not_isNonPureShellable_of_disjoint_max_facets {K : PreAbstractSimplicialComplex ι}
    {A B : Finset ι} {c : ℕ} (hA : Maximal (· ∈ K) A) (hB : Maximal (· ∈ K) B) (hc : 2 ≤ c)
    (hAc : A.card = c) (hBc : B.card = c) (hdisj : Disjoint A B)
    (hother : ∀ C : Finset ι, Maximal (· ∈ K) C → C ≠ A → C ≠ B → C.card < c) :
    ¬ K.IsNonPureShellable := by
  rintro ⟨m, F, hF, rfl⟩
  obtain ⟨i, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hA
  obtain ⟨j, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hB
  have hij_ne : i ≠ j := fun heq ↦ by
    obtain ⟨x, hx⟩ := (isNonPureShellingOrder_def F |>.mp hF).1 j
    exact Finset.disjoint_left.mp (heq ▸ hdisj) hx hx
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · exact disjoint_max_facets_lt_false hF hij hc hBc hdisj hother
  · exact disjoint_max_facets_lt_false hF hji hc hAc hdisj.symm
      (fun C hC hCB hCA ↦ hother C hC hCA hCB)

end LinkAndObstruction
end PreAbstractSimplicialComplex

/-! ### 5. Separation witnesses between purity and non-pure shellability -/

namespace PreAbstractSimplicialComplex
section Witnesses

/-- The non-pure simplicial precomplex on `Fin 3` generated by the edge `{0, 1}` and the isolated
vertex `{2}`. -/
def edgePlusVertex : PreAbstractSimplicialComplex (Fin 3) := simplex {0, 1} ⊔ simplex {2}

/-- Definitional formula for `edgePlusVertex`. -/
theorem edgePlusVertex_def :
    edgePlusVertex = simplex ({0, 1} : Finset (Fin 3)) ⊔ simplex {2} := by rfl

/-- Membership characterization for `edgePlusVertex`: a finite set `σ` is a face iff it is
nonempty and contained in `{0, 1}` or `{2}`. -/
@[simp, grind =]
theorem mem_edgePlusVertex {σ : Finset (Fin 3)} :
    σ ∈ edgePlusVertex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2}) := by
  rw [edgePlusVertex_def, mem_sup, mem_simplex, mem_simplex, and_or_left]

/-- `edgePlusVertex` on `Fin 3` is non-pure shellable via the facet order `![{0, 1}, {2}]`. -/
theorem isNonPureShellable_edgePlusVertex : edgePlusVertex.IsNonPureShellable := by
  let F : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
  have hF : IsNonPureShellingOrder F := by
    refine isNonPureShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hsub ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases j <;> decide
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hsub (by decide)
    · obtain rfl : i = 0 := Fin.ext (by have := i.2; have := j.2; omega)
      obtain rfl : j = 1 := Fin.ext (by have := j.2; omega)
      exact ⟨0, 2, by decide, by decide, Finset.Subset.rfl, by decide⟩
  refine isNonPureShellable_iff.mpr ⟨2, F, hF, SetLike.ext fun σ ↦ ?_⟩
  rw [mem_edgePlusVertex, mem_ofFacets_iff, Fin.exists_fin_two]; rfl

/-- `edgePlusVertex` on `Fin 3` is not pure of any dimension `d`. -/
theorem not_isPure_edgePlusVertex (d : ℕ) : ¬ edgePlusVertex.IsPure d := fun hpure ↦ by
  obtain ⟨τ₁, _, hsub₁, hcard₁⟩ := isPure_iff.mp hpure {0, 1}
    (mem_edgePlusVertex.mpr ⟨by decide, Or.inl Finset.Subset.rfl⟩)
  obtain ⟨τ₂, hτ₂, hsub₂, hcard₂⟩ := isPure_iff.mp hpure {2}
    (mem_edgePlusVertex.mpr ⟨by decide, Or.inr Finset.Subset.rfl⟩)
  have hle₂ : τ₂.card ≤ 1 := (mem_edgePlusVertex.mp hτ₂).2.elim
    (fun h ↦ absurd (hsub₂.trans h) (by decide)) Finset.card_le_card
  have hge₁ : 2 ≤ τ₁.card := Finset.card_le_card hsub₁
  omega

/-- Combined separation witness on `Fin 3`: `edgePlusVertex` is non-pure shellable and not pure of
any dimension. -/
theorem isNonPureShellable_and_not_isPure_edgePlusVertex :
    edgePlusVertex.IsNonPureShellable ∧ ∀ d : ℕ, ¬ edgePlusVertex.IsPure d :=
  ⟨isNonPureShellable_edgePlusVertex, not_isPure_edgePlusVertex⟩

private theorem maximal_mem_disjointTwoEdges_iff {C : Finset (Fin 4)} :
    Maximal (· ∈ disjointTwoEdges) C ↔ C = {0, 1} ∨ C = {2, 3} := by
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ disjointTwoEdges :=
    mem_disjointTwoEdges.mpr ⟨by decide, Or.inl Finset.Subset.rfl⟩
  have h23 : ({2, 3} : Finset (Fin 4)) ∈ disjointTwoEdges :=
    mem_disjointTwoEdges.mpr ⟨by decide, Or.inr Finset.Subset.rfl⟩
  refine ⟨fun hC ↦ (mem_disjointTwoEdges.mp hC.prop).2.imp
    (fun h ↦ Finset.Subset.antisymm h (hC.2 h01 h))
    (fun h ↦ Finset.Subset.antisymm h (hC.2 h23 h)), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨h01, fun _ hD hsub ↦ (mem_disjointTwoEdges.mp hD).2.resolve_right
      fun h ↦ absurd (hsub.trans h) (by decide)⟩
  · exact ⟨h23, fun _ hD hsub ↦ (mem_disjointTwoEdges.mp hD).2.resolve_left
      fun h ↦ absurd (hsub.trans h) (by decide)⟩

/-- The pure `1`-dimensional precomplex `disjointTwoEdges` on `Fin 4` is not non-pure shellable. -/
theorem not_isNonPureShellable_disjointTwoEdges : ¬ disjointTwoEdges.IsNonPureShellable :=
  not_isNonPureShellable_of_disjoint_max_facets
    (maximal_mem_disjointTwoEdges_iff.mpr (Or.inl rfl))
    (maximal_mem_disjointTwoEdges_iff.mpr (Or.inr rfl))
    (c := 2) le_rfl (by decide) (by decide) (by decide)
    (fun _ hC hCA hCB ↦ (maximal_mem_disjointTwoEdges_iff.mp hC).elim
      (fun h ↦ absurd h hCA) (fun h ↦ absurd h hCB))

/-- Combined separation witness on `Fin 4`: `disjointTwoEdges` is pure of dimension `1` and not
non-pure shellable. -/
theorem isPure_and_not_isNonPureShellable_disjointTwoEdges :
    disjointTwoEdges.IsPure 1 ∧ ¬ disjointTwoEdges.IsNonPureShellable :=
  ⟨isPure_disjointTwoEdges, not_isNonPureShellable_disjointTwoEdges⟩

/-- Non-vacuity separation witness on `Fin 3`: there exists a non-pure shellable precomplex that is
not pure of any dimension. -/
theorem exists_isNonPureShellable_not_isPure_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3), K.IsNonPureShellable ∧ ∀ d, ¬ K.IsPure d :=
  ⟨edgePlusVertex, isNonPureShellable_and_not_isPure_edgePlusVertex⟩

/-- Non-tautology separation witness on `Fin 4`: there exists a pure `1`-dimensional precomplex
that is not non-pure shellable. -/
theorem exists_isPure_not_isNonPureShellable_fin_four :
    ∃ K : PreAbstractSimplicialComplex (Fin 4), K.IsPure 1 ∧ ¬ K.IsNonPureShellable :=
  ⟨disjointTwoEdges, isPure_and_not_isNonPureShellable_disjointTwoEdges⟩

end Witnesses
end PreAbstractSimplicialComplex
