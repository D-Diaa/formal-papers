/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.LowerUpperTopology

/-!
# Rectangular Subsets and Product Open Coverings

This module develops rectangular subsets of binary Cartesian products (characterized by coordinate
recombination and projection factorization), their intersection, equivalence, swap, and topological
closure stability, and generic-fiber closure descent; introduces indexed and binary product open
coverings (`PaperLib.Topology.Sets.IsCoveredByProductOpens` and
`PaperLib.Topology.Sets.IsCoveredByBinaryProductOpens`) together with their union
characterizations, homeomorphism invariance, equivalence with product-topology openness over finite
index types, and strict separation over infinite index types; and establishes open/closed/closure
identities and `[Nontrivial]` positive and negative witnesses on the two-point Sierpiński space
`Topology.upper Bool`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Topology.Sets.IsRectangular`: rectangular subsets of `X₁ × X₂` closed under coordinate
  recombination.
* `PaperLib.Topology.Sets.IsCoveredByProductOpens`: subsets of $\prod_{i \in \iota} X_i$ covered
  by indexed open boxes $\prod_{i \in \iota} V_i$.
* `PaperLib.Topology.Sets.IsCoveredByBinaryProductOpens`: subsets of $X_1 \times X_2$ covered by
  binary open rectangles $V_1 \times V_2$.

## Main results

* `PaperLib.Topology.Sets.eq_fst_prod_snd_iff_isRectangular`,
  `PaperLib.Topology.Sets.IsRectangular.inter`, `PaperLib.Topology.Sets.isRectangular_iInter`,
  `PaperLib.Topology.Sets.isRectangular_sInter`,
  `PaperLib.Topology.Sets.isRectangular_preimage_swap_iff`,
  `PaperLib.Topology.Sets.isRectangular_image_swap_iff`,
  `PaperLib.Topology.Sets.isRectangular_preimage_prodMap_equiv_iff`,
  `PaperLib.Topology.Sets.isRectangular_preimage_prodCongr_iff`,
  `PaperLib.Topology.Sets.IsRectangular.closure`,
  `PaperLib.Topology.Sets.eq_prod_of_isClosed_of_subset_closure_singleton`,
  `PaperLib.Topology.Sets.isRectangular_of_isClosed_of_subset_closure_singleton`: projection
  factorization, lattice/equivalence/closure invariance, and generic-fiber closure descent for
  rectangular subsets.
* `PaperLib.Topology.Sets.isCoveredByProductOpens_iff_isOpen`,
  `PaperLib.Topology.Sets.IsCoveredByProductOpens.isOpen`,
  `PaperLib.Topology.Sets.isCoveredByProductOpens_preimage_piCongrRight_iff`,
  `PaperLib.Topology.Sets.biUnion_productOpens_eq_iff_isCoveredByProductOpens`: union
  characterization, factorwise homeomorphism invariance, and finite-index equivalence with
  product-topology openness.
* `PaperLib.Topology.Sets.isCoveredByBinaryProductOpens_iff_isOpen`,
  `PaperLib.Topology.Sets.IsCoveredByBinaryProductOpens.isOpen`,
  `PaperLib.Topology.Sets.isCoveredByBinaryProductOpens_preimage_prodMap_homeomorph_iff`,
  `PaperLib.Topology.Sets.isCoveredByBinaryProductOpens_preimage_prodCongr_iff`,
  `PaperLib.Topology.Sets.isCoveredByBinaryProductOpens_preimage_swap_iff`,
  `PaperLib.Topology.Sets.isCoveredByBinaryProductOpens_preimage_prodComm_iff`,
  `PaperLib.Topology.Sets.biUnion_binaryProductOpens_eq_iff_isCoveredByBinaryProductOpens`,
  `PaperLib.Topology.Sets.isCoveredByBinaryProductOpens_compl_prod_of_isClosed`: equivalence of
  binary product open coverings with product openness, homeomorphism/swap invariance, and
  complements of closed rectangles.
* `PaperLib.Topology.Sets.upper_bool_eq_generateFrom`,
  `PaperLib.Topology.Sets.isOpen_singleton_true_upper`,
  `PaperLib.Topology.Sets.mem_true_of_isOpen_upper`,
  `PaperLib.Topology.Sets.isClosed_singleton_false_upper`,
  `PaperLib.Topology.Sets.closure_singleton_true_upper`,
  `PaperLib.Topology.Sets.not_isOpen_univ_pi_const_of_infinite`,
  `PaperLib.Topology.Sets.isCoveredByProductOpens_and_not_isOpen_pi_nat_upper`,
  `PaperLib.Topology.Sets.exists_infinite_isCoveredByProductOpens_and_not_isOpen`: Sierpiński
  topology `Topology.upper Bool` and infinite-index strictness showing necessity of `[Finite ι]`
  in `PaperLib.Topology.Sets.isCoveredByProductOpens_iff_isOpen`.
* `PaperLib.Topology.Sets.exists_nontrivial_isRectangular`,
  `PaperLib.Topology.Sets.exists_nontrivial_not_isRectangular`,
  `PaperLib.Topology.Sets.exists_nontrivial_closure_singleton_isRectangular`,
  `PaperLib.Topology.Sets.exists_nontrivial_isCoveredByProductOpens`,
  `PaperLib.Topology.Sets.exists_nontrivial_not_isCoveredByProductOpens`,
  `PaperLib.Topology.Sets.exists_nontrivial_isCoveredByBinaryProductOpens`,
  `PaperLib.Topology.Sets.exists_nontrivial_not_isCoveredByBinaryProductOpens`: `[Nontrivial]`
  positive and negative separation witnesses.

## References

* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris / Addison-Wesley, Ch. I (§4), MR205210.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 1 (§1.1–1.2) & Ch. 2 (§2.3), ISBN 3-88538-006-4,
  MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), 2nd ed., Prentice Hall, Upper Saddle River,
  NJ, §15 & §19, ISBN 0-13-181629-2.

## Tags

rectangular subset, product topology, product open covering, Sierpiński space, generic-fiber
closure descent
-/

public section

open Set TopologicalSpace
open scoped Topology

namespace PaperLib.Topology.Sets

/-! ### Rectangular subsets and generic-fiber closure descent -/

section RectangularSubsets

/-- A subset $Z \subseteq X_1 \times X_2$ is **rectangular** if it is closed under coordinate
recombination: whenever $(x_1, x_2) \in Z$ and $(y_1, y_2) \in Z$, $(x_1, y_2) \in Z$. -/
def IsRectangular {X₁ X₂ : Type*} (Z : Set (X₁ × X₂)) : Prop :=
  ∀ ⦃x y : X₁ × X₂⦄, x ∈ Z → y ∈ Z → (x.1, y.2) ∈ Z

/-- Definitional equality unfolding `PaperLib.Topology.Sets.IsRectangular`. -/
lemma isRectangular_def {X₁ X₂ : Type*} (Z : Set (X₁ × X₂)) :
    IsRectangular Z = ∀ ⦃x y : X₁ × X₂⦄, x ∈ Z → y ∈ Z → (x.1, y.2) ∈ Z := by rfl

/-- Unfolding iff characterization of `PaperLib.Topology.Sets.IsRectangular`. -/
@[grind =]
lemma isRectangular_iff {X₁ X₂ : Type*} {Z : Set (X₁ × X₂)} :
    IsRectangular Z ↔ ∀ ⦃x y : X₁ × X₂⦄, x ∈ Z → y ∈ Z → (x.1, y.2) ∈ Z := Iff.rfl

/-- The empty subset of $X_1 \times X_2$ is rectangular. -/
@[simp]
lemma isRectangular_empty {X₁ X₂ : Type*} : IsRectangular (∅ : Set (X₁ × X₂)) :=
  fun _ _ hx ↦ False.elim hx

/-- The ambient product `Set.univ` in $X_1 \times X_2$ is rectangular. -/
@[simp]
lemma isRectangular_univ {X₁ X₂ : Type*} : IsRectangular (Set.univ : Set (X₁ × X₂)) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Every singleton subset of $X_1 \times X_2$ is rectangular. -/
@[simp]
lemma isRectangular_singleton {X₁ X₂ : Type*} (x : X₁ × X₂) :
    IsRectangular ({x} : Set (X₁ × X₂)) := by
  intro a b ha hb
  rw [Set.mem_singleton_iff] at ha hb ⊢
  rw [ha, hb]

/-- Every Cartesian product $Z_1 \times Z_2 \subseteq X_1 \times X_2$ is rectangular. -/
lemma isRectangular_prod {X₁ X₂ : Type*} (Z₁ : Set X₁) (Z₂ : Set X₂) :
    IsRectangular (Z₁ ×ˢ Z₂) :=
  fun _ _ hx hy ↦ ⟨hx.1, hy.2⟩

/-- A subset $Z \subseteq X_1 \times X_2$ equals $\mathrm{pr}_1(Z) \times \mathrm{pr}_2(Z)$ if and
only if $Z$ is rectangular. -/
lemma eq_fst_prod_snd_iff_isRectangular {X₁ X₂ : Type*} {Z : Set (X₁ × X₂)} :
    Z = (Prod.fst '' Z) ×ˢ (Prod.snd '' Z) ↔ IsRectangular Z := by
  refine ⟨fun hZ x y hx hy ↦ ?_, fun hrect ↦ ?_⟩
  · rw [hZ]; exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  · ext ⟨x₁, y₂⟩
    simp only [Set.mem_prod, Set.mem_image]
    refine ⟨fun h ↦ ⟨⟨(x₁, y₂), h, rfl⟩, ⟨(x₁, y₂), h, rfl⟩⟩, ?_⟩
    rintro ⟨⟨⟨_, _⟩, hx, rfl⟩, ⟨⟨_, _⟩, hy, rfl⟩⟩
    exact hrect hx hy

/-- The intersection of two rectangular subsets of $X_1 \times X_2$ is rectangular. -/
lemma IsRectangular.inter {X₁ X₂ : Type*} {Z W : Set (X₁ × X₂)}
    (hZ : IsRectangular Z) (hW : IsRectangular W) : IsRectangular (Z ∩ W) :=
  fun _ _ hx hy ↦ ⟨hZ hx.1 hy.1, hW hx.2 hy.2⟩

/-- An arbitrary indexed intersection of rectangular subsets of $X_1 \times X_2$ is rectangular. -/
lemma isRectangular_iInter {ι : Sort*} {X₁ X₂ : Type*} {f : ι → Set (X₁ × X₂)}
    (hf : ∀ i, IsRectangular (f i)) : IsRectangular (⋂ i, f i) := by
  intro x y hx hy
  rw [Set.mem_iInter] at hx hy ⊢
  exact fun i ↦ hf i (hx i) (hy i)

/-- The intersection of any set family of rectangular subsets of $X_1 \times X_2$ is rectangular. -/
lemma isRectangular_sInter {X₁ X₂ : Type*} {S : Set (Set (X₁ × X₂))}
    (hS : ∀ Z ∈ S, IsRectangular Z) : IsRectangular (⋂₀ S) :=
  fun _ _ hx hy Z hZ ↦ hS Z hZ (hx Z hZ) (hy Z hZ)

/-- Rectangularity is invariant under preimage along `Prod.swap`. -/
@[simp]
lemma isRectangular_preimage_swap_iff {X₁ X₂ : Type*} {Z : Set (X₂ × X₁)} :
    IsRectangular (Prod.swap ⁻¹' Z) ↔ IsRectangular Z :=
  ⟨fun h x y hx hy ↦ @h y.swap x.swap hy hx, fun h _ _ hx hy ↦ h hy hx⟩

/-- Rectangularity is invariant under image along `Prod.swap`. -/
@[simp]
lemma isRectangular_image_swap_iff {X₁ X₂ : Type*} {Z : Set (X₁ × X₂)} :
    IsRectangular (Prod.swap '' Z) ↔ IsRectangular Z := by
  rw [Set.image_swap_eq_preimage_swap, isRectangular_preimage_swap_iff]

/-- Rectangularity is invariant under preimage along `Prod.map e₁ e₂` for equivalences `e₁, e₂`. -/
@[simp, grind =]
lemma isRectangular_preimage_prodMap_equiv_iff {X₁ X₂ Y₁ Y₂ : Type*}
    (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) {Z : Set (Y₁ × Y₂)} :
    IsRectangular (Prod.map e₁ e₂ ⁻¹' Z) ↔ IsRectangular Z := by
  refine ⟨fun h x y hx hy ↦ ?_, fun h _ _ hx hy ↦ h hx hy⟩
  simpa using @h (e₁.symm x.1, e₂.symm x.2) (e₁.symm y.1, e₂.symm y.2) (by simp [hx]) (by simp [hy])

/-- Rectangularity is invariant under direct image along `Prod.map e₁ e₂` for equivalences
`e₁, e₂`. -/
@[simp, grind =]
lemma isRectangular_image_prodMap_equiv_iff {X₁ X₂ Y₁ Y₂ : Type*}
    (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) {Z : Set (X₁ × X₂)} :
    IsRectangular (Prod.map e₁ e₂ '' Z) ↔ IsRectangular Z := by
  have heq : Prod.map e₁ e₂ '' Z = Prod.map e₁.symm e₂.symm ⁻¹' Z :=
    (Equiv.prodCongr e₁ e₂).image_eq_preimage_symm Z
  rw [heq, isRectangular_preimage_prodMap_equiv_iff]

/-- Rectangularity is invariant under preimage along `Equiv.prodCongr e₁ e₂`. -/
@[grind =]
lemma isRectangular_preimage_prodCongr_iff {X₁ X₂ Y₁ Y₂ : Type*}
    (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) {Z : Set (Y₁ × Y₂)} :
    IsRectangular (Equiv.prodCongr e₁ e₂ ⁻¹' Z) ↔ IsRectangular Z :=
  isRectangular_preimage_prodMap_equiv_iff e₁ e₂

/-- Rectangularity is invariant under direct image along `Equiv.prodCongr e₁ e₂`. -/
@[grind =]
lemma isRectangular_image_prodCongr_iff {X₁ X₂ Y₁ Y₂ : Type*}
    (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) {Z : Set (X₁ × X₂)} :
    IsRectangular (Equiv.prodCongr e₁ e₂ '' Z) ↔ IsRectangular Z :=
  isRectangular_image_prodMap_equiv_iff e₁ e₂

/-- The topological closure of a rectangular subset in $X_1 \times X_2$ is rectangular. -/
lemma IsRectangular.closure {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Z : Set (X₁ × X₂)} (hZ : IsRectangular Z) : IsRectangular (closure Z) := by
  rw [eq_fst_prod_snd_iff_isRectangular.mpr hZ, closure_prod_eq]
  exact isRectangular_prod _ _

/-- Generic-fiber closure descent for closed subsets of a binary product: if $Z \subseteq
X_1 \times X_2$ is closed, $Z \subseteq Z_1 \times Z_2$, $Z_1 \subseteq \overline{\{\eta_1\}}$, and
$\{\eta_1\} \times Z_2 \subseteq Z$, then $Z = Z_1 \times Z_2$. -/
lemma eq_prod_of_isClosed_of_subset_closure_singleton {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {Z : Set (X₁ × X₂)} (hZ : IsClosed Z)
    {Z₁ : Set X₁} {Z₂ : Set X₂} (hZsub : Z ⊆ Z₁ ×ˢ Z₂) {η₁ : X₁}
    (hη₁ : Z₁ ⊆ closure ({η₁} : Set X₁)) (hslice : ({η₁} : Set X₁) ×ˢ Z₂ ⊆ Z) :
    Z = Z₁ ×ˢ Z₂ := by
  refine Set.Subset.antisymm hZsub ?_
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have hclosed_fiber : IsClosed {x : X₁ | (x, x₂) ∈ Z} :=
    hZ.preimage (continuous_id.prodMk continuous_const)
  have hη_mem : ({η₁} : Set X₁) ⊆ {x : X₁ | (x, x₂) ∈ Z} := fun x hx ↦ hslice ⟨hx, hx₂⟩
  exact closure_minimal hη_mem hclosed_fiber (hη₁ hx₁)

/-- Under the hypotheses of generic-fiber closure descent ($Z \subseteq X_1 \times X_2$ closed,
$Z \subseteq Z_1 \times Z_2$, $Z_1 \subseteq \overline{\{\eta_1\}}$, and
$\{\eta_1\} \times Z_2 \subseteq Z$), $Z$ is rectangular. -/
lemma isRectangular_of_isClosed_of_subset_closure_singleton {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {Z : Set (X₁ × X₂)} (hZ : IsClosed Z)
    {Z₁ : Set X₁} {Z₂ : Set X₂} (hZsub : Z ⊆ Z₁ ×ˢ Z₂) {η₁ : X₁}
    (hη₁ : Z₁ ⊆ closure ({η₁} : Set X₁)) (hslice : ({η₁} : Set X₁) ×ˢ Z₂ ⊆ Z) :
    IsRectangular Z := by
  rw [eq_prod_of_isClosed_of_subset_closure_singleton hZ hZsub hη₁ hslice]
  exact isRectangular_prod Z₁ Z₂

end RectangularSubsets

/-! ### Indexed and binary product open coverings -/

section ProductOpenCoverings

/-- For an indexed family of topological spaces $(X_i)_{i \in \iota}$, a subset
$U \subseteq \prod_{i \in \iota} X_i$ satisfies `IsCoveredByProductOpens U` if every point
$x \in U$ admits an open box $\prod_{i \in \iota} V_i \subseteq U$ containing $x$. -/
def IsCoveredByProductOpens {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (U : Set (∀ i, X i)) : Prop :=
  ∀ ⦃x : ∀ i, X i⦄, x ∈ U →
    ∃ V : ∀ i, Set (X i), (∀ i, IsOpen (V i)) ∧ x ∈ Set.pi Set.univ V ∧ Set.pi Set.univ V ⊆ U

/-- Definitional equality unfolding `PaperLib.Topology.Sets.IsCoveredByProductOpens`. -/
lemma isCoveredByProductOpens_def {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (U : Set (∀ i, X i)) :
    IsCoveredByProductOpens U =
      ∀ ⦃x : ∀ i, X i⦄, x ∈ U →
        ∃ V : ∀ i, Set (X i),
          (∀ i, IsOpen (V i)) ∧ x ∈ Set.pi Set.univ V ∧ Set.pi Set.univ V ⊆ U := by rfl

/-- Unfolding iff characterization of `PaperLib.Topology.Sets.IsCoveredByProductOpens`. -/
@[grind =]
lemma isCoveredByProductOpens_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {U : Set (∀ i, X i)} :
    IsCoveredByProductOpens U ↔
      ∀ ⦃x : ∀ i, X i⦄, x ∈ U →
        ∃ V : ∀ i, Set (X i),
          (∀ i, IsOpen (V i)) ∧ x ∈ Set.pi Set.univ V ∧ Set.pi Set.univ V ⊆ U := Iff.rfl

/-- The empty subset of $\prod_{i \in \iota} X_i$ is covered by product opens. -/
@[simp]
lemma isCoveredByProductOpens_empty {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] :
    IsCoveredByProductOpens (∅ : Set (∀ i, X i)) :=
  fun _ hx ↦ False.elim hx

/-- The whole product space `Set.univ` is covered by product opens. -/
@[simp]
lemma isCoveredByProductOpens_univ {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] :
    IsCoveredByProductOpens (Set.univ : Set (∀ i, X i)) :=
  fun _ _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, by simp, Set.subset_univ _⟩

/-- Every indexed box $\prod_{i \in \iota} V_i$ of open subsets $V_i \subseteq X_i$ is covered by
product opens. -/
lemma isCoveredByProductOpens_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {V : ∀ i, Set (X i)} (hV : ∀ i, IsOpen (V i)) :
    IsCoveredByProductOpens (Set.pi Set.univ V) :=
  fun _ hx ↦ ⟨V, hV, hx, Set.Subset.rfl⟩

/-- `IsCoveredByProductOpens` is closed under binary unions. -/
lemma IsCoveredByProductOpens.union {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {U W : Set (∀ i, X i)}
    (hU : IsCoveredByProductOpens U) (hW : IsCoveredByProductOpens W) :
    IsCoveredByProductOpens (U ∪ W) := fun _ hx ↦
  hx.elim (fun hxU ↦ let ⟨V, hV, hxV, hVU⟩ := hU hxU; ⟨V, hV, hxV, hVU.trans subset_union_left⟩)
    (fun hxW ↦ let ⟨V, hV, hxV, hVW⟩ := hW hxW; ⟨V, hV, hxV, hVW.trans subset_union_right⟩)

/-- `IsCoveredByProductOpens` is closed under arbitrary indexed unions. -/
lemma isCoveredByProductOpens_iUnion {ι : Type*} {κ : Sort*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {f : κ → Set (∀ i, X i)}
    (hf : ∀ k, IsCoveredByProductOpens (f k)) :
    IsCoveredByProductOpens (⋃ k, f k) := fun _ hx ↦
  let ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
  let ⟨V, hV, hxV, hVf⟩ := hf k hxk
  ⟨V, hV, hxV, hVf.trans (Set.subset_iUnion f k)⟩

/-- `IsCoveredByProductOpens` is closed under unions of arbitrary set families. -/
lemma isCoveredByProductOpens_sUnion {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {S : Set (Set (∀ i, X i))}
    (hS : ∀ U ∈ S, IsCoveredByProductOpens U) :
    IsCoveredByProductOpens (⋃₀ S) := fun _ hx ↦
  let ⟨U, hUS, hxU⟩ := Set.mem_sUnion.mp hx
  let ⟨V, hV, hxV, hVU⟩ := hS U hUS hxU
  ⟨V, hV, hxV, hVU.trans (Set.subset_sUnion_of_mem hUS)⟩

/-- `IsCoveredByProductOpens` is closed under binary intersections. -/
lemma IsCoveredByProductOpens.inter {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {U W : Set (∀ i, X i)}
    (hU : IsCoveredByProductOpens U) (hW : IsCoveredByProductOpens W) :
    IsCoveredByProductOpens (U ∩ W) := fun _ hx ↦
  let ⟨V, hV, hxV, hVU⟩ := hU hx.1
  let ⟨V', hV', hxV', hVW⟩ := hW hx.2
  ⟨fun i ↦ V i ∩ V' i, fun i ↦ (hV i).inter (hV' i), fun i hi ↦ ⟨hxV i hi, hxV' i hi⟩,
    fun _ hy ↦ ⟨hVU fun i hi ↦ (hy i hi).1, hVW fun i hi ↦ (hy i hi).2⟩⟩

/-- Over a finite index type $\iota$, a subset $U \subseteq \prod_{i \in \iota} X_i$ satisfies
`IsCoveredByProductOpens U` if and only if $U$ is open in the product topology. -/
lemma isCoveredByProductOpens_iff_isOpen {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {U : Set (∀ i, X i)} :
    IsCoveredByProductOpens U ↔ IsOpen U := by
  rw [isCoveredByProductOpens_iff, isOpen_pi_iff']
  refine forall₂_congr fun x _ ↦ exists_congr fun V ↦ ?_
  simp only [Set.mem_univ_pi, forall_and, and_assoc]

/-- Over a finite index type $\iota$, every subset covered by product opens is open. -/
lemma IsCoveredByProductOpens.isOpen {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {U : Set (∀ i, X i)} (hU : IsCoveredByProductOpens U) :
    IsOpen U :=
  isCoveredByProductOpens_iff_isOpen.mp hU

/-- Being covered by product opens is invariant under preimage along `Homeomorph.piCongrRight e`. -/
@[simp]
lemma isCoveredByProductOpens_preimage_piCongrRight_iff {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, X i ≃ₜ Y i) {U : Set (∀ i, Y i)} :
    IsCoveredByProductOpens (Homeomorph.piCongrRight e ⁻¹' U) ↔
      IsCoveredByProductOpens U := by
  constructor
  · intro h y hy
    have hx : (Homeomorph.piCongrRight e).symm y ∈ Homeomorph.piCongrRight e ⁻¹' U := by
      rwa [Set.mem_preimage, Homeomorph.apply_symm_apply]
    rcases h hx with ⟨V, hVopen, hxV, hVU⟩
    refine ⟨fun i ↦ (e i).symm ⁻¹' V i, fun i ↦ (hVopen i).preimage (e i).symm.continuous,
      fun i hi ↦ hxV i hi, fun z hz ↦ ?_⟩
    have hzV : (Homeomorph.piCongrRight e).symm z ∈ Set.pi Set.univ V := fun i hi ↦ hz i hi
    have hzU := hVU hzV
    rwa [Set.mem_preimage, Homeomorph.apply_symm_apply] at hzU
  · intro h x hx
    rcases h hx with ⟨V, hVopen, hxV, hVU⟩
    exact ⟨fun i ↦ e i ⁻¹' V i, fun i ↦ (hVopen i).preimage (e i).continuous,
      fun i hi ↦ hxV i hi, fun z hz ↦ hVU fun i hi ↦ hz i hi⟩

/-- Being covered by product opens is invariant under direct image along
`Homeomorph.piCongrRight e`. -/
@[simp, grind =]
lemma isCoveredByProductOpens_image_piCongrRight_iff {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, X i ≃ₜ Y i) {U : Set (∀ i, X i)} :
    IsCoveredByProductOpens (Homeomorph.piCongrRight e '' U) ↔
      IsCoveredByProductOpens U := by
  rw [← isCoveredByProductOpens_preimage_piCongrRight_iff e, Homeomorph.preimage_image]

/-- If $U \subseteq \prod_{i \in \iota} X_i$ satisfies `IsCoveredByProductOpens U`, then $U$ equals
the union of all product open boxes $\prod_{i \in \iota} V_i$ contained in $U$. -/
lemma biUnion_productOpens_eq_of_isCoveredByProductOpens {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {U : Set (∀ i, X i)} (hU : IsCoveredByProductOpens U) :
    (⋃ (V : ∀ i, Set (X i)) (_ : (∀ i, IsOpen (V i)) ∧ Set.pi Set.univ V ⊆ U),
      Set.pi Set.univ V) = U := by
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, ⟨_, hVU⟩, hxV⟩ ↦ hVU hxV,
    fun hxU ↦ let ⟨V, hVopen, hxV, hVU⟩ := hU hxU; ⟨V, ⟨hVopen, hVU⟩, hxV⟩⟩

/-- The union of all product open boxes $\prod_{i \in \iota} V_i \subseteq U$ equals $U$ if and
only if $U$ satisfies `IsCoveredByProductOpens U`. -/
lemma biUnion_productOpens_eq_iff_isCoveredByProductOpens {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {U : Set (∀ i, X i)} :
    (⋃ (V : ∀ i, Set (X i)) (_ : (∀ i, IsOpen (V i)) ∧ Set.pi Set.univ V ⊆ U),
      Set.pi Set.univ V) = U ↔ IsCoveredByProductOpens U := by
  refine ⟨fun h x hxU ↦ ?_, biUnion_productOpens_eq_of_isCoveredByProductOpens⟩
  rw [← h, Set.mem_iUnion] at hxU
  rcases hxU with ⟨V, hxV⟩
  rw [Set.mem_iUnion] at hxV
  rcases hxV with ⟨⟨hVopen, hVU⟩, hx⟩
  exact ⟨V, hVopen, hx, hVU⟩

/-- For topological spaces $X_1, X_2$, a subset $U \subseteq X_1 \times X_2$ satisfies
`IsCoveredByBinaryProductOpens U` if every point $x \in U$ has a binary product open neighborhood
$V_1 \times V_2 \subseteq U$. -/
def IsCoveredByBinaryProductOpens {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (U : Set (X₁ × X₂)) : Prop :=
  ∀ ⦃x : X₁ × X₂⦄, x ∈ U →
    ∃ (V₁ : Set X₁) (V₂ : Set X₂), IsOpen V₁ ∧ IsOpen V₂ ∧ x ∈ V₁ ×ˢ V₂ ∧ V₁ ×ˢ V₂ ⊆ U

/-- Definitional equality unfolding `PaperLib.Topology.Sets.IsCoveredByBinaryProductOpens`. -/
lemma isCoveredByBinaryProductOpens_def {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (U : Set (X₁ × X₂)) :
    IsCoveredByBinaryProductOpens U =
      ∀ ⦃x : X₁ × X₂⦄, x ∈ U →
        ∃ (V₁ : Set X₁) (V₂ : Set X₂),
          IsOpen V₁ ∧ IsOpen V₂ ∧ x ∈ V₁ ×ˢ V₂ ∧ V₁ ×ˢ V₂ ⊆ U := by rfl

/-- Unfolding iff characterization of `PaperLib.Topology.Sets.IsCoveredByBinaryProductOpens`. -/
@[grind =]
lemma isCoveredByBinaryProductOpens_iff {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {U : Set (X₁ × X₂)} :
    IsCoveredByBinaryProductOpens U ↔
      ∀ ⦃x : X₁ × X₂⦄, x ∈ U →
        ∃ (V₁ : Set X₁) (V₂ : Set X₂),
          IsOpen V₁ ∧ IsOpen V₂ ∧ x ∈ V₁ ×ˢ V₂ ∧ V₁ ×ˢ V₂ ⊆ U := Iff.rfl

/-- A subset $U \subseteq X_1 \times X_2$ satisfies `IsCoveredByBinaryProductOpens U` if and only
if $U$ is open in the product topology on $X_1 \times X_2$. -/
lemma isCoveredByBinaryProductOpens_iff_isOpen {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {U : Set (X₁ × X₂)} :
    IsCoveredByBinaryProductOpens U ↔ IsOpen U := by
  rw [isCoveredByBinaryProductOpens_iff, isOpen_prod_iff]
  exact ⟨fun h a b hab ↦
    let ⟨V₁, V₂, h1, h2, ⟨ha, hb⟩, hs⟩ := h hab; ⟨V₁, V₂, h1, h2, ha, hb, hs⟩,
    fun h ⟨a, b⟩ hab ↦
    let ⟨V₁, V₂, h1, h2, ha, hb, hs⟩ := h a b hab; ⟨V₁, V₂, h1, h2, ⟨ha, hb⟩, hs⟩⟩

/-- Every subset of $X_1 \times X_2$ covered by binary product opens is open. -/
lemma IsCoveredByBinaryProductOpens.isOpen {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {U : Set (X₁ × X₂)} (hU : IsCoveredByBinaryProductOpens U) :
    IsOpen U :=
  isCoveredByBinaryProductOpens_iff_isOpen.mp hU

/-- The empty subset of $X_1 \times X_2$ is covered by binary product opens. -/
@[simp]
lemma isCoveredByBinaryProductOpens_empty {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] : IsCoveredByBinaryProductOpens (∅ : Set (X₁ × X₂)) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr isOpen_empty

/-- The whole product space `Set.univ` in $X_1 \times X_2$ is covered by binary product opens. -/
@[simp]
lemma isCoveredByBinaryProductOpens_univ {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] : IsCoveredByBinaryProductOpens (Set.univ : Set (X₁ × X₂)) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr isOpen_univ

/-- Every binary product $V_1 \times V_2$ of open subsets is covered by binary product opens. -/
lemma isCoveredByBinaryProductOpens_prod {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {V₁ : Set X₁} {V₂ : Set X₂} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) :
    IsCoveredByBinaryProductOpens (V₁ ×ˢ V₂) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr (hV₁.prod hV₂)

/-- `IsCoveredByBinaryProductOpens` is closed under binary unions. -/
lemma IsCoveredByBinaryProductOpens.union {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {U W : Set (X₁ × X₂)}
    (hU : IsCoveredByBinaryProductOpens U) (hW : IsCoveredByBinaryProductOpens W) :
    IsCoveredByBinaryProductOpens (U ∪ W) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr (hU.isOpen.union hW.isOpen)

/-- `IsCoveredByBinaryProductOpens` is closed under arbitrary indexed unions. -/
lemma isCoveredByBinaryProductOpens_iUnion {κ : Sort*} {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {f : κ → Set (X₁ × X₂)}
    (hf : ∀ k, IsCoveredByBinaryProductOpens (f k)) :
    IsCoveredByBinaryProductOpens (⋃ k, f k) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr (isOpen_iUnion fun k ↦ (hf k).isOpen)

/-- `IsCoveredByBinaryProductOpens` is closed under unions of arbitrary set families. -/
lemma isCoveredByBinaryProductOpens_sUnion {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {S : Set (Set (X₁ × X₂))}
    (hS : ∀ U ∈ S, IsCoveredByBinaryProductOpens U) :
    IsCoveredByBinaryProductOpens (⋃₀ S) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr (isOpen_sUnion fun U hU ↦ (hS U hU).isOpen)

/-- `IsCoveredByBinaryProductOpens` is closed under binary intersections. -/
lemma IsCoveredByBinaryProductOpens.inter {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {U W : Set (X₁ × X₂)}
    (hU : IsCoveredByBinaryProductOpens U) (hW : IsCoveredByBinaryProductOpens W) :
    IsCoveredByBinaryProductOpens (U ∩ W) :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr (hU.isOpen.inter hW.isOpen)

/-- Being covered by binary product opens is invariant under preimage along `Prod.map e₁ e₂` for
homeomorphisms `e₁, e₂`. -/
@[simp, grind =]
lemma isCoveredByBinaryProductOpens_preimage_prodMap_homeomorph_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) {U : Set (Y₁ × Y₂)} :
    IsCoveredByBinaryProductOpens (Prod.map e₁ e₂ ⁻¹' U) ↔
      IsCoveredByBinaryProductOpens U := by
  rw [← Homeomorph.coe_prodCongr, isCoveredByBinaryProductOpens_iff_isOpen,
    isCoveredByBinaryProductOpens_iff_isOpen, Homeomorph.isOpen_preimage]

/-- Being covered by binary product opens is invariant under preimage along `e₁.prodCongr e₂`. -/
@[grind =]
lemma isCoveredByBinaryProductOpens_preimage_prodCongr_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) {U : Set (Y₁ × Y₂)} :
    IsCoveredByBinaryProductOpens (e₁.prodCongr e₂ ⁻¹' U) ↔
      IsCoveredByBinaryProductOpens U :=
  isCoveredByBinaryProductOpens_preimage_prodMap_homeomorph_iff e₁ e₂

/-- Being covered by binary product opens is invariant under preimage along `Prod.swap`. -/
@[simp, grind =]
lemma isCoveredByBinaryProductOpens_preimage_swap_iff {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {U : Set (X₂ × X₁)} :
    IsCoveredByBinaryProductOpens (Prod.swap ⁻¹' U) ↔ IsCoveredByBinaryProductOpens U := by
  rw [← Homeomorph.coe_prodComm, isCoveredByBinaryProductOpens_iff_isOpen,
    isCoveredByBinaryProductOpens_iff_isOpen, Homeomorph.isOpen_preimage]

/-- Being covered by binary product opens is invariant under `Homeomorph.prodComm X₁ X₂`. -/
@[grind =]
lemma isCoveredByBinaryProductOpens_preimage_prodComm_iff {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {U : Set (X₂ × X₁)} :
    IsCoveredByBinaryProductOpens (Homeomorph.prodComm X₁ X₂ ⁻¹' U) ↔
      IsCoveredByBinaryProductOpens U :=
  isCoveredByBinaryProductOpens_preimage_swap_iff

/-- Being covered by binary product opens is invariant under direct image along `Prod.map e₁ e₂`
for homeomorphisms `e₁, e₂`. -/
@[simp, grind =]
lemma isCoveredByBinaryProductOpens_image_prodMap_homeomorph_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) {U : Set (X₁ × X₂)} :
    IsCoveredByBinaryProductOpens (Prod.map e₁ e₂ '' U) ↔
      IsCoveredByBinaryProductOpens U := by
  rw [← Homeomorph.coe_prodCongr, ← isCoveredByBinaryProductOpens_preimage_prodCongr_iff e₁ e₂,
    Homeomorph.preimage_image]

/-- Being covered by binary product opens is invariant under image along `e₁.prodCongr e₂`. -/
@[grind =]
lemma isCoveredByBinaryProductOpens_image_prodCongr_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) {U : Set (X₁ × X₂)} :
    IsCoveredByBinaryProductOpens (e₁.prodCongr e₂ '' U) ↔
      IsCoveredByBinaryProductOpens U :=
  isCoveredByBinaryProductOpens_image_prodMap_homeomorph_iff e₁ e₂

/-- Being covered by binary product opens is invariant under direct image along `Prod.swap`. -/
@[simp, grind =]
lemma isCoveredByBinaryProductOpens_image_swap_iff {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {U : Set (X₁ × X₂)} :
    IsCoveredByBinaryProductOpens (Prod.swap '' U) ↔ IsCoveredByBinaryProductOpens U := by
  rw [Set.image_swap_eq_preimage_swap, isCoveredByBinaryProductOpens_preimage_swap_iff]

/-- Being covered by binary product opens is invariant under image along
`Homeomorph.prodComm X₁ X₂`. -/
@[grind =]
lemma isCoveredByBinaryProductOpens_image_prodComm_iff {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {U : Set (X₁ × X₂)} :
    IsCoveredByBinaryProductOpens (Homeomorph.prodComm X₁ X₂ '' U) ↔
      IsCoveredByBinaryProductOpens U :=
  isCoveredByBinaryProductOpens_image_swap_iff

/-- If $U \subseteq X_1 \times X_2$ satisfies `IsCoveredByBinaryProductOpens U`, then $U$ equals
the union of all binary product open rectangles $V_1 \times V_2$ contained in $U$. -/
lemma biUnion_binaryProductOpens_eq_of_isCoveredByBinaryProductOpens {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {U : Set (X₁ × X₂)}
    (hU : IsCoveredByBinaryProductOpens U) :
    (⋃ (V₁ : Set X₁) (V₂ : Set X₂) (_ : IsOpen V₁ ∧ IsOpen V₂ ∧ V₁ ×ˢ V₂ ⊆ U),
      V₁ ×ˢ V₂) = U := by
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, _, ⟨_, _, hVU⟩, hxV⟩ ↦ hVU hxV,
    fun hxU ↦ let ⟨V₁, V₂, hV₁, hV₂, hxV, hVU⟩ := hU hxU; ⟨V₁, V₂, ⟨hV₁, hV₂, hVU⟩, hxV⟩⟩

/-- The union of all binary product open rectangles $V_1 \times V_2 \subseteq U$ equals $U$ if and
only if $U$ satisfies `IsCoveredByBinaryProductOpens U`. -/
lemma biUnion_binaryProductOpens_eq_iff_isCoveredByBinaryProductOpens {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {U : Set (X₁ × X₂)} :
    (⋃ (V₁ : Set X₁) (V₂ : Set X₂) (_ : IsOpen V₁ ∧ IsOpen V₂ ∧ V₁ ×ˢ V₂ ⊆ U),
      V₁ ×ˢ V₂) = U ↔ IsCoveredByBinaryProductOpens U := by
  refine ⟨fun h x hxU ↦ ?_, biUnion_binaryProductOpens_eq_of_isCoveredByBinaryProductOpens⟩
  rw [← h, Set.mem_iUnion] at hxU
  rcases hxU with ⟨V₁, hxV₁⟩
  rw [Set.mem_iUnion] at hxV₁
  rcases hxV₁ with ⟨V₂, hxV₂⟩
  rw [Set.mem_iUnion] at hxV₂
  rcases hxV₂ with ⟨⟨hV₁, hV₂, hVU⟩, hx⟩
  exact ⟨V₁, V₂, hV₁, hV₂, hx, hVU⟩

/-- For closed subsets $Z_1 \subseteq X_1$ and $Z_2 \subseteq X_2$, the complement
$(Z_1 \times Z_2)^c \subseteq X_1 \times X_2$ is covered by binary product opens. -/
lemma isCoveredByBinaryProductOpens_compl_prod_of_isClosed {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {Z₁ : Set X₁} {Z₂ : Set X₂}
    (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) :
    IsCoveredByBinaryProductOpens (Z₁ ×ˢ Z₂)ᶜ :=
  isCoveredByBinaryProductOpens_iff_isOpen.mpr (hZ₁.prod hZ₂).isOpen_compl

end ProductOpenCoverings

/-! ### Sierpiński topology on `Bool`, infinite-product strictness, and `[Nontrivial]` witnesses -/

section SierpinskiWitnesses

/-- The upper topology `Topology.upper Bool` on `Bool` (`false < true`) coincides with the
Sierpiński topology generated by `{{true}}`. -/
lemma upper_bool_eq_generateFrom : Topology.upper Bool = generateFrom {{true}} := by
  change generateFrom {s : Set Bool | ∃ a, (Iic a)ᶜ = s} = generateFrom {{true}}
  rw [← generateFrom_insert_empty (s := {{true}})]
  congr 1
  ext s
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    cases a
    · exact Or.inr (by ext b; cases b <;> simp)
    · exact Or.inl (by ext b; cases b <;> simp)
  · rintro (rfl | rfl)
    · exact ⟨true, by ext b; cases b <;> simp⟩
    · exact ⟨false, by ext b; cases b <;> simp⟩

/-- In `Bool` equipped with `Topology.upper Bool`, the singleton `{true}` is open. -/
lemma isOpen_singleton_true_upper : IsOpen[Topology.upper Bool] ({true} : Set Bool) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  have : Topology.IsUpper Bool := ⟨rfl⟩
  have h : ({true} : Set Bool) = (Iic false)ᶜ := by ext b; cases b <;> simp
  exact h ▸ isClosed_Iic.isOpen_compl

/-- In `Bool` equipped with `Topology.upper Bool`, every open set containing `false` also contains
`true`. -/
lemma mem_true_of_isOpen_upper {V : Set Bool} (hV : IsOpen[Topology.upper Bool] V)
    (hfalse : false ∈ V) : true ∈ V := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  have : Topology.IsUpper Bool := ⟨rfl⟩
  exact Topology.IsUpper.isUpperSet_of_isOpen hV (Bool.false_le true) hfalse

/-- In `Bool` equipped with `Topology.upper Bool`, the singleton `{false}` is closed. -/
lemma isClosed_singleton_false_upper : IsClosed[Topology.upper Bool] ({false} : Set Bool) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  have : Topology.IsUpper Bool := ⟨rfl⟩
  have h : ({false} : Set Bool) = Iic false := by ext b; cases b <;> simp
  exact h ▸ isClosed_Iic

/-- In `Bool` equipped with `Topology.upper Bool`, `closure {true} = Set.univ`. -/
lemma closure_singleton_true_upper :
    closure[Topology.upper Bool] ({true} : Set Bool) = Set.univ := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  have : Topology.IsUpper Bool := ⟨rfl⟩
  rw [Topology.IsUpper.closure_singleton]
  ext b; cases b <;> simp

/-- In `Bool × Bool`, the singleton `{(true, true)}` is rectangular. -/
lemma isRectangular_singleton_bool : IsRectangular ({(true, true)} : Set (Bool × Bool)) :=
  isRectangular_singleton (true, true)

/-- In `Bool × Bool`, the horizontal slice `{true} ×ˢ Set.univ` is rectangular. -/
lemma isRectangular_singleton_true_prod_univ_bool :
    IsRectangular (({true} : Set Bool) ×ˢ (Set.univ : Set Bool)) :=
  isRectangular_prod {true} Set.univ

/-- In `Bool × Bool`, the diagonal `{p | p.1 = p.2}` is not rectangular. -/
lemma not_isRectangular_diagonal_bool : ¬ IsRectangular {p : Bool × Bool | p.1 = p.2} :=
  fun h ↦ Bool.false_ne_true (@h (true, true) (false, false) rfl rfl).symm

/-- There exist a nontrivial type $X$ and a proper, nontrivial rectangular subset
$Z \subseteq X \times X$. -/
theorem exists_nontrivial_isRectangular :
    ∃ (X : Type) (_ : Nontrivial X) (Z : Set (X × X)) (_ : Nontrivial Z) (_ : Z ≠ Set.univ),
      IsRectangular Z :=
  ⟨Bool, inferInstance, ({true} : Set Bool) ×ˢ (Set.univ : Set Bool),
    ⟨⟨(true, true), ⟨rfl, trivial⟩⟩, ⟨(true, false), ⟨rfl, trivial⟩⟩, by decide⟩,
    fun h ↦ Bool.false_ne_true ((h.symm ▸ Set.mem_univ ((false, true) : Bool × Bool)).1),
    isRectangular_singleton_true_prod_univ_bool⟩

/-- There exist a nontrivial type $X$ and a non-rectangular subset $Z \subseteq X \times X$. -/
theorem exists_nontrivial_not_isRectangular :
    ∃ (X : Type) (_ : Nontrivial X) (Z : Set (X × X)), ¬ IsRectangular Z :=
  ⟨Bool, inferInstance, {p : Bool × Bool | p.1 = p.2}, not_isRectangular_diagonal_bool⟩

/-- On `Bool × Bool` with `Topology.upper Bool` on each factor, `Set.univ ×ˢ {false}` is
rectangular via generic-fiber closure descent from `{true} ×ˢ {false}`. -/
lemma isRectangular_univ_prod_false_upper :
    IsRectangular ((Set.univ : Set Bool) ×ˢ ({false} : Set Bool)) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  exact isRectangular_of_isClosed_of_subset_closure_singleton
    (isClosed_univ.prod isClosed_singleton_false_upper) Set.Subset.rfl
    (by rw [closure_singleton_true_upper]) (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)

/-- Joint non-vacuity witness for generic-fiber closure descent: there exist topological spaces
$X_1, X_2$, a nontrivial subset $Z_1 \subseteq X_1$, $Z_2 \subseteq X_2$, $\eta_1 \in X_1$, and a
proper nontrivial closed subset $Z \subseteq X_1 \times X_2$ satisfying
$Z \subseteq Z_1 \times Z_2$, $Z_1 \subseteq \overline{\{\eta_1\}}$,
$\{\eta_1\} \times Z_2 \subseteq Z$, and `IsRectangular Z`. -/
theorem exists_nontrivial_closure_singleton_isRectangular :
    ∃ (X₁ X₂ : Type) (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂)
      (Z : Set (X₁ × X₂)) (Z₁ : Set X₁) (Z₂ : Set X₂) (η₁ : X₁)
      (_ : Nontrivial Z₁) (_ : Nontrivial Z) (_ : Z ≠ Set.univ)
      (_ : IsClosed Z) (_ : Z ⊆ Z₁ ×ˢ Z₂)
      (_ : Z₁ ⊆ closure ({η₁} : Set X₁)) (_ : ({η₁} : Set X₁) ×ˢ Z₂ ⊆ Z),
      IsRectangular Z := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  exact ⟨Bool, Bool, inferInstance, inferInstance,
    (Set.univ : Set Bool) ×ˢ ({false} : Set Bool), Set.univ, {false}, true,
    ⟨⟨true, trivial⟩, ⟨false, trivial⟩, by decide⟩,
    ⟨⟨(true, false), ⟨trivial, rfl⟩⟩, ⟨(false, false), ⟨trivial, rfl⟩⟩, by decide⟩,
    fun h ↦ Bool.false_ne_true ((h.symm ▸ Set.mem_univ ((true, true) : Bool × Bool)).2.symm),
    isClosed_univ.prod isClosed_singleton_false_upper, Set.Subset.rfl,
    by rw [closure_singleton_true_upper], Set.prod_mono (Set.subset_univ _) Set.Subset.rfl,
    isRectangular_univ_prod_false_upper⟩

/-- In `Fin 2 → Bool` with `Topology.upper Bool` on each coordinate, the box
`Set.pi Set.univ (fun _ ↦ {true})` is covered by indexed product opens. -/
lemma isCoveredByProductOpens_pi_singleton_true_upper :
    @IsCoveredByProductOpens (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Topology.upper Bool)
      (Set.pi Set.univ (fun _ : Fin 2 ↦ ({true} : Set Bool))) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  exact isCoveredByProductOpens_pi fun _ ↦ isOpen_singleton_true_upper

/-- In `Fin 2 → Bool` with `Topology.upper Bool` on each coordinate, `{fun _ ↦ false}` is not
covered by indexed product opens. -/
lemma not_isCoveredByProductOpens_singleton_false_upper :
    ¬ @IsCoveredByProductOpens (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Topology.upper Bool)
      ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  intro h
  rcases h rfl with ⟨V, hVopen, hxV, hVU⟩
  have htrue : (fun _ : Fin 2 ↦ true) ∈ Set.pi Set.univ V := fun i _ ↦
    mem_true_of_isOpen_upper (hVopen i) (hxV i (Set.mem_univ i))
  exact Bool.false_ne_true (congr_fun (hVU htrue) 0).symm

/-- Over any infinite index type $\iota$ and topological space $X$, the infinite constant box
$\prod_{i \in \iota} s$ of a nonempty proper subset $s \subsetneq X$ is never open in the Tychonoff
product topology on $\iota \to X$. -/
theorem not_isOpen_univ_pi_const_of_infinite {ι X : Type*} [Infinite ι] [TopologicalSpace X]
    {s : Set X} (hne : s.Nonempty) (hproper : s ≠ Set.univ) :
    ¬ IsOpen (Set.pi Set.univ (fun _ : ι ↦ s)) := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem s).mp hproper
  intro hopen
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hopen (fun _ ↦ a) (fun _ _ ↦ ha)
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset I
  let y : ι → X := fun i ↦ if i ∈ I then a else b
  have hy : y ∈ Set.pi (I : Set ι) u := fun i hi ↦ by
    have hiI : i ∈ I := hi
    simpa only [y, hiI, ↓reduceIte] using (hu i hiI).2
  have hyk : y k ∈ s := hsub hy k (Set.mem_univ k)
  simp only [y, hk, ↓reduceIte] at hyk
  exact hb hyk

/-- Under `Topology.upper Bool` on each coordinate of `ℕ → Bool`, the infinite box
`Set.pi Set.univ (fun _ : ℕ ↦ {true})` satisfies `IsCoveredByProductOpens` yet is not open in the
Tychonoff product topology, proving the necessity of `[Finite ι]` in
`PaperLib.Topology.Sets.isCoveredByProductOpens_iff_isOpen`. -/
theorem isCoveredByProductOpens_and_not_isOpen_pi_nat_upper :
    @IsCoveredByProductOpens ℕ (fun _ ↦ Bool) (fun _ ↦ Topology.upper Bool)
      (Set.pi Set.univ (fun _ : ℕ ↦ ({true} : Set Bool))) ∧
    ¬ @IsOpen (ℕ → Bool) (@Pi.topologicalSpace ℕ (fun _ ↦ Bool) fun _ ↦ Topology.upper Bool)
      (Set.pi Set.univ (fun _ : ℕ ↦ ({true} : Set Bool))) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  exact ⟨isCoveredByProductOpens_pi (fun _ ↦ isOpen_singleton_true_upper),
    not_isOpen_univ_pi_const_of_infinite ⟨true, rfl⟩
      (fun h ↦ Bool.false_ne_true (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ false)))⟩

/-- There exist an infinite index type $\iota$, nontrivial topological spaces $(X_i)_{i \in \iota}$,
and a subset $U \subseteq \prod_{i \in \iota} X_i$ that is covered by product opens
(`IsCoveredByProductOpens U`) but not open in the product topology (`¬ IsOpen U`). -/
theorem exists_infinite_isCoveredByProductOpens_and_not_isOpen :
    ∃ (ι : Type) (_ : Infinite ι) (X : ι → Type) (_ : ∀ i, Nontrivial (X i))
      (_ : ∀ i, TopologicalSpace (X i)) (U : Set (∀ i, X i)),
      IsCoveredByProductOpens U ∧ ¬ IsOpen U :=
  ⟨ℕ, inferInstance, fun _ ↦ Bool, fun _ ↦ inferInstance, fun _ ↦ Topology.upper Bool,
    Set.pi Set.univ (fun _ : ℕ ↦ ({true} : Set Bool)),
    isCoveredByProductOpens_and_not_isOpen_pi_nat_upper⟩

/-- There exist a nontrivial index type $\iota$, nontrivial topological spaces
$(X_i)_{i \in \iota}$, and a proper nonempty subset $U \subseteq \prod_{i \in \iota} X_i$ covered
by product opens. -/
theorem exists_nontrivial_isCoveredByProductOpens :
    ∃ (ι : Type) (_ : Nontrivial ι) (X : ι → Type) (_ : ∀ i, Nontrivial (X i))
      (_ : ∀ i, TopologicalSpace (X i)) (U : Set (∀ i, X i)) (_ : U.Nonempty) (_ : U ≠ Set.univ),
      IsCoveredByProductOpens U := by
  refine ⟨Fin 2, inferInstance, fun _ ↦ Bool, fun _ ↦ inferInstance, fun _ ↦ Topology.upper Bool,
    Set.pi Set.univ (fun _ : Fin 2 ↦ ({true} : Set Bool)),
    ⟨fun _ ↦ true, fun _ _ ↦ rfl⟩, fun h ↦ ?_,
    isCoveredByProductOpens_pi_singleton_true_upper⟩
  have hmem : (fun _ : Fin 2 ↦ false) ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ ({true} : Set Bool)) :=
    h.symm ▸ Set.mem_univ _
  exact Bool.false_ne_true (hmem 0 (Set.mem_univ 0))

/-- There exist a nontrivial index type $\iota$, nontrivial topological spaces
$(X_i)_{i \in \iota}$, and a subset $U \subseteq \prod_{i \in \iota} X_i$ not covered by product
opens. -/
theorem exists_nontrivial_not_isCoveredByProductOpens :
    ∃ (ι : Type) (_ : Nontrivial ι) (X : ι → Type) (_ : ∀ i, Nontrivial (X i))
      (_ : ∀ i, TopologicalSpace (X i)) (U : Set (∀ i, X i)),
      ¬ IsCoveredByProductOpens U :=
  ⟨Fin 2, inferInstance, fun _ ↦ Bool, fun _ ↦ inferInstance, fun _ ↦ Topology.upper Bool,
    {fun _ : Fin 2 ↦ false}, not_isCoveredByProductOpens_singleton_false_upper⟩

/-- In `Bool × Bool` with `Topology.upper Bool` on each factor, `{true} ×ˢ {true}` is covered by
binary product opens. -/
lemma isCoveredByBinaryProductOpens_singleton_true_upper :
    @IsCoveredByBinaryProductOpens Bool Bool (Topology.upper Bool) (Topology.upper Bool)
      (({true} : Set Bool) ×ˢ ({true} : Set Bool)) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  exact isCoveredByBinaryProductOpens_prod isOpen_singleton_true_upper isOpen_singleton_true_upper

/-- In `Bool × Bool` with `Topology.upper Bool` on each factor, `{(false, true)}` is not covered by
binary product opens. -/
lemma not_isCoveredByBinaryProductOpens_singleton_false_true_upper :
    ¬ @IsCoveredByBinaryProductOpens Bool Bool (Topology.upper Bool) (Topology.upper Bool)
      ({(false, true)} : Set (Bool × Bool)) := by
  let _ : TopologicalSpace Bool := Topology.upper Bool
  intro h
  rcases h rfl with ⟨V₁, _, hV₁, _, ⟨hfalseV₁, htrueV₂⟩, hsub⟩
  have hmem : ((true, true) : Bool × Bool) ∈ ({(false, true)} : Set (Bool × Bool)) :=
    hsub ⟨mem_true_of_isOpen_upper hV₁ hfalseV₁, htrueV₂⟩
  exact Bool.false_ne_true (congr_arg Prod.fst hmem).symm

/-- There exist nontrivial topological spaces $X_1, X_2$ and a proper nonempty subset
$U \subseteq X_1 \times X_2$ covered by binary product opens. -/
theorem exists_nontrivial_isCoveredByBinaryProductOpens :
    ∃ (X₁ X₂ : Type) (_ : Nontrivial X₁) (_ : Nontrivial X₂)
      (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂)
      (U : Set (X₁ × X₂)) (_ : U.Nonempty) (_ : U ≠ Set.univ),
      IsCoveredByBinaryProductOpens U :=
  ⟨Bool, Bool, inferInstance, inferInstance, Topology.upper Bool, Topology.upper Bool,
    ({true} : Set Bool) ×ˢ ({true} : Set Bool), ⟨(true, true), ⟨rfl, rfl⟩⟩,
    fun h ↦ Bool.false_ne_true ((h.symm ▸ Set.mem_univ ((false, true) : Bool × Bool)).1),
    isCoveredByBinaryProductOpens_singleton_true_upper⟩

/-- There exist nontrivial topological spaces $X_1, X_2$ and a subset $U \subseteq X_1 \times X_2$
not covered by binary product opens. -/
theorem exists_nontrivial_not_isCoveredByBinaryProductOpens :
    ∃ (X₁ X₂ : Type) (_ : Nontrivial X₁) (_ : Nontrivial X₂)
      (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂) (U : Set (X₁ × X₂)),
      ¬ IsCoveredByBinaryProductOpens U :=
  ⟨Bool, Bool, inferInstance, inferInstance, Topology.upper Bool, Topology.upper Bool,
    {(false, true)}, not_isCoveredByBinaryProductOpens_singleton_false_true_upper⟩

end SierpinskiWitnesses

end PaperLib.Topology.Sets
