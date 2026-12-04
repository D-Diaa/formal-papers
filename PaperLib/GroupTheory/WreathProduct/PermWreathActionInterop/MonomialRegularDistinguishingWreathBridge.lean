module

public import PaperLib.GroupTheory.GroupAction.BaseControlling.WreathProduct
public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
public import TauCeti.GroupTheory.Perm.WreathProduct.Regular

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Interoperability Bridge for Permutation, Monomial, Regular, and Distinguishing Wreath Products

This module builds a verified interoperability bridge under standard Lean axioms between:
* `PaperLib.MulAction.wreathSubgroup` and `TauCeti.PermSubgroupWreathProduct`,
  `TauCeti.WreathProduct`, `TauCeti.PermutationWreathProduct`, and Mathlib's
  `RegularWreathProduct` (`D ≀ᵣ Q`), together with cardinality transport and imprimitive/product
  permutation action transports;
* `Subgroup.monomialHom` and `Subgroup.monomialFinHom` into `PaperLib.MulAction.wreathSubgroup`,
  with
  injectivity, range cardinality, and Lagrange divisibility;
* the **Kaloujnine–Krasner universal embedding theorem** for arbitrary (possibly infinite) group
  extensions `S : GroupExtension N E Q` into `N ≀ᵣ Q`, `TauCeti.PermutationWreathProduct N Q Q`,
  and `PaperLib.MulAction.wreathSubgroup N (MulAction.toPermHom Q Q).range`, together with finite
  divisibility and nontrivial non-abelian and non-split witnesses;
* the **Chan binomial distinguishing-number theorem** for imprimitive wreath products
  `imprimitiveWreathPerm H P ≤ Equiv.Perm (ι × Λ)`, sharpness when `H = ⊤`, the base lower
  bound, and the concrete `D(S₂ ≀ S₂) = 3` witness on `Fin 2 × Fin 2`.

## Main declarations

* `GroupTheory.PermWreathWellsInterop.wreathSubgroupEquivPermSubgroupWreath`: canonical
  isomorphism `PaperLib.MulAction.wreathSubgroup G P ≃* TauCeti.PermSubgroupWreathProduct G ι P`.
* `GroupTheory.PermWreathWellsInterop.regularWreathProductEquivWreathSubgroup`: canonical
  isomorphism `(D ≀ᵣ Q) ≃* PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range`.
* `GroupTheory.PermWreathWellsInterop.imprimitiveWreathSubgroupToPerm`,
  `GroupTheory.PermWreathWellsInterop.imprimitiveWreathPerm`,
  `GroupTheory.PermWreathWellsInterop.productWreathSubgroupToPerm`: imprimitive and product
  permutation representations of `PaperLib.MulAction.wreathSubgroup`.
* `GroupTheory.PermWreathWellsInterop.monomialFinHom_injective_card`: injectivity, range
  cardinality, and Lagrange divisibility for `Subgroup.monomialFinHom`.
* `GroupTheory.PermWreathWellsInterop.kaloujnineKrasnerHom` and
  `GroupTheory.PermWreathWellsInterop.kaloujnineKrasner_extension_embedding`: explicit
  Kaloujnine–Krasner embedding `E →* (N ≀ᵣ Q)` for any `GroupExtension N E Q`.
* `GroupTheory.PermWreathWellsInterop.distinguishingNumber_wreathProduct_bound`,
  `GroupTheory.PermWreathWellsInterop.distinguishingNumber_imprimitiveWreathPerm_top_le_iff`,
  `GroupTheory.PermWreathWellsInterop.distinguishingNumber_le_imprimitiveWreathPerm`:
  Chan's binomial bound, `H = ⊤` sharpness, and base lower bound for `imprimitiveWreathPerm H P`.
-/

public section

namespace GroupTheory.PermWreathWellsInterop

open TauCeti

section WreathEquivs

/-- Canonical inverse of `PaperLib.MulAction.permSubgroupWreathProductMulEquiv`: the wreath subgroup
`(ι → G) ⋊ P` of `TauCeti.WreathProduct G ι` is canonically isomorphic to
`TauCeti.PermSubgroupWreathProduct G ι P`. -/
def wreathSubgroupEquivPermSubgroupWreath (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    PaperLib.MulAction.wreathSubgroup G P ≃* TauCeti.PermSubgroupWreathProduct G ι P :=
  (PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P).symm

/-- Definitional characterization of `wreathSubgroupEquivPermSubgroupWreath`. -/
theorem wreathSubgroupEquivPermSubgroupWreath_def (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    wreathSubgroupEquivPermSubgroupWreath G P =
      (PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P).symm := by rfl

/-- Base coordinates are preserved by `wreathSubgroupEquivPermSubgroupWreath`. -/
@[simp]
theorem wreathSubgroupEquivPermSubgroupWreath_left {G ι : Type*} [Group G]
    {P : Subgroup (Equiv.Perm ι)} (w : PaperLib.MulAction.wreathSubgroup G P) :
    (wreathSubgroupEquivPermSubgroupWreath G P w).left =
      (w : TauCeti.WreathProduct G ι).left := by rfl

/-- Top permutation in `P` under `wreathSubgroupEquivPermSubgroupWreath`. -/
@[simp]
theorem wreathSubgroupEquivPermSubgroupWreath_coe_right {G ι : Type*} [Group G]
    {P : Subgroup (Equiv.Perm ι)} (w : PaperLib.MulAction.wreathSubgroup G P) :
    ((wreathSubgroupEquivPermSubgroupWreath G P w).right : Equiv.Perm ι) =
      (w : TauCeti.WreathProduct G ι).right := by rfl

/-- Subtype top permutation under `wreathSubgroupEquivPermSubgroupWreath`. -/
theorem wreathSubgroupEquivPermSubgroupWreath_right {G ι : Type*} [Group G]
    {P : Subgroup (Equiv.Perm ι)} (w : PaperLib.MulAction.wreathSubgroup G P) :
    (wreathSubgroupEquivPermSubgroupWreath G P w).right =
      ⟨(w : TauCeti.WreathProduct G ι).right,
        PaperLib.MulAction.mem_wreathSubgroup_iff.mp w.2⟩ := by rfl

/-- Symmetrized equivalence recovers `PaperLib.MulAction.permSubgroupWreathProductMulEquiv`. -/
@[simp]
theorem wreathSubgroupEquivPermSubgroupWreath_symm (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    (wreathSubgroupEquivPermSubgroupWreath G P).symm =
      PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P := by rfl

/-- Existence of a coordinate-preserving group isomorphism between
`PaperLib.MulAction.wreathSubgroup G P` and `TauCeti.PermSubgroupWreathProduct G ι P`. -/
theorem wreathSubgroup_equiv_permSubgroupWreath (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    ∃ e : PaperLib.MulAction.wreathSubgroup G P ≃* TauCeti.PermSubgroupWreathProduct G ι P,
      (∀ w, (e w).left = (w : TauCeti.WreathProduct G ι).left) ∧
      (∀ w, ((e w).right : Equiv.Perm ι) = (w : TauCeti.WreathProduct G ι).right) :=
  ⟨wreathSubgroupEquivPermSubgroupWreath G P, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cardinality of `PaperLib.MulAction.wreathSubgroup G P` for finite index type `ι`. -/
theorem natCard_wreathSubgroup (G : Type*) [Group G] {ι : Type*} [Finite ι]
    (P : Subgroup (Equiv.Perm ι)) :
    Nat.card (PaperLib.MulAction.wreathSubgroup G P) = Nat.card G ^ Nat.card ι * Nat.card P := by
  rw [Nat.card_congr (wreathSubgroupEquivPermSubgroupWreath G P).toEquiv,
    TauCeti.PermSubgroupWreathProduct.card]

/-- Cardinality transport between `PaperLib.MulAction.wreathSubgroup` and
`TauCeti.PermSubgroupWreathProduct`. -/
theorem natCard_wreathSubgroup_eq_permSubgroupWreath (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    Nat.card (PaperLib.MulAction.wreathSubgroup G P) =
      Nat.card (TauCeti.PermSubgroupWreathProduct G ι P) :=
  Nat.card_congr (wreathSubgroupEquivPermSubgroupWreath G P).toEquiv

/-- Cardinality formula for `TauCeti.WreathProduct`. -/
theorem natCard_wreathProduct (D : Type*) [Group D] (ι : Type*) [Finite ι] :
    Nat.card (TauCeti.WreathProduct D ι) = Nat.card D ^ Nat.card ι * (Nat.card ι).factorial :=
  TauCeti.WreathProduct.card

/-- Cardinality formula for `TauCeti.PermutationWreathProduct`. -/
theorem natCard_permutationWreathProduct (D Q X : Type*) [Group D] [Group Q] [MulAction Q X]
    [Finite X] :
    Nat.card (TauCeti.PermutationWreathProduct D Q X) = Nat.card D ^ Nat.card X * Nat.card Q :=
  TauCeti.PermutationWreathProduct.card

/-- Cardinality formula for `TauCeti.PermSubgroupWreathProduct`. -/
theorem natCard_permSubgroupWreathProduct (D : Type*) [Group D] {ι : Type*} [Finite ι]
    (P : Subgroup (Equiv.Perm ι)) :
    Nat.card (TauCeti.PermSubgroupWreathProduct D ι P) = Nat.card D ^ Nat.card ι * Nat.card P :=
  TauCeti.PermSubgroupWreathProduct.card P

/-- Scoped `simp` cardinality formula for Mathlib's `RegularWreathProduct`. -/
@[scoped simp]
theorem natCard_regularWreathProduct (D Q : Type*) [Finite Q] :
    Nat.card (D ≀ᵣ Q) = Nat.card D ^ Nat.card Q * Nat.card Q :=
  RegularWreathProduct.card

/-- Canonical isomorphism from Mathlib's regular wreath product `D ≀ᵣ Q` to
`PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range`. -/
noncomputable def regularWreathProductEquivWreathSubgroup (D Q : Type*) [Group D] [Group Q] :
    (D ≀ᵣ Q) ≃* PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range :=
  (TauCeti.regularWreathProductEquiv D Q).trans
    (PaperLib.MulAction.permSubgroupWreathProductMulEquiv D (MulAction.toPermHom Q Q).range)

/-- Definitional characterization of `regularWreathProductEquivWreathSubgroup`. -/
theorem regularWreathProductEquivWreathSubgroup_def (D Q : Type*) [Group D] [Group Q] :
    regularWreathProductEquivWreathSubgroup D Q =
      (TauCeti.regularWreathProductEquiv D Q).trans
        (PaperLib.MulAction.permSubgroupWreathProductMulEquiv D
          (MulAction.toPermHom Q Q).range) := by rfl

/-- Base coordinates under `regularWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem regularWreathProductEquivWreathSubgroup_coe_left {D Q : Type*} [Group D] [Group Q]
    (w : D ≀ᵣ Q) :
    ((regularWreathProductEquivWreathSubgroup D Q w :
        PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
        TauCeti.WreathProduct D Q).left = w.left := by
  ext x
  rw [regularWreathProductEquivWreathSubgroup_def, MulEquiv.trans_apply,
    PaperLib.MulAction.permSubgroupWreathProductMulEquiv_apply_coe_left,
    TauCeti.regularWreathProductEquiv_left]

/-- Top permutation under `regularWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem regularWreathProductEquivWreathSubgroup_coe_right {D Q : Type*} [Group D] [Group Q]
    (w : D ≀ᵣ Q) :
    ((regularWreathProductEquivWreathSubgroup D Q w :
        PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
        TauCeti.WreathProduct D Q).right = MulAction.toPerm w.right := by
  ext x
  rw [regularWreathProductEquivWreathSubgroup_def, MulEquiv.trans_apply,
    PaperLib.MulAction.permSubgroupWreathProductMulEquiv_apply_coe_right,
    TauCeti.regularWreathProductEquiv_right, TauCeti.subgroupOfMulAction_apply,
    MulAction.toPerm_apply]

/-- Base coordinates under the inverse of `regularWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem regularWreathProductEquivWreathSubgroup_symm_left {D Q : Type*} [Group D] [Group Q]
    (w : PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
    ((regularWreathProductEquivWreathSubgroup D Q).symm w).left =
      (w : TauCeti.WreathProduct D Q).left := by
  ext x
  rw [regularWreathProductEquivWreathSubgroup_def, MulEquiv.symm_trans_apply,
    TauCeti.regularWreathProductEquiv_symm_left]
  rfl

/-- Top element under the inverse of `regularWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem regularWreathProductEquivWreathSubgroup_symm_right {D Q : Type*} [Group D] [Group Q]
    (w : PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
    ((regularWreathProductEquivWreathSubgroup D Q).symm w).right =
      (Equiv.Perm.subgroupOfMulAction Q Q).symm
        ⟨(w : TauCeti.WreathProduct D Q).right,
          PaperLib.MulAction.mem_wreathSubgroup_iff.mp w.2⟩ := by
  rw [regularWreathProductEquivWreathSubgroup_def, MulEquiv.symm_trans_apply,
    TauCeti.regularWreathProductEquiv_symm_right]
  rfl

/-- Cardinality transport between `D ≀ᵣ Q` and its image `wreathSubgroup`. -/
theorem natCard_wreathSubgroup_regular_range (D Q : Type*) [Group D] [Group Q] :
    Nat.card (PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) =
      Nat.card (D ≀ᵣ Q) :=
  (Nat.card_congr (regularWreathProductEquivWreathSubgroup D Q).toEquiv).symm

/-- Canonical isomorphism from `TauCeti.PermutationWreathProduct D Q Q` to
`PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range`. -/
noncomputable def permutationWreathProductEquivWreathSubgroup
    (D Q : Type*) [Group D] [Group Q] :
    TauCeti.PermutationWreathProduct D Q Q ≃*
      PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range :=
  (TauCeti.permutationWreathProductEquivRegular D Q).trans
    (regularWreathProductEquivWreathSubgroup D Q)

/-- Definitional characterization of `permutationWreathProductEquivWreathSubgroup`. -/
theorem permutationWreathProductEquivWreathSubgroup_def
    (D Q : Type*) [Group D] [Group Q] :
    permutationWreathProductEquivWreathSubgroup D Q =
      (TauCeti.permutationWreathProductEquivRegular D Q).trans
        (regularWreathProductEquivWreathSubgroup D Q) := by rfl

/-- Base coordinates under `permutationWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem permutationWreathProductEquivWreathSubgroup_coe_left
    {D Q : Type*} [Group D] [Group Q] (w : TauCeti.PermutationWreathProduct D Q Q) :
    ((permutationWreathProductEquivWreathSubgroup D Q w :
        PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
        TauCeti.WreathProduct D Q).left = w.left := by
  rw [permutationWreathProductEquivWreathSubgroup_def, MulEquiv.trans_apply,
    regularWreathProductEquivWreathSubgroup_coe_left,
    TauCeti.permutationWreathProductEquivRegular_apply]

/-- Top permutation under `permutationWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem permutationWreathProductEquivWreathSubgroup_coe_right
    {D Q : Type*} [Group D] [Group Q] (w : TauCeti.PermutationWreathProduct D Q Q) :
    ((permutationWreathProductEquivWreathSubgroup D Q w :
        PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
        TauCeti.WreathProduct D Q).right = MulAction.toPerm w.right := by
  rw [permutationWreathProductEquivWreathSubgroup_def, MulEquiv.trans_apply,
    regularWreathProductEquivWreathSubgroup_coe_right,
    TauCeti.permutationWreathProductEquivRegular_apply]

/-- Base coordinates under the inverse of
`permutationWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem permutationWreathProductEquivWreathSubgroup_symm_left
    {D Q : Type*} [Group D] [Group Q]
    (w : PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
    ((permutationWreathProductEquivWreathSubgroup D Q).symm w).left =
      (w : TauCeti.WreathProduct D Q).left := by
  rw [permutationWreathProductEquivWreathSubgroup_def, MulEquiv.symm_trans_apply,
    TauCeti.permutationWreathProductEquivRegular_symm_apply,
    regularWreathProductEquivWreathSubgroup_symm_left]

/-- Top element under the inverse of `permutationWreathProductEquivWreathSubgroup`. -/
@[simp]
theorem permutationWreathProductEquivWreathSubgroup_symm_right
    {D Q : Type*} [Group D] [Group Q]
    (w : PaperLib.MulAction.wreathSubgroup D (MulAction.toPermHom Q Q).range) :
    ((permutationWreathProductEquivWreathSubgroup D Q).symm w).right =
      (Equiv.Perm.subgroupOfMulAction Q Q).symm
        ⟨(w : TauCeti.WreathProduct D Q).right,
          PaperLib.MulAction.mem_wreathSubgroup_iff.mp w.2⟩ := by
  rw [permutationWreathProductEquivWreathSubgroup_def, MulEquiv.symm_trans_apply,
    TauCeti.permutationWreathProductEquivRegular_symm_apply,
    regularWreathProductEquivWreathSubgroup_symm_right]

end WreathEquivs

section ActionTransports

/-- Canonical inclusion of `TauCeti.PermSubgroupWreathProduct G ι P` into
`TauCeti.WreathProduct G ι` via `PaperLib.MulAction.permSubgroupWreathProductMulEquiv`. -/
def permSubgroupWreathProductToWreath (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    TauCeti.PermSubgroupWreathProduct G ι P →* TauCeti.WreathProduct G ι :=
  (PaperLib.MulAction.wreathSubgroup G P).subtype.comp
    (PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P).toMonoidHom

/-- Definitional characterization of `permSubgroupWreathProductToWreath`. -/
theorem permSubgroupWreathProductToWreath_def (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    permSubgroupWreathProductToWreath G P =
      (PaperLib.MulAction.wreathSubgroup G P).subtype.comp
        (PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P).toMonoidHom := by rfl

/-- Base coordinates under `permSubgroupWreathProductToWreath`. -/
@[simp]
theorem permSubgroupWreathProductToWreath_left {G ι : Type*} [Group G]
    {P : Subgroup (Equiv.Perm ι)} (w : TauCeti.PermSubgroupWreathProduct G ι P) :
    (permSubgroupWreathProductToWreath G P w).left = w.left := by rfl

/-- Top permutation under `permSubgroupWreathProductToWreath`. -/
@[simp]
theorem permSubgroupWreathProductToWreath_right {G ι : Type*} [Group G]
    {P : Subgroup (Equiv.Perm ι)} (w : TauCeti.PermSubgroupWreathProduct G ι P) :
    (permSubgroupWreathProductToWreath G P w).right = w.right.1 := by rfl

/-- Compatibility of `permSubgroupWreathProductToWreath` with
`wreathSubgroupEquivPermSubgroupWreath`. -/
theorem permSubgroupWreathProductToWreath_comp_wreathSubgroup_equiv
    (G : Type*) [Group G] {ι : Type*} (P : Subgroup (Equiv.Perm ι)) :
    (permSubgroupWreathProductToWreath G P).comp
        (wreathSubgroupEquivPermSubgroupWreath G P).toMonoidHom =
      (PaperLib.MulAction.wreathSubgroup G P).subtype := by ext w <;> rfl

/-- Imprimitive permutation action homomorphism
`PaperLib.MulAction.wreathSubgroup G P →* Equiv.Perm (ι × Λ)`. -/
def imprimitiveWreathSubgroupToPerm (G : Type*) {ι : Type*} (Λ : Type*)
    [Group G] [MulAction G Λ] (P : Subgroup (Equiv.Perm ι)) :
    PaperLib.MulAction.wreathSubgroup G P →* Equiv.Perm (ι × Λ) :=
  (TauCeti.WreathProduct.imprimitiveToPerm G ι Λ).comp
    (PaperLib.MulAction.wreathSubgroup G P).subtype

/-- Definitional characterization of `imprimitiveWreathSubgroupToPerm`. -/
theorem imprimitiveWreathSubgroupToPerm_def (G : Type*) {ι : Type*} (Λ : Type*)
    [Group G] [MulAction G Λ] (P : Subgroup (Equiv.Perm ι)) :
    imprimitiveWreathSubgroupToPerm G Λ P =
      (TauCeti.WreathProduct.imprimitiveToPerm G ι Λ).comp
        (PaperLib.MulAction.wreathSubgroup G P).subtype := by rfl

/-- Evaluation of `imprimitiveWreathSubgroupToPerm` on pairs `(i, l)`. -/
@[simp]
theorem imprimitiveWreathSubgroupToPerm_apply {G ι Λ : Type*} [Group G] [MulAction G Λ]
    {P : Subgroup (Equiv.Perm ι)} (w : PaperLib.MulAction.wreathSubgroup G P) (x : ι × Λ) :
    imprimitiveWreathSubgroupToPerm G Λ P w x =
      ((w : TauCeti.WreathProduct G ι).right x.1,
        (w : TauCeti.WreathProduct G ι).left
          ((w : TauCeti.WreathProduct G ι).right x.1) • x.2) := by
  rw [imprimitiveWreathSubgroupToPerm_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
    TauCeti.WreathProduct.imprimitiveToPerm_apply]

/-- Faithfulness of the imprimitive action of `PaperLib.MulAction.wreathSubgroup G P` on `ι × Λ`
when `Λ` is nonempty and `G` acts faithfully on `Λ`. -/
theorem imprimitiveWreathSubgroupToPerm_injective (G : Type*) {ι : Type*} (Λ : Type*)
    [Group G] [MulAction G Λ] [Nonempty Λ] [FaithfulSMul G Λ]
    (P : Subgroup (Equiv.Perm ι)) :
    Function.Injective (imprimitiveWreathSubgroupToPerm G Λ P) :=
  (TauCeti.WreathProduct.imprimitiveToPerm_injective G ι Λ).comp Subtype.coe_injective

/-- Compatibility of `imprimitiveWreathSubgroupToPerm` with
`wreathSubgroupEquivPermSubgroupWreath`. -/
theorem imprimitiveWreathSubgroupToPerm_wreathSubgroup_equiv_compat
    (G : Type*) {ι : Type*} (Λ : Type*) [Group G] [MulAction G Λ]
    (P : Subgroup (Equiv.Perm ι)) (w : PaperLib.MulAction.wreathSubgroup G P) :
    imprimitiveWreathSubgroupToPerm G Λ P w =
      TauCeti.WreathProduct.imprimitiveToPerm G ι Λ
        (permSubgroupWreathProductToWreath G P
          (wreathSubgroupEquivPermSubgroupWreath G P w)) := by rfl

/-- Compatibility of `imprimitiveWreathSubgroupToPerm` with
`PaperLib.MulAction.permSubgroupWreathProductMulEquiv`. -/
theorem imprimitiveWreathSubgroupToPerm_comp_permSubgroupWreathProductMulEquiv
    (G : Type*) {ι : Type*} (Λ : Type*) [Group G] [MulAction G Λ]
    (P : Subgroup (Equiv.Perm ι)) (w : TauCeti.PermSubgroupWreathProduct G ι P) (x : ι × Λ) :
    imprimitiveWreathSubgroupToPerm G Λ P
        (PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P w) x =
      (w.right.1 x.1, w.left (w.right.1 x.1) • x.2) := by
  rw [imprimitiveWreathSubgroupToPerm_apply,
    PaperLib.MulAction.permSubgroupWreathProductMulEquiv_apply_coe_left,
    PaperLib.MulAction.permSubgroupWreathProductMulEquiv_apply_coe_right]

/-- Compatibility between Mathlib's `RegularWreathProduct.toPerm` on `Λ × Q` and
`imprimitiveWreathSubgroupToPerm` on `Q × Λ` via `Equiv.prodComm`. -/
theorem imprimitiveWreathSubgroupToPerm_regularWreathProduct_compat
    (D Q Λ : Type*) [Group D] [Group Q] [MulAction D Λ] (w : D ≀ᵣ Q) :
    imprimitiveWreathSubgroupToPerm D Λ (MulAction.toPermHom Q Q).range
        (regularWreathProductEquivWreathSubgroup D Q w) =
      (Equiv.prodComm Λ Q).permCongrHom (RegularWreathProduct.toPerm D Q Λ w) := by
  ext ⟨q, l⟩
  · rw [imprimitiveWreathSubgroupToPerm_apply, regularWreathProductEquivWreathSubgroup_coe_right]
    simp [Equiv.prodComm, RegularWreathProduct.toPerm]
  · rw [imprimitiveWreathSubgroupToPerm_apply, regularWreathProductEquivWreathSubgroup_coe_left,
      regularWreathProductEquivWreathSubgroup_coe_right]
    simp [Equiv.prodComm, RegularWreathProduct.toPerm]

/-- Product permutation action homomorphism
`PaperLib.MulAction.wreathSubgroup G P →* Equiv.Perm (ι → Λ)`. -/
def productWreathSubgroupToPerm (G : Type*) {ι : Type*} (Λ : Type*)
    [Group G] [MulAction G Λ] (P : Subgroup (Equiv.Perm ι)) :
    PaperLib.MulAction.wreathSubgroup G P →* Equiv.Perm (ι → Λ) :=
  (TauCeti.WreathProduct.productToPerm G ι Λ).comp (PaperLib.MulAction.wreathSubgroup G P).subtype

/-- Definitional characterization of `productWreathSubgroupToPerm`. -/
theorem productWreathSubgroupToPerm_def (G : Type*) {ι : Type*} (Λ : Type*)
    [Group G] [MulAction G Λ] (P : Subgroup (Equiv.Perm ι)) :
    productWreathSubgroupToPerm G Λ P =
      (TauCeti.WreathProduct.productToPerm G ι Λ).comp
        (PaperLib.MulAction.wreathSubgroup G P).subtype := by
  rfl

/-- Coordinate evaluation of `productWreathSubgroupToPerm`. -/
@[simp]
theorem productWreathSubgroupToPerm_apply {G ι Λ : Type*} [Group G] [MulAction G Λ]
    {P : Subgroup (Equiv.Perm ι)} (w : PaperLib.MulAction.wreathSubgroup G P) (x : ι → Λ) (i : ι) :
    productWreathSubgroupToPerm G Λ P w x i =
      (w : TauCeti.WreathProduct G ι).left i • x ((w : TauCeti.WreathProduct G ι).right⁻¹ i) := by
  rw [productWreathSubgroupToPerm_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
    TauCeti.WreathProduct.productToPerm_apply]

/-- Faithfulness of the product action of `PaperLib.MulAction.wreathSubgroup G P` on `ι → Λ`
when `Λ` is nontrivial and `G` acts faithfully on `Λ`. -/
theorem productWreathSubgroupToPerm_injective (G : Type*) {ι : Type*} (Λ : Type*)
    [Group G] [MulAction G Λ] [Nontrivial Λ] [FaithfulSMul G Λ]
    (P : Subgroup (Equiv.Perm ι)) :
    Function.Injective (productWreathSubgroupToPerm G Λ P) :=
  (TauCeti.WreathProduct.productToPerm_injective G ι Λ).comp Subtype.coe_injective

/-- Compatibility of `productWreathSubgroupToPerm` with
`wreathSubgroupEquivPermSubgroupWreath`. -/
theorem productWreathSubgroupToPerm_wreathSubgroup_equiv_compat
    (G : Type*) {ι : Type*} (Λ : Type*) [Group G] [MulAction G Λ]
    (P : Subgroup (Equiv.Perm ι)) (w : PaperLib.MulAction.wreathSubgroup G P) :
    productWreathSubgroupToPerm G Λ P w =
      TauCeti.WreathProduct.productToPerm G ι Λ
        (permSubgroupWreathProductToWreath G P
          (wreathSubgroupEquivPermSubgroupWreath G P w)) := by rfl

/-- Compatibility of `productWreathSubgroupToPerm` with
`PaperLib.MulAction.permSubgroupWreathProductMulEquiv`. -/
theorem productWreathSubgroupToPerm_comp_permSubgroupWreathProductMulEquiv
    (G : Type*) {ι : Type*} (Λ : Type*) [Group G] [MulAction G Λ]
    (P : Subgroup (Equiv.Perm ι)) (w : TauCeti.PermSubgroupWreathProduct G ι P)
    (x : ι → Λ) (i : ι) :
    productWreathSubgroupToPerm G Λ P
        (PaperLib.MulAction.permSubgroupWreathProductMulEquiv G P w) x i =
      w.left i • x (w.right.1⁻¹ i) := by
  rw [productWreathSubgroupToPerm_apply,
    PaperLib.MulAction.permSubgroupWreathProductMulEquiv_apply_coe_left,
    PaperLib.MulAction.permSubgroupWreathProductMulEquiv_apply_coe_right]

/-- The imprimitive permutation wreath product subgroup `H ≀ P ≤ Equiv.Perm (ι × Λ)`
defined as the image of `PaperLib.MulAction.wreathSubgroup H P` under
`TauCeti.WreathProduct.imprimitiveToPerm H ι Λ`. -/
def imprimitiveWreathPerm {ι Λ : Type*} (H : Subgroup (Equiv.Perm Λ))
    (P : Subgroup (Equiv.Perm ι)) : Subgroup (Equiv.Perm (ι × Λ)) :=
  (PaperLib.MulAction.wreathSubgroup (↥H) P).map (TauCeti.WreathProduct.imprimitiveToPerm (↥H) ι Λ)

/-- Definitional characterization of `imprimitiveWreathPerm`. -/
theorem imprimitiveWreathPerm_def {ι Λ : Type*} (H : Subgroup (Equiv.Perm Λ))
    (P : Subgroup (Equiv.Perm ι)) :
    imprimitiveWreathPerm H P =
      (PaperLib.MulAction.wreathSubgroup (↥H) P).map
        (TauCeti.WreathProduct.imprimitiveToPerm (↥H) ι Λ) := by rfl

/-- `imprimitiveWreathPerm H P` equals the range of `imprimitiveWreathSubgroupToPerm`. -/
theorem imprimitiveWreathPerm_eq_range {ι Λ : Type*} (H : Subgroup (Equiv.Perm Λ))
    (P : Subgroup (Equiv.Perm ι)) :
    imprimitiveWreathPerm H P = (imprimitiveWreathSubgroupToPerm (↥H) Λ P).range := by
  ext σ
  simp [imprimitiveWreathPerm, imprimitiveWreathSubgroupToPerm]

/-- Membership characterization of `imprimitiveWreathPerm H P`. -/
@[simp]
theorem mem_imprimitiveWreathPerm_iff {ι Λ : Type*}
    {H : Subgroup (Equiv.Perm Λ)} {P : Subgroup (Equiv.Perm ι)} {σ : Equiv.Perm (ι × Λ)} :
    σ ∈ imprimitiveWreathPerm H P ↔
      ∃ w : TauCeti.WreathProduct (↥H) ι, w.right ∈ P ∧
        TauCeti.WreathProduct.imprimitiveToPerm (↥H) ι Λ w = σ := by
  simp [imprimitiveWreathPerm]

/-- Fiberwise permutation characterization of `imprimitiveWreathPerm H P`: `σ` permutes the
fibers `{i} × Λ` according to some `τ ∈ P`, and on each fiber acts via an element of `H`. -/
theorem mem_imprimitiveWreathPerm_iff_fiber {ι Λ : Type*}
    {H : Subgroup (Equiv.Perm Λ)} {P : Subgroup (Equiv.Perm ι)} {σ : Equiv.Perm (ι × Λ)} :
    σ ∈ imprimitiveWreathPerm H P ↔
      ∃ τ ∈ P, (∀ x : ι × Λ, (σ x).1 = τ x.1) ∧
        ∀ i : ι, ∃ h ∈ H, ∀ l : Λ, (σ (i, l)).2 = h l := by
  classical
  constructor
  · rintro ⟨w, hwP, rfl⟩
    refine ⟨w.right, hwP, fun x ↦ by rw [TauCeti.WreathProduct.imprimitiveToPerm_apply],
      fun i ↦ ⟨(w.left (w.right i)).1, (w.left (w.right i)).2, fun l ↦ ?_⟩⟩
    rw [TauCeti.WreathProduct.imprimitiveToPerm_apply]
    rfl
  · rintro ⟨τ, hτP, hfst, hsnd⟩
    choose h hhH hh_eq using hsnd
    refine ⟨⟨fun j ↦ ⟨h (τ.symm j), hhH (τ.symm j)⟩, τ⟩, hτP, ?_⟩
    ext ⟨i, l⟩
    · simp [hfst (i, l)]
    · simp only [TauCeti.WreathProduct.imprimitiveToPerm_apply]
      change ((⟨h (τ.symm (τ i)), hhH (τ.symm (τ i))⟩ : H) : Equiv.Perm Λ) • l = (σ (i, l)).2
      rw [Equiv.symm_apply_apply]
      exact (hh_eq i l).symm

/-- Monotonicity of `imprimitiveWreathPerm` in both subgroup arguments. -/
theorem imprimitiveWreathPerm_mono {ι Λ : Type*}
    {H₁ H₂ : Subgroup (Equiv.Perm Λ)} {P₁ P₂ : Subgroup (Equiv.Perm ι)}
    (hH : H₁ ≤ H₂) (hP : P₁ ≤ P₂) :
    imprimitiveWreathPerm H₁ P₁ ≤ imprimitiveWreathPerm H₂ P₂ := by
  intro σ hσ
  obtain ⟨τ, hτ, hfst, hsnd⟩ := mem_imprimitiveWreathPerm_iff_fiber.mp hσ
  refine mem_imprimitiveWreathPerm_iff_fiber.mpr ⟨τ, hP hτ, hfst, fun i ↦ ?_⟩
  obtain ⟨h, hh, hl⟩ := hsnd i
  exact ⟨h, hH hh, hl⟩

/-- When `Λ` is nonempty, `PaperLib.MulAction.wreathSubgroup (↥H) P` is canonically isomorphic
to its image `imprimitiveWreathPerm H P ≤ Equiv.Perm (ι × Λ)`. -/
noncomputable def wreathSubgroupMulEquivImprimitiveWreathPerm {ι Λ : Type*} [Nonempty Λ]
    (H : Subgroup (Equiv.Perm Λ)) (P : Subgroup (Equiv.Perm ι)) :
    PaperLib.MulAction.wreathSubgroup (↥H) P ≃* imprimitiveWreathPerm H P :=
  (MonoidHom.ofInjective (imprimitiveWreathSubgroupToPerm_injective (↥H) Λ P)).trans
    (MulEquiv.subgroupCongr (imprimitiveWreathPerm_eq_range H P).symm)

/-- Cardinality of `imprimitiveWreathPerm H P` for finite `ι` and nonempty `Λ`. -/
theorem natCard_imprimitiveWreathPerm {ι Λ : Type*} [Finite ι] [Nonempty Λ]
    (H : Subgroup (Equiv.Perm Λ)) (P : Subgroup (Equiv.Perm ι)) :
    Nat.card (imprimitiveWreathPerm H P) = Nat.card H ^ Nat.card ι * Nat.card P := by
  rw [← Nat.card_congr (wreathSubgroupMulEquivImprimitiveWreathPerm H P).toEquiv,
    natCard_wreathSubgroup]

end ActionTransports

section MonomialBridge

/-- The monomial homomorphism `Subgroup.monomialHom U s` lands in
`PaperLib.MulAction.wreathSubgroup` for the left-translation action of `G` on `G ⧸ U`. -/
theorem monomialHom_mem_wreathSubgroup {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) (g : G) :
    Subgroup.monomialHom U s g ∈
      PaperLib.MulAction.wreathSubgroup (↥U) (MulAction.toPermHom G (G ⧸ U)).range := by
  rw [PaperLib.MulAction.mem_wreathSubgroup_iff]
  exact ⟨g, Equiv.ext fun x ↦ by simp⟩

/-- The finite-coordinate monomial homomorphism `Subgroup.monomialFinHom U s e` lands in the
`e`-conjugated `PaperLib.MulAction.wreathSubgroup`. -/
theorem monomialFinHom_mem_wreathSubgroup {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) (e : G ⧸ U ≃ Fin U.index) (g : G) :
    Subgroup.monomialFinHom U s e g ∈
      PaperLib.MulAction.wreathSubgroup (↥U)
        (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ U))).range := by
  rw [PaperLib.MulAction.mem_wreathSubgroup_iff]
  exact ⟨g, Equiv.ext fun i ↦ by simp [Equiv.permCongrHom, Equiv.permCongr_apply]⟩

/-- The monomial homomorphism `Subgroup.monomialHom` factored into
`PaperLib.MulAction.wreathSubgroup`. -/
noncomputable def monomialHomToWreathSubgroup {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) :
    G →* PaperLib.MulAction.wreathSubgroup (↥U) (MulAction.toPermHom G (G ⧸ U)).range :=
  (Subgroup.monomialHom U s).codRestrict _ (monomialHom_mem_wreathSubgroup U s)

/-- Definitional characterization of `monomialHomToWreathSubgroup`. -/
theorem monomialHomToWreathSubgroup_def {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) :
    monomialHomToWreathSubgroup U s =
      (Subgroup.monomialHom U s).codRestrict _ (monomialHom_mem_wreathSubgroup U s) := by rfl

/-- Coercing `monomialHomToWreathSubgroup U s g` to `TauCeti.WreathProduct` recovers
`Subgroup.monomialHom U s g`. -/
@[simp]
theorem monomialHomToWreathSubgroup_coe {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) (g : G) :
    (monomialHomToWreathSubgroup U s g : TauCeti.WreathProduct (↥U) (G ⧸ U)) =
      Subgroup.monomialHom U s g := by rfl

/-- `monomialHomToWreathSubgroup U s` is injective. -/
theorem monomialHomToWreathSubgroup_injective {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) :
    Function.Injective (monomialHomToWreathSubgroup U s) :=
  fun _ _ h ↦ Subgroup.monomialHom_injective U s (congrArg Subtype.val h)

/-- Transport of `Subgroup.monomialHom U s` into `TauCeti.PermSubgroupWreathProduct`. -/
noncomputable def monomialHomToPermSubgroupWreath {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) :
    G →* TauCeti.PermSubgroupWreathProduct (↥U) (G ⧸ U)
      (MulAction.toPermHom G (G ⧸ U)).range :=
  (wreathSubgroupEquivPermSubgroupWreath (↥U)
    (MulAction.toPermHom G (G ⧸ U)).range).toMonoidHom.comp (monomialHomToWreathSubgroup U s)

/-- `monomialHomToPermSubgroupWreath U s` is injective. -/
theorem monomialHomToPermSubgroupWreath_injective {G : Type*} [Group G] (U : Subgroup G)
    (s : U.LeftTransversal) :
    Function.Injective (monomialHomToPermSubgroupWreath U s) :=
  (wreathSubgroupEquivPermSubgroupWreath (↥U) _).injective.comp
    (monomialHomToWreathSubgroup_injective U s)

/-- Cardinality of `TauCeti.WreathProduct (↥U) (Fin U.index)`. -/
theorem natCard_wreathProduct_finIndex {G : Type*} [Group G] (U : Subgroup G) :
    Nat.card (TauCeti.WreathProduct (↥U) (Fin U.index)) =
      Nat.card U ^ U.index * U.index.factorial := by
  rw [TauCeti.WreathProduct.card, Nat.card_fin]

/-- Bridge theorem for `Subgroup.monomialFinHom`: for a group `G`, subgroup `U`,
transversal `s`, and coset bijection `e : G ⧸ U ≃ Fin U.index`, `Subgroup.monomialFinHom U s e`
is injective, its range has cardinality `Nat.card G`, and `Nat.card G` divides
`Nat.card U ^ U.index * U.index.factorial`. -/
theorem monomialFinHom_injective_card {G : Type*} [Group G]
    (U : Subgroup G) (s : U.LeftTransversal) (e : G ⧸ U ≃ Fin U.index) :
    Function.Injective (Subgroup.monomialFinHom U s e) ∧
      Nat.card (Subgroup.monomialFinHom U s e).range = Nat.card G ∧
      Nat.card G ∣ Nat.card U ^ U.index * U.index.factorial := by
  have hinj := Subgroup.monomialFinHom_injective U s e
  have hcard : Nat.card (Subgroup.monomialFinHom U s e).range = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have hdvd : Nat.card G ∣ Nat.card U ^ U.index * U.index.factorial := by
    rw [← hcard, ← natCard_wreathProduct_finIndex U]
    exact Subgroup.card_subgroup_dvd_card (Subgroup.monomialFinHom U s e).range
  exact ⟨hinj, hcard, hdvd⟩

end MonomialBridge

section KaloujnineKrasner

private lemma section_cocycle_mem_range_inl {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (e : E) (x : Q) :
    (σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x) ∈ Set.range S.inl := by
  change (σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x) ∈ S.inl.range
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    σ.rightHom_section, σ.rightHom_section]
  simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel]

/-- The explicit **Kaloujnine–Krasner homomorphism** `E →* (N ≀ᵣ Q)` associated to a group
extension `S : GroupExtension N E Q` and a section `σ : S.Section`, defined on `e : E` with base
coordinate `x ↦ S.inl⁻¹ ((σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x))` and top coordinate
`S.rightHom e`. -/
noncomputable def kaloujnineKrasnerHom {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) : E →* (N ≀ᵣ Q) where
  toFun e :=
    ⟨fun x ↦ Function.invFun S.inl ((σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x)), S.rightHom e⟩
  map_one' := by
    ext x
    · apply S.inl_injective
      have h1 := Function.invFun_eq (section_cocycle_mem_range_inl S σ 1 x)
      dsimp only
      rw [map_one]
      simpa using h1
    · simp
  map_mul' e₁ e₂ := by
    ext x
    · apply S.inl_injective
      have h12 := Function.invFun_eq (section_cocycle_mem_range_inl S σ (e₁ * e₂) x)
      have h1 := Function.invFun_eq (section_cocycle_mem_range_inl S σ e₁ x)
      have h2 := Function.invFun_eq
        (section_cocycle_mem_range_inl S σ e₂ ((S.rightHom e₁)⁻¹ * x))
      rw [RegularWreathProduct.mul_left, Pi.mul_apply, S.inl.map_mul, h12, h1, h2]
      simp only [map_mul, mul_inv_rev, mul_assoc]
      rw [← mul_assoc (σ ((S.rightHom e₁)⁻¹ * x)), mul_inv_cancel, one_mul]
    · simp

/-- Definitional evaluation formula for `kaloujnineKrasnerHom`. -/
theorem kaloujnineKrasnerHom_def {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (e : E) :
    kaloujnineKrasnerHom S σ e =
      ⟨fun x ↦ Function.invFun S.inl ((σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x)),
        S.rightHom e⟩ := by
  rfl

/-- Top component of `kaloujnineKrasnerHom S σ e`. -/
@[simp]
theorem kaloujnineKrasnerHom_right {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (e : E) :
    (kaloujnineKrasnerHom S σ e).right = S.rightHom e := by
  rfl

/-- Applying `S.inl` to the base coordinate of `kaloujnineKrasnerHom S σ e` recovers the
section cocycle `(σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x)`. -/
@[simp]
theorem inl_kaloujnineKrasnerHom_left {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (e : E) (x : Q) :
    S.inl ((kaloujnineKrasnerHom S σ e).left x) =
      (σ x)⁻¹ * e * σ ((S.rightHom e)⁻¹ * x) :=
  Function.invFun_eq (section_cocycle_mem_range_inl S σ e x)

/-- Image of `S.inl n` under `kaloujnineKrasnerHom S σ`. -/
@[simp]
theorem kaloujnineKrasnerHom_inl {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (n : N) :
    kaloujnineKrasnerHom S σ (S.inl n) = ⟨fun x ↦ (S.conjAct (σ x)).symm n, 1⟩ := by
  ext x
  · apply S.inl_injective
    rw [inl_kaloujnineKrasnerHom_left, S.rightHom_inl, inv_one, one_mul]
    have hconj : S.inl n =
        σ x * S.inl ((S.conjAct (σ x)).symm n) * (σ x)⁻¹ := by
      rw [← GroupExtension.inl_conjAct_comm, MulEquiv.apply_symm_apply]
    conv_lhs => rw [hconj]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  · simp [S.rightHom_inl]

/-- The Kaloujnine–Krasner homomorphism `kaloujnineKrasnerHom S σ` is injective for every section
`σ : S.Section`. -/
theorem kaloujnineKrasnerHom_injective {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    Function.Injective (kaloujnineKrasnerHom S σ) := by
  intro e₁ e₂ h
  have hright : S.rightHom e₁ = S.rightHom e₂ := congrArg RegularWreathProduct.right h
  have hleft :
      S.inl ((kaloujnineKrasnerHom S σ e₁).left 1) =
        S.inl ((kaloujnineKrasnerHom S σ e₂).left 1) :=
    congrArg (fun w : N ≀ᵣ Q ↦ S.inl (w.left 1)) h
  rw [inl_kaloujnineKrasnerHom_left, inl_kaloujnineKrasnerHom_left, hright] at hleft
  exact mul_left_cancel (mul_right_cancel hleft)

/-- Projection compatibility `RegularWreathProduct.rightHom.comp (kaloujnineKrasnerHom S σ) =
S.rightHom`. -/
@[simp]
theorem rightHom_comp_kaloujnineKrasnerHom {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    RegularWreathProduct.rightHom.comp (kaloujnineKrasnerHom S σ) = S.rightHom := by ext e; rfl

/-- **Kaloujnine–Krasner universal embedding theorem**: any group extension
`S : GroupExtension N E Q` admits an injective homomorphism `φ : E →* (N ≀ᵣ Q)` intertwining
`RegularWreathProduct.rightHom` with `S.rightHom`. -/
theorem kaloujnineKrasner_extension_embedding {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) :
    ∃ φ : E →* (N ≀ᵣ Q),
      Function.Injective φ ∧ RegularWreathProduct.rightHom.comp φ = S.rightHom :=
  ⟨kaloujnineKrasnerHom S S.surjInvRightHom,
    kaloujnineKrasnerHom_injective S S.surjInvRightHom,
    rightHom_comp_kaloujnineKrasnerHom S S.surjInvRightHom⟩

/-- Transport of `kaloujnineKrasnerHom` into `TauCeti.PermutationWreathProduct N Q Q`. -/
noncomputable def kaloujnineKrasnerPermWreathHom {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    E →* TauCeti.PermutationWreathProduct N Q Q :=
  (TauCeti.permutationWreathProductEquivRegular N Q).symm.toMonoidHom.comp
    (kaloujnineKrasnerHom S σ)

/-- Definitional characterization of `kaloujnineKrasnerPermWreathHom`. -/
theorem kaloujnineKrasnerPermWreathHom_def {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    kaloujnineKrasnerPermWreathHom S σ =
      (TauCeti.permutationWreathProductEquivRegular N Q).symm.toMonoidHom.comp
        (kaloujnineKrasnerHom S σ) := by rfl

/-- Top component of `kaloujnineKrasnerPermWreathHom S σ e`. -/
@[simp]
theorem kaloujnineKrasnerPermWreathHom_right {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (e : E) :
    (kaloujnineKrasnerPermWreathHom S σ e).right = S.rightHom e := by
  rw [kaloujnineKrasnerPermWreathHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.permutationWreathProductEquivRegular_symm_apply]
  rfl

/-- Projection compatibility of `kaloujnineKrasnerPermWreathHom`. -/
@[simp]
theorem rightHom_comp_kaloujnineKrasnerPermWreathHom
    {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    SemidirectProduct.rightHom.comp (kaloujnineKrasnerPermWreathHom S σ) = S.rightHom := by
  ext e; exact kaloujnineKrasnerPermWreathHom_right S σ e

/-- Injectivity of `kaloujnineKrasnerPermWreathHom S σ`. -/
theorem kaloujnineKrasnerPermWreathHom_injective
    {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    Function.Injective (kaloujnineKrasnerPermWreathHom S σ) :=
  (TauCeti.permutationWreathProductEquivRegular N Q).symm.injective.comp
    (kaloujnineKrasnerHom_injective S σ)

/-- Kaloujnine–Krasner embedding into `TauCeti.PermutationWreathProduct N Q Q`. -/
theorem kaloujnineKrasner_extension_embedding_permWreath
    {N E Q : Type*} [Group N] [Group E] [Group Q] (S : GroupExtension N E Q) :
    ∃ φ : E →* TauCeti.PermutationWreathProduct N Q Q,
      Function.Injective φ ∧ SemidirectProduct.rightHom.comp φ = S.rightHom :=
  ⟨kaloujnineKrasnerPermWreathHom S S.surjInvRightHom,
    kaloujnineKrasnerPermWreathHom_injective S S.surjInvRightHom,
    rightHom_comp_kaloujnineKrasnerPermWreathHom S S.surjInvRightHom⟩

/-- Transport of `kaloujnineKrasnerHom` into
`PaperLib.MulAction.wreathSubgroup N (MulAction.toPermHom Q Q).range`. -/
noncomputable def kaloujnineKrasnerWreathSubgroupHom
    {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    E →* PaperLib.MulAction.wreathSubgroup N (MulAction.toPermHom Q Q).range :=
  (regularWreathProductEquivWreathSubgroup N Q).toMonoidHom.comp
    (kaloujnineKrasnerHom S σ)

/-- Definitional characterization of `kaloujnineKrasnerWreathSubgroupHom`. -/
theorem kaloujnineKrasnerWreathSubgroupHom_def
    {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    kaloujnineKrasnerWreathSubgroupHom S σ =
      (regularWreathProductEquivWreathSubgroup N Q).toMonoidHom.comp
        (kaloujnineKrasnerHom S σ) := by rfl

/-- Top permutation of `kaloujnineKrasnerWreathSubgroupHom S σ e`. -/
@[simp]
theorem kaloujnineKrasnerWreathSubgroupHom_coe_right
    {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) (e : E) :
    ((kaloujnineKrasnerWreathSubgroupHom S σ e :
        PaperLib.MulAction.wreathSubgroup N (MulAction.toPermHom Q Q).range) :
        TauCeti.WreathProduct N Q).right =
      MulAction.toPerm (S.rightHom e) := by
  rw [kaloujnineKrasnerWreathSubgroupHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    regularWreathProductEquivWreathSubgroup_coe_right, kaloujnineKrasnerHom_right]

/-- Injectivity of `kaloujnineKrasnerWreathSubgroupHom S σ`. -/
theorem kaloujnineKrasnerWreathSubgroupHom_injective
    {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (σ : S.Section) :
    Function.Injective (kaloujnineKrasnerWreathSubgroupHom S σ) :=
  (regularWreathProductEquivWreathSubgroup N Q).injective.comp
    (kaloujnineKrasnerHom_injective S σ)

/-- Kaloujnine–Krasner embedding into
`PaperLib.MulAction.wreathSubgroup N (MulAction.toPermHom Q Q).range`. -/
theorem kaloujnineKrasner_extension_embedding_wreathSubgroup
    {N E Q : Type*} [Group N] [Group E] [Group Q] (S : GroupExtension N E Q) :
    ∃ φ : E →* PaperLib.MulAction.wreathSubgroup N (MulAction.toPermHom Q Q).range,
      Function.Injective φ ∧
        ∀ e : E, ((φ e : PaperLib.MulAction.wreathSubgroup N _) : TauCeti.WreathProduct N Q).right =
          MulAction.toPerm (S.rightHom e) :=
  ⟨kaloujnineKrasnerWreathSubgroupHom S S.surjInvRightHom,
    kaloujnineKrasnerWreathSubgroupHom_injective S S.surjInvRightHom,
    fun e ↦ kaloujnineKrasnerWreathSubgroupHom_coe_right S S.surjInvRightHom e⟩

/-- Finite Lagrange divisibility induced by the Kaloujnine–Krasner embedding:
whenever `N` and `Q` are finite and `S : GroupExtension N E Q`,
`Nat.card E ∣ Nat.card N ^ Nat.card Q * Nat.card Q`. -/
theorem natCard_extension_dvd_wreath {N E Q : Type*} [Group N] [Group E] [Group Q]
    [Finite N] [Finite Q] (S : GroupExtension N E Q) :
    Nat.card E ∣ Nat.card N ^ Nat.card Q * Nat.card Q := by
  obtain ⟨φ, hinj, _⟩ := kaloujnineKrasner_extension_embedding S
  have hfin : Finite E := Finite.of_injective φ hinj
  have hcard : Nat.card E = Nat.card φ.range :=
    Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  rw [hcard, ← RegularWreathProduct.card (D := N) (Q := Q)]
  exact Subgroup.card_subgroup_dvd_card φ.range

end KaloujnineKrasner

section DistinguishingNumberBounds

private lemma isPartition_fibers {α β : Type*} (f : α → β) :
    Setoid.IsPartition (Set.range fun r : Set.range f ↦ f ⁻¹' {r.1}) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro ⟨⟨_, x, rfl⟩, hempty⟩
    have hx : x ∈ f ⁻¹' {f x} := rfl
    change f ⁻¹' {f x} = ∅ at hempty
    rw [hempty] at hx
    exact hx
  · refine ⟨f ⁻¹' {f x}, ⟨⟨⟨f x, x, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rintro B ⟨⟨⟨_, x', rfl⟩, rfl⟩, hxB⟩
    have hfx : f x = f x' := hxB
    rw [hfx]

private lemma ncard_fibers_le {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    (Set.range fun r : Set.range f ↦ f ⁻¹' {r.1}).ncard ≤ Nat.card β := by
  classical
  let S : Set (Set α) := Set.range fun r : Set.range f ↦ f ⁻¹' {r.1}
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  let _ : Fintype β := Fintype.ofFinite β
  have h1 : S.ncard ≤ Nat.card (Set.range f) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective
      (fun r : Set.range f ↦ (⟨f ⁻¹' {r.1}, ⟨r, rfl⟩⟩ : S))
      fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩
  have h2 : Nat.card (Set.range f) ≤ Nat.card β := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact h1.trans h2

private noncomputable def partOf {α : Type*} {S : Set (Set α)}
    (hS : Setoid.IsPartition S) (x : α) : S :=
  ⟨(hS.2 x).choose, (hS.2 x).choose_spec.1.1⟩

private lemma mem_partOf {α : Type*} {S : Set (Set α)}
    (hS : Setoid.IsPartition S) (x : α) : x ∈ (partOf hS x).1 :=
  (hS.2 x).choose_spec.1.2

private lemma mem_iff_partOf_eq {α : Type*} {S : Set (Set α)}
    (hS : Setoid.IsPartition S) (x : α) (B : S) : x ∈ B.1 ↔ partOf hS x = B :=
  ⟨fun hx ↦ Subtype.ext ((hS.2 x).unique ⟨(partOf hS x).2, mem_partOf hS x⟩ ⟨B.2, hx⟩),
    fun h ↦ h ▸ mem_partOf hS x⟩

private lemma partOf_surjective {α : Type*} {S : Set (Set α)}
    (hS : Setoid.IsPartition S) : Function.Surjective (partOf hS) := fun B ↦ by
  have hne : B.1.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hS.1 (h0 ▸ B.2)
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (mem_iff_partOf_eq hS x B).mp hx⟩

private lemma image_eq_of_partOf_eq {α : Type*} {S : Set (Set α)}
    (hS : Setoid.IsPartition S) (τ : Equiv.Perm α)
    (hfix : ∀ x : α, partOf hS (τ x) = partOf hS x) : ∀ B ∈ S, τ '' B = B := by
  intro B hB
  ext x
  simp only [Set.mem_image]
  refine ⟨?_, fun hx ↦ ⟨τ⁻¹ x, ?_, by simp⟩⟩
  · rintro ⟨y, hyB, rfl⟩
    rw [mem_iff_partOf_eq hS _ ⟨B, hB⟩] at hyB ⊢
    exact (hfix y).trans hyB
  · have hinv : partOf hS (τ⁻¹ x) = partOf hS x := by
      have := hfix (τ⁻¹ x)
      simpa using this.symm
    rw [mem_iff_partOf_eq hS _ ⟨B, hB⟩] at hx ⊢
    exact hinv.trans hx

private lemma distinguishingNumber_eq_zero_of_isEmpty {α : Type*} [IsEmpty α]
    (Q : Subgroup (Equiv.Perm α)) :
    PaperLib.MulAction.distinguishingNumber Q = 0 := by
  have hdist : PaperLib.MulAction.IsDistinguishingPartition Q (∅ : Set (Set α)) :=
    PaperLib.MulAction.isDistinguishingPartition_iff.mpr
      ⟨⟨fun h ↦ h, fun a ↦ isEmptyElim a⟩, fun σ _ ↦ Subsingleton.elim σ 1⟩
  exact Nat.eq_zero_of_le_zero
    ((PaperLib.MulAction.isLeast_distinguishingNumber Q).2 ⟨∅, hdist, Set.ncard_empty _⟩)

private lemma distinguishingNumber_le_of_coloring {α : Type*} [Finite α]
    (Q : Subgroup (Equiv.Perm α)) {k : ℕ} (c : α → Fin k)
    (hc : ∀ σ : Q, (∀ x : α, c ((σ : Equiv.Perm α) x) = c x) → σ = 1) :
    PaperLib.MulAction.distinguishingNumber Q ≤ k := by
  let 𝒰 : Set (Set α) := Set.range fun r : Set.range c ↦ c ⁻¹' {r.1}
  have hdist : PaperLib.MulAction.IsDistinguishingPartition Q 𝒰 := by
    rw [PaperLib.MulAction.isDistinguishingPartition_iff]
    refine ⟨isPartition_fibers c, fun σ hσ ↦ hc σ fun x ↦ ?_⟩
    have himg := hσ (c ⁻¹' {c x}) ⟨⟨c x, x, rfl⟩, rfl⟩
    have hmem : (σ : Equiv.Perm α) x ∈ c ⁻¹' {c x} := by
      rw [← himg]
      exact Set.mem_image_of_mem _ rfl
    exact hmem
  exact ((PaperLib.MulAction.isLeast_distinguishingNumber Q).2 ⟨𝒰, hdist, rfl⟩).trans
    ((ncard_fibers_le c).trans (by rw [Nat.card_fin]))

private lemma exists_coloring_of_distinguishingNumber_le {α : Type*} [Finite α]
    {Q : Subgroup (Equiv.Perm α)} {k : ℕ} (hk : PaperLib.MulAction.distinguishingNumber Q ≤ k) :
    ∃ c : α → Fin k, ∀ σ : Q, (∀ x : α, c ((σ : Equiv.Perm α) x) = c x) → σ = 1 := by
  classical
  by_cases hα : IsEmpty α
  · refine ⟨fun x ↦ isEmptyElim x, fun σ _ ↦ Subsingleton.elim σ 1⟩
  · rw [not_isEmpty_iff] at hα
    obtain ⟨𝒰, h𝒰dist, hcard⟩ := (PaperLib.MulAction.isLeast_distinguishingNumber Q).1
    obtain ⟨hpart, hstab⟩ := PaperLib.MulAction.isDistinguishingPartition_iff.mp h𝒰dist
    let _ : Fintype 𝒰 := (Set.toFinite 𝒰).fintype
    have hcard_le : Fintype.card 𝒰 ≤ Fintype.card (Fin k) := by
      have hc : Fintype.card 𝒰 = PaperLib.MulAction.distinguishingNumber Q := by
        rw [← hcard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [Fintype.card_fin, hc]
      exact hk
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    refine ⟨fun x ↦ emb (partOf hpart x), fun σ hσ ↦ hstab σ ?_⟩
    exact image_eq_of_partOf_eq hpart (σ : Equiv.Perm α) fun x ↦ emb.injective (hσ x)

/-- **Chan's binomial distinguishing-number bound** for imprimitive wreath products:
if `D(P) ≤ C(k, D(H))`, then `D(H ≀ P) ≤ k`. -/
theorem distinguishingNumber_wreathProduct_bound {ι Λ : Type*} [Finite ι] [Finite Λ]
    (H : Subgroup (Equiv.Perm Λ)) (P : Subgroup (Equiv.Perm ι)) (k : ℕ)
    (hk : PaperLib.MulAction.distinguishingNumber P ≤
      Nat.choose k (PaperLib.MulAction.distinguishingNumber H)) :
    PaperLib.MulAction.distinguishingNumber (imprimitiveWreathPerm H P) ≤ k := by
  classical
  by_cases hprod : IsEmpty (ι × Λ)
  · rw [distinguishingNumber_eq_zero_of_isEmpty]
    exact Nat.zero_le k
  · rw [not_isEmpty_iff] at hprod
    let d := PaperLib.MulAction.distinguishingNumber H
    obtain ⟨T, hTdist, hTcard⟩ := (PaperLib.MulAction.isLeast_distinguishingNumber H).1
    obtain ⟨hTpart, hTstab⟩ := PaperLib.MulAction.isDistinguishingPartition_iff.mp hTdist
    obtain ⟨S, hSdist, hScard⟩ := (PaperLib.MulAction.isLeast_distinguishingNumber P).1
    obtain ⟨hSpart, hSstab⟩ := PaperLib.MulAction.isDistinguishingPartition_iff.mp hSdist
    let _ : Fintype T := (Set.toFinite T).fintype
    let _ : Fintype S := (Set.toFinite S).fintype
    let Pk : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard d
    let _ : Fintype Pk := inferInstance
    have hcard_Pk : Fintype.card Pk = Nat.choose k d := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcard_S : Fintype.card S ≤ Fintype.card Pk := by
      have hcS : Fintype.card S = PaperLib.MulAction.distinguishingNumber P := by
        rw [← hScard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hcard_Pk, hcS]
      exact hk
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_S
    have hcard_T : Fintype.card T = d := by
      dsimp only [d]
      rw [← hTcard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hψ : ∀ B : S, Nonempty (T ≃ (emb B).1) := fun B ↦ by
      rw [← Fintype.card_eq, hcard_T, Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp (emb B).2).2.symm
    let ψ : (B : S) → (T ≃ (emb B).1) := fun B ↦ Classical.choice (hψ B)
    let c : ι × Λ → Fin k := fun p ↦ (ψ (partOf hSpart p.1) (partOf hTpart p.2)).1
    refine distinguishingNumber_le_of_coloring (imprimitiveWreathPerm H P) c fun σ hσ ↦ ?_
    obtain ⟨w, hwP, hwσ⟩ := mem_imprimitiveWreathPerm_iff.mp σ.2
    have hpartS_fix : ∀ i : ι, partOf hSpart (w.right i) = partOf hSpart i := by
      intro i
      have hsub : (emb (partOf hSpart i)).1 ⊆ (emb (partOf hSpart (w.right i))).1 := by
        intro a ha
        obtain ⟨l, hl⟩ := partOf_surjective hTpart ((ψ (partOf hSpart i)).symm ⟨a, ha⟩)
        have ha_eq : a = c (i, l) := by simp only [c, hl, Equiv.apply_symm_apply]
        have hσil : (σ : Equiv.Perm (ι × Λ)) (i, l) =
            (w.right i, (w.left (w.right i)).1 l) := by
          rw [← hwσ, TauCeti.WreathProduct.imprimitiveToPerm_apply]; rfl
        rw [ha_eq, ← hσ (i, l), hσil]
        exact (ψ (partOf hSpart (w.right i)) (partOf hTpart ((w.left (w.right i)).1 l))).2
      have hcard_eq :
          (emb (partOf hSpart (w.right i))).1.card ≤ (emb (partOf hSpart i)).1.card := by
        rw [(Finset.mem_powersetCard.mp (emb _).2).2, (Finset.mem_powersetCard.mp (emb _).2).2]
      exact (emb.injective (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard_eq))).symm
    have hw_right : w.right = 1 :=
      congrArg Subtype.val (hSstab ⟨w.right, hwP⟩ (image_eq_of_partOf_eq hSpart w.right hpartS_fix))
    have hw_left : w.left = 1 := funext fun i ↦
      hTstab (w.left i) (image_eq_of_partOf_eq hTpart (w.left i).1 fun l ↦ by
        have hσil : (σ : Equiv.Perm (ι × Λ)) (i, l) = (i, (w.left i).1 l) := by
          rw [← hwσ, TauCeti.WreathProduct.imprimitiveToPerm_apply, hw_right]; rfl
        have heq := hσ (i, l)
        rw [hσil] at heq
        exact (ψ (partOf hSpart i)).injective (Subtype.ext heq))
    have hw1 : w = 1 := SemidirectProduct.ext hw_left hw_right
    exact Subtype.ext (by rw [← hwσ, hw1, map_one]; rfl)

/-- Sharpness of Chan's bound for the full symmetric fiber group `H = ⊤ ≤ Equiv.Perm Λ`
when `Λ` is nonempty: `D(Sym(Λ) ≀ P) ≤ k ↔ D(P) ≤ C(k, |Λ|)`. -/
theorem distinguishingNumber_imprimitiveWreathPerm_top_le_iff
    {ι Λ : Type*} [Finite ι] [Finite Λ] [Nonempty Λ]
    (P : Subgroup (Equiv.Perm ι)) (k : ℕ) :
    PaperLib.MulAction.distinguishingNumber
        (imprimitiveWreathPerm (⊤ : Subgroup (Equiv.Perm Λ)) P) ≤ k ↔
      PaperLib.MulAction.distinguishingNumber P ≤ Nat.choose k (Nat.card Λ) := by
  classical
  constructor
  · intro hk
    by_cases hι : IsEmpty ι
    · rw [distinguishingNumber_eq_zero_of_isEmpty]
      exact Nat.zero_le _
    · rw [not_isEmpty_iff] at hι
      obtain ⟨c, hc⟩ := exists_coloring_of_distinguishingNumber_le hk
      have hfib_inj : ∀ i : ι, Function.Injective fun l : Λ ↦ c (i, l) := by
        intro i l₁ l₂ heq
        by_contra hne
        let w : TauCeti.WreathProduct (↥(⊤ : Subgroup (Equiv.Perm Λ))) ι :=
          ⟨Pi.mulSingle i ⟨Equiv.swap l₁ l₂, Subgroup.mem_top _⟩, 1⟩
        let sw := TauCeti.WreathProduct.imprimitiveToPerm _ ι Λ w
        have hmem : sw ∈ imprimitiveWreathPerm (⊤ : Subgroup (Equiv.Perm Λ)) P :=
          mem_imprimitiveWreathPerm_iff.mpr ⟨w, P.one_mem, rfl⟩
        have hsw : ∀ j l, sw (j, l) = if j = i then (i, Equiv.swap l₁ l₂ l) else (j, l) := by
          intro j l
          simp only [sw, TauCeti.WreathProduct.imprimitiveToPerm_apply, w]
          by_cases hji : j = i
          · subst hji; simp [Subgroup.smul_def, Equiv.Perm.smul_def]
          · simp [hji, Pi.mulSingle_eq_of_ne]
        have hc_fix : ∀ x : ι × Λ, c (sw x) = c x := by
          rintro ⟨j, l⟩
          rw [hsw]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            by_cases hl1 : l = l₁
            · subst hl1; simp [heq]
            · by_cases hl2 : l = l₂
              · subst hl2; simp [heq]
              · simp [Equiv.swap_apply_of_ne_of_ne hl1 hl2]
          · simp [hji]
        have h1 := hc ⟨sw, hmem⟩ hc_fix
        have hval := congrArg (fun σ : Equiv.Perm (ι × Λ) ↦ σ (i, l₁)) (congrArg Subtype.val h1)
        exact hne (congrArg Prod.snd (by simpa [hsw] using hval : (i, l₂) = (i, l₁)).symm)
      cases nonempty_fintype Λ
      let Pk := (Finset.univ : Finset (Fin k)).powersetCard (Nat.card Λ)
      let _ : Fintype Pk := inferInstance
      let F : ι → Pk := fun i ↦
        ⟨Finset.univ.image (fun l : Λ ↦ c (i, l)),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective _ (hfib_inj i), Finset.card_univ,
            Nat.card_eq_fintype_card]⟩⟩
      let S : Set (Set ι) := Set.range fun A : Set.range F ↦ F ⁻¹' {A.1}
      have hdist : PaperLib.MulAction.IsDistinguishingPartition P S := by
        rw [PaperLib.MulAction.isDistinguishingPartition_iff]
        refine ⟨isPartition_fibers F, fun τ hτ ↦ ?_⟩
        have hF_eq : ∀ i : ι, F ((τ : Equiv.Perm ι) i) = F i := fun i ↦ by
          have himg := hτ (F ⁻¹' {F i}) ⟨⟨F i, i, rfl⟩, rfl⟩
          have hmem : (τ : Equiv.Perm ι) i ∈ F ⁻¹' {F i} := by
            rw [← himg]; exact Set.mem_image_of_mem _ rfl
          exact hmem
        have hex_perm : ∀ j : ι, ∃ g : Equiv.Perm Λ,
            ∀ l : Λ, c (j, g l) = c ((τ : Equiv.Perm ι)⁻¹ j, l) := fun j ↦ by
          have hFj : (F j).1 = (F ((τ : Equiv.Perm ι)⁻¹ j)).1 := by
            have h1 := hF_eq ((τ : Equiv.Perm ι)⁻¹ j)
            have h2 : (τ : Equiv.Perm ι) ((τ : Equiv.Perm ι)⁻¹ j) = j := by simp
            rw [h2] at h1
            exact congrArg Subtype.val h1
          have hex_val : ∀ l : Λ, ∃ l' : Λ, c (j, l') = c ((τ : Equiv.Perm ι)⁻¹ j, l) := by
            intro l
            have hmem : c ((τ : Equiv.Perm ι)⁻¹ j, l) ∈ (F j).1 := by
              rw [hFj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
            obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp hmem
            exact ⟨l', hl'⟩
          choose g hg using hex_val
          have hg_inj : Function.Injective g := fun l₁ l₂ heq ↦ by
            apply hfib_inj ((τ : Equiv.Perm ι)⁻¹ j)
            dsimp only
            rw [← hg l₁, ← hg l₂, heq]
          exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), hg⟩
        choose g hg using hex_perm
        let w : TauCeti.WreathProduct (↥(⊤ : Subgroup (Equiv.Perm Λ))) ι :=
          ⟨fun j ↦ ⟨g j, Subgroup.mem_top _⟩, τ.1⟩
        have hw_mem : TauCeti.WreathProduct.imprimitiveToPerm _ ι Λ w ∈
            imprimitiveWreathPerm (⊤ : Subgroup (Equiv.Perm Λ)) P :=
          mem_imprimitiveWreathPerm_iff.mpr ⟨w, τ.2, rfl⟩
        have hc_fix : ∀ x : ι × Λ,
            c (TauCeti.WreathProduct.imprimitiveToPerm _ ι Λ w x) = c x := by
          rintro ⟨i, l⟩
          rw [TauCeti.WreathProduct.imprimitiveToPerm_apply]
          change c ((τ : Equiv.Perm ι) i, g ((τ : Equiv.Perm ι) i) l) = c (i, l)
          rw [hg]; simp
        have h1 := hc ⟨_, hw_mem⟩ hc_fix
        have hw1 : w = 1 :=
          TauCeti.WreathProduct.imprimitiveToPerm_injective
            (↥(⊤ : Subgroup (Equiv.Perm Λ))) ι Λ (by simpa [map_one] using congrArg Subtype.val h1)
        exact Subtype.ext (congrArg SemidirectProduct.right hw1)
      have hcard_S : S.ncard ≤ Nat.choose k (Nat.card Λ) := by
        have hcard_Pk : Nat.card Pk = Nat.choose k (Nat.card Λ) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
        exact (ncard_fibers_le F).trans hcard_Pk.le
      exact ((PaperLib.MulAction.isLeast_distinguishingNumber P).2 ⟨S, hdist, rfl⟩).trans hcard_S
  · intro hk
    apply distinguishingNumber_wreathProduct_bound (⊤ : Subgroup (Equiv.Perm Λ)) P k
    simpa [PaperLib.MulAction.distinguishingNumber_top Λ] using hk

/-- Base lower bound: when `ι` is nonempty, `D(H) ≤ D(imprimitiveWreathPerm H P)`. -/
theorem distinguishingNumber_le_imprimitiveWreathPerm
    {ι Λ : Type*} [Finite ι] [Finite Λ] [Nonempty ι]
    (H : Subgroup (Equiv.Perm Λ)) (P : Subgroup (Equiv.Perm ι)) :
    PaperLib.MulAction.distinguishingNumber H ≤
      PaperLib.MulAction.distinguishingNumber (imprimitiveWreathPerm H P) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨𝒰, h𝒰dist, hcard⟩ :=
    (PaperLib.MulAction.isLeast_distinguishingNumber (imprimitiveWreathPerm H P)).1
  obtain ⟨hpart, hstab⟩ := PaperLib.MulAction.isDistinguishingPartition_iff.mp h𝒰dist
  let T : Set (Set Λ) := (Set.image (fun B : Set (ι × Λ) ↦ {l : Λ | (i₀, l) ∈ B}) 𝒰) \ {∅}
  have hTpart : Setoid.IsPartition T := by
    refine ⟨fun h ↦ h.2 rfl, fun l ↦ ?_⟩
    obtain ⟨B, ⟨hB, hlB⟩, huniq⟩ := hpart.2 (i₀, l)
    refine ⟨{l' : Λ | (i₀, l') ∈ B},
      ⟨⟨⟨B, hB, rfl⟩, Set.nonempty_iff_ne_empty.mp ⟨l, hlB⟩⟩, hlB⟩, ?_⟩
    rintro C' ⟨⟨⟨B', hB', rfl⟩, -⟩, hlC'⟩
    rw [huniq B' ⟨hB', hlC'⟩]
  have hTdist : PaperLib.MulAction.IsDistinguishingPartition H T := by
    rw [PaperLib.MulAction.isDistinguishingPartition_iff]
    refine ⟨hTpart, fun h hfix ↦ ?_⟩
    let w : TauCeti.WreathProduct (↥H) ι := ⟨Pi.mulSingle i₀ h, 1⟩
    let σ : Equiv.Perm (ι × Λ) := TauCeti.WreathProduct.imprimitiveToPerm (↥H) ι Λ w
    have hσ_mem : σ ∈ imprimitiveWreathPerm H P :=
      mem_imprimitiveWreathPerm_iff.mpr ⟨w, P.one_mem, rfl⟩
    have hσ_apply : ∀ (i : ι) (l : Λ),
        σ (i, l) = if i = i₀ then (i₀, h.1 l) else (i, l) := by
      intro i l
      simp only [σ, TauCeti.WreathProduct.imprimitiveToPerm_apply, w]
      by_cases hii₀ : i = i₀
      · subst hii₀; simp [Subgroup.smul_def, Equiv.Perm.smul_def]
      · simp [hii₀, Pi.mulSingle_eq_of_ne]
    have hσ_inv_apply : ∀ (i : ι) (l : Λ),
        σ⁻¹ (i, l) = if i = i₀ then (i₀, (h : Equiv.Perm Λ)⁻¹ l) else (i, l) := by
      intro i l
      rw [Equiv.Perm.inv_eq_iff_eq]
      by_cases hii₀ : i = i₀ <;> simp [hii₀, hσ_apply]
    have hσ_fix : ∀ B ∈ 𝒰, σ '' B = B := by
      intro B hB
      let C : Set Λ := {l : Λ | (i₀, l) ∈ B}
      ext ⟨i, l⟩
      simp only [Set.mem_image]
      refine ⟨?_, fun hp ↦ ⟨σ⁻¹ (i, l), ?_, by simp⟩⟩
      · rintro ⟨⟨i', l'⟩, hp', heq⟩
        rw [hσ_apply] at heq
        by_cases hii₀ : i' = i₀
        · subst hii₀
          simp only [↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hCmem : C ∈ T := ⟨⟨B, hB, rfl⟩, Set.nonempty_iff_ne_empty.mp ⟨l', hp'⟩⟩
          change h.1 l' ∈ C
          rw [← hfix C hCmem]
          exact Set.mem_image_of_mem _ hp'
        · simp only [hii₀, ↓reduceIte] at heq
          rcases heq
          exact hp'
      · rw [hσ_inv_apply]
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp only [↓reduceIte]
          have hCmem : C ∈ T := ⟨⟨B, hB, rfl⟩, Set.nonempty_iff_ne_empty.mp ⟨l, hp⟩⟩
          obtain ⟨l', hl'C, hl'eq⟩ := ((hfix C hCmem).symm ▸ hp : l ∈ (h : Equiv.Perm Λ) '' C)
          exact (by rw [← hl'eq]; simp : l' = (h : Equiv.Perm Λ)⁻¹ l) ▸ hl'C
        · simp only [hii₀, ↓reduceIte]
          exact hp
    have hσ1 := hstab ⟨σ, hσ_mem⟩ hσ_fix
    apply Subtype.ext
    ext l
    have hval := congrArg (fun π : Equiv.Perm (ι × Λ) ↦ (π (i₀, l)).2) (congrArg Subtype.val hσ1)
    simpa [hσ_apply] using hval
  have hTcard : T.ncard ≤ 𝒰.ncard := by
    have h𝒰_fin : 𝒰.Finite := Set.toFinite 𝒰
    exact (Set.ncard_le_ncard Set.sdiff_subset (h𝒰_fin.image _)).trans (Set.ncard_image_le h𝒰_fin)
  exact ((PaperLib.MulAction.isLeast_distinguishingNumber H).2 ⟨T, hTdist, rfl⟩).trans
    (hTcard.trans hcard.le)

end DistinguishingNumberBounds

section Witnesses

/-- Concrete witness for Chan's sharpness theorem on `Fin 2 × Fin 2`:
`D(S₂ ≀ S₂) = 3` and `|S₂ ≀ S₂| = 8 < 24 = |S₄|`. -/
theorem distinguishingNumber_imprimitiveWreath_finTwo_top_eq_three :
    let H : Subgroup (Equiv.Perm (Fin 2)) := ⊤
    let P : Subgroup (Equiv.Perm (Fin 2)) := ⊤
    PaperLib.MulAction.distinguishingNumber (imprimitiveWreathPerm H P) = 3 ∧
      Nat.card (imprimitiveWreathPerm H P) = 8 ∧
      Nat.card (imprimitiveWreathPerm H P) < Nat.card (Equiv.Perm (Fin 2 × Fin 2)) := by
  dsimp only
  have hle3 : PaperLib.MulAction.distinguishingNumber
      (imprimitiveWreathPerm (⊤ : Subgroup (Equiv.Perm (Fin 2)))
        (⊤ : Subgroup (Equiv.Perm (Fin 2)))) ≤ 3 := by
    rw [distinguishingNumber_imprimitiveWreathPerm_top_le_iff,
      PaperLib.MulAction.distinguishingNumber_top, Nat.card_fin]
    decide
  have hnot2 : ¬ PaperLib.MulAction.distinguishingNumber
      (imprimitiveWreathPerm (⊤ : Subgroup (Equiv.Perm (Fin 2)))
        (⊤ : Subgroup (Equiv.Perm (Fin 2)))) ≤ 2 := by
    rw [distinguishingNumber_imprimitiveWreathPerm_top_le_iff,
      PaperLib.MulAction.distinguishingNumber_top, Nat.card_fin]
    decide
  have hcard8 : Nat.card
      (imprimitiveWreathPerm (⊤ : Subgroup (Equiv.Perm (Fin 2)))
        (⊤ : Subgroup (Equiv.Perm (Fin 2)))) = 8 := by
    rw [natCard_imprimitiveWreathPerm, Subgroup.card_top, Nat.card_perm, Nat.card_fin]
    decide
  have hcard24 : Nat.card (Equiv.Perm (Fin 2 × Fin 2)) = 24 := by
    rw [Nat.card_perm, Nat.card_prod, Nat.card_fin]
    decide
  exact ⟨by omega, hcard8, by omega⟩

private def unitsIntToPermFinTwo : ℤˣ →* Equiv.Perm (Fin 2) where
  toFun u := if u = 1 then 1 else Equiv.swap 0 1
  map_one' := ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide

private lemma unitsIntToPermFinTwo_injective :
    Function.Injective unitsIntToPermFinTwo := by
  intro a b h
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl
  · rfl
  · exfalso; have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h; revert h0; decide
  · exfalso; have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h; revert h0; decide
  · rfl

private lemma unitsIntToPermFinTwo_surjective :
    Function.Surjective unitsIntToPermFinTwo := by
  intro σ
  have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases hcases with rfl | rfl
  · exact ⟨1, unitsIntToPermFinTwo.map_one⟩
  · exact ⟨-1, by change (if (-1 : ℤˣ) = 1 then 1 else Equiv.swap 0 1) = Equiv.swap 0 1; simp⟩

private def permFinThreeExtension :
    GroupExtension (alternatingGroup (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 2)) where
  inl := (alternatingGroup (Fin 3)).subtype
  rightHom := unitsIntToPermFinTwo.comp Equiv.Perm.sign
  inl_injective := Subgroup.subtype_injective _
  range_inl_eq_ker_rightHom := by
    rw [Subgroup.range_subtype]
    ext σ
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Equiv.Perm.mem_alternatingGroup]
    exact ⟨fun h ↦ by simp [h],
      fun h ↦ unitsIntToPermFinTwo_injective (h.trans unitsIntToPermFinTwo.map_one.symm)⟩
  rightHom_surjective := by
    intro τ
    obtain ⟨u, rfl⟩ := unitsIntToPermFinTwo_surjective τ
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨Equiv.swap 0 1, by simp⟩

/-- Concrete non-abelian witness for the Kaloujnine–Krasner embedding theorem:
the non-abelian extension `1 → A₃ → S₃ → S₂ → 1` embeds injectively into `A₃ ≀ᵣ S₂`,
witnessing `|S₃| = 6`, `|A₃ ≀ᵣ S₂| = 18`, and `6 ∣ 18`. -/
theorem kaloujnineKrasner_permFinThree_witness :
    ∃ (N : Subgroup (Equiv.Perm (Fin 3)))
      (S : GroupExtension N (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 2))),
      Nat.card N = 3 ∧ Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      Nat.card (Equiv.Perm (Fin 2)) = 2 ∧
      (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      ∃ φ : Equiv.Perm (Fin 3) →* (N ≀ᵣ Equiv.Perm (Fin 2)),
        Function.Injective φ ∧ RegularWreathProduct.rightHom.comp φ = S.rightHom ∧
        Nat.card (N ≀ᵣ Equiv.Perm (Fin 2)) = 18 ∧ 6 ∣ 18 := by
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]; decide
  refine ⟨alternatingGroup (Fin 3), permFinThreeExtension, hcardA3,
    by rw [Nat.card_perm, Nat.card_fin]; decide,
    by rw [Nat.card_perm, Nat.card_fin]; decide,
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩, ?_⟩
  obtain ⟨φ, hinj, hcomp⟩ := kaloujnineKrasner_extension_embedding permFinThreeExtension
  refine ⟨φ, hinj, hcomp, ?_, by decide⟩
  rw [RegularWreathProduct.card, hcardA3, Nat.card_perm, Nat.card_fin]; decide

private def zmodTwoToFourAdd : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

private def zmodFourToTwoAdd : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

private def zmodTwoFourTwoExtension :
    GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
      (Multiplicative (ZMod 2)) where
  inl := AddMonoidHom.toMultiplicative zmodTwoToFourAdd
  rightHom := AddMonoidHom.toMultiplicative zmodFourToTwoAdd
  inl_injective := by
    intro a b h
    have h' : zmodTwoToFourAdd (Multiplicative.toAdd a) =
        zmodTwoToFourAdd (Multiplicative.toAdd b) := congrArg Multiplicative.toAdd h
    have hinj : Function.Injective zmodTwoToFourAdd := by decide
    exact Multiplicative.toAdd.injective (hinj h')
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    change (∃ y : ZMod 2, zmodTwoToFourAdd y = Multiplicative.toAdd x) ↔
      zmodFourToTwoAdd (Multiplicative.toAdd x) = 0
    generalize Multiplicative.toAdd x = z
    decide +revert
  rightHom_surjective := by
    intro y
    refine ⟨Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd y) : ZMod 4), ?_⟩
    apply Multiplicative.toAdd.injective
    change zmodFourToTwoAdd ((Multiplicative.toAdd y).val : ZMod 4) = Multiplicative.toAdd y
    generalize Multiplicative.toAdd y = z
    decide +revert

/-- Concrete non-split witness for the Kaloujnine–Krasner embedding theorem:
the non-split central extension `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` has no splitting
(`IsEmpty S.Splitting`), yet embeds injectively into `(ℤ/2ℤ) ≀ᵣ (ℤ/2ℤ)` of order `8`. -/
theorem kaloujnineKrasner_zmodFour_nonSplit_witness :
    ∃ (N E Q : Type) (_ : Group N) (_ : Group E) (_ : Group Q)
      (S : GroupExtension N E Q),
      Nat.card N = 2 ∧ Nat.card E = 4 ∧ Nat.card Q = 2 ∧
      IsEmpty S.Splitting ∧
      ∃ φ : E →* (N ≀ᵣ Q),
        Function.Injective φ ∧ RegularWreathProduct.rightHom.comp φ = S.rightHom ∧
        Nat.card (N ≀ᵣ Q) = 8 := by
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 4), Multiplicative (ZMod 2),
    inferInstance, inferInstance, inferInstance, zmodTwoFourTwoExtension,
    by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod],
    by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod],
    by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod],
    ⟨fun s ↦ ?_⟩, ?_⟩
  · have h1 := s.rightHom_splitting (Multiplicative.ofAdd (1 : ZMod 2))
    have hsq : s (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← map_pow]
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
        apply Multiplicative.toAdd.injective; decide
      rw [h2, map_one]
    have hx : Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2))) +
        Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2))) = 0 := by
      simpa [two_smul] using congrArg Multiplicative.toAdd hsq
    have hcast : zmodFourToTwoAdd
        (Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2)))) = 1 :=
      congrArg Multiplicative.toAdd h1
    have himp : ∀ z : ZMod 4, z + z = 0 → zmodFourToTwoAdd z ≠ 1 := by decide
    exact himp _ hx hcast
  · obtain ⟨φ, hinj, hright⟩ := kaloujnineKrasner_extension_embedding zmodTwoFourTwoExtension
    refine ⟨φ, hinj, hright, ?_⟩
    rw [RegularWreathProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide

end Witnesses

end GroupTheory.PermWreathWellsInterop
