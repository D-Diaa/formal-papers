/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.Amalgamation.Ultraproduct
public import PaperLib.Algebra.Universal.PrincipalCongruence

import PaperLib.Algebra.Universal.CongruenceExtension
import PaperLib.Algebra.Universal.Modularity.Maltsev

/-!
# Ultraproduct Congruences and Jónsson's Lemma

Coordinate-agreement and filter congruences on indexed direct products and substructures over
`FirstOrder.Language`, finite ultrapower rigidity (including empty carriers), Jónsson's
distributive ultrafilter separation lemma, Jónsson's Lemma in general ultraproduct and
finite-generator forms, hereditarily simple and minimal-substructure corollaries, and positive and
sharpness separation models, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.Congruence.instHasQuotient`,
  `PaperLib.FirstOrder.Language.Congruence.instStructureHasQuotient`: quotient notation `M ⧸ c` for
  `c : L.Congruence M`.
- `PaperLib.FirstOrder.Language.Congruence.coordAgree`,
  `PaperLib.FirstOrder.Language.Congruence.filterCong`,
  `PaperLib.FirstOrder.Language.Substructure.filterCong`: coordinate-agreement and filter
  congruences on direct products and substructures.
- `PaperLib.FirstOrder.Language.Congruence.filterQuotientEquivReducedProduct`,
  `PaperLib.FirstOrder.Language.Substructure.filterQuotientEmbedding`,
  `PaperLib.FirstOrder.Language.Congruence.filterPowerConstHom`,
  `PaperLib.FirstOrder.Language.Congruence.equivOfBundledEq`,
  `PaperLib.FirstOrder.Language.Congruence.ultrapowerEquivOfFinite`,
  `PaperLib.FirstOrder.Language.Congruence.ultraproductEmbeddingOfFiniteMem`,
  `PaperLib.FirstOrder.Language.Substructure.ultrapowerQuotientEmbedding`: reduced-product quotient
  isomorphisms, embeddings, and finite ultrapower rigidity equivalences.
- `PaperLib.FirstOrder.Language.Congruence.jonssonFilter`: Jónsson separation filter on `I`
  associated to a meet-irreducible congruence in a distributive congruence lattice.
- `PaperLib.FirstOrder.Language.uliftZMod2RingEquiv`,
  `PaperLib.FirstOrder.Language.XorTwoConstNullary`,
  `PaperLib.FirstOrder.Language.xorTwoConstLanguage`,
  `PaperLib.FirstOrder.Language.xorTwoConstSym`,
  `PaperLib.FirstOrder.Language.xorTwoConstAddSym`,
  `PaperLib.FirstOrder.Language.XorTwoConst`,
  `PaperLib.FirstOrder.Language.xorDiagQuotHom`: positive ring-language isomorphism and
  two-constant Boolean exclusive-or sharpness counterexample structures.

## Main results

- `PaperLib.FirstOrder.Language.Substructure.filterCong_eq_biSup_coordAgree`,
  `PaperLib.FirstOrder.Language.filterQuotient_mem_classPu`,
  `PaperLib.FirstOrder.Language.Congruence.bijective_filterPowerConstHom_of_finite`,
  `PaperLib.FirstOrder.Language.Congruence.exists_evalHom_ker_eq_filterCong_of_finite_mem`,
  `PaperLib.FirstOrder.Language.Substructure.ultrapowerQuotient_mem_classS_singleton`: directed
  supremum representation, ultraproduct membership, and finite ultrapower/ultraproduct rigidity.
- `PaperLib.FirstOrder.Language.Congruence.{exists_ultrafilter_filterCong_le,`
  `exists_ultrafilter_filterCong_le_of_isCompletelyMeetIrred}`:
  distributive meet-irreducible ultrafilter separation lemma.
- `PaperLib.FirstOrder.Language.{jonsson_ultraproduct_of_isSubdirectlyIrreducible,`
  `jonsson_ultraproduct_of_forall_isDistribLattice,`
  `HasEDPC.jonsson_ultraproduct_of_isSubdirectlyIrreducible,`
  `mem_classH_classS_classPu_of_isSubdirectlyIrreducible,`
  `mem_classH_classS_of_isSubdirectlyIrreducible_of_finite,`
  `mem_classH_classS_of_isSubdirectlyIrreducible_mem_classHSP_singleton,`
  `IsEquationalVariety.mem_classH_classS_of_isSubdirectlyIrreducible_of_hasEDPC}`
  (with
  `PaperLib.FirstOrder.Language.natCard_le_of_isSubdirectlyIrreducible_mem_classHSP_singleton`):
  Jónsson's Lemma in general ultraproduct, `EDPC`, and finite-generator forms.
- `PaperLib.FirstOrder.Language.exists_substructure_equiv_of_forall_isSimpleStructure`,
  `PaperLib.FirstOrder.Language.nonempty_equiv_of_isSubdirectlyIrreducible_of_substructure_eq_top`,
  `PaperLib.FirstOrder.Language.subsingleton_of_mem_inter_classHSP_of_isEmpty_equiv`: hereditarily
  simple, minimal-substructure, and disjoint minimal-variety corollaries.
- `PaperLib.FirstOrder.Language.isSubdirectlyIrreducible_mem_classHSP_uliftZMod2_iff`,
  `PaperLib.FirstOrder.Language.xorTwoConstB_mem_classH_classP`,
  `PaperLib.FirstOrder.Language.xorTwoConstB_notMem_classH_classS`,
  `PaperLib.FirstOrder.Language.not_isCongruenceDistributiveClass_classHSP_xorTwoConst`,
  `PaperLib.FirstOrder.Language.not_isCongruenceDistributive_xorTwoConst_prod`: positive
  Boolean-ring realization and sharpness counterexample refuting `H(S(K))` containment without
  congruence distributivity.

## References

- B. Jónsson, *Algebras whose congruence lattices are distributive*, Mathematica Scandinavica **21**
  (1967), 110–121, doi:10.7146/math.scand.a-10850.
- P. Köhler and D. Pigozzi, *Varieties with equationally definable principal congruences*, Algebra
  Universalis **11** (1980), 213–219, doi:10.1007/bf02483100.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics
  **78**, Springer, 1981, doi:10.1007/978-1-4613-8130-3.

## Tags

universal algebra, congruence distributivity, Jónsson's lemma, ultraproduct, subdirectly irreducible
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder
open CategoryTheory (Bundled)

/-! ### Quotient Notation, Coordinate-Agreement Congruences, and Filter Congruences -/

namespace Congruence

section HasQuotientBridge

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Algebraic quotient notation `M ⧸ c` for `c : L.Congruence M`, equal to `c.Quotient`. -/
@[instance_reducible]
instance instHasQuotient : HasQuotient M (L.Congruence M) :=
  ⟨_root_.FirstOrder.Language.Congruence.Quotient⟩

/-- Definitional alignment of `M ⧸ c` with `c.Quotient`. -/
theorem hasQuotient_def (c : L.Congruence M) : (M ⧸ c) = c.Quotient := rfl

/-- Canonical `L.Structure` instance on `M ⧸ c`, equal to `c.instStructureQuotient`. -/
@[instance_reducible]
instance instStructureHasQuotient (c : L.Congruence M) : L.Structure (M ⧸ c) :=
  c.instStructureQuotient

end HasQuotientBridge

section CoordAgreeAndFilter

variable {L : Language.{u, v}} {I : Type*} {M : I → Type w} [∀ i, L.Structure (M i)]

/-- Coordinate-agreement congruence on `S : L.Substructure (∀ i, M i)` over `J : Set I`. -/
@[expose] def coordAgree (S : L.Substructure (∀ i, M i)) (J : Set I) : L.Congruence S where
  toSetoid := ⟨fun x y ↦ ∀ i ∈ J, (x : ∀ j, M j) i = (y : ∀ j, M j) i,
    ⟨fun _ _ _ ↦ rfl, fun h i hi ↦ (h i hi).symm, fun h₁ h₂ i hi ↦ (h₁ i hi).trans (h₂ i hi)⟩⟩
  fun_equiv' {_} f {x y} h i hi := by
    change (S.subtype (Structure.funMap f x)) i = (S.subtype (Structure.funMap f y)) i
    rw [S.subtype.map_fun, S.subtype.map_fun, pi_funMap_apply, pi_funMap_apply]
    exact congrArg (Structure.funMap f) (funext fun k ↦ h k i hi)

/-- Definitional unfolding of `Congruence.coordAgree S J`. -/
theorem coordAgree_def (S : L.Substructure (∀ i, M i)) (J : Set I) (x y : S) :
    coordAgree S J x y = (∀ i ∈ J, (x : ∀ j, M j) i = (y : ∀ j, M j) i) := rfl

/-- Membership characterization of `Congruence.coordAgree S J`. -/
@[simp, grind =] theorem coordAgree_rel (S : L.Substructure (∀ i, M i)) (J : Set I) {x y : S} :
    coordAgree S J x y ↔ ∀ i ∈ J, (x : ∀ j, M j) i = (y : ∀ j, M j) i := Iff.rfl

/-- Agreement on `Set.univ` is the equality congruence `⊥`. -/
@[simp] theorem coordAgree_univ (S : L.Substructure (∀ i, M i)) : coordAgree S Set.univ = ⊥ :=
  _root_.FirstOrder.Language.Congruence.ext fun _ _ ↦
    ⟨fun h ↦ _root_.FirstOrder.Language.Congruence.bot_rel.mpr
        (Subtype.ext (funext fun i ↦ h i trivial)),
     fun h _ _ ↦ by rw [_root_.FirstOrder.Language.Congruence.bot_rel.mp h]⟩

/-- Agreement on `∅` is the total congruence `⊤`. -/
@[simp] theorem coordAgree_empty (S : L.Substructure (∀ i, M i)) : coordAgree S ∅ = ⊤ := by
  apply _root_.FirstOrder.Language.Congruence.ext
  simp

/-- Agreement on `J₁ ∪ J₂` equals the meet of the coordinate-agreement congruences. -/
@[simp] theorem coordAgree_union (S : L.Substructure (∀ i, M i)) (J₁ J₂ : Set I) :
    coordAgree S (J₁ ∪ J₂) = coordAgree S J₁ ⊓ coordAgree S J₂ := by
  apply _root_.FirstOrder.Language.Congruence.ext
  simp only [coordAgree_rel, Set.mem_union, or_imp, forall_and,
    _root_.FirstOrder.Language.Congruence.inf_rel, implies_true]

/-- For every subset `J : Set I`, `coordAgree S J` and `coordAgree S Jᶜ` have meet `⊥`. -/
@[simp] theorem coordAgree_compl_inf_self (S : L.Substructure (∀ i, M i)) (J : Set I) :
    coordAgree S J ⊓ coordAgree S Jᶜ = ⊥ := by
  rw [← coordAgree_union, Set.union_compl_self, coordAgree_univ]

/-- Antitonicity of `Congruence.coordAgree S` with respect to subset inclusion `J₁ ⊆ J₂`. -/
theorem coordAgree_anti {S : L.Substructure (∀ i, M i)} {J₁ J₂ : Set I} (h : J₁ ⊆ J₂) :
    coordAgree S J₂ ≤ coordAgree S J₁ := fun _ _ hxy i hi ↦ hxy i (h hi)

/-- Filter congruence on `∀ i, M i` determined by `F : Filter I`. -/
@[expose] def filterCong (M : I → Type w) [∀ i, L.Structure (M i)] (F : Filter I) :
    L.Congruence (∀ i, M i) where
  toSetoid := ⟨fun x y ↦ {i : I | x i = y i} ∈ F,
    ⟨fun _ ↦ Filter.univ_mem' fun _ ↦ rfl, fun h ↦ Filter.mem_of_superset h fun _ hi ↦ hi.symm,
      fun h₁ h₂ ↦ Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨a, b⟩ ↦ a.trans b⟩⟩
  fun_equiv' {_} f {_ _} h := by
    refine Filter.mem_of_superset (Filter.iInter_mem.mpr h) fun i hi ↦ ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hi
    simp only [Set.mem_ofPred_eq, pi_funMap_apply]
    exact congrArg (Structure.funMap f) (funext hi)

/-- Definitional unfolding of `Congruence.filterCong M F`. -/
theorem filterCong_def (M : I → Type w) [∀ i, L.Structure (M i)] (F : Filter I)
    (x y : ∀ i, M i) : filterCong (L := L) M F x y = ({i : I | x i = y i} ∈ F) := rfl

/-- Membership characterization of `Congruence.filterCong M F`. -/
@[simp, grind =] theorem filterCong_rel (M : I → Type w) [∀ i, L.Structure (M i)] (F : Filter I)
    {x y : ∀ i, M i} : filterCong (L := L) M F x y ↔ {i : I | x i = y i} ∈ F := Iff.rfl

/-- `Congruence.filterCong M F` equals the kernel of `ReducedProduct.mk L M F`. -/
theorem filterCong_eq_ker_reducedProductMk (M : I → Type w) [∀ i, L.Structure (M i)]
    (F : Filter I) :
    filterCong (L := L) M F = _root_.FirstOrder.Language.Congruence.ker (ReducedProduct.mk L M F) :=
  _root_.FirstOrder.Language.Congruence.ext fun _ _ ↦ ReducedProduct.mk_eq_mk_iff.symm

/-- Canonical `L`-isomorphism between `(∀ i, M i) ⧸ Congruence.filterCong M F` and `F.Product M`
over an algebraic language `L`. -/
@[expose] noncomputable def filterQuotientEquivReducedProduct [L.IsAlgebraic] (M : I → Type w)
    [∀ i, L.Structure (M i)] (F : Filter I) :
    ((∀ i, M i) ⧸ filterCong (L := L) M F) ≃[L] F.Product M :=
  let φ := ReducedProduct.mk L M F
  let hle : filterCong (L := L) M F ≤ _root_.FirstOrder.Language.Congruence.ker φ :=
    (filterCong_eq_ker_reducedProductMk M F).le
  _root_.FirstOrder.Language.Equiv.ofBijective ((filterCong (L := L) M F).lift φ hle)
    ⟨(_root_.FirstOrder.Language.Congruence.injective_lift_iff hle).mpr
        (filterCong_eq_ker_reducedProductMk M F),
     (_root_.FirstOrder.Language.Congruence.surjective_lift_iff hle).mpr
        (ReducedProduct.mk_surjective L M F)⟩

/-- `filterQuotientEquivReducedProduct` sends `toQuotient x` to `ReducedProduct.mk L M F x`. -/
@[simp, grind =] theorem filterQuotientEquivReducedProduct_toQuotient [L.IsAlgebraic]
    (M : I → Type w) [∀ i, L.Structure (M i)] (F : Filter I) (x : ∀ i, M i) :
    filterQuotientEquivReducedProduct (L := L) M F ((filterCong (L := L) M F).toQuotient x) =
      ReducedProduct.mk L M F x := rfl

end CoordAgreeAndFilter

end Congruence

namespace Substructure

section FilterCong

variable {L : Language.{u, v}} {I : Type*} {M : I → Type w} [∀ i, L.Structure (M i)]

/-- Restriction of `Congruence.filterCong M F` to `S : L.Substructure (∀ i, M i)`, defined as
`(Congruence.filterCong M F).comap S.subtype.toHom`. -/
@[expose] def filterCong (S : L.Substructure (∀ i, M i)) (F : Filter I) : L.Congruence S :=
  (Congruence.filterCong (L := L) M F).comap S.subtype.toHom

/-- Definitional unfolding of `Substructure.filterCong S F` via `Congruence.comap`. -/
theorem filterCong_def (S : L.Substructure (∀ i, M i)) (F : Filter I) :
    filterCong S F = (Congruence.filterCong (L := L) M F).comap S.subtype.toHom := rfl

/-- Membership characterization of `Substructure.filterCong S F`. -/
@[simp, grind =] theorem filterCong_rel (S : L.Substructure (∀ i, M i)) (F : Filter I) {x y : S} :
    filterCong S F x y ↔ {i : I | (x : ∀ j, M j) i = (y : ∀ j, M j) i} ∈ F := Iff.rfl

/-- For every `J ∈ F`, `Congruence.coordAgree S J` is bounded above by `filterCong S F`. -/
theorem coordAgree_le_filterCong (S : L.Substructure (∀ i, M i)) {F : Filter I} {J : Set I}
    (hJ : J ∈ F) : Congruence.coordAgree S J ≤ filterCong S F :=
  fun _ _ hxy ↦ Filter.mem_of_superset hJ hxy

/-- **Directed Supremum Representation of Substructure Filter Congruences**:
`Substructure.filterCong S F = ⨆ J ∈ F, Congruence.coordAgree S J`. -/
theorem filterCong_eq_biSup_coordAgree (S : L.Substructure (∀ i, M i)) (F : Filter I) :
    filterCong S F = ⨆ J ∈ F, Congruence.coordAgree S J := by
  refine le_antisymm ?_ (iSup₂_le fun _ hJ ↦ coordAgree_le_filterCong S hJ)
  let D : Set (L.Congruence S) := (Congruence.coordAgree S) '' {J : Set I | J ∈ F}
  have hDne : D.Nonempty := ⟨Congruence.coordAgree S Set.univ, Set.univ, Filter.univ_mem, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨J₁, hJ₁, rfl⟩ _ ⟨J₂, hJ₂, rfl⟩
    exact ⟨Congruence.coordAgree S (J₁ ∩ J₂), ⟨J₁ ∩ J₂, Filter.inter_mem hJ₁ hJ₂, rfl⟩,
      Congruence.coordAgree_anti Set.inter_subset_left,
      Congruence.coordAgree_anti Set.inter_subset_right⟩
  have hsSup : sSup D = ⨆ J ∈ F, Congruence.coordAgree S J := sSup_image
  rw [← hsSup]
  exact fun x y hxy ↦ (_root_.FirstOrder.Language.Congruence.mem_sSup_of_directedOn hDne hDdir).mpr
    ⟨_, ⟨{i : I | (x : ∀ j, M j) i = (y : ∀ j, M j) i}, hxy, rfl⟩, fun _ hi ↦ hi⟩

/-- Kernel identity for `(Congruence.filterCong M F).quotMk.comp S.subtype.toHom`. -/
theorem filterCong_eq_ker_quotMk_comp (S : L.Substructure (∀ i, M i)) (F : Filter I) :
    filterCong S F =
      _root_.FirstOrder.Language.Congruence.ker
        ((Congruence.filterCong (L := L) M F).quotMk.comp S.subtype.toHom) :=
  _root_.FirstOrder.Language.Congruence.ext fun _ _ ↦
    (_root_.FirstOrder.Language.Congruence.quotMk_eq_iff
      (c := Congruence.filterCong (L := L) M F)).symm

/-- Canonical `L`-embedding
`(S ⧸ Substructure.filterCong S F) ↪[L] ((∀ i, M i) ⧸ Congruence.filterCong M F)`
over an algebraic language `L`. -/
@[expose] def filterQuotientEmbedding [L.IsAlgebraic] (S : L.Substructure (∀ i, M i))
    (F : Filter I) :
    (S ⧸ filterCong S F) ↪[L] ((∀ i, M i) ⧸ Congruence.filterCong (L := L) M F) :=
  let φ := (Congruence.filterCong (L := L) M F).quotMk.comp S.subtype.toHom
  let hEq := filterCong_eq_ker_quotMk_comp S F
  _root_.FirstOrder.Language.Embedding.ofInjective (f := (filterCong S F).lift φ hEq.le)
    ((_root_.FirstOrder.Language.Congruence.injective_lift_iff hEq.le).mpr hEq)

/-- Definitional unfolding of `Substructure.filterQuotientEmbedding`. -/
theorem filterQuotientEmbedding_def [L.IsAlgebraic] (S : L.Substructure (∀ i, M i))
    (F : Filter I) : filterQuotientEmbedding S F =
      _root_.FirstOrder.Language.Embedding.ofInjective
        (f := (filterCong S F).lift
          ((Congruence.filterCong (L := L) M F).quotMk.comp S.subtype.toHom)
          (filterCong_eq_ker_quotMk_comp S F).le)
        ((_root_.FirstOrder.Language.Congruence.injective_lift_iff
            (filterCong_eq_ker_quotMk_comp S F).le).mpr
          (filterCong_eq_ker_quotMk_comp S F)) := rfl

/-- Evaluating `Substructure.filterQuotientEmbedding S F` on `toQuotient s` gives `toQuotient s`. -/
@[simp, grind =] theorem filterQuotientEmbedding_toQuotient [L.IsAlgebraic]
    (S : L.Substructure (∀ i, M i)) (F : Filter I) (s : S) :
    filterQuotientEmbedding S F ((filterCong S F).toQuotient s) =
      (Congruence.filterCong (L := L) M F).toQuotient (s : ∀ i, M i) := rfl

end FilterCong

end Substructure

section ClassPu

variable {L : Language.{u, v}}

/-- Over an algebraic language, `(∀ i, M i) ⧸ Congruence.filterCong M U` lies in `classPu K`. -/
theorem filterQuotient_mem_classPu [L.IsAlgebraic] {K : Set (Bundled.{w} L.Structure)}
    {I : Type w} {M : I → Bundled.{w} L.Structure} (U : Ultrafilter I) (hM : ∀ i, M i ∈ K) :
    Bundled.of (c := L.Structure)
        ((∀ i, M i) ⧸ Congruence.filterCong (L := L) (fun i ↦ (M i : Type w)) (U : Filter I)) ∈
      classPu K :=
  ⟨I, U, M, hM,
    ⟨Congruence.filterQuotientEquivReducedProduct (fun i ↦ (M i : Type w)) (U : Filter I)⟩⟩

end ClassPu

/-! ### Ultrapower Rigidity of Finite Structures -/

namespace Congruence

section FilterPowerConst

variable {L : Language.{u, v}}

/-- Constant-tuple `L`-homomorphism `A →[L] ((I → A) ⧸ filterCong (fun _ : I ↦ A) F)`. -/
@[expose] def filterPowerConstHom {I : Type*} [Nonempty I] (A : Type w) [L.Structure A]
    (F : Filter I) : A →[L] ((I → A) ⧸ filterCong (L := L) (fun _ : I ↦ A) F) :=
  (filterCong (L := L) (fun _ : I ↦ A) F).quotMk.comp
    (_root_.FirstOrder.Language.Embedding.piDiag L I A).toHom

/-- Definitional unfolding of `Congruence.filterPowerConstHom`. -/
theorem filterPowerConstHom_def {I : Type*} [Nonempty I] (A : Type w) [L.Structure A]
    (F : Filter I) : filterPowerConstHom (L := L) A F =
      (filterCong (L := L) (fun _ : I ↦ A) F).quotMk.comp
        (_root_.FirstOrder.Language.Embedding.piDiag L I A).toHom := rfl

/-- Evaluating `filterPowerConstHom A F` at `a : A` gives the class of `fun _ ↦ a`. -/
@[simp, grind =] theorem filterPowerConstHom_apply {I : Type*} [Nonempty I] {A : Type w}
    [L.Structure A] (F : Filter I) (a : A) : filterPowerConstHom (L := L) A F a =
      (filterCong (L := L) (fun _ : I ↦ A) F).toQuotient (fun _ ↦ a) := rfl

/-- For finite `A` and `U : Ultrafilter I`, `filterPowerConstHom A ↑U` is bijective. -/
theorem bijective_filterPowerConstHom_of_finite {I : Type*} {A : Type w} [L.Structure A]
    [Finite A] (U : Ultrafilter I) :
    let _ : Nonempty I := Filter.nonempty_of_neBot (f := (U : Filter I))
    Function.Bijective (filterPowerConstHom (L := L) A (U : Filter I)) := by
  have : Nonempty I := Filter.nonempty_of_neBot (f := (U : Filter I))
  refine ⟨fun a₁ a₂ h ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨_, hi⟩ := Filter.nonempty_of_mem
      ((filterCong_rel (L := L) (fun _ : I ↦ A) (U : Filter I)).mp
        (_root_.FirstOrder.Language.Congruence.toQuotient_eq_iff.mp h))
    exact hi
  · induction q using _root_.FirstOrder.Language.Congruence.induction_on with | h x =>
    have hall : ∀ᶠ i in (U : Filter I), ∃ a : A, x i = a :=
      Filter.Eventually.of_forall fun i ↦ ⟨x i, rfl⟩
    obtain ⟨a, ha⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hall
    exact ⟨a, _root_.FirstOrder.Language.Congruence.toQuotient_eq_iff.mpr
      (Filter.mem_of_superset ha fun _ hi ↦ hi.symm)⟩

/-- Canonical `L`-isomorphism induced by equality of bundled `L`-structures `X = Y`. -/
@[expose] def equivOfBundledEq {X Y : Bundled.{w} L.Structure} (h : X = Y) : X ≃[L] Y := by
  rcases X with ⟨TX, _⟩; cases h; exact _root_.FirstOrder.Language.Equiv.refl L TX

end FilterPowerConst

section FiniteUltrapower

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- **Ultrapower Rigidity of Finite Structures**: over an algebraic language `L`, for any finite
`L`-structure `A` (including empty `A`) and ultrafilter `U : Ultrafilter I`,
`(I → A) ⧸ Congruence.filterCong (fun _ : I ↦ A) ↑U` is canonically `L`-isomorphic to `A`. -/
@[expose] noncomputable def ultrapowerEquivOfFinite {I : Type*} {A : Type w} [L.Structure A]
    (U : Ultrafilter I) [Finite A] :
    ((I → A) ⧸ filterCong (L := L) (fun _ : I ↦ A) (U : Filter I)) ≃[L] A :=
  let _ : Nonempty I := Filter.nonempty_of_neBot (f := (U : Filter I))
  (_root_.FirstOrder.Language.Equiv.ofBijective (filterPowerConstHom (L := L) A (U : Filter I))
    (bijective_filterPowerConstHom_of_finite (L := L) U)).symm

/-- Definitional unfolding of `Congruence.ultrapowerEquivOfFinite`. -/
theorem ultrapowerEquivOfFinite_def {I : Type*} {A : Type w} [L.Structure A]
    (U : Ultrafilter I) [Finite A] : ultrapowerEquivOfFinite (L := L) (A := A) U =
      let _ : Nonempty I := Filter.nonempty_of_neBot (f := (U : Filter I))
      (_root_.FirstOrder.Language.Equiv.ofBijective (filterPowerConstHom (L := L) A (U : Filter I))
        (bijective_filterPowerConstHom_of_finite (L := L) U)).symm := rfl

/-- The inverse of `ultrapowerEquivOfFinite U` maps `a : A` to `toQuotient (fun _ ↦ a)`. -/
@[simp, grind =] theorem ultrapowerEquivOfFinite_symm_apply {I : Type*} {A : Type w}
    [L.Structure A] (U : Ultrafilter I) [Finite A] (a : A) :
    (ultrapowerEquivOfFinite (L := L) U).symm a =
      (filterCong (L := L) (fun _ : I ↦ A) (U : Filter I)).toQuotient (fun _ ↦ a) := rfl

/-- `ultrapowerEquivOfFinite U` sends the equivalence class of `fun _ ↦ a` to `a`. -/
@[simp] theorem ultrapowerEquivOfFinite_toQuotient_const {I : Type*} {A : Type w} [L.Structure A]
    (U : Ultrafilter I) [Finite A] (a : A) : ultrapowerEquivOfFinite (L := L) U
      ((filterCong (L := L) (fun _ : I ↦ A) (U : Filter I)).toQuotient (fun _ ↦ a)) = a :=
  (ultrapowerEquivOfFinite (L := L) U).apply_symm_apply a

/-- `ultrapowerEquivOfFinite U` maps `toQuotient x` to `a` iff `{i : I | x i = a} ∈ U`. -/
theorem ultrapowerEquivOfFinite_toQuotient_eq_iff {I : Type*} {A : Type w} [L.Structure A]
    (U : Ultrafilter I) [Finite A] (x : I → A) (a : A) :
    ultrapowerEquivOfFinite (L := L) U
      ((filterCong (L := L) (fun _ : I ↦ A) (U : Filter I)).toQuotient x) = a ↔
      {i : I | x i = a} ∈ U := by
  let c := filterCong (L := L) (fun _ : I ↦ A) (U : Filter I)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq : c.toQuotient x = c.toQuotient (fun _ ↦ a) := by
      rw [← ultrapowerEquivOfFinite_symm_apply U a]
      exact (ultrapowerEquivOfFinite (L := L) U).injective
        (h.trans ((ultrapowerEquivOfFinite (L := L) U).apply_symm_apply a).symm)
    exact (filterCong_rel (L := L) (fun _ : I ↦ A) (U : Filter I)).mp
      (_root_.FirstOrder.Language.Congruence.toQuotient_eq_iff.mp hq)
  · rw [_root_.FirstOrder.Language.Congruence.toQuotient_eq_iff.mpr h,
      ultrapowerEquivOfFinite_toQuotient_const]

/-- Existence of `(∀ i, M i) →[L] C` with kernel `filterCong M ↑U` when `{i | M i = C} ∈ U`. -/
theorem exists_evalHom_ker_eq_filterCong_of_finite_mem {I : Type*}
    (M : I → Bundled.{w} L.Structure) (U : Ultrafilter I) (C : Bundled.{w} L.Structure)
    [Finite C] (hC : {i : I | M i = C} ∈ U) :
    ∃ ψ : (∀ i, M i) →[L] C,
      filterCong (L := L) (fun i ↦ (M i : Type w)) (U : Filter I) =
        _root_.FirstOrder.Language.Congruence.ker ψ := by
  -- Step 1: Select and prove uniqueness of the `U`-almost-everywhere value in `C`.
  have hex : ∀ x : ∀ i, M i, ∃ c : C,
      {i : I | ∃ h : M i = C, equivOfBundledEq (L := L) h (x i) = c} ∈ (U : Filter I) := fun x ↦ by
    have hall : ∀ᶠ i in (U : Filter I),
        ∃ c : C, ∃ h : M i = C, equivOfBundledEq (L := L) h (x i) = c :=
      Filter.mem_of_superset hC fun i (hi : M i = C) ↦
        ⟨equivOfBundledEq (L := L) hi (x i), hi, rfl⟩
    exact (Ultrafilter.eventually_exists_iff (f := U)).mp hall
  have huniq : ∀ {x : ∀ i, M i} {c₁ c₂ : C},
      {i : I | ∃ h : M i = C, equivOfBundledEq (L := L) h (x i) = c₁} ∈ (U : Filter I) →
      {i : I | ∃ h : M i = C, equivOfBundledEq (L := L) h (x i) = c₂} ∈ (U : Filter I) →
      c₁ = c₂ := fun h₁ h₂ ↦ by
    obtain ⟨_, ⟨_, rfl⟩, ⟨_, hc₂⟩⟩ := Filter.nonempty_of_mem (Filter.inter_mem h₁ h₂); exact hc₂
  -- Step 2: Assemble the evaluation homomorphism `evalHom : (∀ i, M i) →[L] C`.
  let evalHom : (∀ i, M i) →[L] C :=
    { toFun := fun x ↦ (hex x).choose
      map_fun' := fun {n} f xs ↦ by
        have hxs : {i : I | ∀ k : Fin n,
            ∃ h : M i = C, equivOfBundledEq (L := L) h (xs k i) = (hex (xs k)).choose} ∈
            (U : Filter I) := by
          simpa only [Set.iInter_ofPred] using
            Filter.iInter_mem.mpr fun k ↦ (hex (xs k)).choose_spec
        change (hex (Structure.funMap f xs)).choose =
          Structure.funMap f (fun k ↦ (hex (xs k)).choose)
        refine huniq (hex (Structure.funMap f xs)).choose_spec
          (Filter.mem_of_superset (Filter.inter_mem hC hxs) fun i ⟨hi, hki⟩ ↦ ⟨hi, ?_⟩)
        rw [pi_funMap_apply, (equivOfBundledEq (L := L) hi).map_fun]
        exact congrArg (Structure.funMap f) (funext fun k ↦ (hki k).choose_spec)
      map_rel' := fun {_} r ↦ isEmptyElim r }
  -- Step 3: Identify `filterCong M ↑U` with `ker evalHom`.
  refine ⟨evalHom, _root_.FirstOrder.Language.Congruence.ext fun x y ↦ ⟨fun hxy ↦ huniq
    (Filter.mem_of_superset (Filter.inter_mem hxy (hex x).choose_spec)
      fun i ⟨heq, hi, hxi⟩ ↦ ⟨hi, heq ▸ hxi⟩) (hex y).choose_spec, fun hEq ↦ ?_⟩⟩
  change (hex x).choose = (hex y).choose at hEq
  have hy_spec : {i : I | ∃ h : M i = C, equivOfBundledEq (L := L) h (y i) = (hex x).choose} ∈
      (U : Filter I) := hEq ▸ (hex y).choose_spec
  exact Filter.mem_of_superset (Filter.inter_mem (hex x).choose_spec hy_spec)
    fun _ ⟨⟨hi, hxi⟩, ⟨_, hyi⟩⟩ ↦ (equivOfBundledEq (L := L) hi).injective (hxi.trans hyi.symm)

/-- If `{i : I | M i = C} ∈ U` for finite `C`, `(∀ i, M i) ⧸ Congruence.filterCong M ↑U` embeds
into `C`. -/
@[expose] noncomputable def ultraproductEmbeddingOfFiniteMem {I : Type*}
    (M : I → Bundled.{w} L.Structure) (U : Ultrafilter I) (C : Bundled.{w} L.Structure)
    [Finite C] (hC : {i : I | M i = C} ∈ U) :
    ((∀ i, M i) ⧸ filterCong (L := L) (fun i ↦ (M i : Type w)) (U : Filter I)) ↪[L] C :=
  let h := exists_evalHom_ker_eq_filterCong_of_finite_mem (L := L) M U C hC
  _root_.FirstOrder.Language.Embedding.ofInjective
    (f := (filterCong (L := L) _ (U : Filter I)).lift h.choose h.choose_spec.le)
    ((_root_.FirstOrder.Language.Congruence.injective_lift_iff h.choose_spec.le).mpr h.choose_spec)

end FiniteUltrapower

end Congruence

namespace Substructure

section FiniteUltrapowerSubstructure

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- Canonical `L`-embedding `(S ⧸ Substructure.filterCong S ↑U) ↪[L] A` for finite `A`. -/
@[expose] noncomputable def ultrapowerQuotientEmbedding {I : Type*} {A : Type w} [L.Structure A]
    [Finite A] (S : L.Substructure (I → A)) (U : Ultrafilter I) :
    (S ⧸ filterCong S (U : Filter I)) ↪[L] A :=
  (Congruence.ultrapowerEquivOfFinite (L := L) U).toEmbedding.comp
    (filterQuotientEmbedding S (U : Filter I))

/-- Definitional unfolding of `Substructure.ultrapowerQuotientEmbedding`. -/
theorem ultrapowerQuotientEmbedding_def {I : Type*} {A : Type w} [L.Structure A] [Finite A]
    (S : L.Substructure (I → A)) (U : Ultrafilter I) : ultrapowerQuotientEmbedding S U =
      (Congruence.ultrapowerEquivOfFinite (L := L) U).toEmbedding.comp
        (filterQuotientEmbedding S (U : Filter I)) := rfl

/-- `Substructure.ultrapowerQuotientEmbedding S U` maps `toQuotient s` to `a` iff
`{i | s i = a} ∈ U`. -/
theorem ultrapowerQuotientEmbedding_toQuotient_eq_iff {I : Type*} {A : Type w} [L.Structure A]
    [Finite A] (S : L.Substructure (I → A)) (U : Ultrafilter I) (s : S) (a : A) :
    ultrapowerQuotientEmbedding S U ((filterCong S (U : Filter I)).toQuotient s) = a ↔
      {i : I | (s : I → A) i = a} ∈ U :=
  Congruence.ultrapowerEquivOfFinite_toQuotient_eq_iff U (s : I → A) a

/-- For finite `A : Type w`, `I : Type w`, `U : Ultrafilter I`, and `S : L.Substructure (I → A)`,
`Bundled.of (S ⧸ Substructure.filterCong S ↑U) ∈ classS {Bundled.of A}`. -/
theorem ultrapowerQuotient_mem_classS_singleton {I A : Type w} [L.Structure A] [Finite A]
    (S : L.Substructure (I → A)) (U : Ultrafilter I) :
    Bundled.of (c := L.Structure) (S ⧸ filterCong S (U : Filter I)) ∈
      classS {Bundled.of (c := L.Structure) A} :=
  mem_classS_of_embedding (Set.mem_singleton _) (ultrapowerQuotientEmbedding S U)

end FiniteUltrapowerSubstructure

end Substructure

/-! ### Jónsson's Lemma and Finite-Generator Corollaries -/

namespace Congruence

section JonssonSeparation

variable {L : Language.{u, v}} {I : Type*} {M : I → Type w} [∀ i, L.Structure (M i)]

private lemma inf_le_iff_of_infIrred_isDistribLattice {α : Type*} [Lattice α]
    [IsDistribLattice α] {θ : α} (hθ : InfIrred θ) {a b : α} : a ⊓ b ≤ θ ↔ a ≤ θ ∨ b ≤ θ := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (inf_le_left.trans) (inf_le_right.trans)⟩
  have hmeet : (θ ⊔ a) ⊓ (θ ⊔ b) = θ :=
    le_antisymm ((IsDistribLattice.le_sup_inf θ a b).trans (sup_le le_rfl hab))
      (le_inf le_sup_left le_sup_left)
  exact (hθ.2 hmeet).imp (fun ha ↦ le_sup_right.trans ha.le) (fun hb ↦ le_sup_right.trans hb.le)

/-- Jónsson separation filter `{J : Set I | ¬ Congruence.coordAgree S Jᶜ ≤ θ}` for `InfIrred θ`. -/
@[expose] def jonssonFilter (S : L.Substructure (∀ i, M i)) [IsDistribLattice (L.Congruence S)]
    {θ : L.Congruence S} (hθ : InfIrred θ) : Filter I where
  sets := {J : Set I | ¬ coordAgree S Jᶜ ≤ θ}
  univ_sets := by
    simp only [Set.mem_ofPred_eq, Set.compl_univ, coordAgree_empty, top_le_iff]; exact hθ.ne_top
  sets_of_superset {_ _} hJ₁ hsub hle :=
    hJ₁ ((coordAgree_anti (Set.compl_subset_compl.mpr hsub)).trans hle)
  inter_sets {_ _} hJ₁ hJ₂ hle := by
    rw [Set.compl_inter, coordAgree_union] at hle
    exact (inf_le_iff_of_infIrred_isDistribLattice hθ |>.mp hle).elim hJ₁ hJ₂

/-- Definitional unfolding of `Congruence.jonssonFilter`. -/
theorem jonssonFilter_def (S : L.Substructure (∀ i, M i)) [IsDistribLattice (L.Congruence S)]
    {θ : L.Congruence S} (hθ : InfIrred θ) :
    (jonssonFilter S hθ).sets = {J : Set I | ¬ coordAgree S Jᶜ ≤ θ} := rfl

/-- Membership characterization of `Congruence.jonssonFilter`. -/
@[simp, grind =] theorem mem_jonssonFilter_iff (S : L.Substructure (∀ i, M i))
    [IsDistribLattice (L.Congruence S)] {θ : L.Congruence S} (hθ : InfIrred θ) {J : Set I} :
    J ∈ jonssonFilter S hθ ↔ ¬ coordAgree S Jᶜ ≤ θ := Iff.rfl

/-- `Congruence.jonssonFilter S hθ` is a proper (`Filter.NeBot`) filter on `I`. -/
instance jonssonFilter_neBot (S : L.Substructure (∀ i, M i)) [IsDistribLattice (L.Congruence S)]
    {θ : L.Congruence S} (hθ : InfIrred θ) : (jonssonFilter S hθ).NeBot :=
  Filter.neBot_iff.mpr fun hbot ↦ by
    have hempty : (∅ : Set I) ∈ jonssonFilter S hθ := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_jonssonFilter_iff, Set.compl_empty, coordAgree_univ] at hempty; exact hempty bot_le

/-- Any ultrafilter `U` with `↑U ≤ jonssonFilter S hθ` satisfies `coordAgree S J ≤ θ` (`J ∈ U`). -/
theorem coordAgree_le_of_le_jonssonFilter {S : L.Substructure (∀ i, M i)}
    [IsDistribLattice (L.Congruence S)] {θ : L.Congruence S} {hθ : InfIrred θ}
    {U : Ultrafilter I} (hU : (U : Filter I) ≤ jonssonFilter S hθ) {J : Set I} (hJ : J ∈ U) :
    coordAgree S J ≤ θ := by
  by_contra hnot
  have hJc_mem : Jᶜ ∈ jonssonFilter S hθ := by rw [mem_jonssonFilter_iff, compl_compl]; exact hnot
  exact (Ultrafilter.compl_mem_iff_notMem.mp (hU hJc_mem)) hJ

/-- Any ultrafilter `U` refining `jonssonFilter S hθ` satisfies `Substructure.filterCong S ↑U ≤ θ`.
-/
theorem filterCong_le_of_le_jonssonFilter {S : L.Substructure (∀ i, M i)}
    [IsDistribLattice (L.Congruence S)] {θ : L.Congruence S} {hθ : InfIrred θ}
    {U : Ultrafilter I} (hU : (U : Filter I) ≤ jonssonFilter S hθ) :
    Substructure.filterCong S (U : Filter I) ≤ θ := by
  rw [Substructure.filterCong_eq_biSup_coordAgree S]
  exact iSup₂_le fun _ hJ ↦ coordAgree_le_of_le_jonssonFilter hU hJ

/-- **Distributive Meet-Irreducible Ultrafilter Separation Lemma**. -/
theorem exists_ultrafilter_filterCong_le (S : L.Substructure (∀ i, M i))
    [IsDistribLattice (L.Congruence S)] {θ : L.Congruence S} (hθ : InfIrred θ) :
    ∃ U : Ultrafilter I,
      (∀ J ∈ U, coordAgree S J ≤ θ) ∧ Substructure.filterCong S (U : Filter I) ≤ θ :=
  let ⟨U, hU⟩ := Ultrafilter.exists_le (jonssonFilter S hθ)
  ⟨U, fun _ hJ ↦ coordAgree_le_of_le_jonssonFilter hU hJ, filterCong_le_of_le_jonssonFilter hU⟩

/-- Specialization under `IsCongruenceDistributive L S` and `IsCompletelyMeetIrred θ`. -/
theorem exists_ultrafilter_filterCong_le_of_isCompletelyMeetIrred
    {S : L.Substructure (∀ i, M i)} (hdist : IsCongruenceDistributive L S)
    {θ : L.Congruence S} (hθ : IsCompletelyMeetIrred θ) :
    ∃ U : Ultrafilter I,
      (∀ J ∈ U, coordAgree S J ≤ θ) ∧ Substructure.filterCong S (U : Filter I) ≤ θ := by
  have : IsDistribLattice (L.Congruence S) := isCongruenceDistributive_iff.mp hdist
  exact exists_ultrafilter_filterCong_le S hθ.infIrred

end JonssonSeparation

end Congruence

section JonssonLemma

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- **General Jónsson's Lemma (1967)**: over an algebraic language `L`, if `classHSP K` is
congruence-distributive and `B ∈ classHSP K` is subdirectly irreducible, then there exist
`I : Type w`, `M : I → Bundled.{w} L.Structure` in `K`, `U : Ultrafilter I`,
`S : L.Substructure (∀ i, M i)`, and a surjective
`φ : (S ⧸ Substructure.filterCong S ↑U) →[L] B`. -/
theorem jonsson_ultraproduct_of_isSubdirectlyIrreducible {K : Set (Bundled.{w} L.Structure)}
    (hCD : IsCongruenceDistributiveClass (classHSP K)) {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP K) (hSI : IsSubdirectlyIrreducible L B) :
    ∃ (I : Type w) (M : I → Bundled.{w} L.Structure), (∀ i, M i ∈ K) ∧
      ∃ (U : Ultrafilter I) (S : L.Substructure (∀ i, M i))
        (φ : (S ⧸ Substructure.filterCong S (U : Filter I)) →[L] B),
        Function.Surjective φ := by
  -- Step 1: Realize `B` as a surjective image of a substructure `S ≤ ∀ i, M i`.
  obtain ⟨C, hCS, g, hg⟩ := mem_classH_iff.mp (mem_classHSP_iff.mp hB)
  obtain ⟨P, hPK, ⟨eC⟩⟩ := mem_classS_iff.mp hCS
  obtain ⟨I, M, hM, ⟨eP⟩⟩ := mem_classP_iff.mp hPK
  let emb : C ↪[L] ∀ i, M i := eP.toEmbedding.comp eC
  let S : L.Substructure (∀ i, M i) := emb.toHom.range
  let f : S →[L] B := g.comp emb.equivRange.symm.toHom
  have hf : Function.Surjective f := hg.comp emb.equivRange.symm.surjective
  -- Step 2: Apply distributive ultrafilter separation to `ker f` and factor `f` through `U`.
  have hS_mem : Bundled.of (c := L.Structure) S ∈ classHSP K :=
    subset_classH _ (mem_classS_of_embedding (pi_mem_classP hM) S.subtype)
  have hker_irred : IsCompletelyMeetIrred (_root_.FirstOrder.Language.Congruence.ker f) :=
    _root_.FirstOrder.Language.Congruence.isSubdirectlyIrreducible_quotient_iff.mp
      ((_root_.FirstOrder.Language.Congruence.quotientKerEquivOfSurjective f
        hf).isSubdirectlyIrreducible_iff.mpr hSI)
  obtain ⟨U, _, hle⟩ := Congruence.exists_ultrafilter_filterCong_le_of_isCompletelyMeetIrred
    (hCD (Bundled.of (c := L.Structure) S) hS_mem) hker_irred
  exact ⟨I, M, hM, U, S, (Substructure.filterCong S (U : Filter I)).lift f hle,
    (_root_.FirstOrder.Language.Congruence.surjective_lift_iff hle).mpr hf⟩

/-- Specialization of `jonsson_ultraproduct_of_isSubdirectlyIrreducible` under pointwise
`IsDistribLattice`. -/
theorem jonsson_ultraproduct_of_forall_isDistribLattice {K : Set (Bundled.{w} L.Structure)}
    (hCD : ∀ C ∈ classHSP K, IsDistribLattice (L.Congruence C)) {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP K) (hSI : IsSubdirectlyIrreducible L B) :
    ∃ (I : Type w) (M : I → Bundled.{w} L.Structure), (∀ i, M i ∈ K) ∧
      ∃ (U : Ultrafilter I) (S : L.Substructure (∀ i, M i))
        (φ : (S ⧸ Substructure.filterCong S (U : Filter I)) →[L] B),
        Function.Surjective φ :=
  jonsson_ultraproduct_of_isSubdirectlyIrreducible
    (isCongruenceDistributiveClass_iff.mpr fun C hC ↦ isCongruenceDistributive_iff.mpr (hCD C hC))
    hB hSI

/-- Specialization of `jonsson_ultraproduct_of_isSubdirectlyIrreducible` under
`HasEDPC (classHSP K)`. -/
theorem HasEDPC.jonsson_ultraproduct_of_isSubdirectlyIrreducible
    {K : Set (Bundled.{w} L.Structure)} (hEDPC : HasEDPC (classHSP K)) {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP K) (hSI : IsSubdirectlyIrreducible L B) :
    ∃ (I : Type w) (M : I → Bundled.{w} L.Structure), (∀ i, M i ∈ K) ∧
      ∃ (U : Ultrafilter I) (S : L.Substructure (∀ i, M i))
        (φ : (S ⧸ Substructure.filterCong S (U : Filter I)) →[L] B),
        Function.Surjective φ :=
  jonsson_ultraproduct_of_forall_isDistribLattice
    (fun _ hC ↦ hEDPC.isDistribLattice_congruence_of_mem_classHSP hC) hB hSI

/-- **Jónsson's Lemma (`HSP_U` Form)**: every subdirectly irreducible `B ∈ classHSP K` in a
congruence-distributive variety belongs to `classH (classS (classPu K))`. -/
theorem mem_classH_classS_classPu_of_isSubdirectlyIrreducible {K : Set (Bundled.{w} L.Structure)}
    (hCD : IsCongruenceDistributiveClass (classHSP K)) {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP K) (hSI : IsSubdirectlyIrreducible L B) :
    Bundled.of (c := L.Structure) B ∈ classH (classS (classPu K)) := by
  obtain ⟨I, M, hM, U, S, φ, hφ⟩ := jonsson_ultraproduct_of_isSubdirectlyIrreducible hCD hB hSI
  exact ⟨Bundled.of (c := L.Structure) (S ⧸ Substructure.filterCong S (U : Filter I)),
    mem_classS_of_embedding (filterQuotient_mem_classPu U hM)
      (Substructure.filterQuotientEmbedding S (U : Filter I)), φ, hφ⟩

/-- **Finite-Class Jónsson's Lemma**: if `K` is a finite set of finite `L`-structures and
`classHSP K` is congruence-distributive, every subdirectly irreducible `B ∈ classHSP K` lies in
`classH (classS K)`. -/
theorem mem_classH_classS_of_isSubdirectlyIrreducible_of_finite {K : Set (Bundled.{w} L.Structure)}
    (hK_fin : K.Finite) (hfin : ∀ C ∈ K, Finite C)
    (hCD : IsCongruenceDistributiveClass (classHSP K)) {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP K) (hSI : IsSubdirectlyIrreducible L B) :
    Bundled.of (c := L.Structure) B ∈ classH (classS K) := by
  obtain ⟨I, M, hM, U, S, φ, hφ⟩ := jonsson_ultraproduct_of_isSubdirectlyIrreducible hCD hB hSI
  have hcov : (⋃ C ∈ K, {i : I | M i = C}) ∈ U := by
    rw [Set.eq_univ_of_forall fun i ↦ Set.mem_biUnion (hM i) rfl]; exact Filter.univ_mem
  obtain ⟨C₀, hC₀K, hC₀U⟩ := (Ultrafilter.finite_biUnion_mem_iff hK_fin).mp hcov
  have : Finite C₀ := hfin C₀ hC₀K
  let embQ := (Congruence.ultraproductEmbeddingOfFiniteMem (L := L) M U C₀ hC₀U).comp
    (Substructure.filterQuotientEmbedding S (U : Filter I))
  exact ⟨Bundled.of (c := L.Structure) (S ⧸ Substructure.filterCong S (U : Filter I)),
    mem_classS_of_embedding hC₀K embQ, φ, hφ⟩

/-- Equivalence between `Bundled.of B ∈ classH (classS {Bundled.of A})` and existence of
`S : L.Substructure A` and surjective `φ : S →[L] B` (over any first-order language `L`). -/
theorem mem_classH_classS_singleton_iff {L : Language.{u, v}} {A B : Type w}
    [L.Structure A] [L.Structure B] :
    Bundled.of (c := L.Structure) B ∈ classH (classS {Bundled.of (c := L.Structure) A}) ↔
      ∃ (S : L.Substructure A) (φ : S →[L] B), Function.Surjective φ := by
  refine ⟨fun h ↦ ?_, fun ⟨S, φ, hφ⟩ ↦ ⟨Bundled.of (c := L.Structure) S,
    mem_classS_of_embedding (Set.mem_singleton _) S.subtype, φ, hφ⟩⟩
  obtain ⟨D, hDS, g, hg⟩ := mem_classH_iff.mp h; obtain ⟨X, hX, ⟨e⟩⟩ := mem_classS_iff.mp hDS
  let eA : D ↪[L] A :=
    (Congruence.equivOfBundledEq (L := L) (Set.mem_singleton_iff.mp hX)).toEmbedding.comp e
  exact ⟨eA.toHom.range, g.comp eA.equivRange.symm.toHom, hg.comp eA.equivRange.symm.surjective⟩

/-- **Finite-Generator Jónsson's Lemma (`HS({A})` Form)**: for finite `A : Type w` with
congruence-distributive `classHSP {Bundled.of A}`, every subdirectly irreducible
`B ∈ classHSP {Bundled.of A}` lies in `classH (classS {Bundled.of A})`. -/
theorem mem_classH_classS_of_isSubdirectlyIrreducible_mem_classHSP_singleton {A : Type w}
    [L.Structure A] [Finite A]
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) :
    Bundled.of (c := L.Structure) B ∈ classH (classS {Bundled.of (c := L.Structure) A}) :=
  mem_classH_classS_of_isSubdirectlyIrreducible_of_finite (Set.finite_singleton _)
    (fun _ hC ↦ by rw [Set.mem_singleton_iff] at hC; subst hC; change Finite A; infer_instance)
    hCD hB hSI

/-- **Finite-Generator Jónsson's Lemma (Explicit Substructure Form)**. -/
theorem exists_surjective_substructure_of_isSubdirectlyIrreducible_mem_classHSP {A : Type w}
    [L.Structure A] [Finite A]
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) :
    ∃ (S : L.Substructure A) (φ : S →[L] B), Function.Surjective φ :=
  mem_classH_classS_singleton_iff.mp
    (mem_classH_classS_of_isSubdirectlyIrreducible_mem_classHSP_singleton hCD hB hSI)

/-- If an equational variety `V` is congruence-distributive and `K ⊆ V`, then `classHSP K` is
congruence-distributive. -/
theorem IsEquationalVariety.isCongruenceDistributiveClass_classHSP_of_subset
    {L : Language.{u, v}} {V K : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hCD : IsCongruenceDistributiveClass V) (hKV : K ⊆ V) :
    IsCongruenceDistributiveClass (classHSP K) := by
  obtain ⟨_, rfl⟩ := isEquationalVariety_iff.mp hV
  exact fun C hC ↦ hCD C (classHSP_subset_modelsFinEquations hKV hC)

/-- If an equational variety `V` has `HasEDPC V` and `K ⊆ V`, then `classHSP K` is
congruence-distributive. -/
theorem IsEquationalVariety.isCongruenceDistributiveClass_classHSP_of_hasEDPC
    {L : Language.{u, v}} {V K : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hEDPC : HasEDPC V) (hKV : K ⊆ V) : IsCongruenceDistributiveClass (classHSP K) :=
  IsEquationalVariety.isCongruenceDistributiveClass_classHSP_of_subset hV
    (fun _ hM ↦ isCongruenceDistributive_iff.mpr
      (hV.isDistribLattice_congruence_of_hasEDPC hEDPC hM)) hKV

/-- **Finite-Generator Jónsson's Lemma under Ambient `HasEDPC`**. -/
theorem IsEquationalVariety.mem_classH_classS_of_isSubdirectlyIrreducible_of_hasEDPC
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (hEDPC : HasEDPC V)
    {A B : Type w} [L.Structure A] [Finite A] [L.Structure B]
    (hA : Bundled.of (c := L.Structure) A ∈ V)
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) :
    Bundled.of (c := L.Structure) B ∈ classH (classS {Bundled.of (c := L.Structure) A}) :=
  mem_classH_classS_of_isSubdirectlyIrreducible_mem_classHSP_singleton
    (IsEquationalVariety.isCongruenceDistributiveClass_classHSP_of_hasEDPC hV hEDPC
      (Set.singleton_subset_iff.mpr hA))
    hB hSI

/-- Finite cardinality bound `Nat.card B ≤ Nat.card A` for subdirectly irreducible
`B ∈ classHSP {Bundled.of A}`. -/
theorem natCard_le_of_isSubdirectlyIrreducible_mem_classHSP_singleton {A B : Type w}
    [L.Structure A] [Finite A] [L.Structure B]
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) : Finite B ∧ Nat.card B ≤ Nat.card A := by
  obtain ⟨S, φ, hφ⟩ :=
    exists_surjective_substructure_of_isSubdirectlyIrreducible_mem_classHSP hCD hB hSI
  exact ⟨Finite.of_surjective φ hφ, (Nat.card_le_card_of_surjective φ hφ).trans
    (Nat.card_le_card_of_injective S.subtype S.subtype.injective)⟩

/-! ### Simple and Minimal-Substructure Corollaries -/

/-- Over an algebraic language `L`, every surjective `φ : M →[L] N` from simple `M` onto nontrivial
`N` induces `Nonempty (M ≃[L] N)`. -/
theorem IsSimpleStructure.nonempty_equiv_of_surjective {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsSimpleStructure L M) [Nontrivial N]
    {φ : M →[L] N} (hφ : Function.Surjective φ) : Nonempty (M ≃[L] N) :=
  ⟨_root_.FirstOrder.Language.Equiv.ofBijective φ
    (PaperLib.FirstOrder.Language.IsSimpleStructure.bijective_of_surjective hM hφ)⟩

/-- **Hereditarily Simple Finite-Generator Corollary**: if every nontrivial substructure of finite
`A` is simple, every subdirectly irreducible `B ∈ classHSP {Bundled.of A}` is isomorphic to some
nontrivial `S : L.Substructure A`. -/
theorem exists_substructure_equiv_of_forall_isSimpleStructure {A B : Type w} [L.Structure A]
    [Finite A] [L.Structure B]
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    (hsimp : ∀ S : L.Substructure A, Nontrivial S → IsSimpleStructure L S)
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) :
    ∃ S : L.Substructure A, Nontrivial S ∧ Nonempty (S ≃[L] B) := by
  obtain ⟨S, φ, hφ⟩ :=
    exists_surjective_substructure_of_isSubdirectlyIrreducible_mem_classHSP hCD hB hSI
  have : Nontrivial B := hSI.nontrivial
  have hntS : Nontrivial S := Function.Surjective.nontrivial hφ
  exact ⟨S, hntS, IsSimpleStructure.nonempty_equiv_of_surjective (hsimp S hntS) hφ⟩

/-- **Minimal Simple Finite-Generator Corollary (`Nontrivial S → S = ⊤` Form)**. -/
theorem nonempty_equiv_of_isSubdirectlyIrreducible_of_nontrivial_eq_top {A B : Type w}
    [L.Structure A] [Finite A] [L.Structure B]
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    (hA_simp : IsSimpleStructure L A) (hA_min : ∀ S : L.Substructure A, Nontrivial S → S = ⊤)
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) : Nonempty (A ≃[L] B) := by
  obtain ⟨S, φ, hφ⟩ :=
    exists_surjective_substructure_of_isSubdirectlyIrreducible_mem_classHSP hCD hB hSI
  have : Nontrivial B := hSI.nontrivial
  have hSTop : S = ⊤ := hA_min S (Function.Surjective.nontrivial hφ)
  subst hSTop
  exact IsSimpleStructure.nonempty_equiv_of_surjective hA_simp
    (φ := φ.comp _root_.FirstOrder.Language.Substructure.topEquiv.symm.toHom)
    (hφ.comp _root_.FirstOrder.Language.Substructure.topEquiv.symm.surjective)

/-- **Minimal Simple Finite-Generator Corollary (`∀ S, S = ⊤` Form)**. -/
theorem nonempty_equiv_of_isSubdirectlyIrreducible_of_substructure_eq_top {A B : Type w}
    [L.Structure A] [Finite A] [L.Structure B]
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    (hA_simp : IsSimpleStructure L A) (hA_min : ∀ S : L.Substructure A, S = ⊤)
    (hB : Bundled.of (c := L.Structure) B ∈ classHSP {Bundled.of (c := L.Structure) A})
    (hSI : IsSubdirectlyIrreducible L B) : Nonempty (A ≃[L] B) :=
  nonempty_equiv_of_isSubdirectlyIrreducible_of_nontrivial_eq_top hCD hA_simp
    (fun S _ ↦ hA_min S) hB hSI

/-- **Disjoint Minimal Varieties Corollary**: for non-isomorphic finite simple `A₁, A₂` without
proper substructures in congruence-distributive varieties, every
`C ∈ classHSP {Bundled.of A₁} ∩ classHSP {Bundled.of A₂}` is `Subsingleton`. -/
theorem subsingleton_of_mem_inter_classHSP_of_isEmpty_equiv {A₁ A₂ C : Type w}
    [L.Structure A₁] [L.Structure A₂] [Finite A₁] [Finite A₂] [L.Structure C]
    (hCD₁ : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A₁}))
    (hCD₂ : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A₂}))
    (hsimp₁ : IsSimpleStructure L A₁) (hmin₁ : ∀ S : L.Substructure A₁, S = ⊤)
    (hsimp₂ : IsSimpleStructure L A₂) (hmin₂ : ∀ S : L.Substructure A₂, S = ⊤)
    (hne : IsEmpty (A₁ ≃[L] A₂))
    (hC : Bundled.of (c := L.Structure) C ∈
      classHSP {Bundled.of (c := L.Structure) A₁} ∩
        classHSP {Bundled.of (c := L.Structure) A₂}) : Subsingleton C := by
  obtain ⟨ι, c, e, hSI, _, _⟩ := exists_subdirect_representation L C
  have hempty : ι → False := fun i ↦ by
    obtain ⟨e₁⟩ := nonempty_equiv_of_isSubdirectlyIrreducible_of_substructure_eq_top
      hCD₁ hsimp₁ hmin₁ (quotient_mem_classHSP hC.1 (c i)) (hSI i)
    obtain ⟨e₂⟩ := nonempty_equiv_of_isSubdirectlyIrreducible_of_substructure_eq_top
      hCD₂ hsimp₂ hmin₂ (quotient_mem_classHSP hC.2 (c i)) (hSI i)
    exact hne.false (e₂.symm.comp e₁)
  exact ⟨fun _ _ ↦ e.injective (funext fun i ↦ (hempty i).elim)⟩

/-- Ambient congruence-distributive variety specialization of
`subsingleton_of_mem_inter_classHSP_of_isEmpty_equiv`. -/
theorem IsEquationalVariety.subsingleton_of_mem_inter_classHSP_of_isEmpty_equiv
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hCD : IsCongruenceDistributiveClass V) {A₁ A₂ C : Type w}
    [L.Structure A₁] [L.Structure A₂] [Finite A₁] [Finite A₂] [L.Structure C]
    (hA₁ : Bundled.of (c := L.Structure) A₁ ∈ V) (hA₂ : Bundled.of (c := L.Structure) A₂ ∈ V)
    (hsimp₁ : IsSimpleStructure L A₁) (hmin₁ : ∀ S : L.Substructure A₁, S = ⊤)
    (hsimp₂ : IsSimpleStructure L A₂) (hmin₂ : ∀ S : L.Substructure A₂, S = ⊤)
    (hne : IsEmpty (A₁ ≃[L] A₂))
    (hC : Bundled.of (c := L.Structure) C ∈
      classHSP {Bundled.of (c := L.Structure) A₁} ∩
        classHSP {Bundled.of (c := L.Structure) A₂}) : Subsingleton C :=
  PaperLib.FirstOrder.Language.subsingleton_of_mem_inter_classHSP_of_isEmpty_equiv
    (IsEquationalVariety.isCongruenceDistributiveClass_classHSP_of_subset hV hCD
      (Set.singleton_subset_iff.mpr hA₁))
    (IsEquationalVariety.isCongruenceDistributiveClass_classHSP_of_subset hV hCD
      (Set.singleton_subset_iff.mpr hA₂))
    hsimp₁ hmin₁ hsimp₂ hmin₂ hne hC

end JonssonLemma

/-! ### Positive Witness on `ULift.{w} (ZMod 2)` and Sharpness Counterexample -/

section PositiveRingWitness

/-- Local `CompatibleRing` instance on `ZMod 2`. -/
@[instance_reducible] local instance instCompatibleRingZMod2Jonsson :
    Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)

/-- Local `CompatibleRing` instance on `ULift.{w} (ZMod 2)`. -/
@[instance_reducible] local instance instCompatibleRingULiftZMod2 :
    Ring.CompatibleRing (ULift.{w} (ZMod 2)) := Ring.compatibleRingOfRing (ULift.{w} (ZMod 2))

/-- Canonical `Language.ring`-isomorphism `ULift.{w} (ZMod 2) ≃[Language.ring] ZMod 2`. -/
@[expose] def uliftZMod2RingEquiv : ULift.{w} (ZMod 2) ≃[Language.ring] ZMod 2 :=
  ⟨_root_.Equiv.ulift, fun {_} f _ ↦ by cases f <;> rfl, fun {_} r ↦ Empty.elim r⟩

/-- Definitional equality for the underlying equivalence of `uliftZMod2RingEquiv`. -/
theorem uliftZMod2RingEquiv_def : (uliftZMod2RingEquiv.{w}).toEquiv = _root_.Equiv.ulift := rfl

/-- Over `Language.ring`, `ULift.{w} (ZMod 2)` is simple in every carrier universe `w`. -/
theorem uliftZMod2_isSimpleStructure : IsSimpleStructure Language.ring (ULift.{w} (ZMod 2)) :=
  (uliftZMod2RingEquiv.{w}).isSimpleStructure_iff.mpr zmod2_isSimpleStructure

/-- Every `Language.ring`-substructure of `ULift.{w} (ZMod 2)` equals `⊤`. -/
theorem uliftZMod2_substructure_eq_top (S : Language.ring.Substructure (ULift.{w} (ZMod 2))) :
    S = ⊤ := eq_top_iff.mpr fun ⟨x⟩ _ ↦ match x with
  | 0 => S.fun_mem Ring.zeroFunc Fin.elim0 fun i ↦ i.elim0
  | 1 => S.fun_mem Ring.oneFunc Fin.elim0 fun i ↦ i.elim0

/-- `classHSP {Bundled.of (ULift.{w} (ZMod 2))}` over `Language.ring` is congruence-distributive. -/
theorem isCongruenceDistributiveClass_classHSP_uliftZMod2 :
    IsCongruenceDistributiveClass
      (classHSP {Bundled.of (c := Language.ring.Structure) (ULift.{w} (ZMod 2))}) := by
  let maj : Language.ring.Term (Fin 3) :=
    Term.var 0 * Term.var 1 + Term.var 1 * Term.var 2 + Term.var 2 * Term.var 0
  have hseq : IsJonssonTermSeq
      {Bundled.of (c := Language.ring.Structure) (ULift.{w} (ZMod 2))}
      ![Term.var 0, maj, Term.var 2] := by
    intro M hM; rw [Set.mem_singleton_iff] at hM; subst hM
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i ⟨x⟩ ⟨y⟩ ↦ ?_, fun i hi ⟨x⟩ ⟨z⟩ ↦ ?_,
      fun i hi ⟨x⟩ ⟨z⟩ ↦ ?_⟩
    · fin_cases i
      exacts [rfl, ULift.ext ((by decide : ∀ a b : ZMod 2, a * b + b * a + a * a = a) x y), rfl]
    · fin_cases i
      exacts [ULift.ext ((by decide : ∀ a c : ZMod 2, a = a * a + a * c + c * a) x z),
        (Nat.not_even_one hi).elim]
    · fin_cases i
      exacts [(Nat.not_odd_zero hi).elim,
        ULift.ext ((by decide : ∀ a c : ZMod 2, a * c + c * c + c * a = c) x z)]
  exact fun _ hB ↦ (hseq.isJonssonTermSeqOn_of_mem_classHSP hB).isCongruenceDistributive

/-- **Positive Witness for Jónsson's Lemma across Universes**: over `Language.ring`, `B : Type w`
is a subdirectly irreducible member of `classHSP {Bundled.of (ULift.{w} (ZMod 2))}` iff
`Nonempty (ULift.{w} (ZMod 2) ≃[Language.ring] B)`. -/
theorem isSubdirectlyIrreducible_mem_classHSP_uliftZMod2_iff {B : Type w}
    [Language.ring.Structure B] :
    (Bundled.of (c := Language.ring.Structure) B ∈
        classHSP {Bundled.of (c := Language.ring.Structure) (ULift.{w} (ZMod 2))} ∧
      IsSubdirectlyIrreducible Language.ring B) ↔
      Nonempty (ULift.{w} (ZMod 2) ≃[Language.ring] B) :=
  ⟨fun ⟨hB, hSI⟩ ↦ nonempty_equiv_of_isSubdirectlyIrreducible_of_substructure_eq_top
      isCongruenceDistributiveClass_classHSP_uliftZMod2 uliftZMod2_isSimpleStructure
      uliftZMod2_substructure_eq_top hB hSI,
   fun ⟨e⟩ ↦ ⟨mem_classHSP_of_equiv (subset_classHSP _ (Set.mem_singleton _)) e,
      e.isSubdirectlyIrreducible_iff.mp uliftZMod2_isSimpleStructure.isSubdirectlyIrreducible⟩⟩

end PositiveRingWitness

section SharpnessCounterexample

/-- Nullary operation symbols `(0, c₁, c₂)` of `xorTwoConstLanguage`. -/
inductive XorTwoConstNullary : Type
  /-- Zero constant `0`. -/ | zero
  /-- First distinguished constant `c₁`. -/ | c₁
  /-- Second distinguished constant `c₂`. -/ | c₂
  deriving DecidableEq

/-- Algebraic signature `(+, 0, c₁, c₂)` with one binary symbol and three constant symbols. -/
@[expose] def xorTwoConstLanguage : Language.{0, 0} where
  Functions | 0 => XorTwoConstNullary | 2 => PUnit | _ => Empty
  Relations _ := Empty

/-- `xorTwoConstLanguage` is an algebraic first-order language. -/
instance instIsAlgebraicXorTwoConstLanguage : xorTwoConstLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Nullary function symbol of `xorTwoConstLanguage` associated to `k : XorTwoConstNullary`. -/
@[expose] def xorTwoConstSym (k : XorTwoConstNullary) : xorTwoConstLanguage.Functions 0 := k

/-- Binary exclusive-or function symbol `+` of `xorTwoConstLanguage`. -/
@[expose] def xorTwoConstAddSym : xorTwoConstLanguage.Functions 2 := PUnit.unit

/-- Two-element Boolean carrier for `(+, 0, c₁, c₂)` parameterized by `(d₁, d₂)` for `(c₁, c₂)`. -/
@[ext] structure XorTwoConst (d₁ d₂ : Bool) : Type where
  /-- Underlying Boolean value. -/
  toBool : Bool
  deriving DecidableEq

/-- `XorTwoConst d₁ d₂` is a finite two-element carrier. -/
instance instFiniteXorTwoConst (d₁ d₂ : Bool) : Finite (XorTwoConst d₁ d₂) :=
  Finite.of_injective XorTwoConst.toBool fun _ _ h ↦ XorTwoConst.ext h

/-- Canonical `Nontrivial` instance on `XorTwoConst d₁ d₂`. -/
instance instNontrivialXorTwoConst (d₁ d₂ : Bool) : Nontrivial (XorTwoConst d₁ d₂) :=
  ⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg XorTwoConst.toBool h)⟩

/-- Canonical `xorTwoConstLanguage.Structure` on `XorTwoConst d₁ d₂`. -/
instance instStructureXorTwoConst (d₁ d₂ : Bool) :
    xorTwoConstLanguage.Structure (XorTwoConst d₁ d₂) where
  funMap {n} f x := match n, f with
    | 0, .zero => ⟨false⟩ | 0, .c₁ => ⟨d₁⟩ | 0, .c₂ => ⟨d₂⟩
    | 2, PUnit.unit => ⟨(x 0).toBool != (x 1).toBool⟩
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of `+` on `XorTwoConst d₁ d₂` as Boolean exclusive-or. -/
@[simp, grind =] theorem xorTwoConst_funMap_add {d₁ d₂ : Bool}
    (x : Fin 2 → XorTwoConst d₁ d₂) :
    Structure.funMap xorTwoConstAddSym x = ⟨(x 0).toBool != (x 1).toBool⟩ := rfl

/-- Every `XorTwoConst d₁ d₂` is a simple `xorTwoConstLanguage`-structure. -/
theorem xorTwoConst_isSimpleStructure (d₁ d₂ : Bool) :
    IsSimpleStructure xorTwoConstLanguage (XorTwoConst d₁ d₂) := by
  refine ⟨inferInstance, fun θ ↦ ?_⟩
  by_cases h01 : θ ⟨false⟩ ⟨true⟩
  · refine Or.inr (_root_.FirstOrder.Language.Congruence.ext fun ⟨a⟩ ⟨b⟩ ↦
      ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
    cases a <;> cases b; exacts [θ.refl _, h01, θ.symm h01, θ.refl _]
  · refine Or.inl (_root_.FirstOrder.Language.Congruence.ext fun ⟨a⟩ ⟨b⟩ ↦
      ⟨fun hab ↦ ?_, fun hab ↦
        (_root_.FirstOrder.Language.Congruence.bot_rel.mp hab) ▸ θ.refl _⟩)
    cases a <;> cases b
    exacts [_root_.FirstOrder.Language.Congruence.bot_rel.mpr rfl, (h01 hab).elim,
      (h01 (θ.symm hab)).elim, _root_.FirstOrder.Language.Congruence.bot_rel.mpr rfl]

/-- Every `XorTwoConst d₁ d₂` is subdirectly irreducible over `xorTwoConstLanguage`. -/
theorem xorTwoConst_isSubdirectlyIrreducible (d₁ d₂ : Bool) :
    IsSubdirectlyIrreducible xorTwoConstLanguage (XorTwoConst d₁ d₂) :=
  (xorTwoConst_isSimpleStructure d₁ d₂).isSubdirectlyIrreducible

/-- Surjective homomorphism `(XorTwoConst true false × XorTwoConst false true)` onto
`XorTwoConst true true` sending `(x, y) ↦ x ⊕ y`. -/
@[expose] def xorDiagQuotHom :
    (XorTwoConst true false × XorTwoConst false true) →[xorTwoConstLanguage]
      XorTwoConst true true where
  toFun p := ⟨p.1.toBool != p.2.toBool⟩
  map_fun' {n} f x := match n, f with
    | 0, .zero => rfl | 0, .c₁ => rfl | 0, .c₂ => rfl
    | 2, PUnit.unit => XorTwoConst.ext <|
      (by decide : ∀ a₁ b₁ a₂ b₂ : Bool,
        ((a₁ != b₁) != (a₂ != b₂)) = ((a₁ != a₂) != (b₁ != b₂)))
        (x 0).1.toBool (x 1).1.toBool (x 0).2.toBool (x 1).2.toBool
  map_rel' {_} r := Empty.elim r

/-- Definitional unfolding of `xorDiagQuotHom`. -/
theorem xorDiagQuotHom_def (p : XorTwoConst true false × XorTwoConst false true) :
    xorDiagQuotHom p = ⟨p.1.toBool != p.2.toBool⟩ := rfl

/-- Evaluation of `xorDiagQuotHom` on a pair `p`. -/
@[simp, grind =] theorem xorDiagQuotHom_apply
    (p : XorTwoConst true false × XorTwoConst false true) :
    xorDiagQuotHom p = ⟨p.1.toBool != p.2.toBool⟩ := rfl

/-- `xorDiagQuotHom` is surjective onto `XorTwoConst true true`. -/
theorem xorDiagQuotHom_surjective : Function.Surjective xorDiagQuotHom := fun ⟨b⟩ ↦
  ⟨(⟨b⟩, ⟨false⟩), by cases b <;> rfl⟩

/-- Kernel zero-class characterization of `xorDiagQuotHom`. -/
theorem ker_xorDiagQuotHom_zero_iff (p : XorTwoConst true false × XorTwoConst false true) :
    _root_.FirstOrder.Language.Congruence.ker xorDiagQuotHom p (⟨false⟩, ⟨false⟩) ↔
      p = (⟨false⟩, ⟨false⟩) ∨ p = (⟨true⟩, ⟨true⟩) := by
  rcases p with ⟨⟨x⟩, ⟨y⟩⟩
  rw [_root_.FirstOrder.Language.Congruence.ker_rel, xorDiagQuotHom_apply, xorDiagQuotHom_apply]
  cases x <;> cases y <;> decide

/-- `XorTwoConst true true` lies in `classH (classP {A₁, A₂})`. -/
theorem xorTwoConstB_mem_classH_classP :
    Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true true) ∈
      classH (classP
        {Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true false),
         Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst false true)}) := by
  let A₁ := Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true false)
  let A₂ := Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst false true)
  let fam : Bool → Bundled.{0} xorTwoConstLanguage.Structure | true => A₁ | false => A₂
  have hfam : ∀ b : Bool, fam b ∈ ({A₁, A₂} : Set _) := fun b ↦ by
    cases b; exacts [Or.inr rfl, Or.inl rfl]
  let eProd : (XorTwoConst true false × XorTwoConst false true) ≃[xorTwoConstLanguage]
      ∀ b : Bool, fam b :=
    ⟨⟨fun p b ↦ match b with | true => p.1 | false => p.2, fun f ↦ (f true, f false),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ funext fun | true => rfl | false => rfl⟩,
     fun _ _ ↦ funext fun | true => rfl | false => rfl, fun {_} r ↦ Empty.elim r⟩
  exact ⟨Bundled.of (c := xorTwoConstLanguage.Structure)
      (XorTwoConst true false × XorTwoConst false true),
    ⟨Bool, fam, hfam, ⟨eProd⟩⟩, xorDiagQuotHom, xorDiagQuotHom_surjective⟩

/-- `XorTwoConst true true` belongs to `classHSP {A₁, A₂}`. -/
theorem xorTwoConstB_mem_classHSP :
    Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true true) ∈
      classHSP
        {Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true false),
         Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst false true)} :=
  classH_mono (subset_classS _) xorTwoConstB_mem_classH_classP

private lemma xorTwoConst_map_const {X Y : Type} [xorTwoConstLanguage.Structure X]
    [xorTwoConstLanguage.Structure Y] (f : X →[xorTwoConstLanguage] Y)
    (k : XorTwoConstNullary) :
    f (Structure.funMap (xorTwoConstSym k) Fin.elim0) =
      Structure.funMap (xorTwoConstSym k) Fin.elim0 := by
  rw [f.map_fun (xorTwoConstSym k) Fin.elim0]
  exact congrArg (Structure.funMap (xorTwoConstSym k)) (Subsingleton.elim _ _)

/-- **Sharpness Counterexample for Jónsson's Lemma**: although `A₁ = XorTwoConst true false`,
`A₂ = XorTwoConst false true`, and `B = XorTwoConst true true` are finite simple structures with
`B ∈ classH (classP {A₁, A₂}) ⊆ classHSP {A₁, A₂}`, `B ∉ classH (classS {A₁, A₂})`. -/
theorem xorTwoConstB_notMem_classH_classS :
    Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true true) ∉
      classH (classS
        {Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true false),
         Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst false true)}) := by
  rintro ⟨D, ⟨C, hC, ⟨e⟩⟩, g, _⟩
  -- Step 1: Any `D ↪ A` collapsing `c_k = 0` contradicts `c_k = 1 ≠ 0` in `B = g(D)`.
  have hrefute : ∀ {d₁ d₂ : Bool} (k : XorTwoConstNullary),
      (Structure.funMap (xorTwoConstSym k) Fin.elim0 : XorTwoConst d₁ d₂) = ⟨false⟩ →
      (Structure.funMap (xorTwoConstSym k) Fin.elim0 : XorTwoConst true true) = ⟨true⟩ →
      (D ↪[xorTwoConstLanguage] XorTwoConst d₁ d₂) → False := fun k hkC hkB e' ↦ by
    have heqD : (Structure.funMap (xorTwoConstSym k) Fin.elim0 : D) =
        Structure.funMap (xorTwoConstSym .zero) Fin.elim0 := e'.injective <| by
      change e'.toHom _ = e'.toHom _
      rw [xorTwoConst_map_const e'.toHom k, xorTwoConst_map_const e'.toHom .zero, hkC]; rfl
    have hk : (g (Structure.funMap (xorTwoConstSym k) Fin.elim0) : XorTwoConst true true) =
        ⟨true⟩ := (xorTwoConst_map_const g k).trans hkB
    have hz : (g (Structure.funMap (xorTwoConstSym .zero) Fin.elim0) : XorTwoConst true true) =
        ⟨false⟩ := xorTwoConst_map_const g .zero
    exact Bool.false_ne_true
      (congrArg XorTwoConst.toBool (hk.symm.trans ((congrArg g heqD).trans hz))).symm
  -- Step 2: Refute `C = A₁` via `k = c₂` and `C = A₂` via `k = c₁`.
  rcases Set.mem_insert_iff.mp hC with hA₁ | hA₂
  · exact hrefute .c₂ rfl rfl
      ((Congruence.equivOfBundledEq (L := xorTwoConstLanguage) hA₁).toEmbedding.comp e)
  · exact hrefute .c₁ rfl rfl ((Congruence.equivOfBundledEq (L := xorTwoConstLanguage)
      (Set.mem_singleton_iff.mp hA₂)).toEmbedding.comp e)

/-- `classHSP {A₁, A₂}` for the two-constant Boolean exclusive-or family is not
congruence-distributive. -/
theorem not_isCongruenceDistributiveClass_classHSP_xorTwoConst :
    ¬ IsCongruenceDistributiveClass
      (classHSP
        {Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst true false),
         Bundled.of (c := xorTwoConstLanguage.Structure) (XorTwoConst false true)}) :=
  fun hCD ↦ xorTwoConstB_notMem_classH_classS <|
    mem_classH_classS_of_isSubdirectlyIrreducible_of_finite ((Set.finite_singleton _).insert _)
      (fun _ hC ↦ by
        rcases Set.mem_insert_iff.mp hC with rfl | h₂
        · change Finite (XorTwoConst true false); infer_instance
        · rw [Set.mem_singleton_iff] at h₂; subst h₂
          change Finite (XorTwoConst false true); infer_instance)
      hCD xorTwoConstB_mem_classHSP (xorTwoConst_isSubdirectlyIrreducible true true)

/-- `XorTwoConst true false × XorTwoConst false true` is not congruence-distributive. -/
theorem not_isCongruenceDistributive_xorTwoConst_prod :
    ¬ IsCongruenceDistributive xorTwoConstLanguage
      (XorTwoConst true false × XorTwoConst false true) := by
  intro hdist
  have : IsDistribLattice
      (xorTwoConstLanguage.Congruence (XorTwoConst true false × XorTwoConst false true)) :=
    isCongruenceDistributive_iff.mp hdist
  -- Step 1: Form coordinate projection kernels `κ₁, κ₂` and the XOR diagonal kernel `δ`.
  let κ₁ := _root_.FirstOrder.Language.Congruence.ker (_root_.FirstOrder.Language.Hom.fst
    xorTwoConstLanguage (XorTwoConst true false) (XorTwoConst false true))
  let κ₂ := _root_.FirstOrder.Language.Congruence.ker (_root_.FirstOrder.Language.Hom.snd
    xorTwoConstLanguage (XorTwoConst true false) (XorTwoConst false true))
  let δ := _root_.FirstOrder.Language.Congruence.ker xorDiagQuotHom
  -- Step 2: Witness `((0, 0), (1, 1)) ∈ δ ⊓ (κ₁ ⊔ κ₂)` while `δ ⊓ κ₁ = δ ⊓ κ₂ = ⊥`.
  have h₁ : κ₁ (⟨false⟩, ⟨false⟩) (⟨false⟩, ⟨true⟩) :=
    (_root_.FirstOrder.Language.Congruence.ker_rel _).mpr rfl
  have h₂ : κ₂ (⟨false⟩, ⟨true⟩) (⟨true⟩, ⟨true⟩) :=
    (_root_.FirstOrder.Language.Congruence.ker_rel _).mpr rfl
  have hjoin : (κ₁ ⊔ κ₂) (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) :=
    (κ₁ ⊔ κ₂).trans (le_sup_left (a := κ₁) h₁) (le_sup_right (b := κ₂) h₂)
  have hmeet₁ : δ ⊓ κ₁ = ⊥ := _root_.FirstOrder.Language.Congruence.ext
    fun ⟨⟨a₁⟩, ⟨a₂⟩⟩ ⟨⟨b₁⟩, ⟨b₂⟩⟩ ↦ by
      rw [_root_.FirstOrder.Language.Congruence.inf_rel,
        _root_.FirstOrder.Language.Congruence.bot_rel,
        _root_.FirstOrder.Language.Congruence.ker_rel,
        _root_.FirstOrder.Language.Congruence.ker_rel]
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  have hmeet₂ : δ ⊓ κ₂ = ⊥ := _root_.FirstOrder.Language.Congruence.ext
    fun ⟨⟨a₁⟩, ⟨a₂⟩⟩ ⟨⟨b₁⟩, ⟨b₂⟩⟩ ↦ by
      rw [_root_.FirstOrder.Language.Congruence.inf_rel,
        _root_.FirstOrder.Language.Congruence.bot_rel,
        _root_.FirstOrder.Language.Congruence.ker_rel,
        _root_.FirstOrder.Language.Congruence.ker_rel]
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  have hlhs : (δ ⊓ (κ₁ ⊔ κ₂)) (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) :=
    ⟨(_root_.FirstOrder.Language.Congruence.ker_rel _).mpr rfl, hjoin⟩
  rw [IsDistribLattice.inf_sup_left, hmeet₁, hmeet₂, bot_sup_eq,
    _root_.FirstOrder.Language.Congruence.bot_rel] at hlhs
  exact Bool.false_ne_true (congrArg (XorTwoConst.toBool ∘ Prod.fst) hlhs)

end SharpnessCounterexample

end PaperLib.FirstOrder.Language
