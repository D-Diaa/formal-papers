module

public import PaperLib.Order.Semilattice.Distributive
public import PaperLib.Order.Semilattice.Implicative
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Order.Category.Semilat
public import Mathlib.Order.Completion
public import TauCeti.CategoryTheory.Injective.Envelope

import PaperLib.Order.CompleteLattice.Basic
import PaperLib.Order.Lattice.MacNeilleCompletion
import Mathlib.Basic.SetLike.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Closure
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Hom.Order
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.FinCases

/-!
# Dedekind–MacNeille Uniqueness and the Bruns–Lakser Injective Hull of Meet-Semilattices

This module establishes the Banaschewski–Bruns uniqueness and minimality theorem for the
Dedekind–MacNeille completion and the Bruns–Lakser theory of distributive subset joins,
distributive ideals, universal frame hulls, and injective hulls in `SemilatInfCat` under standard
Lean axioms:

1. **Banaschewski–Bruns Uniqueness and Minimality**: For an order embedding `e : P ↪o L` into a
   complete lattice `L`, `e` extends uniquely to `DedekindCut P ≃o L` iff `e` is join-dense and
   meet-dense, iff the lower and upper cut envelopes on `L` coincide everywhere; moreover,
   `DedekindCut P` is order-reflectingly minimal over `P`.
2. **Distributive Subset Joins & Distributive Ideals (`DIdeal P`)**: Lower sets closed under all
   distributive subset joins (`IsDistributiveSubsetJoin`) form a complete Heyting algebra
   (`Order.Frame (DIdeal P)`) with `U ⇨ V = {x | ∀ y ∈ U, x ⊓ y ∈ V}`, and `DIdeal.principal`
   preserves meets and distributive subset joins.
3. **Bruns–Lakser Universal Frame Property & Injective Hulls**: `DIdeal P` is universal among
   frames receiving a distributive-join-preserving `InfTopHom` from `P`. In `SemilatInfCat`,
   monomorphisms coincide with injective maps, an object is injective iff its `(⊓, ⊤)` structure
   extends to an `Order.Frame`, `DIdeal.principalInfTopHom` is an essential monomorphism, and
   injective hulls are unique up to isomorphism.
4. **Separating Examples**: Concrete examples on `Order.AboveTwoChain`,
   `Order.NonDistribSixElem`, `Bool`, and `Fin 3` separate `DIdeal` from `DedekindCut`.
-/

public section

namespace Order.MedianBrunsLakserRPO

open CategoryTheory

/-! ### Section 1: Join-Dense and Meet-Dense Embeddings & Dedekind–MacNeille Uniqueness -/

section DedekindMacNeille

variable {P : Type*} {L : Type*} [PartialOrder P] [CompleteLattice L]

/-- An order embedding `e : P ↪o L` into a complete lattice is join-dense if every element of `L`
is the least upper bound of the image of some subset of `P`. -/
@[expose]
def IsJoinDense (e : P ↪o L) : Prop :=
  ∀ x : L, ∃ S : Set P, IsLUB (e '' S) x

/-- Definitional unfolding of `IsJoinDense`. -/
theorem isJoinDense_def (e : P ↪o L) :
    IsJoinDense e = ∀ x : L, ∃ S : Set P, IsLUB (e '' S) x := rfl

/-- Characterization of `IsJoinDense`. -/
theorem isJoinDense_iff {e : P ↪o L} :
    IsJoinDense e ↔ ∀ x : L, ∃ S : Set P, IsLUB (e '' S) x := Iff.rfl

/-- An order embedding `e : P ↪o L` into a complete lattice is meet-dense if every element of `L`
is the greatest lower bound of the image of some subset of `P`. -/
@[expose]
def IsMeetDense (e : P ↪o L) : Prop :=
  ∀ x : L, ∃ T : Set P, IsGLB (e '' T) x

/-- Definitional unfolding of `IsMeetDense`. -/
theorem isMeetDense_def (e : P ↪o L) :
    IsMeetDense e = ∀ x : L, ∃ T : Set P, IsGLB (e '' T) x := rfl

/-- Characterization of `IsMeetDense`. -/
theorem isMeetDense_iff {e : P ↪o L} :
    IsMeetDense e ↔ ∀ x : L, ∃ T : Set P, IsGLB (e '' T) x := Iff.rfl

/-- Join-density is equivalent to every `x : L` being the supremum of all `e p ≤ x`. -/
theorem isJoinDense_iff_eq_biSup {e : P ↪o L} :
    IsJoinDense e ↔ ∀ x : L, (⨆ p ∈ {p : P | e p ≤ x}, e p) = x := by
  constructor
  · intro h x
    obtain ⟨S, hS⟩ := h x
    refine le_antisymm (iSup₂_le fun _ hp ↦ hp) (hS.2 ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact le_iSup₂_of_le s (hS.1 (Set.mem_image_of_mem e hs)) le_rfl
  · intro h x
    refine ⟨{p : P | e p ≤ x}, ?_⟩
    have hs : sSup (e '' {p : P | e p ≤ x}) = x := by rw [sSup_image]; exact h x
    simpa only [hs] using isLUB_sSup (e '' {p : P | e p ≤ x})

/-- Join-density is equivalent to order-separation from below by the image of `e`. -/
theorem isJoinDense_iff_le_of_forall_le {e : P ↪o L} :
    IsJoinDense e ↔ ∀ x y : L, (∀ p : P, e p ≤ x → e p ≤ y) → x ≤ y := by
  rw [isJoinDense_iff_eq_biSup]
  refine ⟨fun h x y hxy ↦ (h x).symm ▸ iSup₂_le fun p hp ↦ hxy p hp, fun h x ↦ ?_⟩
  exact le_antisymm (iSup₂_le fun _ hp ↦ hp) (h x _ fun p hp ↦ le_iSup₂_of_le p hp le_rfl)

/-- Meet-density is equivalent to every `x : L` being the infimum of all `x ≤ e q`. -/
theorem isMeetDense_iff_eq_biInf {e : P ↪o L} :
    IsMeetDense e ↔ ∀ x : L, (⨅ q ∈ {q : P | x ≤ e q}, e q) = x := by
  constructor
  · intro h x
    obtain ⟨T, hT⟩ := h x
    refine le_antisymm (hT.2 ?_) (le_iInf₂ fun _ hq ↦ hq)
    rintro _ ⟨t, ht, rfl⟩
    exact iInf₂_le_of_le t (hT.1 (Set.mem_image_of_mem e ht)) le_rfl
  · intro h x
    refine ⟨{q : P | x ≤ e q}, ?_⟩
    have hi : sInf (e '' {q : P | x ≤ e q}) = x := by rw [sInf_image]; exact h x
    simpa only [hi] using isGLB_sInf (e '' {q : P | x ≤ e q})

/-- Meet-density is equivalent to order-separation from above by the image of `e`. -/
theorem isMeetDense_iff_le_of_forall_le {e : P ↪o L} :
    IsMeetDense e ↔ ∀ x y : L, (∀ q : P, y ≤ e q → x ≤ e q) → x ≤ y := by
  rw [isMeetDense_iff_eq_biInf]
  refine ⟨fun h x y hxy ↦ (h y).symm ▸ le_iInf₂ fun q hq ↦ hxy q hq, fun h x ↦ ?_⟩
  exact le_antisymm (h _ x fun q hq ↦ iInf₂_le_of_le q hq le_rfl) (le_iInf₂ fun _ hq ↦ hq)

/-- Join-density is preserved under post-composition with an order isomorphism. -/
theorem IsJoinDense.comp_orderIso {M : Type*} [CompleteLattice M] {e : P ↪o L}
    (he : IsJoinDense e) (φ : L ≃o M) : IsJoinDense (e.trans φ.toOrderEmbedding) := by
  intro y
  obtain ⟨S, hS⟩ := he (φ.symm y)
  refine ⟨S, ?_⟩
  have hImg : (e.trans φ.toOrderEmbedding) '' S = φ '' (e '' S) := by ext z; simp [Set.mem_image]
  rw [hImg]
  simpa only [φ.apply_symm_apply] using φ.isLUB_image.mpr hS

/-- Meet-density is preserved under post-composition with an order isomorphism. -/
theorem IsMeetDense.comp_orderIso {M : Type*} [CompleteLattice M] {e : P ↪o L}
    (he : IsMeetDense e) (φ : L ≃o M) : IsMeetDense (e.trans φ.toOrderEmbedding) := by
  intro y
  obtain ⟨T, hT⟩ := he (φ.symm y)
  refine ⟨T, ?_⟩
  have hImg : (e.trans φ.toOrderEmbedding) '' T = φ '' (e '' T) := by ext z; simp [Set.mem_image]
  rw [hImg]
  simpa only [φ.apply_symm_apply] using φ.isGLB_image.mpr hT

variable (P) in
/-- The canonical principal order embedding `P ↪o DedekindCut P`. -/
@[expose]
def principalCutEmbedding : P ↪o DedekindCut P where
  toFun := DedekindCut.principal
  inj' _ _ h := le_antisymm (DedekindCut.principal_le_principal.mp h.le)
    (DedekindCut.principal_le_principal.mp h.ge)
  map_rel_iff' := DedekindCut.principal_le_principal

variable (P) in
/-- Definitional unfolding of `principalCutEmbedding`. -/
theorem principalCutEmbedding_def :
    ⇑(principalCutEmbedding P) = DedekindCut.principal := rfl

/-- Evaluation of `principalCutEmbedding`. -/
@[simp, grind =]
theorem principalCutEmbedding_apply (p : P) :
    principalCutEmbedding P p = DedekindCut.principal p := rfl

/-- The principal embedding into `DedekindCut P` is join-dense. -/
theorem isJoinDense_principalCutEmbedding : IsJoinDense (principalCutEmbedding P) := by
  intro A
  refine ⟨A.left, ?_⟩
  have hEq : sSup (principalCutEmbedding P '' A.left) = A := by
    rw [sSup_image]
    simpa only [principalCutEmbedding_apply] using DedekindCut.biSup_left_principal A
  simpa only [hEq] using isLUB_sSup (principalCutEmbedding P '' A.left)

/-- The principal embedding into `DedekindCut P` is meet-dense. -/
theorem isMeetDense_principalCutEmbedding : IsMeetDense (principalCutEmbedding P) := by
  intro A
  refine ⟨A.right, ?_⟩
  have hEq : sInf (principalCutEmbedding P '' A.right) = A := by
    rw [sInf_image]
    simpa only [principalCutEmbedding_apply] using DedekindCut.biInf_right_principal A
  simpa only [hEq] using isGLB_sInf (principalCutEmbedding P '' A.right)

/-- The canonical lower extension `A ↦ ⨆ p ∈ A.left, e p` from `DedekindCut P` to `L`. -/
@[expose]
def dmLowerMap (e : P ↪o L) (A : DedekindCut P) : L :=
  ⨆ p ∈ A.left, e p

/-- Definitional unfolding of `dmLowerMap`. -/
theorem dmLowerMap_def (e : P ↪o L) :
    dmLowerMap e = fun A : DedekindCut P ↦ ⨆ p ∈ A.left, e p := rfl

/-- Evaluation of `dmLowerMap`. -/
@[grind =]
theorem dmLowerMap_apply (e : P ↪o L) (A : DedekindCut P) :
    dmLowerMap e A = ⨆ p ∈ A.left, e p := rfl

/-- The canonical upper extension `A ↦ ⨅ q ∈ A.right, e q` from `DedekindCut P` to `L`. -/
@[expose]
def dmUpperMap (e : P ↪o L) (A : DedekindCut P) : L :=
  ⨅ q ∈ A.right, e q

/-- Definitional unfolding of `dmUpperMap`. -/
theorem dmUpperMap_def (e : P ↪o L) :
    dmUpperMap e = fun A : DedekindCut P ↦ ⨅ q ∈ A.right, e q := rfl

/-- Evaluation of `dmUpperMap`. -/
@[grind =]
theorem dmUpperMap_apply (e : P ↪o L) (A : DedekindCut P) :
    dmUpperMap e A = ⨅ q ∈ A.right, e q := rfl

/-- The canonical lower cut map is always below the canonical upper cut map. -/
theorem dmLowerMap_le_dmUpperMap (e : P ↪o L) (A : DedekindCut P) :
    dmLowerMap e A ≤ dmUpperMap e A :=
  iSup₂_le fun _ hp ↦ le_iInf₂ fun _ hq ↦
    e.monotone ((A.upperBounds_left.symm ▸ hq) hp)

/-- Monotonicity of `dmLowerMap`. -/
theorem dmLowerMap_mono (e : P ↪o L) : Monotone (dmLowerMap e) := fun _ _ hAB ↦
  iSup₂_le fun p hp ↦ le_iSup₂_of_le p (DedekindCut.left_subset_left_iff.mpr hAB hp) le_rfl

/-- Monotonicity of `dmUpperMap`. -/
theorem dmUpperMap_mono (e : P ↪o L) : Monotone (dmUpperMap e) := fun _ _ hAB ↦
  le_iInf₂ fun q hq ↦ iInf₂_le_of_le q (DedekindCut.right_subset_right_iff.mpr hAB hq) le_rfl

/-- `dmLowerMap e` agrees with `e` on principal cuts. -/
@[simp, grind =]
theorem dmLowerMap_principal (e : P ↪o L) (p : P) :
    dmLowerMap e (DedekindCut.principal p) = e p :=
  le_antisymm (iSup₂_le fun _ ha ↦ e.monotone (DedekindCut.principal_le_iff.mp
    (DedekindCut.principal_le_iff.mpr ha)))
    (le_iSup₂_of_le p (DedekindCut.principal_le_iff.mp le_rfl) le_rfl)

/-- `dmUpperMap e` agrees with `e` on principal cuts. -/
@[simp, grind =]
theorem dmUpperMap_principal (e : P ↪o L) (p : P) :
    dmUpperMap e (DedekindCut.principal p) = e p :=
  le_antisymm (iInf₂_le_of_le p (DedekindCut.le_principal_iff.mp le_rfl) le_rfl)
    (le_iInf₂ fun _ hq ↦ e.monotone (DedekindCut.le_principal_iff.mp
      (DedekindCut.le_principal_iff.mpr hq)))

/-- `dmLowerMap e` preserves and reflects order for every order embedding `e : P ↪o L`. -/
theorem dmLowerMap_le_iff (e : P ↪o L) {A B : DedekindCut P} :
    dmLowerMap e A ≤ dmLowerMap e B ↔ A ≤ B := by
  refine ⟨fun h ↦ DedekindCut.left_subset_left_iff.mp fun p hp ↦ ?_, fun h ↦ dmLowerMap_mono e h⟩
  rw [← B.lowerBounds_right]
  intro q hq
  exact e.le_iff_le.mp ((le_iSup₂_of_le p hp le_rfl).trans
    (h.trans ((dmLowerMap_le_dmUpperMap e B).trans (iInf₂_le_of_le q hq le_rfl))))

/-- `dmUpperMap e` preserves and reflects order for every order embedding `e : P ↪o L`. -/
theorem dmUpperMap_le_iff (e : P ↪o L) {A B : DedekindCut P} :
    dmUpperMap e A ≤ dmUpperMap e B ↔ A ≤ B := by
  refine ⟨fun h ↦ DedekindCut.left_subset_left_iff.mp fun p hp ↦ ?_, fun h ↦ dmUpperMap_mono e h⟩
  rw [← B.lowerBounds_right]
  intro q hq
  exact e.le_iff_le.mp ((le_iSup₂_of_le p hp le_rfl).trans
    ((dmLowerMap_le_dmUpperMap e A).trans (h.trans (iInf₂_le_of_le q hq le_rfl))))

/-- Canonical Banaschewski–Bruns order isomorphism `DedekindCut P ≃o L` for a join-dense and
meet-dense embedding `e : P ↪o L`. -/
@[expose]
def dmOrderIsoOfJoinMeetDense (e : P ↪o L) (hJ : IsJoinDense e) (hM : IsMeetDense e) :
    DedekindCut P ≃o L where
  toFun := dmLowerMap e
  invFun x :=
    { extent := {p : P | e p ≤ x}
      intent := {q : P | x ≤ e q}
      upperPolar_extent := by
        ext q
        exact ⟨fun hq ↦ isJoinDense_iff_le_of_forall_le.mp hJ x (e q) fun p hp ↦
          e.monotone (hq hp), fun hq _ hp ↦ e.le_iff_le.mp (hp.trans hq)⟩
      lowerPolar_intent := by
        ext p
        exact ⟨fun hp ↦ isMeetDense_iff_le_of_forall_le.mp hM (e p) x fun q hq ↦
          e.monotone (hp hq), fun hp _ hq ↦ e.le_iff_le.mp (hp.trans hq)⟩ }
  left_inv A := by
    apply DedekindCut.ext
    ext p
    refine ⟨fun hp ↦ A.lowerBounds_right ▸ fun q hq ↦ e.le_iff_le.mp
      (hp.trans ((dmLowerMap_le_dmUpperMap e A).trans (iInf₂_le_of_le q hq le_rfl))),
      fun hp ↦ le_iSup₂_of_le p hp le_rfl⟩
  right_inv x := isJoinDense_iff_eq_biSup.mp hJ x
  map_rel_iff' := dmLowerMap_le_iff e

/-- Evaluation of `dmOrderIsoOfJoinMeetDense`. -/
@[grind =]
theorem dmOrderIsoOfJoinMeetDense_apply (e : P ↪o L) (hJ : IsJoinDense e) (hM : IsMeetDense e)
    (A : DedekindCut P) :
    dmOrderIsoOfJoinMeetDense e hJ hM A = dmLowerMap e A := rfl

/-- `dmOrderIsoOfJoinMeetDense` extends `e` on principal cuts. -/
@[simp, grind =]
theorem dmOrderIsoOfJoinMeetDense_principal (e : P ↪o L) (hJ : IsJoinDense e) (hM : IsMeetDense e)
    (p : P) :
    dmOrderIsoOfJoinMeetDense e hJ hM (DedekindCut.principal p) = e p :=
  dmLowerMap_principal e p

/-- When `e` is join-dense, the lower and upper cut maps coincide on all cuts. -/
theorem dmLowerMap_eq_dmUpperMap_of_isJoinDense (e : P ↪o L)
    (hJ : IsJoinDense e) (A : DedekindCut P) :
    dmLowerMap e A = dmUpperMap e A := by
  refine le_antisymm (dmLowerMap_le_dmUpperMap e A)
    (isJoinDense_iff_le_of_forall_le.mp hJ _ _ fun p hp ↦ ?_)
  have hpA : p ∈ A.left :=
    A.lowerBounds_right ▸ fun q hq ↦ e.le_iff_le.mp (hp.trans (iInf₂_le_of_le q hq le_rfl))
  exact le_iSup₂_of_le p hpA le_rfl

/-- When `e` is join-dense and meet-dense, the lower and upper cut maps coincide on all cuts. -/
theorem dmLowerMap_eq_dmUpperMap_of_isJoinDense_isMeetDense (e : P ↪o L)
    (hJ : IsJoinDense e) (_ : IsMeetDense e) (A : DedekindCut P) :
    dmLowerMap e A = dmUpperMap e A :=
  dmLowerMap_eq_dmUpperMap_of_isJoinDense e hJ A

/-- Uniqueness of an order isomorphism `DedekindCut P ≃o L` extending `e`. -/
theorem dedekindCut_orderIso_unique (e : P ↪o L) {φ₁ φ₂ : DedekindCut P ≃o L}
    (h₁ : ∀ p : P, φ₁ (DedekindCut.principal p) = e p)
    (h₂ : ∀ p : P, φ₂ (DedekindCut.principal p) = e p) :
    φ₁ = φ₂ := by
  have hEq : ∀ φ : DedekindCut P ≃o L, (∀ p : P, φ (DedekindCut.principal p) = e p) →
      ∀ A, φ A = dmLowerMap e A := fun φ hφ A ↦ by
    conv_lhs => rw [← DedekindCut.biSup_left_principal A]
    rw [map_iSup]
    exact iSup_congr fun p ↦ (map_iSup _ _).trans (iSup_congr fun _ ↦ hφ p)
  ext A
  rw [hEq φ₁ h₁ A, hEq φ₂ h₂ A]

/-- Banaschewski–Bruns characterization of the Dedekind–MacNeille completion: `e : P ↪o L` extends
to an order isomorphism `DedekindCut P ≃o L` if and only if `e` is join-dense and meet-dense. -/
theorem exists_orderIso_dedekindCut_iff_isJoinDense_isMeetDense (e : P ↪o L) :
    (∃ φ : DedekindCut P ≃o L, ∀ p : P, φ (DedekindCut.principal p) = e p) ↔
      IsJoinDense e ∧ IsMeetDense e := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hTrans : (principalCutEmbedding P).trans φ.toOrderEmbedding = e := by ext p; exact hφ p
    exact ⟨hTrans ▸ (isJoinDense_principalCutEmbedding (P := P)).comp_orderIso φ,
      hTrans ▸ (isMeetDense_principalCutEmbedding (P := P)).comp_orderIso φ⟩
  · rintro ⟨hJ, hM⟩
    exact ⟨dmOrderIsoOfJoinMeetDense e hJ hM, dmOrderIsoOfJoinMeetDense_principal e hJ hM⟩

/-- Banaschewski–Bruns unique existence of an order isomorphism `DedekindCut P ≃o L` extending
`e`. -/
theorem existsUnique_orderIso_dedekindCut_iff_isJoinDense_isMeetDense (e : P ↪o L) :
    (∃! φ : DedekindCut P ≃o L, ∀ p : P, φ (DedekindCut.principal p) = e p) ↔
      IsJoinDense e ∧ IsMeetDense e := by
  refine ⟨fun ⟨φ, hφ, _⟩ ↦
    (exists_orderIso_dedekindCut_iff_isJoinDense_isMeetDense e).mp ⟨φ, hφ⟩, fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (exists_orderIso_dedekindCut_iff_isJoinDense_isMeetDense e).mpr h
  exact ⟨φ, hφ, fun ψ hψ ↦ dedekindCut_orderIso_unique e hψ hφ⟩

/-- Minimality (order-reflection essentiality) of `DedekindCut P`: any monotone map out of
`DedekindCut P` into a preordered set whose restriction to principal cuts reflects order
reflects order everywhere. -/
theorem macNeilleCompletion_reflects_order {M : Type*} [Preorder M]
    (g : DedekindCut P → M) (hg : Monotone g)
    (hRefl : ∀ p q : P, g (DedekindCut.principal p) ≤ g (DedekindCut.principal q) → p ≤ q) :
    ∀ A B : DedekindCut P, g A ≤ g B → A ≤ B := by
  intro A B hAB
  refine DedekindCut.left_subset_left_iff.mp fun p hp ↦ B.lowerBounds_right ▸ fun q hq ↦ ?_
  exact hRefl p q ((hg (DedekindCut.principal_le_iff.mpr hp)).trans
    (hAB.trans (hg (DedekindCut.le_principal_iff.mpr hq))))

/-- Every monotone map `g : DedekindCut P → M` into a partial order whose restriction to principal
cuts reflects order upgrades to an order embedding `DedekindCut P ↪o M`. -/
def macNeilleOrderEmbeddingOfPrincipal {M : Type*} [PartialOrder M]
    (g : DedekindCut P → M) (hg : Monotone g)
    (hRefl : ∀ p q : P, g (DedekindCut.principal p) ≤ g (DedekindCut.principal q) → p ≤ q) :
    DedekindCut P ↪o M where
  toFun := g
  inj' A B hAB := le_antisymm
    (macNeilleCompletion_reflects_order g hg hRefl A B hAB.le)
    (macNeilleCompletion_reflects_order g hg hRefl B A hAB.ge)
  map_rel_iff' := ⟨macNeilleCompletion_reflects_order g hg hRefl _ _, fun h ↦ hg h⟩

/-- Banaschewski–Bruns Uniqueness and Minimality Theorem for the Dedekind–MacNeille completion:
uniqueness via join/meet-density, lower/upper envelope inequality and coincidence criterion, and
order-reflection minimality over principal cuts. -/
theorem macNeilleCompletion_joinMeetDense_minimal (e : P ↪o L) :
    ((∃! φ : DedekindCut P ≃o L, ∀ p : P, φ (DedekindCut.principal p) = e p) ↔
      IsJoinDense e ∧ IsMeetDense e) ∧
    (∀ A : DedekindCut P, dmLowerMap e A ≤ dmUpperMap e A) ∧
    ((∀ x : L, (⨆ p ∈ {p : P | e p ≤ x}, e p) = ⨅ q ∈ {q : P | x ≤ e q}, e q) ↔
      IsJoinDense e ∧ IsMeetDense e) ∧
    (∀ g : DedekindCut P → L, Monotone g →
      (∀ p q : P, g (DedekindCut.principal p) ≤ g (DedekindCut.principal q) → p ≤ q) →
      ∀ A B : DedekindCut P, g A ≤ g B → A ≤ B) := by
  refine ⟨existsUnique_orderIso_dedekindCut_iff_isJoinDense_isMeetDense e,
    dmLowerMap_le_dmUpperMap e, ?_, fun g hg hRefl ↦ macNeilleCompletion_reflects_order g hg hRefl⟩
  refine ⟨fun hEq ↦ ⟨isJoinDense_iff_eq_biSup.mpr fun x ↦
      le_antisymm (iSup₂_le fun _ hp ↦ hp) ((hEq x).symm ▸ le_iInf₂ fun _ hq ↦ hq),
    isMeetDense_iff_eq_biInf.mpr fun x ↦
      le_antisymm ((hEq x) ▸ iSup₂_le fun _ hp ↦ hp) (le_iInf₂ fun _ hq ↦ hq)⟩,
    fun ⟨hJ, hM⟩ x ↦ by rw [isJoinDense_iff_eq_biSup.mp hJ x, isMeetDense_iff_eq_biInf.mp hM x]⟩

/-- Every complete lattice is canonically order-isomorphic to its Dedekind–MacNeille completion. -/
def dedekindCutOrderIsoSelf (M : Type*) [CompleteLattice M] :
    DedekindCut M ≃o M :=
  dmOrderIsoOfJoinMeetDense (RelEmbedding.refl (· ≤ ·))
    (fun x ↦ ⟨{x}, by simp⟩) (fun x ↦ ⟨{x}, by simp⟩)

end DedekindMacNeille

/-! ### Section 2: Distributive Subset Joins & Meet-Semilattice Distributive Ideals (`DIdeal`) -/

section DistributiveJoins

section
variable {P : Type*} [SemilatticeInf P]

/-- A subset `S : Set P` of a meet-semilattice `P` has distributive join `a : P` if `a` is the
least upper bound of `S` and `b ⊓ a` is the least upper bound of `(b ⊓ ·) '' S` for every
`b : P`. -/
@[expose]
def IsDistributiveSubsetJoin (S : Set P) (a : P) : Prop :=
  IsLUB S a ∧ ∀ b : P, IsLUB ((b ⊓ ·) '' S) (b ⊓ a)

/-- Definitional unfolding of `IsDistributiveSubsetJoin`. -/
theorem isDistributiveSubsetJoin_def (S : Set P) (a : P) :
    IsDistributiveSubsetJoin S a = (IsLUB S a ∧ ∀ b : P, IsLUB ((b ⊓ ·) '' S) (b ⊓ a)) := rfl

/-- Characterization of `IsDistributiveSubsetJoin`. -/
theorem isDistributiveSubsetJoin_iff {S : Set P} {a : P} :
    IsDistributiveSubsetJoin S a ↔ IsLUB S a ∧ ∀ b : P, IsLUB ((b ⊓ ·) '' S) (b ⊓ a) := Iff.rfl

/-- A distributive subset join is in particular a least upper bound. -/
theorem IsDistributiveSubsetJoin.isLUB {S : Set P} {a : P}
    (h : IsDistributiveSubsetJoin S a) : IsLUB S a := h.1

/-- For every `b : P`, meeting with `b` preserves a distributive subset join. -/
theorem IsDistributiveSubsetJoin.isLUB_inf {S : Set P} {a : P}
    (h : IsDistributiveSubsetJoin S a) (b : P) : IsLUB ((b ⊓ ·) '' S) (b ⊓ a) := h.2 b

/-- Uniqueness of a distributive subset join. -/
theorem IsDistributiveSubsetJoin.unique {S : Set P} {a b : P}
    (ha : IsDistributiveSubsetJoin S a) (hb : IsDistributiveSubsetJoin S b) : a = b :=
  ha.1.unique hb.1

/-- Meeting with any element `c : P` transforms a distributive subset join into another
distributive subset join. -/
theorem IsDistributiveSubsetJoin.image_inf {S : Set P} {a : P}
    (h : IsDistributiveSubsetJoin S a) (c : P) :
    IsDistributiveSubsetJoin ((c ⊓ ·) '' S) (c ⊓ a) := by
  refine ⟨h.2 c, fun b ↦ ?_⟩
  have hImg : (b ⊓ ·) '' ((c ⊓ ·) '' S) = ((b ⊓ c) ⊓ ·) '' S := by
    rw [Set.image_image]
    congr 1; funext s; exact (inf_assoc b c s).symm
  rw [hImg, ← inf_assoc]
  exact h.2 (b ⊓ c)

/-- Every singleton `{a}` has distributive subset join `a`. -/
theorem isDistributiveSubsetJoin_singleton (a : P) :
    IsDistributiveSubsetJoin ({a} : Set P) a :=
  ⟨isLUB_singleton, fun b ↦ by rw [Set.image_singleton]; exact isLUB_singleton⟩

/-- The empty subset has distributive subset join `a` if and only if `a` is a bottom element. -/
theorem isDistributiveSubsetJoin_empty_iff {a : P} :
    IsDistributiveSubsetJoin (∅ : Set P) a ↔ IsBot a := by
  refine ⟨fun h x ↦ h.1.2 (by simp), fun ha ↦ ⟨⟨by simp, fun x _ ↦ ha x⟩, fun b ↦ ?_⟩⟩
  rw [Set.image_empty, le_antisymm inf_le_right (le_inf (ha b) le_rfl)]
  exact ⟨by simp, fun x _ ↦ ha x⟩

/-- In a meet-semilattice with bottom, the empty subset has distributive join `⊥`. -/
theorem isDistributiveSubsetJoin_empty [OrderBot P] :
    IsDistributiveSubsetJoin (∅ : Set P) (⊥ : P) :=
  isDistributiveSubsetJoin_empty_iff.mpr isBot_bot

private theorem isDistributiveSubsetJoin_image_orderIso_mpr {Q : Type*} [SemilatticeInf Q]
    (e : P ≃o Q) {S : Set P} {a : P} (h : IsDistributiveSubsetJoin S a) :
    IsDistributiveSubsetJoin (e '' S) (e a) := by
  refine ⟨⟨fun _ ⟨_, hs, hEq⟩ ↦ hEq ▸ e.monotone (h.1.1 hs), fun u hu ↦ ?_⟩,
    fun b ↦ ⟨fun _ ⟨_, ⟨s, hs, hEq1⟩, hEq2⟩ ↦ ?_, fun u hu ↦ ?_⟩⟩
  · rw [← e.apply_symm_apply u]
    exact e.monotone (h.1.2 fun s hs ↦ e.symm_apply_apply s ▸
      e.symm.monotone (hu (Set.mem_image_of_mem e hs)))
  · rw [← hEq2, ← hEq1]
    change b ⊓ e s ≤ b ⊓ e a
    rw [← e.apply_symm_apply b, ← map_inf, ← map_inf]
    exact e.monotone ((h.2 (e.symm b)).1 (Set.mem_image_of_mem (e.symm b ⊓ ·) hs))
  · rw [← e.apply_symm_apply u, ← e.apply_symm_apply b, ← map_inf]
    refine e.monotone ((h.2 (e.symm b)).2 ?_)
    rintro _ ⟨s, hs, rfl⟩
    have hLe : e (e.symm b ⊓ s) ≤ u := by
      simpa only [map_inf, e.apply_symm_apply] using
        hu (Set.mem_image_of_mem (b ⊓ ·) (Set.mem_image_of_mem e hs))
    simpa only [e.symm_apply_apply] using e.symm.monotone hLe

/-- Order isomorphisms preserve distributive subset joins. -/
theorem isDistributiveSubsetJoin_image_orderIso {Q : Type*} [SemilatticeInf Q]
    (e : P ≃o Q) {S : Set P} {a : P} :
    IsDistributiveSubsetJoin (e '' S) (e a) ↔ IsDistributiveSubsetJoin S a := by
  refine ⟨fun h ↦ ?_, isDistributiveSubsetJoin_image_orderIso_mpr e⟩
  have h1 := isDistributiveSubsetJoin_image_orderIso_mpr e.symm h
  have hS : (e.symm '' (e '' S)) = S := by ext x; simp
  simpa only [hS, e.symm_apply_apply] using h1

/-- In any frame, every subset `S` has distributive subset join `sSup S`. -/
theorem isDistributiveSubsetJoin_of_frame {F : Type*} [Order.Frame F] (S : Set F) :
    IsDistributiveSubsetJoin S (sSup S) := by
  refine ⟨isLUB_sSup S, fun b ↦ ?_⟩
  have hEq : sSup ((b ⊓ ·) '' S) = b ⊓ sSup S := by rw [sSup_image, inf_sSup_eq]
  simpa only [hEq] using isLUB_sSup ((b ⊓ ·) '' S)

/-- A subset `I : Set P` of a meet-semilattice `P` is a distributive ideal (D-ideal) if it is a
lower set closed under all distributive subset joins. -/
@[expose]
def IsDIdeal (I : Set P) : Prop :=
  IsLowerSet I ∧ ∀ ⦃S : Set P⦄ ⦃a : P⦄, S ⊆ I → IsDistributiveSubsetJoin S a → a ∈ I

/-- Definitional unfolding of `IsDIdeal`. -/
theorem isDIdeal_def (I : Set P) :
    IsDIdeal I =
      (IsLowerSet I ∧ ∀ ⦃S : Set P⦄ ⦃a : P⦄, S ⊆ I → IsDistributiveSubsetJoin S a → a ∈ I) := rfl

/-- Characterization of `IsDIdeal`. -/
theorem isDIdeal_iff {I : Set P} :
    IsDIdeal I ↔
      IsLowerSet I ∧ ∀ ⦃S : Set P⦄ ⦃a : P⦄, S ⊆ I → IsDistributiveSubsetJoin S a → a ∈ I :=
  Iff.rfl

/-- `Set.univ` is a distributive ideal. -/
theorem isDIdeal_univ : IsDIdeal (Set.univ : Set P) :=
  ⟨isLowerSet_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- Every principal lower set `Set.Iic x` is a distributive ideal. -/
theorem isDIdeal_Iic (x : P) : IsDIdeal (Set.Iic x) :=
  ⟨IsLowerSet.Iic x, fun _ _ hS hJoin ↦ hJoin.1.2 hS⟩

/-- Arbitrary intersections of distributive ideals are distributive ideals. -/
theorem isDIdeal_sInter {𝒮 : Set (Set P)} (h𝒮 : ∀ I ∈ 𝒮, IsDIdeal I) :
    IsDIdeal (⋂₀ 𝒮) :=
  ⟨fun _ _ hxy hy I hI ↦ (h𝒮 I hI).1 hxy (hy I hI),
   fun _ _ hS hJoin I hI ↦ (h𝒮 I hI).2 (fun _ hs ↦ hS hs I hI) hJoin⟩

/-- Relative pseudocomplement `{x | ∀ y ∈ U, x ⊓ y ∈ V}` is a distributive ideal whenever `V` is
a distributive ideal. -/
theorem isDIdeal_himp {U V : Set P} (hV : IsDIdeal V) :
    IsDIdeal {x : P | ∀ y ∈ U, x ⊓ y ∈ V} := by
  refine ⟨fun _ _ hxx' hx y hy ↦ hV.1 (inf_le_inf_right y hxx') (hx y hy),
    fun S a hS hJoin y hy ↦ ?_⟩
  have hSub : (y ⊓ ·) '' S ⊆ V := by
    rintro _ ⟨s, hs, rfl⟩
    change y ⊓ s ∈ V
    rw [inf_comm]
    exact hS hs y hy
  change a ⊓ y ∈ V
  rw [inf_comm]
  exact hV.2 hSub (hJoin.image_inf y)

end

/-- The type of distributive ideals (D-ideals) of a meet-semilattice `P`. -/
structure DIdeal (P : Type*) [SemilatticeInf P] where
  /-- Underlying subset of `P`. -/
  carrier : Set P
  /-- Proof that `carrier` is a distributive ideal. -/
  isDIdeal' : IsDIdeal carrier

namespace DIdeal

variable {P : Type*} [SemilatticeInf P]

instance instSetLike : SetLike (DIdeal P) P where
  coe := DIdeal.carrier
  coe_injective := fun I J h ↦ by cases I; cases J; congr

/-- Extensionality for distributive ideals. -/
@[ext]
theorem ext {I J : DIdeal P} (h : ∀ x : P, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Coercion of `DIdeal.mk` to `Set P`. -/
@[simp, grind =]
theorem coe_mk (S : Set P) (hS : IsDIdeal S) : ((⟨S, hS⟩ : DIdeal P) : Set P) = S := rfl

/-- Membership in `DIdeal.mk`. -/
@[simp, grind =]
theorem mem_mk {S : Set P} (hS : IsDIdeal S) {x : P} :
    x ∈ (⟨S, hS⟩ : DIdeal P) ↔ x ∈ S := Iff.rfl

/-- Every `DIdeal P` satisfies `IsDIdeal`. -/
theorem isDIdeal (I : DIdeal P) : IsDIdeal (I : Set P) := I.isDIdeal'

/-- Every `DIdeal P` is a lower set. -/
theorem lower (I : DIdeal P) : IsLowerSet (I : Set P) := I.isDIdeal'.1

/-- Every `DIdeal P` is closed under distributive subset joins. -/
theorem mem_of_isDistributiveSubsetJoin (I : DIdeal P) {S : Set P} {a : P}
    (hS : S ⊆ (I : Set P)) (hJoin : IsDistributiveSubsetJoin S a) : a ∈ I :=
  I.isDIdeal'.2 hS hJoin

/-- Partial order on `DIdeal P` by set inclusion. -/
instance instPartialOrder : PartialOrder (DIdeal P) :=
  .ofSetLike (DIdeal P)

/-- Order characterization on `DIdeal P`. -/
theorem le_def {I J : DIdeal P} : I ≤ J ↔ (I : Set P) ⊆ (J : Set P) := Iff.rfl

/-- Arbitrary infimum of distributive ideals as set intersection. -/
instance instInfSet : InfSet (DIdeal P) where
  sInf 𝒮 := ⟨⋂ I ∈ 𝒮, (I : Set P), by
    rw [show (⋂ I ∈ 𝒮, (I : Set P)) = ⋂₀ ((fun I : DIdeal P ↦ (I : Set P)) '' 𝒮) by
      ext x; simp]
    exact isDIdeal_sInter (fun _ ⟨I, _, hEq⟩ ↦ hEq ▸ I.isDIdeal)⟩

/-- Complete lattice structure on `DIdeal P` with arbitrary intersections as infima. -/
instance instCompleteLattice : CompleteLattice (DIdeal P) where
  inf I J := ⟨(I : Set P) ∩ (J : Set P),
    ⟨fun _ _ hxy hy ↦ ⟨I.lower hxy hy.1, J.lower hxy hy.2⟩,
     fun _ _ hS hJoin ↦
      ⟨I.mem_of_isDistributiveSubsetJoin (hS.trans Set.inter_subset_left) hJoin,
       J.mem_of_isDistributiveSubsetJoin (hS.trans Set.inter_subset_right) hJoin⟩⟩⟩
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  top := ⟨Set.univ, isDIdeal_univ⟩
  le_top _ _ _ := Set.mem_univ _
  __ := completeLatticeOfInf (DIdeal P) (fun _ ↦
    ⟨fun _ hI _ hx ↦ (Set.mem_iInter₂.mp hx) _ hI,
     fun _ hJ _ hx ↦ Set.mem_iInter₂.mpr fun _ hI ↦ hJ hI hx⟩)

/-- `DIdeal P` is a frame (complete Heyting algebra) with explicit Heyting implication
`U ⇨ V = {x | ∀ y ∈ U, x ⊓ y ∈ V}`. -/
instance instFrame : Order.Frame (DIdeal P) where
  __ := instCompleteLattice
  himp U V := ⟨{x : P | ∀ y ∈ U, x ⊓ y ∈ V}, isDIdeal_himp V.isDIdeal⟩
  compl U := ⟨{x : P | ∀ y ∈ U, x ⊓ y ∈ (⊥ : DIdeal P)}, isDIdeal_himp (⊥ : DIdeal P).isDIdeal⟩
  le_himp_iff U V W := by
    refine ⟨fun h z hz ↦ ?_, fun h x hx y hy ↦ h ⟨U.lower inf_le_left hx, V.lower inf_le_right hy⟩⟩
    have hzz : z ⊓ z ∈ W := h hz.1 z hz.2
    simpa only [inf_idem] using hzz
  himp_bot _ := rfl

/-- Membership in `sInf 𝒮` for `𝒮 : Set (DIdeal P)`. -/
@[simp, grind =]
theorem mem_sInf_iff {𝒮 : Set (DIdeal P)} {x : P} :
    x ∈ sInf 𝒮 ↔ ∀ I ∈ 𝒮, x ∈ I :=
  Set.mem_iInter₂

/-- Membership in `I ⊓ J` is set intersection. -/
@[simp, grind =]
theorem mem_inf_iff {I J : DIdeal P} {x : P} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Every element of `P` belongs to `⊤ : DIdeal P`. -/
@[simp]
theorem mem_top (x : P) : x ∈ (⊤ : DIdeal P) := Set.mem_univ x

/-- Explicit membership characterization for the frame Heyting implication on `DIdeal P`. -/
@[simp, grind =]
theorem mem_himp_iff {U V : DIdeal P} {x : P} :
    x ∈ U ⇨ V ↔ ∀ y ∈ U, x ⊓ y ∈ V := Iff.rfl

/-- In a meet-semilattice with bottom, `⊥ : P` belongs to every distributive ideal. -/
theorem bot_mem [OrderBot P] (I : DIdeal P) : (⊥ : P) ∈ I :=
  I.mem_of_isDistributiveSubsetJoin (Set.empty_subset _) isDistributiveSubsetJoin_empty

variable (P) in
/-- The distributive-ideal closure operator on subsets of `P`. -/
@[expose]
def dIdealClosure : ClosureOperator (Set P) where
  toFun S := ⋂ (I : DIdeal P) (_ : S ⊆ (I : Set P)), (I : Set P)
  monotone' _ _ hST _ hx := Set.mem_iInter₂.mpr fun I hTI ↦
    (Set.mem_iInter₂.mp hx) I (hST.trans hTI)
  le_closure' _ _ hx := Set.mem_iInter₂.mpr fun _ hSI ↦ hSI hx
  idempotent' S := by
    refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.mpr fun I hSI ↦
      (Set.mem_iInter₂.mp hx) I fun y hy ↦ (Set.mem_iInter₂.mp hy) I hSI)
      (fun _ hx ↦ Set.mem_iInter₂.mpr fun _ hI ↦ hI hx)

/-- Evaluation of `dIdealClosure`. -/
theorem dIdealClosure_apply (S : Set P) :
    dIdealClosure P S = ⋂ (I : DIdeal P) (_ : S ⊆ (I : Set P)), (I : Set P) := rfl

/-- Extensiveness of `dIdealClosure`. -/
theorem subset_dIdealClosure (S : Set P) : S ⊆ dIdealClosure P S :=
  (dIdealClosure P).le_closure S

/-- The distributive-ideal closure of any subset is a distributive ideal. -/
theorem isDIdeal_dIdealClosure (S : Set P) : IsDIdeal (dIdealClosure P S) := by
  rw [dIdealClosure_apply]
  have hEq : (⋂ (I : DIdeal P) (_ : S ⊆ (I : Set P)), (I : Set P)) =
      ⋂₀ {T : Set P | ∃ I : DIdeal P, S ⊆ (I : Set P) ∧ (I : Set P) = T} := by ext x; simp
  rw [hEq]
  exact isDIdeal_sInter (fun _ ⟨I, _, hEq'⟩ ↦ hEq' ▸ I.isDIdeal)

/-- The supremum of a family of D-ideals equals the `dIdealClosure` of their union. -/
theorem coe_sSup_eq_dIdealClosure (𝒮 : Set (DIdeal P)) :
    ((sSup 𝒮 : DIdeal P) : Set P) = dIdealClosure P (⋃ I ∈ 𝒮, (I : Set P)) := by
  let K : DIdeal P := ⟨dIdealClosure P (⋃ I ∈ 𝒮, (I : Set P)), isDIdeal_dIdealClosure _⟩
  have hEq : sSup 𝒮 = K := by
    refine le_antisymm (sSup_le fun I hI x hx ↦
      subset_dIdealClosure _ (Set.mem_biUnion hI hx)) ?_
    change dIdealClosure P (⋃ I ∈ 𝒮, (I : Set P)) ⊆ ((sSup 𝒮 : DIdeal P) : Set P)
    rw [dIdealClosure_apply]
    intro x hx
    exact (Set.mem_iInter₂.mp hx) (sSup 𝒮) fun y hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨I, hI, hyI⟩
      exact (le_def.mp (le_sSup hI)) hyI
  rw [hEq, coe_mk]

variable (P) in
/-- The principal distributive ideal embedding `p ↦ Set.Iic p : P ↪o DIdeal P`. -/
@[expose]
def principal : P ↪o DIdeal P where
  toFun x := ⟨Set.Iic x, isDIdeal_Iic x⟩
  inj' x y h := by
    have hSub : Set.Iic x = Set.Iic y := congrArg (fun I : DIdeal P ↦ (I : Set P)) h
    have hx : x ∈ Set.Iic y := hSub ▸ (le_rfl : x ≤ x)
    have hy : y ∈ Set.Iic x := hSub.symm ▸ (le_rfl : y ≤ y)
    exact le_antisymm hx hy
  map_rel_iff' := ⟨fun h ↦ (le_def.mp h) (le_rfl : _ ≤ _), fun hxy _ hz ↦ hz.trans hxy⟩

variable (P) in
/-- Definitional unfolding of `DIdeal.principal`. -/
theorem principal_def :
    ⇑(principal P) = fun x : P ↦ (⟨Set.Iic x, isDIdeal_Iic x⟩ : DIdeal P) := rfl

/-- Membership in a principal distributive ideal. -/
@[simp, grind =]
theorem mem_principal_iff {x y : P} : y ∈ principal P x ↔ y ≤ x := Iff.rfl

/-- Order characterization for `principal P x ≤ I`. -/
@[simp, grind =]
theorem principal_le_iff {x : P} {I : DIdeal P} : principal P x ≤ I ↔ x ∈ I :=
  ⟨fun h ↦ (le_def.mp h) (le_rfl : x ≤ x), fun hx _ hy ↦ I.lower hy hx⟩

/-- `DIdeal.principal` preserves binary meets. -/
@[simp, grind =]
theorem principal_inf (x y : P) : principal P (x ⊓ y) = principal P x ⊓ principal P y := by
  ext z; simp [le_inf_iff]

/-- `DIdeal.principal` preserves `⊤` when `P` has a top element. -/
@[simp, grind =]
theorem principal_top [OrderTop P] : principal P (⊤ : P) = ⊤ := by
  ext z; simp

/-- `DIdeal.principal` preserves `⊥` when `P` has a bottom element. -/
@[simp, grind =]
theorem principal_bot [OrderBot P] : principal P (⊥ : P) = ⊥ :=
  le_antisymm (principal_le_iff.mpr (bot_mem ⊥)) bot_le

variable (P) in
/-- The principal embedding bundled as an `InfHom P (DIdeal P)`. -/
@[expose]
def principalInfHom : InfHom P (DIdeal P) where
  toFun := principal P
  map_inf' := principal_inf

variable (P) in
/-- Evaluation of `principalInfHom`. -/
@[simp, grind =]
theorem principalInfHom_apply (x : P) : principalInfHom P x = principal P x := rfl

variable (P) in
/-- The principal embedding bundled as an `InfTopHom P (DIdeal P)`. -/
@[expose]
def principalInfTopHom [OrderTop P] : InfTopHom P (DIdeal P) where
  toFun := principal P
  map_inf' := principal_inf
  map_top' := principal_top

variable (P) in
/-- Evaluation of `principalInfTopHom`. -/
@[simp, grind =]
theorem principalInfTopHom_apply [OrderTop P] (x : P) :
    principalInfTopHom P x = principal P x := rfl

/-- Join-density of principal D-ideals: every `I : DIdeal P` is `⨆ x ∈ I, principal P x`. -/
theorem eq_biSup_principal (I : DIdeal P) : I = ⨆ x ∈ I, principal P x :=
  le_antisymm (fun x hx ↦ le_def.mp (le_iSup₂_of_le (α := DIdeal P) x hx le_rfl)
    (le_rfl : x ≤ x)) (iSup₂_le (α := DIdeal P) fun _ hx ↦ principal_le_iff.mpr hx)

/-- `DIdeal.principal P` is join-dense in `DIdeal P`. -/
theorem isJoinDense_principal : IsJoinDense (principal P) := fun I ↦ ⟨(I : Set P), by
  have hEq : sSup (principal P '' (I : Set P)) = I := by
    rw [sSup_image]; exact (eq_biSup_principal I).symm
  simpa only [hEq] using isLUB_sSup (principal P '' (I : Set P))⟩

/-- `DIdeal.principal` preserves every distributive subset join. -/
theorem isLUB_principal_of_isDistributiveSubsetJoin {S : Set P} {a : P}
    (h : IsDistributiveSubsetJoin S a) :
    IsLUB (principal P '' S) (principal P a) :=
  ⟨fun _ ⟨_, hs, hEq⟩ ↦ hEq ▸ (principal P).monotone (h.1.1 hs),
   fun I hI ↦ principal_le_iff.mpr (I.mem_of_isDistributiveSubsetJoin
    (fun _ hs ↦ principal_le_iff.mp (hI (Set.mem_image_of_mem (principal P) hs))) h)⟩

/-- Supremum equation for distributive subset joins under `DIdeal.principal`. -/
theorem biSup_principal_of_isDistributiveSubsetJoin {S : Set P} {a : P}
    (h : IsDistributiveSubsetJoin S a) :
    (⨆ s ∈ S, principal P s) = principal P a := by
  rw [← sSup_image]
  exact (isLUB_principal_of_isDistributiveSubsetJoin h).sSup_eq

/-- Exact Bruns–Lakser characterization: a subset `S ⊆ P` has distributive join `a` if and only
if `principal P a` is the least upper bound of `principal P '' S` in `DIdeal P`. -/
theorem isDistributiveSubsetJoin_iff_isLUB_principal {S : Set P} {a : P} :
    IsDistributiveSubsetJoin S a ↔ IsLUB (principal P '' S) (principal P a) := by
  refine ⟨isLUB_principal_of_isDistributiveSubsetJoin, fun h ↦ ?_⟩
  have hEq : principal P a = ⨆ s ∈ S, principal P s := by rw [← sSup_image]; exact h.sSup_eq.symm
  refine ⟨⟨fun s hs ↦ (principal P).le_iff_le.mp (h.1 (Set.mem_image_of_mem _ hs)),
    fun u hu ↦ (principal P).le_iff_le.mp (h.2 fun _ ⟨_, hs, hEq'⟩ ↦
      hEq' ▸ (principal P).monotone (hu hs))⟩, fun b ↦ ?_⟩
  have hInf : principal P (b ⊓ a) = ⨆ s ∈ S, principal P (b ⊓ s) := by
    rw [principal_inf, hEq, inf_iSup_eq]
    exact iSup_congr fun s ↦ by rw [inf_iSup_eq]; exact iSup_congr fun _ ↦ (principal_inf b s).symm
  refine ⟨fun _ ⟨s, hs, hEq'⟩ ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← hEq']
    exact (principal P).le_iff_le.mp (hInf ▸ le_iSup₂_of_le (α := DIdeal P) s hs le_rfl)
  · exact (principal P).le_iff_le.mp (hInf ▸ iSup₂_le (α := DIdeal P) fun s hs ↦
      (principal P).monotone (hu (Set.mem_image_of_mem (b ⊓ ·) hs)))

end DIdeal

end DistributiveJoins

/-! ### Section 3: Bruns–Lakser Universal Frame Property -/

section UniversalFrameHull

variable {P : Type*} {F : Type*} [SemilatticeInf P] [OrderTop P] [Order.Frame F]

/-- The canonical frame homomorphism `DIdeal P → F` induced by a distributive-join-preserving
`InfTopHom P F`, defined by `I ↦ ⨆ x ∈ I, f x`. -/
@[expose]
def DIdeal.liftFrameHom (f : InfTopHom P F)
    (hf : ∀ (S : Set P) (a : P), IsDistributiveSubsetJoin S a → f a = ⨆ s ∈ S, f s) :
    FrameHom (DIdeal P) F where
  toFun I := ⨆ x ∈ I, f x
  map_inf' I J := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun x hx ↦ ?_
      rw [DIdeal.mem_inf_iff] at hx
      exact le_inf (le_iSup₂_of_le x hx.1 le_rfl) (le_iSup₂_of_le x hx.2 le_rfl)
    · rw [iSup_inf_eq]
      refine iSup_le fun x ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun hx ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun y ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hy ↦ ?_
      rw [← map_inf]
      have hxy : x ⊓ y ∈ I ⊓ J := ⟨I.lower inf_le_left hx, J.lower inf_le_right hy⟩
      exact le_iSup₂_of_le (x ⊓ y) hxy le_rfl
  map_top' := by
    refine le_antisymm le_top ?_
    calc (⊤ : F) = f ⊤ := (map_top f).symm
      _ ≤ ⨆ x ∈ (⊤ : DIdeal P), f x := le_iSup₂_of_le ⊤ (DIdeal.mem_top ⊤) le_rfl
  map_sSup' 𝒮 := by
    refine le_antisymm ?_ ?_
    · set c : F := ⨆ I ∈ 𝒮, ⨆ x ∈ I, f x
      have hK : IsDIdeal {x : P | f x ≤ c} := by
        refine ⟨fun x' x hxx' hx ↦ (OrderHomClass.mono f hxx').trans hx, fun S a hS hJoin ↦ ?_⟩
        change f a ≤ c
        rw [hf S a hJoin]
        exact iSup₂_le fun s hs ↦ hS hs
      let K : DIdeal P := ⟨{x : P | f x ≤ c}, hK⟩
      have hLe : sSup 𝒮 ≤ K := sSup_le fun I hI x hx ↦
        le_iSup₂_of_le I hI (le_iSup₂_of_le x hx le_rfl)
      rw [sSup_image]
      exact iSup₂_le fun x hx ↦ (DIdeal.le_def.mp hLe) hx
    · rw [sSup_image]
      exact iSup₂_le fun I hI ↦ iSup₂_le fun x hx ↦
        le_iSup₂_of_le x (DIdeal.le_def.mp (le_sSup hI) hx) le_rfl

/-- Evaluation formula for `DIdeal.liftFrameHom`. -/
theorem DIdeal.liftFrameHom_apply (f : InfTopHom P F)
    (hf : ∀ (S : Set P) (a : P), IsDistributiveSubsetJoin S a → f a = ⨆ s ∈ S, f s)
    (I : DIdeal P) : DIdeal.liftFrameHom f hf I = ⨆ x ∈ I, f x := rfl

/-- `DIdeal.liftFrameHom` extends `f` on principal D-ideals. -/
@[simp, grind =]
theorem DIdeal.liftFrameHom_principal (f : InfTopHom P F)
    (hf : ∀ (S : Set P) (a : P), IsDistributiveSubsetJoin S a → f a = ⨆ s ∈ S, f s)
    (p : P) : DIdeal.liftFrameHom f hf (DIdeal.principal P p) = f p :=
  le_antisymm (iSup₂_le fun _ hx ↦ OrderHomClass.mono f hx) (le_iSup₂_of_le p le_rfl le_rfl)

/-- Bruns–Lakser Universal Frame Hull Theorem: for every bounded-above meet-semilattice `P`,
every frame `F`, and every `InfTopHom P F` preserving all distributive subset joins, there exists
a unique frame homomorphism `g : FrameHom (DIdeal P) F` extending `f` along `DIdeal.principal`. -/
theorem brunsLakser_distributiveCompleteHull_universal (f : InfTopHom P F)
    (hf : ∀ (S : Set P) (a : P), IsDistributiveSubsetJoin S a → f a = ⨆ s ∈ S, f s) :
    ∃! g : FrameHom (DIdeal P) F, ∀ p : P, g (DIdeal.principal P p) = f p := by
  refine ⟨DIdeal.liftFrameHom f hf, DIdeal.liftFrameHom_principal f hf, fun g hg ↦ ?_⟩
  ext I
  conv_lhs => rw [DIdeal.eq_biSup_principal I]
  rw [map_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [map_iSup]
  exact iSup_congr fun _ ↦ hg x

/-- Equivalence between frame homomorphisms out of `DIdeal P` and distributive-join-preserving
`InfTopHom`s out of `P`. -/
@[expose]
def DIdeal.frameHomEquivDistributiveInfTopHom :
    FrameHom (DIdeal P) F ≃
      {f : InfTopHom P F // ∀ (S : Set P) (a : P), IsDistributiveSubsetJoin S a →
        f a = ⨆ s ∈ S, f s} where
  toFun g :=
    ⟨g.toInfTopHom.comp (DIdeal.principalInfTopHom P), fun S a hJoin ↦ by
      change g (DIdeal.principal P a) = ⨆ s ∈ S, g (DIdeal.principal P s)
      rw [← DIdeal.biSup_principal_of_isDistributiveSubsetJoin hJoin, map_iSup]
      exact iSup_congr fun s ↦ map_iSup _ _⟩
  invFun f := DIdeal.liftFrameHom f.1 f.2
  left_inv g := by
    ext I
    change ⨆ x ∈ I, g (DIdeal.principal P x) = g I
    conv_rhs => rw [DIdeal.eq_biSup_principal I]
    rw [map_iSup]
    exact (iSup_congr fun x ↦ map_iSup g _).symm
  right_inv f := Subtype.ext <| by ext p; exact DIdeal.liftFrameHom_principal f.1 f.2 p

end UniversalFrameHull

/-! ### Section 4: Bruns–Lakser Characterization of Injective Objects in `SemilatInfCat` -/

section SemilatInfInjective

universe u

private inductive TwoSemilat : Type u
  | bot
  | top
  deriving DecidableEq

private instance : SemilatticeInf TwoSemilat.{u} where
  le a b := match a, b with
    | .bot, _ => True
    | .top, .top => True
    | .top, .bot => False
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_antisymm a b := by cases a <;> cases b <;> simp
  inf a b := match a, b with
    | .top, .top => .top
    | _, _ => .bot
  inf_le_left a b := by cases a <;> cases b <;> trivial
  inf_le_right a b := by cases a <;> cases b <;> trivial
  le_inf a b c := by cases a <;> cases b <;> cases c <;> simp

private instance : OrderTop TwoSemilat.{u} where
  top := .top
  le_top a := by cases a <;> trivial

private def twoSemilatHom {X : SemilatInfCat.{u}} (x : X) :
    SemilatInfCat.of TwoSemilat.{u} ⟶ X :=
  ConcreteCategory.ofHom (C := SemilatInfCat.{u})
    { toFun := fun b ↦ match b with | .top => ⊤ | .bot => x
      map_inf' := fun a b ↦ by
        cases a <;> cases b
        · exact (inf_idem x).symm
        · exact (inf_top_eq x).symm
        · exact (top_inf_eq x).symm
        · exact (inf_top_eq (⊤ : X)).symm
      map_top' := rfl }

/-- Monomorphisms in `SemilatInfCat` coincide with injective homomorphisms. -/
theorem semilatInfCat_mono_iff_injective {X Y : SemilatInfCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective (ConcreteCategory.hom f) := by
  constructor
  · intro hf x₁ x₂ hx
    have hEq : twoSemilatHom x₁ ≫ f = twoSemilatHom x₂ ≫ f := by
      apply ConcreteCategory.hom_ext
      intro b
      cases b
      · change ConcreteCategory.hom f (ConcreteCategory.hom (twoSemilatHom x₁) TwoSemilat.bot) =
          ConcreteCategory.hom f (ConcreteCategory.hom (twoSemilatHom x₂) TwoSemilat.bot)
        exact hx
      · change ConcreteCategory.hom f (ConcreteCategory.hom (twoSemilatHom x₁) TwoSemilat.top) =
          ConcreteCategory.hom f (ConcreteCategory.hom (twoSemilatHom x₂) TwoSemilat.top)
        rfl
    exact congrArg (fun φ : SemilatInfCat.of TwoSemilat.{u} ⟶ X ↦
      ConcreteCategory.hom φ TwoSemilat.bot) ((cancel_mono f).mp hEq)
  · intro hf
    refine ⟨fun {Z} g₁ g₂ hEq ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_⟩
    exact hf (congrArg (fun φ : Z ⟶ Y ↦ ConcreteCategory.hom φ z) hEq)

private theorem reflects_le_of_mono {X Y : SemilatInfCat.{u}} (i : X ⟶ Y) [Mono i]
    {x₁ x₂ : X} (h : ConcreteCategory.hom i x₁ ≤ ConcreteCategory.hom i x₂) : x₁ ≤ x₂ := by
  have hInj : Function.Injective (ConcreteCategory.hom i) :=
    (semilatInfCat_mono_iff_injective i).mp inferInstance
  exact inf_eq_left.mp (hInj (by rw [map_inf, inf_eq_left.mpr h]))

/-- Every frame defines an injective object in `SemilatInfCat`. -/
theorem injective_semilatInfCat_of_frame (M : Type u) [Order.Frame M] :
    Injective (SemilatInfCat.of M) := by
  refine ⟨fun {X Y} f i hi ↦ ?_⟩
  let fHom : InfTopHom X M := ConcreteCategory.hom f
  let iHom : InfTopHom X Y := ConcreteCategory.hom i
  let gFun : Y → M := fun y ↦ ⨆ (x : X) (_ : iHom x ≤ y), fHom x
  have hgMono : Monotone gFun := fun y₁ y₂ hy ↦
    iSup₂_le fun x hx ↦ le_iSup₂_of_le x (hx.trans hy) le_rfl
  let g : Y ⟶ SemilatInfCat.of M :=
    ConcreteCategory.ofHom (C := SemilatInfCat.{u})
      { toFun := gFun
        map_inf' := fun y₁ y₂ ↦ by
          refine le_antisymm (le_inf (hgMono inf_le_left) (hgMono inf_le_right)) ?_
          dsimp only [gFun]
          rw [iSup_inf_eq]
          refine iSup_le fun x₁ ↦ ?_
          rw [iSup_inf_eq]
          refine iSup_le fun hx₁ ↦ ?_
          rw [inf_iSup_eq]
          refine iSup_le fun x₂ ↦ ?_
          rw [inf_iSup_eq]
          refine iSup_le fun hx₂ ↦ ?_
          have hx₁₂ : iHom (x₁ ⊓ x₂) ≤ y₁ ⊓ y₂ := by rw [map_inf]; exact inf_le_inf hx₁ hx₂
          rw [← map_inf]
          exact le_iSup₂_of_le (x₁ ⊓ x₂) hx₁₂ le_rfl
        map_top' := le_antisymm le_top <|
          (map_top fHom).symm.le.trans (le_iSup₂_of_le (⊤ : X) le_top le_rfl) }
  refine ⟨g, ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
  have hL : ConcreteCategory.hom (i ≫ g) x = gFun (iHom x) := rfl
  have hR : ConcreteCategory.hom f x = fHom x := rfl
  rw [hL, hR]
  exact le_antisymm (iSup₂_le fun x' hx' ↦ OrderHomClass.mono fHom (reflects_le_of_mono i hx'))
    (le_iSup₂_of_le x le_rfl le_rfl)

/-- Every `DIdeal M` is an injective object in `SemilatInfCat`. -/
theorem injective_semilatInfCat_dIdeal (M : Type u) [SemilatticeInf M] :
    Injective (SemilatInfCat.of (DIdeal M)) :=
  injective_semilatInfCat_of_frame (DIdeal M)

private theorem retract_dIdeal_sSup_isLUB {M : Type u} [SemilatticeInf M] [OrderTop M]
    (rHom : InfTopHom (DIdeal M) M) (hrp : ∀ x : M, rHom (DIdeal.principal M x) = x)
    (S : Set M) : IsLUB S (rHom (⨆ x ∈ S, DIdeal.principal M x)) := by
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 : DIdeal.principal M x ≤ ⨆ y ∈ S, DIdeal.principal M y :=
      le_iSup₂_of_le (α := DIdeal M) x hx le_rfl
    have h2 : rHom (DIdeal.principal M x) ≤ rHom (⨆ y ∈ S, DIdeal.principal M y) :=
      OrderHomClass.mono rHom h1
    rwa [hrp x] at h2
  · have h1 : (⨆ y ∈ S, DIdeal.principal M y) ≤ DIdeal.principal M u :=
      iSup₂_le (α := DIdeal M) fun y hy ↦ (DIdeal.principal M).monotone (hu hy)
    have h2 : rHom (⨆ y ∈ S, DIdeal.principal M y) ≤ rHom (DIdeal.principal M u) :=
      OrderHomClass.mono rHom h1
    rwa [hrp u] at h2

private theorem retract_dIdeal_distrib {M : Type u} [SemilatticeInf M] [OrderTop M]
    (rHom : InfTopHom (DIdeal M) M) (hrp : ∀ x : M, rHom (DIdeal.principal M x) = x)
    (a : M) (S : Set M) :
    a ⊓ rHom (⨆ x ∈ S, DIdeal.principal M x) =
      rHom (⨆ y ∈ (a ⊓ ·) '' S, DIdeal.principal M y) := by
  conv_lhs => rw [← hrp a, ← map_inf]
  have hEq : DIdeal.principal M a ⊓ ⨆ x ∈ S, DIdeal.principal M x =
      ⨆ y ∈ (a ⊓ ·) '' S, DIdeal.principal M y := by
    calc DIdeal.principal M a ⊓ ⨆ x ∈ S, DIdeal.principal M x
        = ⨆ x, DIdeal.principal M a ⊓ ⨆ (_ : x ∈ S), DIdeal.principal M x := by rw [inf_iSup_eq]
      _ = ⨆ x ∈ S, DIdeal.principal M a ⊓ DIdeal.principal M x :=
        iSup_congr fun x ↦ by rw [inf_iSup_eq]
      _ = ⨆ x ∈ S, DIdeal.principal M (a ⊓ x) :=
        iSup_congr fun x ↦ iSup_congr fun _ ↦ (DIdeal.principal_inf a x).symm
      _ = ⨆ y ∈ (a ⊓ ·) '' S, DIdeal.principal M y := le_antisymm
        (iSup₂_le (α := DIdeal M) fun x hx ↦
          le_iSup₂_of_le (α := DIdeal M) (a ⊓ x) (Set.mem_image_of_mem _ hx) le_rfl)
        (iSup₂_le (α := DIdeal M) fun y hy ↦ by
          rcases hy with ⟨x, hx, rfl⟩
          exact le_iSup₂_of_le (α := DIdeal M) x hx le_rfl)
  rw [hEq]

private def frameOfRetractDIdeal {M : Type u} [hInf : SemilatticeInf M] [hTop : OrderTop M]
    (rHom : InfTopHom (DIdeal M) M) (hrp : ∀ x : M, rHom (DIdeal.principal M x) = x) :
    {F : Order.Frame M // F.toSemilatticeInf = hInf ∧ HEq F.toOrderTop hTop} :=
  let sSupOp : Set M → M := fun S ↦ rHom (⨆ x ∈ S, DIdeal.principal M x)
  let hLUB : ∀ S : Set M, IsLUB S (sSupOp S) := retract_dIdeal_sSup_isLUB rHom hrp
  let cl : CompleteLattice M :=
    { toSemilatticeInf := hInf
      top := ⊤
      le_top := hTop.le_top
      sup := fun a b ↦ sSupOp {a, b}
      le_sup_left := fun a b ↦ (hLUB {a, b}).1 (by simp)
      le_sup_right := fun a b ↦ (hLUB {a, b}).1 (by simp)
      sup_le := fun a b c hac hbc ↦ (hLUB {a, b}).2 (by rintro x (rfl | rfl) <;> assumption)
      sSup := sSupOp
      isLUB_sSup := hLUB
      sInf := fun S ↦ sSupOp (lowerBounds S)
      isGLB_sInf := fun S ↦
        ⟨fun _ hx ↦ (hLUB (lowerBounds S)).2 fun _ hy ↦ hy hx,
         fun _ hx ↦ (hLUB (lowerBounds S)).1 hx⟩
      bot := sSupOp ∅
      bot_le := fun _ ↦ (hLUB ∅).2 (by simp) }
  let minAx : @Order.Frame.MinimalAxioms M cl :=
    { inf_sSup_le_iSup_inf := fun a S ↦ by
        let : CompleteLattice M := cl
        change a ⊓ sSupOp S ≤ ⨆ b ∈ S, a ⊓ b
        rw [retract_dIdeal_distrib rHom hrp a S]
        refine (hLUB ((a ⊓ ·) '' S)).2 ?_
        rintro _ ⟨b, hb, rfl⟩
        exact le_iSup₂_of_le b hb le_rfl }
  ⟨@Order.Frame.ofMinimalAxioms M cl minAx, rfl, HEq.rfl⟩

/-- Bruns–Lakser Necessity Theorem: if `SemilatInfCat.of M` is injective in `SemilatInfCat`, then
its meet-semilattice and top structure extends to an `Order.Frame`. -/
theorem exists_frame_of_injective_semilatInfCat (M : Type u) [hInf : SemilatticeInf M]
    [hTop : OrderTop M] [Injective (SemilatInfCat.of M)] :
    Nonempty {F : Order.Frame M // F.toSemilatticeInf = hInf ∧ HEq F.toOrderTop hTop} := by
  let ι : SemilatInfCat.of M ⟶ SemilatInfCat.of (DIdeal M) :=
    ConcreteCategory.ofHom (C := SemilatInfCat.{u}) (DIdeal.principalInfTopHom M)
  have hInjι : Function.Injective (ConcreteCategory.hom ι) := (DIdeal.principal M).injective
  have : Mono ι := (semilatInfCat_mono_iff_injective ι).mpr hInjι
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 (SemilatInfCat.of M)) ι
  let rHom : InfTopHom (DIdeal M) M := ConcreteCategory.hom r
  have hrp : ∀ x : M, rHom (DIdeal.principal M x) = x := fun x ↦
    congrArg (fun φ : SemilatInfCat.of M ⟶ SemilatInfCat.of M ↦ ConcreteCategory.hom φ x) hr
  exact ⟨frameOfRetractDIdeal rHom hrp⟩

/-- Full bidirectional Bruns–Lakser Characterization Theorem (1970, Theorem 1):
an object `SemilatInfCat.of M` is injective in `SemilatInfCat` if and only if its meet-semilattice
and top structure extends to an `Order.Frame`. -/
theorem injective_semilatInfCat_iff_exists_frame (M : Type u) [hInf : SemilatticeInf M]
    [hTop : OrderTop M] :
    Injective (SemilatInfCat.of M) ↔
      Nonempty {F : Order.Frame M // F.toSemilatticeInf = hInf ∧ HEq F.toOrderTop hTop} := by
  constructor
  · intro _; exact exists_frame_of_injective_semilatInfCat M
  · rintro ⟨⟨F, hFInf, hFTop⟩⟩
    have hObj : @SemilatInfCat.of M F.toSemilatticeInf F.toOrderTop =
        @SemilatInfCat.of M hInf hTop := by cases hFInf; cases hFTop; rfl
    rw [← hObj]
    exact @injective_semilatInfCat_of_frame M F

/-- Bruns–Lakser Essentiality Theorem: the principal embedding into `DIdeal M` is an essential
monomorphism in `SemilatInfCat`. -/
theorem isEssentialMono_dIdealPrincipal (M : Type u) [SemilatticeInf M] [OrderTop M] :
    TauCeti.IsEssentialMono
      (ConcreteCategory.ofHom (C := SemilatInfCat.{u}) (DIdeal.principalInfTopHom M) :
        SemilatInfCat.of M ⟶ SemilatInfCat.of (DIdeal M)) := by
  let ι : SemilatInfCat.of M ⟶ SemilatInfCat.of (DIdeal M) :=
    ConcreteCategory.ofHom (C := SemilatInfCat.{u}) (DIdeal.principalInfTopHom M)
  have hInjι : Function.Injective (ConcreteCategory.hom ι) := (DIdeal.principal M).injective
  have hMonoι : Mono ι := (semilatInfCat_mono_iff_injective ι).mpr hInjι
  refine ⟨hMonoι, fun {Z} g hMonoComp ↦ ?_⟩
  let gHom : InfTopHom (DIdeal M) Z := ConcreteCategory.hom g
  have hCompInj : Function.Injective (fun x : M ↦ gHom (DIdeal.principal M x)) :=
    (semilatInfCat_mono_iff_injective (ι ≫ g)).mp hMonoComp
  rw [semilatInfCat_mono_iff_injective]
  have hSub : ∀ I J : DIdeal M, gHom I = gHom J → I ≤ J := by
    intro I J hIJ
    refine DIdeal.le_def.mpr fun a haI ↦ ?_
    let S : Set M := {x : M | x ≤ a ∧ x ∈ J}
    have hStep : ∀ b : M, IsLUB ((b ⊓ ·) '' S) (b ⊓ a) := by
      intro b
      refine ⟨fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ inf_le_inf_left b hx.1, fun u hu ↦ ?_⟩
      have hbaI : DIdeal.principal M (b ⊓ a) ≤ I :=
        DIdeal.principal_le_iff.mpr (I.lower inf_le_right haI)
      have hbaJ : DIdeal.principal M (b ⊓ a) ⊓ J ≤ DIdeal.principal M u := by
        refine DIdeal.le_def.mpr fun z hz ↦ ?_
        have hzP : z ∈ DIdeal.principal M (b ⊓ a) := hz.1
        rw [DIdeal.mem_principal_iff] at hzP
        have hbz : b ⊓ z = z := inf_eq_right.mpr (hzP.trans inf_le_left)
        exact DIdeal.mem_principal_iff.mpr (hbz ▸ hu ⟨z, ⟨hzP.trans inf_le_right, hz.2⟩, rfl⟩)
      have hgLe : gHom (DIdeal.principal M (b ⊓ a)) ≤ gHom (DIdeal.principal M u) := by
        have h1 : gHom (DIdeal.principal M (b ⊓ a)) =
            gHom (DIdeal.principal M (b ⊓ a)) ⊓ gHom I :=
          (inf_eq_left.mpr (OrderHomClass.mono gHom hbaI)).symm
        rw [h1, hIJ, ← map_inf]
        exact OrderHomClass.mono gHom hbaJ
      have hgEq : gHom (DIdeal.principal M (b ⊓ a)) =
          gHom (DIdeal.principal M ((b ⊓ a) ⊓ u)) := by
        calc gHom (DIdeal.principal M (b ⊓ a))
            = gHom (DIdeal.principal M (b ⊓ a)) ⊓ gHom (DIdeal.principal M u) :=
              (inf_eq_left.mpr hgLe).symm
          _ = gHom (DIdeal.principal M (b ⊓ a) ⊓ DIdeal.principal M u) :=
            (map_inf gHom _ _).symm
          _ = gHom (DIdeal.principal M ((b ⊓ a) ⊓ u)) := by rw [← DIdeal.principal_inf]
      exact inf_eq_left.mp (hCompInj hgEq).symm
    have hJoin : IsDistributiveSubsetJoin S a :=
      ⟨by simpa only [top_inf_eq, Set.image_id'] using hStep ⊤, hStep⟩
    have hSJ : S ⊆ (J : Set M) := fun _ hx ↦ hx.2
    exact J.mem_of_isDistributiveSubsetJoin hSJ hJoin
  intro I J hIJ
  exact le_antisymm (hSub I J hIJ) (hSub J I hIJ.symm)

/-- Uniqueness of injective hulls in `SemilatInfCat`: every essential monomorphism from `M` into
an injective object `E` is isomorphic over `M` to the Bruns–Lakser frame hull `DIdeal M`. -/
theorem injectiveHull_semilatInfCat_unique_iso (M : Type u) [SemilatticeInf M] [OrderTop M]
    {E : SemilatInfCat.{u}} [Injective E]
    (e : SemilatInfCat.of M ⟶ E) (he : TauCeti.IsEssentialMono e) :
    ∃ φ : SemilatInfCat.of (DIdeal M) ≅ E,
      (ConcreteCategory.ofHom (C := SemilatInfCat.{u}) (DIdeal.principalInfTopHom M) :
        SemilatInfCat.of M ⟶ SemilatInfCat.of (DIdeal M)) ≫ φ.hom = e := by
  have : Injective (SemilatInfCat.of (DIdeal M)) := injective_semilatInfCat_dIdeal M
  exact (isEssentialMono_dIdealPrincipal M).exists_iso he

end SemilatInfInjective

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- `Order.AboveTwoChain` embeds essentially into its injective frame hull `DIdeal`. -/
theorem isEssentialMono_dIdealPrincipal_aboveTwoChain :
    TauCeti.IsEssentialMono
      (ConcreteCategory.ofHom (C := SemilatInfCat.{0})
        (DIdeal.principalInfTopHom Order.AboveTwoChain) :
        SemilatInfCat.of Order.AboveTwoChain ⟶
          SemilatInfCat.of (DIdeal Order.AboveTwoChain)) :=
  isEssentialMono_dIdealPrincipal Order.AboveTwoChain

/-- `DIdeal Order.AboveTwoChain` is injective in `SemilatInfCat`. -/
theorem injective_semilatInfCat_dIdeal_aboveTwoChain :
    Injective (SemilatInfCat.of (DIdeal Order.AboveTwoChain)) :=
  injective_semilatInfCat_dIdeal Order.AboveTwoChain

/-- `Order.AboveTwoChain` lacks binary joins and is therefore not injective in `SemilatInfCat`. -/
theorem not_injective_semilatInfCat_aboveTwoChain :
    ¬ Injective (SemilatInfCat.of Order.AboveTwoChain) := by
  intro _
  obtain ⟨⟨F, hFInf, _⟩⟩ := exists_frame_of_injective_semilatInfCat Order.AboveTwoChain
  apply Order.AboveTwoChain.not_exists_semilatticeSup
  exact ⟨F.toSemilatticeSup,
    congrArg (fun S : SemilatticeInf Order.AboveTwoChain ↦ S.toPartialOrder) hFInf⟩

/-- In `Order.NonDistribSixElem`, the binary join `elemA ⊔ elemB = top` is not a distributive
subset join. -/
theorem not_isDistributiveSubsetJoin_nonDistribSixElem :
    ¬ IsDistributiveSubsetJoin
      ({Order.NonDistribSixElem.elemA, Order.NonDistribSixElem.elemB} :
        Set Order.NonDistribSixElem)
      Order.NonDistribSixElem.top := by
  intro h
  have hLe : Order.NonDistribSixElem.elemT ⊓ Order.NonDistribSixElem.top ≤
      Order.NonDistribSixElem.bot := (h.isLUB_inf Order.NonDistribSixElem.elemT).2 (by
    rintro _ ⟨x, (rfl | rfl), rfl⟩ <;> decide)
  exact (by decide : ¬ (Order.NonDistribSixElem.elemT ⊓ Order.NonDistribSixElem.top ≤
    Order.NonDistribSixElem.bot)) hLe

/-- `Order.NonDistribSixElem` is not injective in `SemilatInfCat`. -/
theorem not_injective_semilatInfCat_nonDistribSixElem :
    ¬ Injective (SemilatInfCat.of Order.NonDistribSixElem) := by
  intro _
  obtain ⟨⟨F, hFInf, _⟩⟩ := exists_frame_of_injective_semilatInfCat Order.NonDistribSixElem
  have hDist : @IsDistribInf Order.NonDistribSixElem F.toSemilatticeInf :=
    @Order.instIsDistribInfOfDistribLattice Order.NonDistribSixElem F.toDistribLattice
  rw [hFInf] at hDist
  exact Order.not_isDistribInf_nonDistribSixElem hDist

/-- Separation of the Bruns–Lakser hull from the Dedekind–MacNeille completion: on the finite
non-distributive lattice `Order.NonDistribSixElem`, `DIdeal` is not order-isomorphic to
`DedekindCut`. -/
theorem not_orderIso_dIdeal_dedekindCut_nonDistribSixElem :
    IsEmpty (DIdeal Order.NonDistribSixElem ≃o DedekindCut Order.NonDistribSixElem) := by
  refine ⟨fun e ↦ ?_⟩
  let cl : CompleteLattice Order.NonDistribSixElem :=
    Fintype.toCompleteLattice Order.NonDistribSixElem
  let isoSelf : DedekindCut Order.NonDistribSixElem ≃o Order.NonDistribSixElem :=
    @dedekindCutOrderIsoSelf Order.NonDistribSixElem cl
  let φ : DIdeal Order.NonDistribSixElem ≃o Order.NonDistribSixElem := e.trans isoSelf
  exact Order.not_isDistribInf_nonDistribSixElem <|
    @Order.instIsDistribInfOfDistribLattice (DIdeal Order.NonDistribSixElem)
      DIdeal.instFrame.toDistribLattice |> (OrderIso.isDistribInf_iff φ).mp

/-- `Bool` is an injective object in `SemilatInfCat`. -/
theorem injective_semilatInfCat_bool : Injective (SemilatInfCat.of Bool) :=
  injective_semilatInfCat_of_frame Bool

/-- `Fin 3` is an injective object in `SemilatInfCat`. -/
theorem injective_semilatInfCat_fin3 : Injective (SemilatInfCat.of (Fin 3)) := by
  let cl : CompleteLattice (Fin 3) := Fintype.toCompleteLattice (Fin 3)
  let minAx : @Order.Frame.MinimalAxioms (Fin 3) cl :=
    { inf_sSup_le_iSup_inf := fun a S ↦ by
        let : CompleteLattice (Fin 3) := cl
        have hFin : ∃ b : Fin 3, (b ∈ S ∧ sSup S ≤ b) ∨ (S = ∅ ∧ sSup S = 0) := by
          by_cases hne : S.Nonempty
          · obtain ⟨b, hb⟩ := hne
            have hEx : ∃ m ∈ S, ∀ x ∈ S, x ≤ m := by
              by_cases h2 : (2 : Fin 3) ∈ S
              · exact ⟨2, h2, fun x _ ↦ by fin_cases x <;> decide⟩
              · by_cases h1 : (1 : Fin 3) ∈ S
                · refine ⟨1, h1, fun x hx ↦ ?_⟩
                  fin_cases x <;> first | decide | exact (h2 hx).elim
                · refine ⟨0, ?_, fun x hx ↦ ?_⟩
                  · fin_cases b <;> first | exact hb | exact (h1 hb).elim | exact (h2 hb).elim
                  · fin_cases x <;> first | decide | exact (h1 hx).elim | exact (h2 hx).elim
            obtain ⟨m, hmS, hmMax⟩ := hEx
            exact ⟨m, Or.inl ⟨hmS, sSup_le hmMax⟩⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            refine ⟨0, Or.inr ⟨hne, ?_⟩⟩
            rw [hne, sSup_empty]
            exact le_antisymm (bot_le : (⊥ : Fin 3) ≤ 0) bot_le
        obtain ⟨m, hm⟩ := hFin
        rcases hm with ⟨hmS, hmLe⟩ | ⟨_, hZero⟩
        · exact (inf_le_inf_left a hmLe).trans (le_iSup₂_of_le m hmS le_rfl)
        · rw [hZero]
          have hBot : a ⊓ (0 : Fin 3) = ⊥ := by
            have h0 : (0 : Fin 3) = ⊥ := rfl
            rw [h0, inf_bot_eq]
          rw [hBot]
          exact bot_le }
  let F : Order.Frame (Fin 3) := @Order.Frame.ofMinimalAxioms (Fin 3) cl minAx
  have hObj : @SemilatInfCat.of (Fin 3) F.toSemilatticeInf F.toOrderTop =
      SemilatInfCat.of (Fin 3) := rfl
  rw [← hObj]
  exact @injective_semilatInfCat_of_frame (Fin 3) F

/-- Concrete non-vacuity witness for `IsDistributiveSubsetJoin` on `Fin 3`. -/
theorem isDistributiveSubsetJoin_fin3_pair :
    IsDistributiveSubsetJoin ({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)) (1 : Fin 3) := by
  refine ⟨⟨?_, fun u hu ↦ hu (by simp)⟩, fun b ↦ ⟨?_, fun u hu ↦ hu ⟨1, by simp, rfl⟩⟩⟩
  · rintro x (rfl | rfl) <;> decide
  · rintro _ ⟨x, (rfl | rfl), rfl⟩ <;> fin_cases b <;> decide

/-- Concrete witness using `Order.iSup_fin_castSucc` on `Fin 3` in `DIdeal (Fin 3)`. -/
theorem dIdeal_iSup_fin3_principal_top :
    (⨆ i : Fin 3, DIdeal.principal (Fin 3) i) = ⊤ := by
  rw [Order.iSup_fin_castSucc (n := 2)]
  have hLast : (Fin.last 2 : Fin 3) = ⊤ := rfl
  rw [hLast, DIdeal.principal_top]
  exact sup_top_eq _

end Witnesses

end Order.MedianBrunsLakserRPO

