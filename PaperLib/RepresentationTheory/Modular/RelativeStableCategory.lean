module

public import PaperLib.RepresentationTheory.Modular.RelativeProjectiveTo
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Biproduct
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough

import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RingTheory.KrullSchmidt.Henselian

/-!
# The Relative Stable Category Modulo a Module

This module constructs the `M`-relative stable category `Rep.RelStableCategory M` obtained by
quotienting `Rep k G` by the two-sided morphism ideal `Rep.relStableIdeal M` of morphisms
factoring through relatively `M`-projective representations.

## Main declarations

- `Rep.relProjProperty`, `Rep.relProjProperty_def`, `Rep.relProjProperty_iff`, and closure
  instances (`ContainsZero`, `IsClosedUnderIsomorphisms`, `IsStableUnderRetracts`,
  `IsClosedUnderBinaryProducts`).
- `Rep.relStableIdeal`, `Rep.relStableIdeal_def`, `Rep.mem_relStableIdeal_iff`,
  `Rep.id_mem_relStableIdeal_iff`, `Rep.RelStableCategory`, `Rep.relStableFunctor`.
- `Rep.IsRelStableIso`, `Rep.isRelStableIso_def`, `Rep.isRelStableIso_iff`, and equivalence
  relation lemmas (`refl`, `symm`, `trans`, `of_iso`).
- `Rep.isRelStableIso_iff_exists_biprod`: direct-summand characterization over any commutative
  ring and monoid.
- `Rep.exists_finite_of_mem_relStableIdeal`, `Rep.isRelStableIso_iff_exists_biprod_finite`:
  finite-dimensional factorization and direct-summand characterization over a field for a finite
  group.
- Congruence under binary and finite biproducts (`biprod`, `biprod_left`, `biprod_right`,
  `isRelStableIso_biprod_of_isRelProjectiveTo_right`,
  `isRelStableIso_biprod_of_isRelProjectiveTo_left`, `isRelStableIso_zero_iff`, `biproduct`),
  tensor compatibility (`tprodLeft`, `tprodRight`, `tprod`, `tensorLeft`, `tensorRight`, `tensor`),
  Krull–Schmidt cancellation (`cancel_biprod_left`, `cancel_biprod_right`), and monotonicity in `M`
  (`of_retract_left`, `isRelStableIso_congr_left`, `of_projective_biprod`, `of_projective_stable`).
- Modular separation witnesses over `ZMod 2`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory _root_.TensorProduct MonoidAlgebra

universe u v w w'

namespace Rep

noncomputable section

section Core

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- The object property of representations in `Rep.{w} k G` that are projective relative to `M`. -/
@[expose]
def relProjProperty (M : Rep.{w} k G) : ObjectProperty (Rep.{w} k G) :=
  fun P ↦ IsRelProjectiveTo M P

/-- Definitional unfolding of `Rep.relProjProperty`. -/
theorem relProjProperty_def (M : Rep.{w} k G) :
    relProjProperty M = fun P ↦ IsRelProjectiveTo M P := rfl

/-- Membership in `Rep.relProjProperty M` is `Rep.IsRelProjectiveTo M`. -/
@[simp]
theorem relProjProperty_iff (M P : Rep.{w} k G) :
    relProjProperty M P ↔ IsRelProjectiveTo M P := Iff.rfl

/-- `Rep.relProjProperty M` contains the zero representation. -/
instance instContainsZeroRelProjProperty (M : Rep.{w} k G) :
    (relProjProperty M).ContainsZero where
  exists_zero := ⟨⊥_ (Rep.{w} k G), Limits.initialIsInitial.isZero, isRelProjectiveTo_zero M⟩

/-- `Rep.relProjProperty M` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsRelProjProperty (M : Rep.{w} k G) :
    (relProjProperty M).IsClosedUnderIsomorphisms where
  of_iso e h := IsRelProjectiveTo.of_iso h e

/-- `Rep.relProjProperty M` is stable under retracts. -/
instance instIsStableUnderRetractsRelProjProperty (M : Rep.{w} k G) :
    (relProjProperty M).IsStableUnderRetracts where
  of_retract r h := IsRelProjectiveTo.of_retract r h

/-- `Rep.relProjProperty M` is closed under binary products (equivalently binary biproducts). -/
instance instIsClosedUnderBinaryProductsRelProjProperty (M : Rep.{w} k G) :
    (relProjProperty M).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod (relProjProperty M)
    fun _ _ h₁ h₂ ↦ h₁.biprod h₂

/-- The two-sided morphism ideal in `Rep.{w} k G` of morphisms factoring through relatively
`M`-projective representations. -/
@[expose]
def relStableIdeal (M : Rep.{w} k G) : TauCeti.MorphismIdeal (Rep.{w} k G) :=
  (relProjProperty M).factorIdeal

/-- Definitional unfolding of `Rep.relStableIdeal`. -/
theorem relStableIdeal_def (M : Rep.{w} k G) :
    relStableIdeal M = (relProjProperty M).factorIdeal := rfl

/-- A morphism belongs to `Rep.relStableIdeal M` if and only if it factors through a single
relatively `M`-projective representation. -/
theorem mem_relStableIdeal_iff (M : Rep.{w} k G) {X Y : Rep.{w} k G} (f : X ⟶ Y) :
    f ∈ (relStableIdeal M).hom X Y ↔
      ∃ P : Rep.{w} k G, IsRelProjectiveTo M P ∧ ∃ (i : X ⟶ P) (p : P ⟶ Y), f = i ≫ p := by
  rw [relStableIdeal, ObjectProperty.mem_factorIdeal_iff, ObjectProperty.factorsThrough_iff]
  rfl

/-- The identity morphism of `X` belongs to `Rep.relStableIdeal M` if and only if `X` is
relatively `M`-projective. -/
theorem id_mem_relStableIdeal_iff (M X : Rep.{w} k G) :
    𝟙 X ∈ (relStableIdeal M).hom X X ↔ IsRelProjectiveTo M X := by
  rw [relStableIdeal, ObjectProperty.mem_factorIdeal_iff, ObjectProperty.factorsThrough_id_iff]
  rfl

/-- The **`M`-relative stable category** `Rep.{w} k G / relStableIdeal M`. -/
abbrev RelStableCategory (M : Rep.{w} k G) : Type (max u v (w + 1)) :=
  (relStableIdeal M).Quotient

/-- The additive quotient functor `Rep.{w} k G ⥤ RelStableCategory M`. -/
abbrev relStableFunctor (M : Rep.{w} k G) : Rep.{w} k G ⥤ RelStableCategory M :=
  (relStableIdeal M).quotientFunctor

/-- Two representations `X` and `Y` are **stably isomorphic relative to `M`**
(`Rep.IsRelStableIso M X Y`) if their images in `Rep.RelStableCategory M` are isomorphic. -/
@[expose]
def IsRelStableIso (M X Y : Rep.{w} k G) : Prop :=
  Nonempty ((relStableFunctor M).obj X ≅ (relStableFunctor M).obj Y)

/-- Definitional unfolding of `Rep.IsRelStableIso`. -/
theorem isRelStableIso_def (M X Y : Rep.{w} k G) :
    IsRelStableIso M X Y =
      Nonempty ((relStableFunctor M).obj X ≅ (relStableFunctor M).obj Y) := rfl

/-- Explicit morphism characterization of relative stable isomorphism: `X` and `Y` are stably
isomorphic relative to `M` iff there exist morphisms `f : X ⟶ Y` and `g : Y ⟶ X` that are
two-sided inverses modulo `Rep.relStableIdeal M`. -/
theorem isRelStableIso_iff (M X Y : Rep.{w} k G) :
    IsRelStableIso M X Y ↔
      ∃ (f : X ⟶ Y) (g : Y ⟶ X),
        f ≫ g - 𝟙 X ∈ (relStableIdeal M).hom X X ∧
          g ≫ f - 𝟙 Y ∈ (relStableIdeal M).hom Y Y := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := (relStableIdeal M).quotientFunctor.map_surjective e.hom
    have hIso : IsIso ((relStableIdeal M).quotientFunctor.map f) := hf ▸ inferInstance
    obtain ⟨g, hfg, hgf⟩ := (TauCeti.MorphismIdeal.isIso_quotientFunctor_map_iff _ f).mp hIso
    exact ⟨f, g, hfg, hgf⟩
  · rintro ⟨f, g, hfg, hgf⟩
    have hIso : IsIso ((relStableIdeal M).quotientFunctor.map f) :=
      (TauCeti.MorphismIdeal.isIso_quotientFunctor_map_iff _ f).mpr ⟨g, hfg, hgf⟩
    exact ⟨asIso ((relStableFunctor M).map f)⟩

/-- Relative stable isomorphism is reflexive. -/
theorem IsRelStableIso.refl (M X : Rep.{w} k G) : IsRelStableIso M X X :=
  ⟨Iso.refl _⟩

/-- Relative stable isomorphism is symmetric. -/
theorem IsRelStableIso.symm {M X Y : Rep.{w} k G} (h : IsRelStableIso M X Y) :
    IsRelStableIso M Y X :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Relative stable isomorphism is transitive. -/
theorem IsRelStableIso.trans {M X Y Z : Rep.{w} k G}
    (h₁ : IsRelStableIso M X Y) (h₂ : IsRelStableIso M Y Z) :
    IsRelStableIso M X Z :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁ ≪≫ e₂⟩

/-- Isomorphic representations are stably isomorphic relative to any `M`. -/
theorem IsRelStableIso.of_iso (M : Rep.{w} k G) {X Y : Rep.{w} k G} (e : X ≅ Y) :
    IsRelStableIso M X Y :=
  ⟨(relStableFunctor M).mapIso e⟩

/-! ### Direct-Summand Characterization -/

private def relStableIsoBiprodRight (M X P : Rep.{w} k G) (hP : IsRelProjectiveTo M P) :
    (relStableFunctor M).obj (X ⊞ P) ≅ (relStableFunctor M).obj X where
  hom := (relStableFunctor M).map biprod.fst
  inv := (relStableFunctor M).map biprod.inl
  hom_inv_id := by
    rw [← (relStableFunctor M).map_comp, ← (relStableFunctor M).map_id]
    refine (TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff _).mpr ?_
    rw [mem_relStableIdeal_iff]
    refine ⟨P, hP, -biprod.snd, biprod.inr, ?_⟩
    have htot := biprod.total (X := X) (Y := P)
    rw [Preadditive.neg_comp]
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, htot, sub_self])
  inv_hom_id := by
    rw [← (relStableFunctor M).map_comp, biprod.inl_fst, (relStableFunctor M).map_id]

private lemma split_epi_kernel_retract {M X Y P₁ Q₁ : Rep.{w} k G}
    (f : X ⟶ Y) (g : Y ⟶ X)
    (i₁ : X ⟶ P₁) (p₁ : P₁ ⟶ X) (h₁ : 𝟙 X - f ≫ g = i₁ ≫ p₁)
    (i₂ : Y ⟶ Q₁) (p₂ : Q₁ ⟶ Y) (h₂ : 𝟙 Y - g ≫ f = i₂ ≫ p₂)
    (hP₁ : IsRelProjectiveTo M P₁) (hQ₁ : IsRelProjectiveTo M Q₁) :
    ∃ K : Rep.{w} k G, Nonempty (CategoryTheory.Retract K (P₁ ⊞ Q₁)) ∧
      IsRelProjectiveTo M K ∧ Nonempty (X ⊞ Q₁ ≅ Y ⊞ K) := by
  let φ : X ⊞ Q₁ ⟶ Y := biprod.desc f p₂
  let σ : Y ⟶ X ⊞ Q₁ := biprod.lift g i₂
  have hσφ : σ ≫ φ = 𝟙 Y := by
    rw [biprod.lift_desc, ← h₂]; abel
  let K : Rep.{w} k G := kernel φ
  let κ : K ⟶ X ⊞ Q₁ := kernel.ι φ
  let r : X ⊞ Q₁ ⟶ K := kernel.lift φ (𝟙 (X ⊞ Q₁) - φ ≫ σ)
    (by simp [Preadditive.sub_comp, Category.assoc, hσφ])
  have hκr : κ ≫ r = 𝟙 K := by
    rw [← cancel_mono κ, Category.assoc, Category.id_comp, kernel.lift_ι,
      Preadditive.comp_sub, Category.comp_id, ← Category.assoc, kernel.condition, zero_comp,
      sub_zero]
  have hκφ : κ ≫ biprod.fst ≫ f + κ ≫ biprod.snd ≫ p₂ = 0 := by
    have h0 : κ ≫ φ = 0 := kernel.condition φ
    have hsplit : κ = κ ≫ biprod.fst ≫ biprod.inl + κ ≫ biprod.snd ≫ biprod.inr := by
      rw [← Preadditive.comp_add, biprod.total, Category.comp_id]
    calc κ ≫ biprod.fst ≫ f + κ ≫ biprod.snd ≫ p₂
        = (κ ≫ biprod.fst ≫ biprod.inl + κ ≫ biprod.snd ≫ biprod.inr) ≫ φ := by
            simp [φ, Preadditive.add_comp, Category.assoc]
      _ = κ ≫ φ := by rw [← hsplit]
      _ = 0 := h0
  let α : K ⟶ P₁ ⊞ Q₁ := biprod.lift (κ ≫ biprod.fst ≫ i₁) (κ ≫ biprod.snd)
  let u : P₁ ⊞ Q₁ ⟶ X ⊞ Q₁ :=
    biprod.desc (p₁ ≫ biprod.inl) ((-p₂ ≫ g) ≫ biprod.inl + biprod.inr)
  have hαu : α ≫ u = κ := by
    apply biprod.hom_ext
    · dsimp only [α, u]
      rw [biprod.lift_desc, Preadditive.add_comp]
      simp only [Preadditive.add_comp, Category.assoc, biprod.inl_fst,
        biprod.inr_fst, Category.comp_id, add_zero, Preadditive.neg_comp]
      have hsub : (κ ≫ biprod.fst) ≫ (i₁ ≫ p₁) = κ ≫ biprod.fst - κ ≫ biprod.fst ≫ f ≫ g := by
        rw [← h₁, Preadditive.comp_sub, Category.comp_id, Category.assoc]
      have hneg : κ ≫ biprod.snd ≫ (-(p₂ ≫ g)) = κ ≫ biprod.fst ≫ f ≫ g := by
        have hfg : -(κ ≫ biprod.snd ≫ p₂) = κ ≫ biprod.fst ≫ f :=
          neg_eq_of_add_eq_zero_left hκφ
        calc κ ≫ biprod.snd ≫ (-(p₂ ≫ g))
            = (-(κ ≫ biprod.snd ≫ p₂)) ≫ g := by
                simp [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
          _ = (κ ≫ biprod.fst ≫ f) ≫ g := by rw [hfg]
          _ = κ ≫ biprod.fst ≫ f ≫ g := by simp [Category.assoc]
      rw [show κ ≫ biprod.fst ≫ i₁ ≫ p₁ = (κ ≫ biprod.fst) ≫ (i₁ ≫ p₁) by simp [Category.assoc],
        hsub, hneg, sub_add_cancel]
    · dsimp only [α, u]
      rw [biprod.lift_desc, Preadditive.add_comp]
      simp [Category.assoc]
  have hret : CategoryTheory.Retract K (P₁ ⊞ Q₁) :=
    ⟨α, u ≫ r, by rw [← Category.assoc, hαu, hκr]⟩
  have hK : IsRelProjectiveTo M K := (hP₁.biprod hQ₁).of_retract hret
  let e : X ⊞ Q₁ ≅ Y ⊞ K :=
    { hom := biprod.lift φ r
      inv := biprod.desc σ κ
      hom_inv_id := by rw [biprod.lift_desc, kernel.lift_ι]; abel
      inv_hom_id := by
        apply biprod.hom_ext <;> apply biprod.hom_ext'
        · simp [Category.assoc, hσφ]
        · simp [Category.assoc, κ, kernel.condition]
        · rw [← cancel_mono κ]
          simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
            Category.id_comp, BinaryBicone.inl_snd, zero_comp]
          dsimp only [r, κ]
          rw [kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
            ← Category.assoc σ φ σ, hσφ, Category.id_comp, sub_self]
        · simp [Category.assoc, hκr] }
  exact ⟨K, ⟨hret⟩, hK, ⟨e⟩⟩

/-- **Direct-summand characterization of relative stable isomorphism**: over any commutative ring
`k` and monoid `G`, two representations `X` and `Y` are stably isomorphic relative to `M` if and
only if `X ⊞ P ≅ Y ⊞ Q` for some relatively `M`-projective representations `P` and `Q`. -/
theorem isRelStableIso_iff_exists_biprod (M X Y : Rep.{w} k G) :
    IsRelStableIso M X Y ↔
      ∃ P Q : Rep.{w} k G, IsRelProjectiveTo M P ∧ IsRelProjectiveTo M Q ∧
        Nonempty (X ⊞ P ≅ Y ⊞ Q) := by
  constructor
  · intro h
    obtain ⟨f, g, hfg, hgf⟩ := (isRelStableIso_iff M X Y).mp h
    have h₁ : 𝟙 X - f ≫ g ∈ (relStableIdeal M).hom X X := by
      simpa [neg_sub] using ((relStableIdeal M).hom X X).neg_mem hfg
    have h₂ : 𝟙 Y - g ≫ f ∈ (relStableIdeal M).hom Y Y := by
      simpa [neg_sub] using ((relStableIdeal M).hom Y Y).neg_mem hgf
    obtain ⟨P₁, hP₁, i₁, p₁, hi₁⟩ := (mem_relStableIdeal_iff M _).mp h₁
    obtain ⟨Q₁, hQ₁, i₂, p₂, hi₂⟩ := (mem_relStableIdeal_iff M _).mp h₂
    obtain ⟨K, -, hK, he⟩ := split_epi_kernel_retract f g i₁ p₁ hi₁ i₂ p₂ hi₂ hP₁ hQ₁
    exact ⟨Q₁, K, hQ₁, hK, he⟩
  · rintro ⟨P, Q, hP, hQ, ⟨e⟩⟩
    exact ⟨(relStableIsoBiprodRight M X P hP).symm ≪≫
      (relStableFunctor M).mapIso e ≪≫ relStableIsoBiprodRight M Y Q hQ⟩

/-! ### Congruence under Biproducts and Monotonicity in `M` -/

/-- Relative stable isomorphism is a congruence for binary biproducts. -/
theorem IsRelStableIso.biprod {M X₁ Y₁ X₂ Y₂ : Rep.{w} k G}
    (h₁ : IsRelStableIso M X₁ Y₁) (h₂ : IsRelStableIso M X₂ Y₂) :
    IsRelStableIso M (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  have : PreservesBinaryBiproducts (relStableFunctor M) :=
    preservesBinaryBiproducts_of_preservesBiproducts (relStableFunctor M)
  exact ⟨(relStableFunctor M).mapBiprod X₁ X₂ ≪≫ biprod.mapIso e₁ e₂ ≪≫
    ((relStableFunctor M).mapBiprod Y₁ Y₂).symm⟩

/-- Adding a common right summand preserves relative stable isomorphism. -/
theorem IsRelStableIso.biprod_left {M X Y Z : Rep.{w} k G} (h : IsRelStableIso M X Y) :
    IsRelStableIso M (X ⊞ Z) (Y ⊞ Z) :=
  h.biprod (IsRelStableIso.refl M Z)

/-- Adding a common left summand preserves relative stable isomorphism. -/
theorem IsRelStableIso.biprod_right {M X Y Z : Rep.{w} k G} (h : IsRelStableIso M X Y) :
    IsRelStableIso M (Z ⊞ X) (Z ⊞ Y) :=
  (IsRelStableIso.refl M Z).biprod h

/-- Adding a relatively `M`-projective right summand preserves relative stable isomorphism class. -/
theorem isRelStableIso_biprod_of_isRelProjectiveTo_right (M X P : Rep.{w} k G)
    (hP : IsRelProjectiveTo M P) : IsRelStableIso M (X ⊞ P) X :=
  ⟨relStableIsoBiprodRight M X P hP⟩

/-- Adding a relatively `M`-projective left summand preserves relative stable isomorphism class. -/
theorem isRelStableIso_biprod_of_isRelProjectiveTo_left (M P X : Rep.{w} k G)
    (hP : IsRelProjectiveTo M P) : IsRelStableIso M (P ⊞ X) X :=
  (IsRelStableIso.of_iso M (biprod.braiding P X)).trans
    (isRelStableIso_biprod_of_isRelProjectiveTo_right M X P hP)

/-- A representation is stably isomorphic to zero relative to `M` if and only if it is relatively
`M`-projective. -/
theorem isRelStableIso_zero_iff (M X : Rep.{w} k G) :
    IsRelStableIso M X (⊥_ (Rep.{w} k G)) ↔ IsRelProjectiveTo M X := by
  constructor
  · rintro ⟨e⟩
    have hZ : IsZero ((relStableFunctor M).obj (⊥_ (Rep.{w} k G))) :=
      (TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
        ((id_mem_relStableIdeal_iff M _).mpr (isRelProjectiveTo_zero M))
    have hX : IsZero ((relStableFunctor M).obj X) := hZ.of_iso e
    exact (id_mem_relStableIdeal_iff M X).mp
      ((TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mp hX)
  · intro hX
    have hZ : IsZero ((relStableFunctor M).obj (⊥_ (Rep.{w} k G))) :=
      (TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
        ((id_mem_relStableIdeal_iff M _).mpr (isRelProjectiveTo_zero M))
    have hX0 : IsZero ((relStableFunctor M).obj X) :=
      (TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
        ((id_mem_relStableIdeal_iff M X).mpr hX)
    exact ⟨hX0.iso hZ⟩

private lemma biproduct_eqToHom_iota {α : Type*} (H : α → Rep.{w} k G) [HasBiproduct H]
    {x y : α} (h : x = y) (pf : H y = H x) :
    eqToHom pf ≫ biproduct.ι H x = biproduct.ι H y := by
  subst h; simp

private def biproductReindexIso {α β : Type*} (e : α ≃ β) (F : β → Rep.{w} k G)
    [HasBiproduct (F ∘ e)] [HasBiproduct F] : (⨁ (F ∘ e)) ≅ (⨁ F) where
  hom := biproduct.desc fun i ↦ biproduct.ι F (e i)
  inv := biproduct.desc fun j ↦
    eqToHom (congrArg F (e.apply_symm_apply j).symm) ≫
      biproduct.ι (F ∘ e) (e.symm j)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro i
    rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc, Category.comp_id]
    exact biproduct_eqToHom_iota (F ∘ e) (e.symm_apply_apply i) _
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    rw [← Category.assoc, biproduct.ι_desc, Category.assoc, biproduct.ι_desc, Category.comp_id]
    exact biproduct_eqToHom_iota F (e.apply_symm_apply j) _

private lemma biproduct_stable_iso_fin (M : Rep.{w} k G) :
    ∀ {n : ℕ} (F₁ F₂ : Fin n → Rep.{w} k G) [HasBiproduct F₁] [HasBiproduct F₂],
      (∀ i, IsRelStableIso M (F₁ i) (F₂ i)) → IsRelStableIso M (⨁ F₁) (⨁ F₂) := by
  have : HasFiniteBiproducts (Rep.{w} k G) := Abelian.hasFiniteBiproducts
  intro n; induction n with
  | zero =>
    intro F₁ F₂ _ _ _
    exact IsRelStableIso.of_iso M
      ((TauCeti.isZero_biproduct_of_isEmpty F₁).iso (TauCeti.isZero_biproduct_of_isEmpty F₂))
  | succ n ih =>
    intro F₁ F₂ _ _ hF
    let eOpt : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim (Fin.last n) Fin.castSucc
        invFun := fun i ↦ if h : i.1 < n then some ⟨i.1, h⟩ else none
        left_inv := fun o ↦ by cases o <;> simp
        right_inv := fun i ↦ by
          by_cases h : i.1 < n
          · simp [h]
          · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
            subst hi; simp }
    have hstep : IsRelStableIso M (⨁ (F₁ ∘ eOpt)) (⨁ (F₂ ∘ eOpt)) :=
      (IsRelStableIso.of_iso M (TauCeti.biproductOptionIso (F₁ ∘ eOpt))).trans <|
        ((hF (eOpt none)).biprod (ih (fun i ↦ F₁ (eOpt (some i))) (fun i ↦ F₂ (eOpt (some i)))
          fun i ↦ hF (eOpt (some i)))).trans
          (IsRelStableIso.of_iso M (TauCeti.biproductOptionIso (F₂ ∘ eOpt)).symm)
    exact (IsRelStableIso.of_iso M (biproductReindexIso eOpt F₁).symm).trans <|
      hstep.trans (IsRelStableIso.of_iso M (biproductReindexIso eOpt F₂))

/-- Relative stable isomorphism is preserved by arbitrary finite biproducts. -/
theorem IsRelStableIso.biproduct {ι : Type*} [Finite ι] {M : Rep.{w} k G}
    {F₁ F₂ : ι → Rep.{w} k G} [HasBiproduct F₁] [HasBiproduct F₂]
    (hF : ∀ i, IsRelStableIso M (F₁ i) (F₂ i)) :
    IsRelStableIso M (⨁ F₁) (⨁ F₂) := by
  have : HasFiniteBiproducts (Rep.{w} k G) := Abelian.hasFiniteBiproducts
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (IsRelStableIso.of_iso M (biproductReindexIso e.symm F₁).symm).trans <|
    (biproduct_stable_iso_fin M (F₁ ∘ e.symm) (F₂ ∘ e.symm) fun i ↦ hF (e.symm i)).trans
      (IsRelStableIso.of_iso M (biproductReindexIso e.symm F₂))

/-- Monotonicity of relative stable isomorphism in the test module: if `M₁` is a retract of `M₂`,
then `X ≅_{M₁} Y` implies `X ≅_{M₂} Y`. -/
theorem IsRelStableIso.of_retract_left {M₁ M₂ X Y : Rep.{w} k G}
    (ret : CategoryTheory.Retract M₁ M₂) (h : IsRelStableIso M₁ X Y) :
    IsRelStableIso M₂ X Y := by
  obtain ⟨P, Q, hP, hQ, he⟩ := (isRelStableIso_iff_exists_biprod M₁ X Y).mp h
  exact (isRelStableIso_iff_exists_biprod M₂ X Y).mpr
    ⟨P, Q, hP.of_retract_left ret, hQ.of_retract_left ret, he⟩

/-- Isomorphic test modules induce the same relative stable isomorphism relation. -/
theorem isRelStableIso_congr_left {M₁ M₂ X Y : Rep.{w} k G} (e : M₁ ≅ M₂) :
    IsRelStableIso M₁ X Y ↔ IsRelStableIso M₂ X Y :=
  ⟨fun h ↦ h.of_retract_left (CategoryTheory.Retract.ofIso e),
    fun h ↦ h.of_retract_left (CategoryTheory.Retract.ofIso e.symm)⟩

/-- If `X ⊞ P ≅ Y ⊞ Q` for categorically projective `P` and `Q`, then `X` and `Y` are stably
isomorphic relative to every `M`. -/
theorem IsRelStableIso.of_projective_biprod (M : Rep.{w} k G) {X Y P Q : Rep.{w} k G}
    [Projective P] [Projective Q] (e : X ⊞ P ≅ Y ⊞ Q) :
    IsRelStableIso M X Y :=
  (isRelStableIso_iff_exists_biprod M X Y).mpr
    ⟨P, Q, isRelProjectiveTo_of_projective M P, isRelProjectiveTo_of_projective M Q, ⟨e⟩⟩

end Core

/-! ### Krull–Schmidt Cancellation Modulo `M` -/

section Cancellation

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

private def biprodAsModuleEquiv (A B : Rep.{w} k G) :
    (A ⊞ B).ρ.asModule ≃ₗ[k[G]] A.ρ.asModule × B.ρ.asModule :=
  let eProd : (A ⊞ B).ρ.Equiv (A.ρ.prod B.ρ) :=
    { toFun := fun z ↦ ((biprod.fst : A ⊞ B ⟶ A).hom z, (biprod.snd : A ⊞ B ⟶ B).hom z)
      invFun := fun p ↦ (biprod.inl : A ⟶ A ⊞ B).hom p.1 + (biprod.inr : B ⟶ A ⊞ B).hom p.2
      left_inv := fun z ↦ by
        have htot := congrArg (fun k : A ⊞ B ⟶ A ⊞ B ↦ k.hom z) (biprod.total (X := A) (Y := B))
        exact htot
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (by
          dsimp only
          rw [map_add, ← Rep.comp_apply, ← Rep.comp_apply, biprod.inl_fst, biprod.inr_fst]
          simp)
        (by
          dsimp only
          rw [map_add, ← Rep.comp_apply, ← Rep.comp_apply, biprod.inl_snd, biprod.inr_snd]
          simp)
      map_add' := fun z₁ z₂ ↦ Prod.ext (map_add _ z₁ z₂) (map_add _ z₁ z₂)
      map_smul' := fun r z ↦ Prod.ext (map_smul _ r z) (map_smul _ r z)
      isIntertwining' := fun g ↦ LinearMap.ext fun z ↦ Prod.ext
        (LinearMap.congr_fun ((biprod.fst : A ⊞ B ⟶ A).hom.isIntertwining' g) z)
        (LinearMap.congr_fun ((biprod.snd : A ⊞ B ⟶ B).hom.isIntertwining' g) z) }
  (TauCeti.Representation.asModuleLinearEquivOfEquiv eProd).trans
    (Representation.prodAsModuleEquiv A.ρ B.ρ)

private lemma nonempty_iso_right_of_biprod_iso_field {A R₁ R₂ : Rep.{w} k G}
    [Module.Finite k A] (e : A ⊞ R₁ ≅ A ⊞ R₂) : Nonempty (R₁ ≅ R₂) := by
  let eRep : (A ⊞ R₁).ρ.Equiv (A ⊞ R₂).ρ :=
    { toFun := e.hom.hom
      invFun := e.inv.hom
      left_inv := fun x ↦ by rw [← Rep.comp_apply, e.hom_inv_id]; rfl
      right_inv := fun x ↦ by rw [← Rep.comp_apply, e.inv_hom_id]; rfl
      map_add' := map_add e.hom.hom
      map_smul' := map_smul e.hom.hom
      isIntertwining' := e.hom.hom.isIntertwining' }
  let eA : (R₁.ρ.asModule × A.ρ.asModule) ≃ₗ[k[G]] (R₂.ρ.asModule × A.ρ.asModule) :=
    (LinearEquiv.prodComm k[G] R₁.ρ.asModule A.ρ.asModule).trans <|
      (biprodAsModuleEquiv A R₁).symm.trans <|
        (TauCeti.Representation.asModuleLinearEquivOfEquiv eRep).trans <|
          (biprodAsModuleEquiv A R₂).trans <|
            LinearEquiv.prodComm k[G] A.ρ.asModule R₂.ρ.asModule
  have : Module.Finite k A.ρ.asModule := Module.Finite.equiv A.ρ.asModuleEquiv.symm
  obtain ⟨eR⟩ :=
    TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_henselianRing (R := k) ⟨eA⟩
  exact ⟨Rep.mkIso (TauCeti.Representation.equivOfAsModuleLinearEquiv eR)⟩

/-- **Left Krull–Schmidt cancellation modulo `M`**: over a field `k` and arbitrary monoid `G`, a
finite-dimensional left summand `A` cancels from relative stable isomorphisms (with no finiteness
assumptions on `G`, `M`, `X`, or `Y`). -/
theorem IsRelStableIso.cancel_biprod_left {M A X Y : Rep.{w} k G} [Module.Finite k A]
    (h : IsRelStableIso M (A ⊞ X) (A ⊞ Y)) : IsRelStableIso M X Y := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := (isRelStableIso_iff_exists_biprod M (A ⊞ X) (A ⊞ Y)).mp h
  have hIso : Nonempty (X ⊞ P ≅ Y ⊞ Q) :=
    nonempty_iso_right_of_biprod_iso_field
      ((biprod.associator A X P).symm ≪≫ e ≪≫ biprod.associator A Y Q)
  exact (isRelStableIso_iff_exists_biprod M X Y).mpr ⟨P, Q, hP, hQ, hIso⟩

/-- **Right Krull–Schmidt cancellation modulo `M`**: over a field `k` and arbitrary monoid `G`, a
finite-dimensional right summand `A` cancels from relative stable isomorphisms (with no finiteness
assumptions on `G`, `M`, `X`, or `Y`). -/
theorem IsRelStableIso.cancel_biprod_right {M A X Y : Rep.{w} k G} [Module.Finite k A]
    (h : IsRelStableIso M (X ⊞ A) (Y ⊞ A)) : IsRelStableIso M X Y :=
  ((IsRelStableIso.of_iso M (biprod.braiding A X)).trans
    (h.trans (IsRelStableIso.of_iso M (biprod.braiding Y A)))).cancel_biprod_left

end Cancellation

/-! ### Finite-Dimensional Factorization, Tensor Compatibility, and Projective Stable Bridge -/

section FiniteGroupField

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

private lemma small_of_nontrivial_field_stable {V : Type w} [AddCommGroup V] [Module k V]
    [Nontrivial V] : Small.{w} k := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  exact small_of_injective (smul_left_injective k hv₀)

private lemma small_of_finite_of_small_stable {V : Type w'} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [Small.{w} k] : Small.{w} V :=
  small_of_injective ((Module.finBasis k V).equivFun.toEquiv.trans
    (Equiv.piCongrRight fun _ ↦ equivShrink k)).injective

private def conjRepStable {V : Type w} {W : Type w'}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (e : V ≃ₗ[k] W) : Representation k G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

private def conjRepStableEquiv {V : Type w} {W : Type w'}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (e : V ≃ₗ[k] W) : ρ.Equiv (conjRepStable ρ e) where
  toLinearEquiv := e
  isIntertwining' g := by ext x; simp [conjRepStable]

private lemma exists_finite_factor_of_tprod {M X Y Z : Rep.{w} k G}
    [Nontrivial M] [Module.Finite k M] [Module.Finite k X]
    (i : X ⟶ Rep.of (Z.ρ.tprod M.ρ)) (p : Rep.of (Z.ρ.tprod M.ρ) ⟶ Y) :
    ∃ P₀ : Rep.{w} k G, Module.Finite k P₀ ∧ IsRelProjectiveTo M P₀ ∧
      ∃ (i₀ : X ⟶ P₀) (p₀ : P₀ ⟶ Y), i ≫ p = i₀ ≫ p₀ := by
  let bX := Module.finBasis k X.V
  let bM := Module.finBasis k M.V
  let coordZ (W : Type w) [AddCommGroup W] [Module k W] (j : Fin (Module.finrank k M.V)) :
      W ⊗[k] M.V →ₗ[k] W :=
    (TensorProduct.rid k W).toLinearMap.comp (TensorProduct.map LinearMap.id (bM.coord j))
  have hdecomp : ∀ (W : Type w) [AddCommGroup W] [Module k W] (u : W ⊗[k] M.V),
      ∑ j, coordZ W j u ⊗ₜ[k] bM j = u := fun W _ _ u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul w m =>
      have hterm : ∀ j, coordZ W j (w ⊗ₜ[k] m) ⊗ₜ[k] bM j = w ⊗ₜ[k] (bM.coord j m • bM j) :=
        fun j ↦ by
          change (bM.coord j m • w) ⊗ₜ[k] bM j = _
          rw [TensorProduct.smul_tmul]
      simp_rw [bM.coord_apply] at hterm
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← TensorProduct.tmul_sum, bM.sum_repr m]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, h₁, h₂]
  let genFn : G × Fin (Module.finrank k M.V) × Fin (Module.finrank k X.V) → Z.V :=
    fun ⟨g, j, a⟩ ↦ Z.ρ g (coordZ Z.V j (i.hom (bX a)))
  let S : Set Z.V := Set.range genFn
  have hSfin : S.Finite := Set.finite_range genFn
  let Z₀Sub : Submodule k Z.V := Submodule.span k S
  have hZ₀fin : Module.Finite k Z₀Sub := Module.Finite.span_of_finite k hSfin
  have hZ₀inv : ∀ g : G, Z₀Sub ≤ Z₀Sub.comap (Z.ρ g) := fun g ↦
    Submodule.span_le.mpr fun z hz ↦ by
      obtain ⟨⟨h, j, a⟩, rfl⟩ := hz
      change Z.ρ g (Z.ρ h (coordZ Z.V j (i.hom (bX a)))) ∈ Z₀Sub
      rw [← mul_apply_eq_comp, ← map_mul]
      exact Submodule.subset_span ⟨⟨g * h, j, a⟩, rfl⟩
  let Z₀ : Rep.{w} k G := Rep.subrepresentation Z Z₀Sub hZ₀inv
  let ιZ : Z₀ ⟶ Z := Rep.ofHom
    { toLinearMap := Z₀Sub.subtype
      isIntertwining' := fun _ ↦ rfl }
  have hcoordMem : ∀ (j : Fin (Module.finrank k M.V)) (x : X.V),
      coordZ Z.V j (i.hom x) ∈ Z₀Sub := fun j x ↦ by
    rw [← bX.sum_repr x, map_sum, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, j, a⟩, ?_⟩)
    simp [genFn]
  let P₀ : Rep.{w} k G := Rep.of (Z₀.ρ.tprod M.ρ)
  let ιP : P₀ ⟶ Rep.of (Z.ρ.tprod M.ρ) :=
    Rep.ofHom (Representation.IntertwiningMap.rTensor M.ρ ιZ.hom)
  have hιP_inj : Function.Injective ιP.hom := fun u₁ u₂ hu ↦ by
    rw [← hdecomp Z₀.V u₁, ← hdecomp Z₀.V u₂]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ⊗ₜ[k] bM j) (Subtype.ext ?_)
    have hnat : ∀ u : Z₀.V ⊗[k] M.V,
        Z₀Sub.subtype (coordZ Z₀.V j u) = coordZ Z.V j (ιP.hom u) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul z₀ m =>
        change (bM.coord j m • (z₀ : Z.V)) = bM.coord j m • (z₀ : Z.V); rfl
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    change Z₀Sub.subtype (coordZ Z₀.V j u₁) = Z₀Sub.subtype (coordZ Z₀.V j u₂)
    rw [hnat u₁, hnat u₂, hu]
  let i₀Lin : X.V →ₗ[k] P₀.V :=
    ∑ j : Fin (Module.finrank k M.V),
      ((TensorProduct.mk k Z₀.V M.V).flip (bM j)).comp
        ((coordZ Z.V j ∘ₗ i.hom.toLinearMap).codRestrict Z₀Sub (hcoordMem j))
  have hιi₀ : ∀ x : X.V, ιP.hom (i₀Lin x) = i.hom x := fun x ↦ by
    simp only [i₀Lin, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, map_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (hdecomp Z.V (i.hom x))
  let i₀ : X ⟶ P₀ := Rep.ofHom
    { toLinearMap := i₀Lin
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ hιP_inj <| by
        have hι := LinearMap.congr_fun (ιP.hom.isIntertwining' g) (i₀Lin x)
        have hi := LinearMap.congr_fun (i.hom.isIntertwining' g) x
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap] at hι hi
        change ιP.hom (i₀Lin (X.ρ g x)) = ιP.hom (P₀.ρ g (i₀Lin x))
        rw [hιi₀, hi, ← hιi₀ x, ← hι] }
  have hfac : i₀ ≫ ιP = i := by ext x; exact hιi₀ x
  exact ⟨P₀, Module.Finite.tensorProduct k Z₀.V M.V, isRelProjectiveTo_tprod_right M Z₀,
    i₀, ιP ≫ p, by rw [← Category.assoc, hfac]⟩

private lemma exists_finite_factor_of_projective {M X Y P : Rep.{w} k G}
    [Module.Finite k X] [Projective P] (i : X ⟶ P) (p : P ⟶ Y) :
    ∃ P₀ : Rep.{w} k G, Module.Finite k P₀ ∧ IsRelProjectiveTo M P₀ ∧
      ∃ (i₀ : X ⟶ P₀) (p₀ : P₀ ⟶ Y), i ≫ p = i₀ ≫ p₀ := by
  classical
  by_cases hX : Nontrivial X.V
  · have : Small.{w} k := small_of_nontrivial_field_stable (k := k) (V := X.V)
    have : Small.{w} k[G] := small_of_finite_of_small_stable (k := k) (V := k[G])
    let Q₀ : Rep.{max u v w} k G := Rep.of (Representation.free k G P.V)
    have : Small.{w} Q₀.V := small_of_injective
      (Finsupp.mapRange.equiv (Shrink.linearEquiv (R := k) (α := k[G])).symm.toEquiv
        (map_zero (Shrink.linearEquiv (R := k) (α := k[G])).symm)).injective
    let eShQ := (Shrink.linearEquiv (R := k) (α := Q₀.V)).symm
    let Q : Rep.{w} k G := Rep.of (conjRepStable Q₀.ρ eShQ)
    let eQ : Q₀.ρ.Equiv Q.ρ := conjRepStableEquiv Q₀.ρ eShQ
    let π : Q ⟶ P := Rep.ofHom ((Representation.freeLift P.ρ id).comp eQ.symm.toIntertwiningMap)
    have hπ : Epi π := (Rep.epi_iff_surjective π).mpr fun v ↦
      ⟨eQ (Finsupp.single v (MonoidAlgebra.single 1 1)), by
        change (Representation.freeLift P.ρ id)
          (eQ.symm (eQ (Finsupp.single v (MonoidAlgebra.single 1 1)))) = v
        rw [eQ.symm_apply_apply]; simp⟩
    let σ : P ⟶ Q := Projective.factorThru (𝟙 P) π
    have hσπ : σ ≫ π = 𝟙 P := Projective.factorThru_comp (𝟙 P) π
    let j : X ⟶ Q := i ≫ σ
    let bX := Module.finBasis k X.V
    let S : Finset P.V := Finset.univ.biUnion fun a ↦ (eQ.symm (j.hom (bX a))).support
    let F₀ : Rep.{max u v w} k G := Rep.of (Representation.free k G {v : P.V // v ∈ S})
    have : Module.Finite k F₀.V := by
      change Module.Finite k ({v : P.V // v ∈ S} →₀ k[G]); infer_instance
    have : Small.{w} F₀.V := small_of_finite_of_small_stable (k := k) (V := F₀.V)
    let eShF := (Shrink.linearEquiv (R := k) (α := F₀.V)).symm
    let F : Rep.{w} k G := Rep.of (conjRepStable F₀.ρ eShF)
    let eF : F₀.ρ.Equiv F.ρ := conjRepStableEquiv F₀.ρ eShF
    have hFfin : Module.Finite k F := Module.Finite.equiv eF.toLinearEquiv
    have : Module.Free k[G] F.ρ.asModule := Module.Free.of_basis
      ((Representation.freeAsModuleBasis k G {v : P.V // v ∈ S}).map
        (TauCeti.Representation.asModuleLinearEquivOfEquiv eF))
    have hFproj : Projective F :=
      Rep.equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective F
        ((IsProjective.iff_projective F.ρ.asModule).mp Module.Projective.of_free)
    let projLin : Q₀.V →ₗ[k] F₀.V :=
      { toFun := Finsupp.subtypeDomain (· ∈ S)
        map_add' := fun _ _ ↦ Finsupp.subtypeDomain_add
        map_smul' := fun r φ ↦ Finsupp.ext fun ⟨v, hv⟩ ↦ rfl }
    let inclLin : F₀.V →ₗ[k] Q₀.V := Finsupp.lmapDomain k[G] k Subtype.val
    let projS : Q ⟶ F := Rep.ofHom
      { toLinearMap := eF.toLinearMap.comp (projLin.comp eQ.symm.toLinearMap)
        isIntertwining' := fun g ↦ LinearMap.ext fun q ↦ by
          have hQ : eQ.symm (Q.ρ g q) = Q₀.ρ g (eQ.symm q) := by
            simpa using LinearMap.congr_fun (eQ.symm.isIntertwining' g) q
          have hF : F.ρ g (eF (Finsupp.subtypeDomain (· ∈ S) (eQ.symm q))) =
              eF (F₀.ρ g (Finsupp.subtypeDomain (· ∈ S) (eQ.symm q))) := by
            simpa using (LinearMap.congr_fun (eF.isIntertwining' g) _).symm
          change eF (Finsupp.subtypeDomain (· ∈ S) (eQ.symm (Q.ρ g q))) =
            F.ρ g (eF (Finsupp.subtypeDomain (· ∈ S) (eQ.symm q)))
          rw [hQ, hF]; congr 1
          dsimp only [Q₀, F₀, Representation.free]
          induction eQ.symm q using Finsupp.induction_linear with
          | zero =>
            have h0 : Finsupp.subtypeDomain (· ∈ S) (0 : P.V →₀ k[G]) = 0 := rfl
            rw [map_zero, h0, map_zero]
          | add f₁ f₂ h₁ h₂ =>
            rw [map_add, Finsupp.subtypeDomain_add, Finsupp.subtypeDomain_add, map_add, h₁, h₂]
          | single w a =>
            rw [Representation.finsupp_single]
            by_cases hw : w ∈ S
            · have hsub : ∀ b : k[G], Finsupp.subtypeDomain (· ∈ S) (Finsupp.single w b) =
                  Finsupp.single ⟨w, hw⟩ b := fun b ↦ Finsupp.ext fun ⟨v, hv⟩ ↦ by
                simp only [Finsupp.subtypeDomain_apply, Finsupp.single_apply, Subtype.mk.injEq]
              rw [hsub, hsub, Representation.finsupp_single]
            · have hsub : ∀ b : k[G], Finsupp.subtypeDomain (· ∈ S) (Finsupp.single w b) = 0 :=
                fun b ↦ Finsupp.ext fun ⟨v, hv⟩ ↦ by
                  have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
                  simp only [Finsupp.subtypeDomain_apply, Finsupp.single_apply, hne, ↓reduceIte,
                    Finsupp.coe_zero, Pi.zero_apply]
              rw [hsub, hsub, map_zero] }
    let inclS : F ⟶ Q := Rep.ofHom
      { toLinearMap := eQ.toLinearMap.comp (inclLin.comp eF.symm.toLinearMap)
        isIntertwining' := fun g ↦ LinearMap.ext fun q ↦ by
          have hF : eF.symm (F.ρ g q) = F₀.ρ g (eF.symm q) := by
            simpa using LinearMap.congr_fun (eF.symm.isIntertwining' g) q
          have hQ : Q.ρ g (eQ (Finsupp.mapDomain Subtype.val (eF.symm q))) =
              eQ (Q₀.ρ g (Finsupp.mapDomain Subtype.val (eF.symm q))) := by
            simpa using (LinearMap.congr_fun (eQ.isIntertwining' g) _).symm
          change eQ (Finsupp.mapDomain Subtype.val (eF.symm (F.ρ g q))) =
            Q.ρ g (eQ (Finsupp.mapDomain Subtype.val (eF.symm q)))
          rw [hF, hQ]; congr 1
          induction eF.symm q using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ h₁ h₂ =>
            rw [map_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, map_add, h₁, h₂]
          | single v r =>
            dsimp only [Q₀, F₀, Representation.free]
            rw [Finsupp.mapDomain_single, Representation.finsupp_single,
              Representation.finsupp_single, Finsupp.mapDomain_single] }
    have hsplit : j ≫ projS ≫ inclS = j := by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (bX.ext fun a ↦ ?_))
      change eQ (Finsupp.mapDomain Subtype.val
        (eF.symm (eF (Finsupp.subtypeDomain (· ∈ S) (eQ.symm (j.hom (bX a))))))) = j.hom (bX a)
      rw [eF.symm_apply_apply]
      have hsup : ∀ v ∈ (eQ.symm (j.hom (bX a))).support, v ∈ S := fun v hv ↦
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hv⟩
      have hext : Finsupp.mapDomain Subtype.val
          (Finsupp.subtypeDomain (· ∈ S) (eQ.symm (j.hom (bX a)))) = eQ.symm (j.hom (bX a)) := by
        refine Finsupp.ext fun v ↦ ?_
        by_cases hv : v ∈ S
        · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv⟩).trans
            (Finsupp.subtypeDomain_apply)
        · rw [Finsupp.mapDomain_of_notMem_image_support (by rintro ⟨⟨w, hw⟩, -, rfl⟩; exact hv hw)]
          exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hv (hsup v hmem)).symm
      rw [hext, eQ.apply_symm_apply]
    exact ⟨F, hFfin, isRelProjectiveTo_of_projective M F, j ≫ projS, inclS ≫ π ≫ p, by
      calc i ≫ p = (j ≫ π) ≫ p := by simp [j, Category.assoc, hσπ]
        _ = ((j ≫ projS ≫ inclS) ≫ π) ≫ p := by rw [hsplit]
        _ = j ≫ projS ≫ inclS ≫ π ≫ p := by simp [Category.assoc]⟩
  · have : Subsingleton X.V := not_nontrivial_iff_subsingleton.mp hX
    have hSubBot : Subsingleton (⊥_ (Rep.{w} k G)).V := ⟨fun a b ↦ by
      have h0 : 𝟙 (⊥_ (Rep.{w} k G)) = 0 := Limits.initialIsInitial.isZero.eq_of_src _ _
      have ha : a = 0 := by
        simpa [Rep.id_apply] using
          congrArg (fun φ : ⊥_ (Rep.{w} k G) ⟶ ⊥_ (Rep.{w} k G) ↦ φ.hom a) h0
      have hb : b = 0 := by
        simpa [Rep.id_apply] using
          congrArg (fun φ : ⊥_ (Rep.{w} k G) ⟶ ⊥_ (Rep.{w} k G) ↦ φ.hom b) h0
      exact ha.trans hb.symm⟩
    have : Module.Finite k (⊥_ (Rep.{w} k G)).V :=
      ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by
        rw [hSubBot.elim x 0]; exact Submodule.zero_mem _⟩⟩
    refine ⟨⊥_ (Rep.{w} k G), inferInstance, isRelProjectiveTo_zero M, 0, 0, ?_⟩
    ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- **Finite-dimensional factorization in `Rep.relStableIdeal M`**: over a field `k` for a finite
group `G`, any morphism `f : X ⟶ Y` in `Rep.relStableIdeal M` with `M` and `X` finite-dimensional
factors through a finite-dimensional relatively `M`-projective representation. -/
theorem exists_finite_of_mem_relStableIdeal {M X Y : Rep.{w} k G}
    [Module.Finite k M] [Module.Finite k X] {f : X ⟶ Y}
    (hf : f ∈ (relStableIdeal M).hom X Y) :
    ∃ P : Rep.{w} k G, Module.Finite k P ∧ IsRelProjectiveTo M P ∧
      ∃ (i : X ⟶ P) (p : P ⟶ Y), f = i ≫ p := by
  obtain ⟨P, hP, i, p, rfl⟩ := (mem_relStableIdeal_iff M f).mp hf
  by_cases hM : Nontrivial M.V
  · obtain ⟨Z, -, ⟨ret⟩⟩ := hP.exists_retract_tprod
    have hfac : i ≫ p = (i ≫ ret.i) ≫ (ret.r ≫ p) := by
      rw [Category.assoc, ← Category.assoc ret.i ret.r, ret.retract, Category.id_comp]
    rw [hfac]
    exact exists_finite_factor_of_tprod (i ≫ ret.i) (ret.r ≫ p)
  · have : Subsingleton M.V := not_nontrivial_iff_subsingleton.mp hM
    have : Projective P := (isRelProjectiveTo_iff_projective_of_subsingleton M P).mp hP
    exact exists_finite_factor_of_projective i p

/-- **Finite-dimensional direct-summand characterization**: over a field `k` for a finite group
`G`, two finite-dimensional representations `X` and `Y` are stably isomorphic relative to a
finite-dimensional `M` if and only if `X ⊞ P ≅ Y ⊞ Q` for some finite-dimensional relatively
`M`-projective representations `P` and `Q`. -/
theorem isRelStableIso_iff_exists_biprod_finite {M X Y : Rep.{w} k G}
    [Module.Finite k M] [Module.Finite k X] [Module.Finite k Y] :
    IsRelStableIso M X Y ↔
      ∃ P Q : Rep.{w} k G, Module.Finite k P ∧ Module.Finite k Q ∧
        IsRelProjectiveTo M P ∧ IsRelProjectiveTo M Q ∧ Nonempty (X ⊞ P ≅ Y ⊞ Q) := by
  constructor
  · intro h
    obtain ⟨f, g, hfg, hgf⟩ := (isRelStableIso_iff M X Y).mp h
    have h₁ : 𝟙 X - f ≫ g ∈ (relStableIdeal M).hom X X := by
      simpa [neg_sub] using ((relStableIdeal M).hom X X).neg_mem hfg
    have h₂ : 𝟙 Y - g ≫ f ∈ (relStableIdeal M).hom Y Y := by
      simpa [neg_sub] using ((relStableIdeal M).hom Y Y).neg_mem hgf
    obtain ⟨P₁, hP₁fin, hP₁, i₁, p₁, hi₁⟩ := exists_finite_of_mem_relStableIdeal h₁
    obtain ⟨Q₁, hQ₁fin, hQ₁, i₂, p₂, hi₂⟩ := exists_finite_of_mem_relStableIdeal h₂
    obtain ⟨K, ⟨hret⟩, hK, he⟩ := split_epi_kernel_retract f g i₁ p₁ hi₁ i₂ p₂ hi₂ hP₁ hQ₁
    have hPQfin : Module.Finite k (P₁ ⊞ Q₁ : Rep.{w} k G).V := by
      let eProd : (P₁ ⊞ Q₁ : Rep.{w} k G).V ≃ₗ[k] P₁.V × Q₁.V :=
        ((biprodAsModuleEquiv P₁ Q₁).restrictScalars k).trans
          (LinearEquiv.prodCongr P₁.ρ.asModuleEquiv Q₁.ρ.asModuleEquiv)
      exact Module.Finite.equiv eProd.symm
    have hKfin : Module.Finite k K :=
      Module.Finite.of_surjective hret.r.hom.toLinearMap fun x ↦
        ⟨hret.i.hom x, congrArg (fun φ : K ⟶ K ↦ φ.hom x) hret.retract⟩
    exact ⟨Q₁, K, hQ₁fin, hKfin, hQ₁, hK, he⟩
  · rintro ⟨P, Q, -, -, hP, hQ, he⟩
    exact (isRelStableIso_iff_exists_biprod M X Y).mpr ⟨P, Q, hP, hQ, he⟩

private def tprodLeftFunctorStable (Z : Rep.{w} k G) : Rep.{w} k G ⥤ Rep.{w} k G where
  obj X := Rep.of (Z.ρ.tprod X.ρ)
  map f := Rep.ofHom (Representation.IntertwiningMap.lTensor Z.ρ f.hom)
  map_id X := by ext1; simp
  map_comp _ _ := by
    ext1; exact Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl)

private instance instAdditiveTprodLeftFunctorStable (Z : Rep.{w} k G) :
    (tprodLeftFunctorStable Z).Additive where
  map_add {X Y} f g := by
    ext1; exact Representation.IntertwiningMap.ext
      (TensorProduct.ext' fun z x ↦ TensorProduct.tmul_add z (f.hom x) (g.hom x))

/-- Tensoring on the left preserves relative stable isomorphism modulo any finite-dimensional `M`
(with no finiteness assumptions on `X`, `Y`, or `Z`). -/
theorem IsRelStableIso.tprodLeft {M X Y : Rep.{w} k G} (Z : Rep.{w} k G)
    [Module.Finite k M] (h : IsRelStableIso M X Y) :
    IsRelStableIso M (Rep.of (Z.ρ.tprod X.ρ)) (Rep.of (Z.ρ.tprod Y.ρ)) := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := (isRelStableIso_iff_exists_biprod M X Y).mp h
  have : PreservesBinaryBiproducts (tprodLeftFunctorStable Z) :=
    preservesBinaryBiproducts_of_preservesBiproducts (tprodLeftFunctorStable Z)
  refine (isRelStableIso_iff_exists_biprod M _ _).mpr
    ⟨Rep.of (Z.ρ.tprod P.ρ), Rep.of (Z.ρ.tprod Q.ρ), hP.tprodLeft Z, hQ.tprodLeft Z, ⟨?_⟩⟩
  exact ((tprodLeftFunctorStable Z).mapBiprod X P).symm ≪≫
    (tprodLeftFunctorStable Z).mapIso e ≪≫ (tprodLeftFunctorStable Z).mapBiprod Y Q

/-- Tensoring on the right preserves relative stable isomorphism modulo any finite-dimensional `M`.
-/
theorem IsRelStableIso.tprodRight {M X Y : Rep.{w} k G} (Z : Rep.{w} k G)
    [Module.Finite k M] (h : IsRelStableIso M X Y) :
    IsRelStableIso M (Rep.of (X.ρ.tprod Z.ρ)) (Rep.of (Y.ρ.tprod Z.ρ)) :=
  (IsRelStableIso.of_iso M (Rep.mkIso (Representation.TensorProduct.comm X.ρ Z.ρ))).trans <|
    (h.tprodLeft Z).trans
      (IsRelStableIso.of_iso M (Rep.mkIso (Representation.TensorProduct.comm Z.ρ Y.ρ)))

/-- Two-sided tensor compatibility for relative stable isomorphism over `Rep.{w} k G`. -/
theorem IsRelStableIso.tprod {M X₁ Y₁ X₂ Y₂ : Rep.{w} k G}
    [Module.Finite k M] (h₁ : IsRelStableIso M X₁ Y₁) (h₂ : IsRelStableIso M X₂ Y₂) :
    IsRelStableIso M (Rep.of (X₁.ρ.tprod X₂.ρ)) (Rep.of (Y₁.ρ.tprod Y₂.ρ)) :=
  (h₁.tprodRight X₂).trans (h₂.tprodLeft Y₁)

/-- Monoidal left tensor compatibility for relative stable isomorphism over `Rep.{u} k G`. -/
theorem IsRelStableIso.tensorLeft {M X Y : Rep.{u} k G} (Z : Rep.{u} k G)
    [Module.Finite k M] (h : IsRelStableIso M X Y) :
    IsRelStableIso M (Z ⊗ X : Rep.{u} k G) (Z ⊗ Y : Rep.{u} k G) := h.tprodLeft Z

/-- Monoidal right tensor compatibility for relative stable isomorphism over `Rep.{u} k G`. -/
theorem IsRelStableIso.tensorRight {M X Y : Rep.{u} k G} (Z : Rep.{u} k G)
    [Module.Finite k M] (h : IsRelStableIso M X Y) :
    IsRelStableIso M (X ⊗ Z : Rep.{u} k G) (Y ⊗ Z : Rep.{u} k G) := h.tprodRight Z

/-- Monoidal two-sided tensor compatibility for relative stable isomorphism over `Rep.{u} k G`. -/
theorem IsRelStableIso.tensor {M X₁ Y₁ X₂ Y₂ : Rep.{u} k G}
    [Module.Finite k M] (h₁ : IsRelStableIso M X₁ Y₁) (h₂ : IsRelStableIso M X₂ Y₂) :
    IsRelStableIso M (X₁ ⊗ X₂ : Rep.{u} k G) (Y₁ ⊗ Y₂ : Rep.{u} k G) := h₁.tprod h₂

/-- Stable isomorphism modulo the left regular representation `k[G]` (ordinary projective stable
isomorphism) implies relative stable isomorphism modulo every representation `M`. -/
theorem IsRelStableIso.of_projective_stable (M : Rep.{max u v} k G) {X Y : Rep.{max u v} k G}
    (h : IsRelStableIso (Rep.leftRegular k G) X Y) : IsRelStableIso M X Y := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := (isRelStableIso_iff_exists_biprod (Rep.leftRegular k G) X Y).mp h
  have : Projective P := (isRelProjectiveTo_leftRegular_iff_projective P).mp hP
  have : Projective Q := (isRelProjectiveTo_leftRegular_iff_projective Q).mp hQ
  exact IsRelStableIso.of_projective_biprod M e

end FiniteGroupField

/-! ### Modular Separation Witnesses over `ZMod 2` -/

section ModularWitnesses

/-- Positive modular witness: `Rep.leftRegular` is stably isomorphic to zero modulo itself over
`ZMod 2`. -/
theorem isRelStableIso_leftRegular_zero_zmod_two :
    IsRelStableIso (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))
      (⊥_ (Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)))) :=
  (isRelStableIso_zero_iff _ _).mpr isRelProjectiveTo_leftRegular_self_zmod_two

/-- Positive modular witness: the trivial representation is stably isomorphic to zero modulo
itself over `ZMod 2`. -/
theorem isRelStableIso_trivial_zero_zmod_two :
    IsRelStableIso (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
      (⊥_ (Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)))) :=
  (isRelStableIso_zero_iff _ _).mpr isRelProjectiveTo_trivial_self_zmod_two

/-- Negative modular witness: the trivial representation of `Multiplicative (ZMod 2)` over
`ZMod 2` is not stably isomorphic to zero modulo `Rep.leftRegular`. -/
theorem not_isRelStableIso_leftRegular_trivial_zero_zmod_two :
    ¬ IsRelStableIso (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))
        (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
        (⊥_ (Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)))) := by
  rw [isRelStableIso_zero_iff]
  exact not_isRelProjectiveTo_leftRegular_trivial_zmod_two

/-- Nontrivial positive witness for `Rep.IsRelStableIso` over `ZMod 2`. -/
theorem exists_nontrivial_isRelStableIso_zero :
    ∃ M X : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Nontrivial M.V ∧ Nontrivial X.V ∧
        IsRelStableIso M X (⊥_ (Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)))) :=
  ⟨Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, isRelStableIso_leftRegular_zero_zmod_two⟩

/-- Nontrivial negative witness separating `Rep.IsRelStableIso` from vacuity over `ZMod 2`. -/
theorem exists_nontrivial_not_isRelStableIso_zero :
    ∃ M X : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Nontrivial M.V ∧ Nontrivial X.V ∧
        ¬ IsRelStableIso M X (⊥_ (Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)))) :=
  ⟨Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2),
    inferInstance, inferInstance, not_isRelStableIso_leftRegular_trivial_zero_zmod_two⟩

end ModularWitnesses

end

end Rep
