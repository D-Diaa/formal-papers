/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Coefficient
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Expectation
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Functoriality
public import TauCeti.Analysis.CStarAlgebra.Action.Ideal

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import TauCeti.Analysis.CStarAlgebra.Action.Basic
import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Discrete
import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Fourier
import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Full
import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Ideal
import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Regular
import TauCeti.Analysis.CStarAlgebra.Action.Equivariant
import TauCeti.Analysis.CStarAlgebra.Action.Hom
import TauCeti.Analysis.CStarAlgebra.Action.Quotient
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Ideal
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal

/-!
# Integer C*-Actions, Equivariant Ideals, and Crossed Product Bridges

Bridge connecting point-norm continuous C*-actions `TauCeti.CStarAction`, invariant closed
two-sided ideals (`TauCeti.Analysis.CStarAlgebra.Action.Ideal`), full and discrete regular
crossed products (`TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.*`), C*-conditional
expectations (`TauCeti.CStarConditionalExpectation`), and completely positive matrix
compressions (`PaperLib.Analysis.OperatorSpace.KadisonSchwarz` and
`TauCeti.Analysis.CStarAlgebra.CStarMatrix`), together with non-degenerate witnesses on
`ℂ × ℂ × ℂ` and the integer regular crossed product of `ℂ`, proved under standard Lean axioms.
-/

public section

noncomputable section

universe u

open MeasureTheory
open scoped CompactlySupported CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace Analysis.CStarActionCrossedInterop

open TauCeti

/-! ### Section 1: Integer Actions from Single `*`-Automorphisms -/

section IntAction

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Construct a point-norm continuous `Multiplicative ℤ` C*-action on `A` from a single
complex `*`-algebra automorphism `α : A ≃⋆ₐ[ℂ] A`. -/
def cstarActionOfIntAutomorphism (α : A ≃⋆ₐ[ℂ] A) : CStarAction (Multiplicative ℤ) A where
  toMonoidHom := zpowersHom (A ≃⋆ₐ[ℂ] A) α; continuous_orbit _ := continuous_of_discreteTopology

/-- Definitional characterization of `cstarActionOfIntAutomorphism`. -/
theorem cstarActionOfIntAutomorphism_def (α : A ≃⋆ₐ[ℂ] A) :
    (cstarActionOfIntAutomorphism α).toMonoidHom = zpowersHom (A ≃⋆ₐ[ℂ] A) α := by
  rw [cstarActionOfIntAutomorphism]

/-- Evaluation of `cstarActionOfIntAutomorphism α` at `g : Multiplicative ℤ`. -/
theorem cstarActionOfIntAutomorphism_apply (α : A ≃⋆ₐ[ℂ] A) (g : Multiplicative ℤ) (a : A) :
    cstarActionOfIntAutomorphism α g a = (α ^ Multiplicative.toAdd g) a := by
  rw [← CStarAction.toMonoidHom_apply, cstarActionOfIntAutomorphism_def, zpowersHom_apply]

/-- Evaluation of `cstarActionOfIntAutomorphism α` at `Multiplicative.ofAdd k`. -/
@[simp, grind =]
theorem cstarActionOfIntAutomorphism_ofAdd (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    cstarActionOfIntAutomorphism α (Multiplicative.ofAdd k) a = (α ^ k) a := by
  rw [cstarActionOfIntAutomorphism_apply, toAdd_ofAdd]

/-- Evaluation at `Multiplicative.ofAdd 1` applies `α`. -/
theorem cstarActionOfIntAutomorphism_one (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    cstarActionOfIntAutomorphism α (Multiplicative.ofAdd 1) a = α a := by simp

/-- Evaluation at `Multiplicative.ofAdd (-1)` applies `α.symm`. -/
theorem cstarActionOfIntAutomorphism_neg_one (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    cstarActionOfIntAutomorphism α (Multiplicative.ofAdd (-1)) a = α.symm a := by
  rw [cstarActionOfIntAutomorphism_ofAdd, zpow_neg_one]; rfl

/-- Evaluation at `Multiplicative.ofAdd 0` acts as the identity. -/
theorem cstarActionOfIntAutomorphism_zero (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    cstarActionOfIntAutomorphism α (Multiplicative.ofAdd 0) a = a := by simp

/-- The integer action generated by `StarAlgEquiv.refl ℂ A` is `CStarAction.trivial`. -/
@[simp]
theorem cstarActionOfIntAutomorphism_trivial :
    cstarActionOfIntAutomorphism (StarAlgEquiv.refl ℂ A) =
      (CStarAction.trivial : CStarAction (Multiplicative ℤ) A) := by
  ext g a; rw [cstarActionOfIntAutomorphism_apply, CStarAction.trivial_apply,
    show StarAlgEquiv.refl ℂ A = (1 : A ≃⋆ₐ[ℂ] A) from rfl, one_zpow]; rfl

/-- Passing to `α.symm` corresponds to inverting the group parameter. -/
@[simp]
theorem cstarActionOfIntAutomorphism_symm (α : A ≃⋆ₐ[ℂ] A) (g : Multiplicative ℤ) (a : A) :
    cstarActionOfIntAutomorphism α.symm g a = cstarActionOfIntAutomorphism α g⁻¹ a := by
  rw [cstarActionOfIntAutomorphism_apply, cstarActionOfIntAutomorphism_apply, toAdd_inv,
    zpow_neg, show α.symm = α⁻¹ from rfl, inv_zpow]

/-- Conjugating `cstarActionOfIntAutomorphism α` by `e : A ≃⋆ₐ[ℂ] B`. -/
@[simp]
theorem cstarActionOfIntAutomorphism_conjugate (α : A ≃⋆ₐ[ℂ] A) (e : A ≃⋆ₐ[ℂ] B) :
    (cstarActionOfIntAutomorphism α).conjugate e =
      cstarActionOfIntAutomorphism ((e.symm.trans α).trans e) := by
  ext g b
  rw [CStarAction.conjugate_apply, cstarActionOfIntAutomorphism_apply,
    cstarActionOfIntAutomorphism_apply]
  induction Multiplicative.toAdd g using Int.induction_on generalizing b with
  | zero => simp [StarAlgEquiv.one_apply]
  | succ m ih =>
    rw [zpow_add_one, zpow_add_one, StarAlgEquiv.mul_apply, StarAlgEquiv.mul_apply, ← ih]
    simp [StarAlgEquiv.trans_apply]
  | pred m ih =>
    have hstep (x : A) : e (α⁻¹ x) = ((e.symm.trans α).trans e)⁻¹ (e x) := by
      change e (α.symm x) = ((e.symm.trans α).trans e).symm (e x); simp
    have hcomm (n : ℤ) (x : A) : (α ^ n) (α⁻¹ x) = α⁻¹ ((α ^ n) x) := by
      rw [← StarAlgEquiv.mul_apply, ← StarAlgEquiv.mul_apply, ← zpow_sub_one, ← zpow_neg_one,
        ← zpow_add, show n - 1 = (-1) + n by omega]
    rw [zpow_sub_one, zpow_sub_one, StarAlgEquiv.mul_apply, StarAlgEquiv.mul_apply,
      hcomm, hstep, ih, ← StarAlgEquiv.mul_apply, ← StarAlgEquiv.mul_apply, ← zpow_sub_one,
      ← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + -(m : ℤ) = -(m : ℤ) - 1 by omega]

/-- A subset `s ⊆ A` is invariant under `cstarActionOfIntAutomorphism α` iff both `α` and
`α.symm` preserve `s`. -/
theorem isInvariant_cstarActionOfIntAutomorphism_iff (α : A ≃⋆ₐ[ℂ] A) (s : Set A) :
    _root_.IsInvariant (fun g a ↦ cstarActionOfIntAutomorphism α g a) s ↔
      (∀ a ∈ s, α a ∈ s) ∧ (∀ a ∈ s, α.symm a ∈ s) := by
  refine ⟨fun hs ↦ ⟨fun a ha ↦ by simpa using hs (Multiplicative.ofAdd 1) ha, fun a ha ↦ ?_⟩, ?_⟩
  · have h : cstarActionOfIntAutomorphism α (Multiplicative.ofAdd (-1)) a ∈ s := hs _ ha
    rwa [cstarActionOfIntAutomorphism_neg_one] at h
  · rintro ⟨hα, hα_symm⟩ g a ha
    change cstarActionOfIntAutomorphism α g a ∈ s; rw [cstarActionOfIntAutomorphism_apply]
    induction Multiplicative.toAdd g using Int.induction_on generalizing a with
    | zero => simpa [StarAlgEquiv.one_apply] using ha
    | succ m ih => rw [zpow_add_one, StarAlgEquiv.mul_apply]; exact ih (hα a ha)
    | pred m ih => rw [zpow_sub_one, StarAlgEquiv.mul_apply]; exact ih (hα_symm a ha)

/-- Equivariance between integer actions reduces to intertwining the generating automorphisms. -/
theorem isEquivariant_cstarActionOfIntAutomorphism_iff
    (α : A ≃⋆ₐ[ℂ] A) (β : B ≃⋆ₐ[ℂ] B) (f : A →⋆ₙₐ[ℂ] B) :
    (cstarActionOfIntAutomorphism α).IsEquivariant (cstarActionOfIntAutomorphism β) f ↔
      ∀ a : A, f (α a) = β (f a) := by
  rw [CStarAction.isEquivariant_iff]
  refine ⟨fun h a ↦ by simpa using h (Multiplicative.ofAdd 1) a, fun hf g a ↦ ?_⟩
  have hfinv (x : A) : f (α.symm x) = β.symm (f x) := β.injective <| by
    change β (f (α.symm x)) = β (β.symm (f x)); rw [β.apply_symm_apply, ← hf, α.apply_symm_apply]
  rw [cstarActionOfIntAutomorphism_apply, cstarActionOfIntAutomorphism_apply]
  induction Multiplicative.toAdd g using Int.induction_on generalizing a with
  | zero => simp [StarAlgEquiv.one_apply]
  | succ m ih =>
    rw [zpow_add_one, zpow_add_one, StarAlgEquiv.mul_apply, StarAlgEquiv.mul_apply, ih, hf]
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one, StarAlgEquiv.mul_apply, StarAlgEquiv.mul_apply, ih]
    exact congrArg (β ^ (-(m : ℤ))) (hfinv a)

/-- Construct an equivariant homomorphism between integer C*-actions from a non-unital
`*`-homomorphism intertwining the generating automorphisms. -/
def homOfIntAutomorphism (α : A ≃⋆ₐ[ℂ] A) (β : B ≃⋆ₐ[ℂ] B) (f : A →⋆ₙₐ[ℂ] B)
    (hf : ∀ a : A, f (α a) = β (f a)) :
    CStarAction.Hom (cstarActionOfIntAutomorphism α) (cstarActionOfIntAutomorphism β) where
  toNonUnitalStarAlgHom := f
  map_action' g a := ((isEquivariant_cstarActionOfIntAutomorphism_iff α β f).mpr hf).apply g a

/-- Pointwise evaluation of `homOfIntAutomorphism`. -/
@[simp, grind =]
theorem homOfIntAutomorphism_apply (α : A ≃⋆ₐ[ℂ] A) (β : B ≃⋆ₐ[ℂ] B) (f : A →⋆ₙₐ[ℂ] B)
    (hf : ∀ a : A, f (α a) = β (f a)) (a : A) :
    homOfIntAutomorphism α β f hf a = f a := by rw [homOfIntAutomorphism]; rfl

end IntAction

/-! ### Section 2: Equivariant Preimages, Restrictions, Quotient Maps, and Crossed Product Ideals -/

section InvariantIdeals

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : CStarAction G A} {β : CStarAction G B} {γ : CStarAction G C}

/-- Pulling back an invariant two-sided ideal `J` along `f : CStarAction.Hom α β` produces an
invariant two-sided ideal `TwoSidedIdeal.comap f.toNonUnitalStarAlgHom J`. -/
theorem equivariantHom_preimage_invariantIdeal (f : CStarAction.Hom α β)
    {J : TwoSidedIdeal B} (hJ : _root_.IsInvariant (fun g b ↦ β g b) (J : Set B)) :
    _root_.IsInvariant (fun g a ↦ α g a)
      (TwoSidedIdeal.comap f.toNonUnitalStarAlgHom J : Set A) := IsInvariant.comap_ideal hJ f

/-- The preimage of a closed two-sided ideal under an equivariant C*-homomorphism is closed. -/
theorem isClosed_equivariantHom_preimage_ideal (f : CStarAction.Hom α β)
    (J : TwoSidedIdeal B) [hJ : IsClosed (J : Set B)] :
    IsClosed ((TwoSidedIdeal.comap f.toNonUnitalStarAlgHom J : TwoSidedIdeal A) : Set A) := by
  have hset : ((TwoSidedIdeal.comap f.toNonUnitalStarAlgHom J : TwoSidedIdeal A) : Set A) =
      f ⁻¹' (J : Set B) := by ext a; simp [TwoSidedIdeal.mem_comap]
  exact hset ▸ hJ.preimage (map_continuous f.toNonUnitalStarAlgHom)

/-- Restriction of an equivariant homomorphism `f` sending a closed invariant ideal `I` into `J`. -/
def equivariantHomMapRestrictIdeal (f : CStarAction.Hom α β)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (hJ : _root_.IsInvariant (fun g b ↦ β g b) (J : Set B)) (hfIJ : ∀ a ∈ I, f a ∈ J) :
    CStarAction.Hom hI.restrictIdeal hJ.restrictIdeal where
  toNonUnitalStarAlgHom :=
    { toFun := fun x ↦ ⟨f (x : A), hfIJ (x : A) x.2⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f (x : A) (y : A))
      map_smul' := fun c x ↦ Subtype.ext (map_smul f c (x : A))
      map_mul' := fun x y ↦ Subtype.ext (map_mul f (x : A) (y : A))
      map_star' := fun x ↦ Subtype.ext (map_star f (x : A)) }
  map_action' g x := Subtype.ext <| by
    change f ((hI.restrictIdeal g x : I) : A) =
      (hJ.restrictIdeal g ⟨f (x : A), hfIJ (x : A) x.2⟩ : J)
    rw [IsInvariant.coe_restrictIdeal_apply, IsInvariant.coe_restrictIdeal_apply, f.map_action]

/-- Pointwise evaluation of `equivariantHomMapRestrictIdeal`. -/
@[simp, grind =]
theorem equivariantHom_map_restrictIdeal_apply (f : CStarAction.Hom α β)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (hJ : _root_.IsInvariant (fun g b ↦ β g b) (J : Set B)) (hfIJ : ∀ a ∈ I, f a ∈ J) (x : I) :
    ((equivariantHomMapRestrictIdeal f hI hJ hfIJ x : J) : B) = f (x : A) := by
  rw [equivariantHomMapRestrictIdeal]; rfl

/-- Induced equivariant quotient morphism `A ⧸ I → B ⧸ J` for `f(I) ⊆ J`. -/
def equivariantHomQuotientMap (f : CStarAction.Hom α β)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (hJ : _root_.IsInvariant (fun g b ↦ β g b) (J : Set B)) (hfIJ : ∀ a ∈ I, f a ∈ J) :
    CStarAction.Hom (α.quotient I hI) (β.quotient J hJ) :=
  ((β.quotientMkHom J hJ).comp f).quotientLift I hI fun a ha ↦ by
    rw [CStarAction.Hom.comp_apply, β.quotientMkHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact hfIJ a ha

/-- Evaluation of `equivariantHomQuotientMap` on quotient classes. -/
@[simp, grind =]
theorem equivariantHom_quotientMap_mk (f : CStarAction.Hom α β)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (hJ : _root_.IsInvariant (fun g b ↦ β g b) (J : Set B)) (hfIJ : ∀ a ∈ I, f a ∈ J) (a : A) :
    equivariantHomQuotientMap f hI hJ hfIJ (TwoSidedIdeal.Quotient.mk I a) =
      TwoSidedIdeal.Quotient.mk J (f a) := by
  rw [equivariantHomQuotientMap, CStarAction.Hom.quotientLift_mk, CStarAction.Hom.comp_apply,
    β.quotientMkHom_apply]

/-- The restricted `Multiplicative ℤ` action on a closed invariant ideal `I` equals the integer
action generated by `hI.restrictIdealEquiv (Multiplicative.ofAdd 1)`. -/
theorem restrictIdeal_cstarActionOfIntAutomorphism_eq (α : A ≃⋆ₐ[ℂ] A)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ cstarActionOfIntAutomorphism α g a) (I : Set A)) :
    hI.restrictIdeal =
      cstarActionOfIntAutomorphism (hI.restrictIdealEquiv (Multiplicative.ofAdd 1)) := by
  ext g x
  have h1 : (hI.restrictIdealEquiv (Multiplicative.ofAdd 1) : I ≃⋆ₐ[ℂ] I) =
      hI.restrictIdeal (Multiplicative.ofAdd 1) := by
    ext y; rw [IsInvariant.restrictIdealEquiv_apply, IsInvariant.restrictIdeal_apply]
  have hpow : (zpowersHom (I ≃⋆ₐ[ℂ] I) (hI.restrictIdealEquiv (Multiplicative.ofAdd 1))) =
      (hI.restrictIdeal).toMonoidHom := by
    apply (zpowersHom (I ≃⋆ₐ[ℂ] I)).symm.injective
    rw [Equiv.symm_apply_apply, zpowersHom_symm_apply, CStarAction.toMonoidHom_apply, h1]
  have heq : cstarActionOfIntAutomorphism (hI.restrictIdealEquiv (Multiplicative.ofAdd 1)) g =
      hI.restrictIdeal g := by
    rw [← CStarAction.toMonoidHom_apply, cstarActionOfIntAutomorphism_def, hpow]; rfl
  rw [IsInvariant.restrictIdeal_apply, heq, IsInvariant.restrictIdeal_apply]

end InvariantIdeals

section FullCrossedIdeals

/-- Functoriality of `FullCrossedProduct` on equivariant integer-automorphism homomorphisms. -/
theorem fullCrossedProductMap_homOfIntAutomorphism_comp {A B C : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A ≃⋆ₐ[ℂ] A) (β : B ≃⋆ₐ[ℂ] B) (γ : C ≃⋆ₐ[ℂ] C)
    (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a))
    (g : B →⋆ₙₐ[ℂ] C) (hg : ∀ b, g (β b) = γ (g b))
    (hfg : ∀ a, (g.comp f) (α a) = γ ((g.comp f) a))
    (μ : Measure (Multiplicative ℤ)) [μ.IsHaarMeasure] :
    (homOfIntAutomorphism α γ (g.comp f) hfg).fullCrossedProductMap μ =
      ((homOfIntAutomorphism β γ g hg).fullCrossedProductMap μ).comp
        ((homOfIntAutomorphism α β f hf).fullCrossedProductMap μ) := by
  rw [show homOfIntAutomorphism α γ (g.comp f) hfg = (homOfIntAutomorphism β γ g hg).comp
    (homOfIntAutomorphism α β f hf) from CStarAction.Hom.ext fun a ↦ by simp,
    CStarAction.Hom.fullCrossedProductMap_comp]

/-- Every closed invariant `TwoSidedIdeal` `I` of `(A, G, α)` induces a closed isometric embedding
of `FullCrossedProduct` into `FullCrossedProduct α μ` whose image is a closed two-sided ideal. -/
theorem fullCrossedProduct_invariantIdeal_embedding {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] (α : CStarAction G A) (μ : Measure G) [μ.IsHaarMeasure]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) :
    have hJ : _root_.IsInvariant (fun g a ↦ α g a) (I.toNonUnitalStarSubalgebra : Set A) := by
      simpa only [TwoSidedIdeal.coe_toNonUnitalStarSubalgebra] using hI
    Topology.IsClosedEmbedding (hJ.subtypeHom.fullCrossedProductMap μ) ∧
      (∀ (a : CStarAction.FullCrossedProduct α μ) {y},
        y ∈ (hJ.subtypeHom.fullCrossedProductMap μ).range →
          a * y ∈ (hJ.subtypeHom.fullCrossedProductMap μ).range) ∧
      (∀ {y} (a : CStarAction.FullCrossedProduct α μ),
        y ∈ (hJ.subtypeHom.fullCrossedProductMap μ).range →
          y * a ∈ (hJ.subtypeHom.fullCrossedProductMap μ).range) := by
  have hJ : _root_.IsInvariant (fun g a ↦ α g a) (I.toNonUnitalStarSubalgebra : Set A) := by
    simpa only [TwoSidedIdeal.coe_toNonUnitalStarSubalgebra] using hI
  have hmul : ∀ a : A, ∀ x ∈ I.toNonUnitalStarSubalgebra, a * x ∈ I.toNonUnitalStarSubalgebra :=
    fun a x hx ↦ I.mem_toNonUnitalStarSubalgebra.mpr
      (I.mul_mem_left a x (I.mem_toNonUnitalStarSubalgebra.mp hx))
  exact ⟨hJ.isClosedEmbedding_fullCrossedProductMap_subtypeHom μ hmul,
    fun a _ hy ↦ hJ.mul_mem_range_fullCrossedProductMap_subtypeHom_left μ hmul a hy,
    fun {_} a hy ↦ hJ.mul_mem_range_fullCrossedProductMap_subtypeHom_right μ hmul hy a⟩
end FullCrossedIdeals

/-! ### Section 3: Unital Discrete Regular Crossed Products and Implementing Shift Unitaries -/
private def pointSupported {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace A] [Zero A] [DecidableEq G] (g : G) (a : A) : C_c(G, A) where
  toFun h := if h = g then a else 0; continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := HasCompactSupport.intro (isCompact_singleton (x := g)) fun h hh ↦ by
    simp only [Set.mem_singleton_iff] at hh; simp [hh]

private theorem pointSupported_apply {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace A] [Zero A] [DecidableEq G] (g : G) (a : A) (h : G) :
    pointSupported g a h = if h = g then a else 0 := rfl

section UnitalRegularCrossedProduct
variable {G A H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem regular_coefficient_one (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
      Measure.count).coefficient 1 = 1 := by
  apply ContinuousLinearMap.ext; intro ξ
  rw [CStarAction.CovariantRepresentation.regular_coefficient_eq_iff]
  filter_upwards with r; simp [map_one]

/-- For a unital C*-algebra `A` and unital `*`-representation `ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)`,
the identity operator on `L²(G, H)` lies in `TauCeti.CStarAction.regularAlgebra`. -/
theorem one_mem_regularAlgebra (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (1 : Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)) ∈
      CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count := by
  have h1 : (CStarAction.RegularCrossedProduct.coefficient α ρ.toNonUnitalStarAlgHom 1 :
      Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)) = 1 := by
    rw [CStarAction.RegularCrossedProduct.coe_coefficient, regular_coefficient_one]
  exact h1 ▸ (CStarAction.RegularCrossedProduct.coefficient α ρ.toNonUnitalStarAlgHom 1).2

private theorem integratedOperator_pointSupported [DecidableEq G] (α : CStarAction G A)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : G) (a : A) :
    (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
        Measure.count).integratedOperator Measure.count (pointSupported g a) =
      (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
          Measure.count).coefficient a *
        (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
          Measure.count).group g := by
  classical
  let P := CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom Measure.count
  apply ContinuousLinearMap.ext; intro v
  rw [P.integratedOperator_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have h (s : G) : P.coefficient (pointSupported g a s) (P.group s v) =
      ({g} : Set G).indicator (fun _ ↦ P.coefficient a (P.group g v)) s := by
    by_cases hs : s = g <;> simp [pointSupported_apply, hs]
  simp_rw [h]; rw [integral_indicator (measurableSet_singleton _), integral_singleton,
    count_real_singleton]; exact one_smul ℂ _

private theorem group_mem_regularAlgebra (α : CStarAction G A)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : G) :
    (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
        Measure.count).group g ∈
      CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count := by
  classical
  have h := integratedOperator_pointSupported α ρ g (1 : A)
  rw [regular_coefficient_one, one_mul] at h; rw [← h]
  simpa only [CStarAction.RegularCrossedProduct.coe_of,
    CStarAction.CovariantRepresentation.integratedStarAlgHom_apply,
    CStarAction.ConvolutionAlgebra.ofConv_toConv] using
    (CStarAction.RegularCrossedProduct.of α ρ.toNonUnitalStarAlgHom Measure.count
      (CStarAction.ConvolutionAlgebra.toConv (pointSupported g (1 : A)))).2

/-- Unital concrete regular crossed product `A ⋊_{α,r} G` as a closed unital `StarSubalgebra` of
`B(L²(G, H))`, sharing the exact carrier of `TauCeti.CStarAction.regularAlgebra`. -/
def unitalRegularCrossedProduct (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    StarSubalgebra ℂ
      (Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)) where
  carrier := (CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count : Set _)
  mul_mem' hx hy := (CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom _).mul_mem hx hy
  one_mem' := one_mem_regularAlgebra α ρ
  add_mem' hx hy := (CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom _).add_mem hx hy
  zero_mem' := (CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact SMulMemClass.smul_mem c (one_mem_regularAlgebra α ρ)
  star_mem' hx := star_mem (s := CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom _) hx

/-- Carrier equality between `unitalRegularCrossedProduct` and `regularAlgebra`. -/
theorem coe_unitalRegularCrossedProduct (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (unitalRegularCrossedProduct α ρ :
        Set (Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G))) =
      (CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count : Set _) := by
  ext x; rw [SetLike.mem_coe, unitalRegularCrossedProduct]; rfl

/-- `unitalRegularCrossedProduct α ρ` is norm-closed in `B(L²(G, H))`. -/
instance isClosed_unitalRegularCrossedProduct (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (unitalRegularCrossedProduct α ρ :
      Set (Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G))) := by
  rw [coe_unitalRegularCrossedProduct]; infer_instance

/-- The subtype partial order on the closed C*-subalgebra `unitalRegularCrossedProduct α ρ`
makes it a `StarOrderedRing`. -/
instance instStarOrderedRing_unitalRegularCrossedProduct (α : CStarAction G A)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : StarOrderedRing (unitalRegularCrossedProduct α ρ) := by
  let Op := Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)
  have : ContinuousFunctionalCalculus ℂ Op IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  have : ContinuousFunctionalCalculus ℝ Op IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have : StarModule ℝ Op := StarModule.complexToReal
  exact .of_nonneg_iff' add_le_add_right fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦ Subtype.coe_le_coe.mp ?_⟩
    · have hx' : (0 : Op) ≤ (x : Op) := Subtype.coe_le_coe.mpr hx
      refine ⟨⟨CFC.sqrt (x : Op), cfcₙ_nnreal_mem (𝕜 := ℂ) NNReal.sqrt x.2⟩, Subtype.ext ?_⟩
      change (x : Op) = star (CFC.sqrt (x : Op)) * CFC.sqrt (x : Op)
      rw [(CFC.sqrt_nonneg (x : Op)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (x : Op) hx']
    · change (0 : Op) ≤ (x : Op)
      rw [congrArg Subtype.val hs, MulMemClass.coe_mul, StarMemClass.coe_star]
      exact star_mul_self_nonneg (s : Op)

private def toRegular {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (x : unitalRegularCrossedProduct α ρ) :
    CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count :=
  ⟨x.1, (Set.ext_iff.mp (coe_unitalRegularCrossedProduct α ρ) x.1).mp x.2⟩

private def ofRegular {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (x : CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count) :
    unitalRegularCrossedProduct α ρ :=
  ⟨x.1, (Set.ext_iff.mp (coe_unitalRegularCrossedProduct α ρ) x.1).mpr x.2⟩

private lemma toRegular_injective {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} :
    Function.Injective (toRegular (α := α) (ρ := ρ)) := fun _ _ h ↦
  Subtype.ext (congrArg Subtype.val h)

private lemma norm_toRegular {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (x : unitalRegularCrossedProduct α ρ) : ‖toRegular x‖ = ‖x‖ := rfl

private lemma toRegular_mul {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (x y : unitalRegularCrossedProduct α ρ) : toRegular (x * y) = toRegular x * toRegular y :=
  Subtype.ext rfl

private lemma toRegular_star {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (x : unitalRegularCrossedProduct α ρ) : toRegular (star x) = star (toRegular x) :=
  Subtype.ext rfl

/-- Unital coefficient inclusion `A →⋆ₐ[ℂ] unitalRegularCrossedProduct α ρ`. -/
def unitalRegularCrossedProductIncl (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] unitalRegularCrossedProduct α ρ :=
  let coeff := CStarAction.RegularCrossedProduct.coefficient α ρ.toNonUnitalStarAlgHom
  { toFun := fun a ↦ ofRegular (coeff a)
    map_one' := Subtype.ext <| by
      change (coeff 1 : Lp H 2 (Measure.count : Measure G) →L[ℂ]
        Lp H 2 (Measure.count : Measure G)) = 1
      rw [CStarAction.RegularCrossedProduct.coe_coefficient, regular_coefficient_one]
    map_mul' := fun a b ↦ Subtype.ext <| congrArg Subtype.val (map_mul coeff a b)
    map_zero' := Subtype.ext <| congrArg Subtype.val (map_zero coeff)
    map_add' := fun a b ↦ Subtype.ext <| congrArg Subtype.val (map_add coeff a b)
    commutes' := fun c ↦ Subtype.ext <| by
      change (coeff (algebraMap ℂ A c) : Lp H 2 (Measure.count : Measure G) →L[ℂ]
        Lp H 2 (Measure.count : Measure G)) = algebraMap ℂ _ c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
        SetLike.val_smul,
        CStarAction.RegularCrossedProduct.coe_coefficient, regular_coefficient_one]
    map_star' := fun a ↦ Subtype.ext <| congrArg Subtype.val (map_star coeff a) }

private lemma toRegular_incl (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    toRegular (unitalRegularCrossedProductIncl α ρ a) =
      CStarAction.RegularCrossedProduct.coefficient α ρ.toNonUnitalStarAlgHom a := rfl

/-- Faithfulness of `ρ` makes `unitalRegularCrossedProductIncl α ρ` an isometry. -/
theorem isometry_unitalRegularCrossedProductIncl (α : CStarAction G A)
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) :
    Isometry (unitalRegularCrossedProductIncl α ρ) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  have h := (CStarAction.RegularCrossedProduct.isometry_coefficient α ρ.toNonUnitalStarAlgHom
    hρ).dist_eq a b; rw [Subtype.dist_eq] at h ⊢; exact h

private def toRegularLI (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    unitalRegularCrossedProduct α ρ →ₗᵢ[ℂ]
      CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count where
  toFun := toRegular; map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl; norm_map' := norm_toRegular

/-- Continuous linear `g`-th Fourier coefficient map on `unitalRegularCrossedProduct α ρ`. -/
def unitalRegularCrossedProductFourier {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G) :
    unitalRegularCrossedProduct α ρ →L[ℂ] A :=
  (CStarAction.RegularCrossedProduct.fourierCoeff α ρ.toNonUnitalStarAlgHom hρ g).comp
    (toRegularLI α ρ).toContinuousLinearMap

private lemma unitalRegularCrossedProductFourier_eq {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G)
    (x : unitalRegularCrossedProduct α ρ) : unitalRegularCrossedProductFourier hρ g x =
      CStarAction.RegularCrossedProduct.fourierCoeff α ρ.toNonUnitalStarAlgHom hρ g
        (toRegular x) := rfl

/-- Contractive norm bound `‖unitalRegularCrossedProductFourier hρ g x‖ ≤ ‖x‖`. -/
theorem norm_unitalRegularCrossedProductFourier_le {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G)
    (x : unitalRegularCrossedProduct α ρ) :
    ‖unitalRegularCrossedProductFourier hρ g x‖ ≤ ‖x‖ := by
  rw [unitalRegularCrossedProductFourier_eq, ← norm_toRegular x]
  exact CStarAction.RegularCrossedProduct.norm_fourierCoeff_apply_le α ρ.toNonUnitalStarAlgHom
    hρ g (toRegular x)

/-- Fourier coefficients of `incl a` vanish off `g = 1` and equal `a` at `g = 1`. -/
@[simp]
theorem unitalRegularCrossedProductFourier_incl [DecidableEq G] {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G) (a : A) :
    unitalRegularCrossedProductFourier hρ g (unitalRegularCrossedProductIncl α ρ a) =
      if g = 1 then a else 0 := by
  rw [unitalRegularCrossedProductFourier_eq, toRegular_incl,
    CStarAction.RegularCrossedProduct.fourierCoeff_coefficient (α := α)
      (ρ := ρ.toNonUnitalStarAlgHom) (hρ := hρ) g a]; by_cases hg : g = 1 <;> simp [hg]

/-- Left `A`-linearity of Fourier coefficients. -/
@[simp]
theorem unitalRegularCrossedProductFourier_incl_mul {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G) (a : A)
    (x : unitalRegularCrossedProduct α ρ) :
    unitalRegularCrossedProductFourier hρ g (unitalRegularCrossedProductIncl α ρ a * x) =
      a * unitalRegularCrossedProductFourier hρ g x := by
  rw [unitalRegularCrossedProductFourier_eq, unitalRegularCrossedProductFourier_eq,
    toRegular_mul, toRegular_incl]
  exact CStarAction.RegularCrossedProduct.fourierCoeff_coefficient_mul α ρ.toNonUnitalStarAlgHom
    hρ g a (toRegular x)

/-- Twisted right `A`-linearity of Fourier coefficients. -/
@[simp]
theorem unitalRegularCrossedProductFourier_mul_incl {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G) (a : A)
    (x : unitalRegularCrossedProduct α ρ) :
    unitalRegularCrossedProductFourier hρ g (x * unitalRegularCrossedProductIncl α ρ a) =
      unitalRegularCrossedProductFourier hρ g x * α g a := by
  rw [unitalRegularCrossedProductFourier_eq, unitalRegularCrossedProductFourier_eq,
    toRegular_mul, toRegular_incl]
  exact CStarAction.RegularCrossedProduct.fourierCoeff_mul_coefficient α ρ.toNonUnitalStarAlgHom
    hρ g a (toRegular x)

/-- Fourier coefficients of `star x`. -/
@[simp]
theorem unitalRegularCrossedProductFourier_star {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (g : G)
    (x : unitalRegularCrossedProduct α ρ) : unitalRegularCrossedProductFourier hρ g (star x) =
      α g (star (unitalRegularCrossedProductFourier hρ g⁻¹ x)) := by
  rw [unitalRegularCrossedProductFourier_eq, unitalRegularCrossedProductFourier_eq, toRegular_star]
  exact CStarAction.RegularCrossedProduct.fourierCoeff_star α ρ.toNonUnitalStarAlgHom hρ g
    (toRegular x)

/-- Extensionality of elements of `unitalRegularCrossedProduct α ρ` via all Fourier coefficients. -/
theorem unitalRegularCrossedProduct_ext_fourier {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    {x y : unitalRegularCrossedProduct α ρ}
    (h : ∀ g : G, unitalRegularCrossedProductFourier hρ g x =
      unitalRegularCrossedProductFourier hρ g y) : x = y := by
  simp_rw [unitalRegularCrossedProductFourier_eq] at h
  exact toRegular_injective <| CStarAction.RegularCrossedProduct.fourierCoeff_ext α
    ρ.toNonUnitalStarAlgHom hρ h

/-- The canonical implementing shift unitary `u_g ∈ unitary (unitalRegularCrossedProduct α ρ)`. -/
def unitalRegularCrossedProductShift (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : G) :
    unitary (unitalRegularCrossedProduct α ρ) :=
  ⟨ofRegular ⟨(CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
        Measure.count).group g, group_mem_regularAlgebra α ρ g⟩, by
    have hu := (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
      Measure.count).isUnitary.mem_unitary g; exact ⟨Subtype.ext hu.1, Subtype.ext hu.2⟩⟩

/-- Underlying operator of `unitalRegularCrossedProductShift α ρ g`. -/
@[simp]
theorem coe_unitalRegularCrossedProductShift (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (g : G) :
    (((unitalRegularCrossedProductShift α ρ g : unitary (unitalRegularCrossedProduct α ρ)) :
        unitalRegularCrossedProduct α ρ) :
      Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)) =
      (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
        Measure.count).group g := by rw [unitalRegularCrossedProductShift]; rfl

/-- Covariance law `u_g * incl a * u_g^* = incl (α g a)`. -/
theorem unitalRegularCrossedProduct_covariance (α : CStarAction G A) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (g : G) (a : A) :
    (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ) *
        unitalRegularCrossedProductIncl α ρ a *
        star (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ) =
      unitalRegularCrossedProductIncl α ρ (α g a) := by
  let P := CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom Measure.count
  apply Subtype.ext; have hstar : star (P.group g) = P.group g⁻¹ := by
    rw [ContinuousLinearMap.star_eq_adjoint, P.isUnitary.adjoint_eq_inv]
  have hcoeff (b : A) : ((unitalRegularCrossedProductIncl α ρ b :
      unitalRegularCrossedProduct α ρ) :
      Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)) =
      P.coefficient b := (congrArg Subtype.val (toRegular_incl α ρ b)).trans
        (CStarAction.RegularCrossedProduct.coe_coefficient α ρ.toNonUnitalStarAlgHom b)
  simp only [MulMemClass.coe_mul, StarMemClass.coe_star, coe_unitalRegularCrossedProductShift,
    hcoeff]; change P.group g * P.coefficient a * star (P.group g) = P.coefficient (α g a)
  rw [hstar]; exact (P.coefficient_action g a).symm

/-- Fourier coefficient of `incl a * u_g` is `a` at `g` and `0` elsewhere. -/
theorem unitalRegularCrossedProductFourier_incl_mul_shift [DecidableEq G] {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (h g : G) (a : A) :
    unitalRegularCrossedProductFourier hρ h (unitalRegularCrossedProductIncl α ρ a *
        (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ)) =
      if h = g then a else 0 := by
  have heq : toRegular (unitalRegularCrossedProductIncl α ρ a *
        (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ)) =
      CStarAction.RegularCrossedProduct.of α ρ.toNonUnitalStarAlgHom Measure.count
        (CStarAction.ConvolutionAlgebra.toConv (pointSupported g a)) := by
    apply Subtype.ext; rw [toRegular, MulMemClass.coe_mul,
      show ((unitalRegularCrossedProductIncl α ρ a : unitalRegularCrossedProduct α ρ) :
        Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)) =
        (CStarAction.CovariantRepresentation.regular α ρ.toNonUnitalStarAlgHom
          Measure.count).coefficient a from (congrArg Subtype.val (toRegular_incl α ρ a)).trans
          (CStarAction.RegularCrossedProduct.coe_coefficient α ρ.toNonUnitalStarAlgHom a),
      coe_unitalRegularCrossedProductShift]
    simpa only [CStarAction.RegularCrossedProduct.coe_of,
      CStarAction.CovariantRepresentation.integratedStarAlgHom_apply,
      CStarAction.ConvolutionAlgebra.ofConv_toConv] using
      (integratedOperator_pointSupported α ρ g a).symm
  rw [unitalRegularCrossedProductFourier_eq, heq,
    CStarAction.RegularCrossedProduct.fourierCoeff_of α ρ.toNonUnitalStarAlgHom hρ h
      (CStarAction.ConvolutionAlgebra.toConv (pointSupported g a)),
    CStarAction.ConvolutionAlgebra.ofConv_toConv]; exact pointSupported_apply g a h

/-- Fourier coefficient of `u_g * incl a` is `α g a` at `g` and `0` elsewhere. -/
theorem unitalRegularCrossedProductFourier_shift_mul_incl [DecidableEq G] {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (h g : G) (a : A) :
    unitalRegularCrossedProductFourier hρ h ((unitalRegularCrossedProductShift α ρ g :
        unitalRegularCrossedProduct α ρ) * unitalRegularCrossedProductIncl α ρ a) =
      if h = g then α g a else 0 := by
  set u : unitalRegularCrossedProduct α ρ := (unitalRegularCrossedProductShift α ρ g).1
  have hcomm : u * unitalRegularCrossedProductIncl α ρ a =
      unitalRegularCrossedProductIncl α ρ (α g a) * u := by
    calc u * unitalRegularCrossedProductIncl α ρ a
        = (u * unitalRegularCrossedProductIncl α ρ a) * (star u * u) := by
          rw [Unitary.star_mul_self_of_mem (unitalRegularCrossedProductShift α ρ g).2, mul_one]
      _ = (u * unitalRegularCrossedProductIncl α ρ a * star u) * u := by simp only [mul_assoc]
      _ = unitalRegularCrossedProductIncl α ρ (α g a) * u := by
          rw [unitalRegularCrossedProduct_covariance]
  rw [hcomm]; exact unitalRegularCrossedProductFourier_incl_mul_shift hρ h g (α g a)

private lemma unitary_conj_left_inv {R : Type*} [Monoid R] [StarMul R]
    {u : R} (hu : star u * u = 1) (x : R) : star u * (u * x * star u) * u = x := by
  rw [← mul_assoc (star u), ← mul_assoc (star u) u, hu, one_mul, mul_assoc, hu, mul_one]

private lemma unitary_conj_right_inv {R : Type*} [Monoid R] [StarMul R]
    {u : R} (hu : u * star u = 1) (x : R) : u * (star u * x * u) * star u = x := by
  rw [← mul_assoc u, ← mul_assoc u (star u), hu, one_mul, mul_assoc, hu, mul_one]

private lemma unitary_conj_mul_unitary {R : Type*} [Monoid R] [StarMul R]
    {u : R} (hu : star u * u = 1) (x y : R) :
    u * (x * y) * star u = (u * x * star u) * (u * y * star u) := by
  calc u * (x * y) * star u = u * (x * (1 * y)) * star u := by rw [one_mul]
    _ = u * (x * (star u * u * y)) * star u := by rw [hu]
    _ = (u * x * star u) * (u * y * star u) := by simp only [mul_assoc]

/-- Inner conjugation `*`-automorphism `x ↦ u_g * x * u_g^*` on
`unitalRegularCrossedProduct α ρ`. -/
def unitalRegularCrossedProductShiftConj (α : CStarAction G A)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : G) :
    unitalRegularCrossedProduct α ρ ≃⋆ₐ[ℂ] unitalRegularCrossedProduct α ρ where
  toFun x := (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ) * x *
    star (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ)
  invFun x := star (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ) *
    x * (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ)
  left_inv x := unitary_conj_left_inv
    (Unitary.star_mul_self_of_mem (unitalRegularCrossedProductShift α ρ g).2) x
  right_inv x := unitary_conj_right_inv
    (Unitary.mul_star_self_of_mem (unitalRegularCrossedProductShift α ρ g).2) x
  map_mul' x y := unitary_conj_mul_unitary
    (Unitary.star_mul_self_of_mem (unitalRegularCrossedProductShift α ρ g).2) x y
  map_add' _ _ := by simp only [mul_add, add_mul]
  map_smul' _ _ := by simp only [mul_smul_comm, smul_mul_assoc]
  map_star' _ := by simp only [star_mul, star_star, mul_assoc]

/-- Pointwise evaluation of `unitalRegularCrossedProductShiftConj`. -/
@[simp, grind =]
theorem unitalRegularCrossedProductShiftConj_apply (α : CStarAction G A)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : G) (x : unitalRegularCrossedProduct α ρ) :
    unitalRegularCrossedProductShiftConj α ρ g x =
      (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ) * x *
        star (unitalRegularCrossedProductShift α ρ g : unitalRegularCrossedProduct α ρ) := by
  rw [unitalRegularCrossedProductShiftConj]; rfl

private lemma crossedProductZ_incl_intertwine (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (a : A) :
    (unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α) ρ).toNonUnitalStarAlgHom
        (α a) = unitalRegularCrossedProductShiftConj (cstarActionOfIntAutomorphism α) ρ
        (Multiplicative.ofAdd 1)
        ((unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α) ρ).toNonUnitalStarAlgHom
          a) := by
  rw [StarAlgHom.coe_toNonUnitalStarAlgHom, unitalRegularCrossedProductShiftConj_apply]
  have hc := unitalRegularCrossedProduct_covariance (cstarActionOfIntAutomorphism α) ρ
    (Multiplicative.ofAdd 1) a; rw [cstarActionOfIntAutomorphism_one] at hc; exact hc.symm

/-- Equivariant inclusion of `(A, cstarActionOfIntAutomorphism α)` into the integer regular
crossed product equipped with inner shift conjugation by `u_1`. -/
def crossedProductZInclEquivariantHom (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    CStarAction.Hom (cstarActionOfIntAutomorphism α) (cstarActionOfIntAutomorphism
        (unitalRegularCrossedProductShiftConj (cstarActionOfIntAutomorphism α) ρ
          (Multiplicative.ofAdd 1))) :=
  homOfIntAutomorphism α
    (unitalRegularCrossedProductShiftConj (cstarActionOfIntAutomorphism α) ρ
      (Multiplicative.ofAdd 1))
    (unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α) ρ).toNonUnitalStarAlgHom
    (crossedProductZ_incl_intertwine ρ α)

/-- Pointwise evaluation of `crossedProductZInclEquivariantHom`. -/
@[simp, grind =]
theorem crossedProductZ_incl_equivariantHom_apply (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (a : A) : crossedProductZInclEquivariantHom ρ α a =
      unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α) ρ a := by
  rw [crossedProductZInclEquivariantHom, homOfIntAutomorphism_apply]; rfl

end UnitalRegularCrossedProduct

/-! ### Section 4: Completely Positive Contractivity and Følner/Toeplitz Matrix Compressions -/

section Compressions

/-- Any completely positive map `φ : A →CP B` between unital C*-algebras with `φ 1 ≤ 1` is
contractive (`‖φ a‖ ≤ ‖a‖`), via Kadison–Schwarz. -/
theorem norm_completelyPositiveMap_le_of_map_one_le_one {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) (h1 : φ 1 ≤ 1) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  have hks := φ.star_map_mul_map_le_of_map_one_le_one h1 a
  have hmono : φ (star a * a) ≤ (‖a‖ ^ 2 : ℝ) • φ 1 := by
    have hle := OrderHomClass.mono φ (CStarAlgebra.star_mul_le_algebraMap_norm_sq a)
    rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, Complex.coe_smul] at hle
  have hnorm_sq : ‖star (φ a) * φ a‖ ≤ ‖a‖ ^ 2 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _)).mpr
      (hks.trans (hmono.trans <| by
        rw [Algebra.algebraMap_eq_smul_one]; exact smul_le_smul_of_nonneg_left h1 (sq_nonneg _)))
  rw [CStarRing.norm_star_mul_self, ← sq] at hnorm_sq
  nlinarith [norm_nonneg (φ a), norm_nonneg a]

private lemma sum_swap4 {α₁ α₂ α₃ α₄ M : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [AddCommMonoid M] (g : α₁ → α₂ → α₃ → α₄ → M) :
    ∑ r, ∑ t, ∑ a, ∑ b, g r t a b = ∑ a, ∑ b, ∑ r, ∑ t, g r t a b := by
  calc ∑ r, ∑ t, ∑ a, ∑ b, g r t a b
      = ∑ r, ∑ a, ∑ t, ∑ b, g r t a b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ t, ∑ b, g r t a b := Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ b, ∑ t, g r t a b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma matrix_quad_sum_eq {B : Type*} [NonUnitalRing B] [StarRing B]
    {k N : ℕ} (X : Fin k → CStarMatrix (Fin N) (Fin N) B) (v : Fin N → B)
    (F : Fin k → Fin k → CStarMatrix (Fin N) (Fin N) B) :
    ∑ r : Fin N, ∑ t : Fin N,
        star (v r) * (∑ a : Fin k, ∑ b : Fin k, star (X a) * F a b * X b) r t * v t =
      ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ j : Fin N,
        star (∑ r : Fin N, X a i r * v r) * F a b i j * (∑ t : Fin N, X b j t * v t) := by
  have hLHS : ∑ r : Fin N, ∑ t : Fin N,
        star (v r) * (∑ a : Fin k, ∑ b : Fin k, star (X a) * F a b * X b) r t * v t =
      ∑ r : Fin N, ∑ t : Fin N, ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ j : Fin N,
        star (v r) * (star (X a i r) * (F a b i j * (X b j t * v t))) := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hRHS : ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ j : Fin N,
        star (∑ r : Fin N, X a i r * v r) * F a b i j * (∑ t : Fin N, X b j t * v t) =
      ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, ∑ t : Fin N,
        star (v r) * (star (X a i r) * (F a b i j * (X b j t * v t))) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [hLHS, hRHS, sum_swap4 (fun r t a b ↦ ∑ i, ∑ j,
    star (v r) * (star (X a i r) * (F a b i j * (X b j t * v t))))]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    sum_swap4 (fun r t i j ↦ star (v r) * (star (X a i r) * (F a b i j * (X b j t * v t))))

private def matrixMapCP {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (N : ℕ) (φ : A →CP B) :
    CStarMatrix (Fin N) (Fin N) A →CP CStarMatrix (Fin N) (Fin N) B where
  toFun M := M.map φ; map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_cstarMatrix_nonneg' k M hM := by
    rcases N.eq_zero_or_pos with rfl | hNpos
    · simp [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    · let e : Fin k × Fin N ≃ Fin (k * N) := finProdFinEquiv
      let flatM : CStarMatrix (Fin (k * N)) (Fin (k * N)) A := CStarMatrix.ofMatrix
        (Matrix.of fun p q ↦ M (e.symm p).1 (e.symm q).1 (e.symm p).2 (e.symm q).2)
      have hflatM : 0 ≤ flatM := by
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
        have hdiag := CStarMatrix.diag_nonneg_of_nonneg
          ((CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM)
            (fun a ↦ CStarMatrix.ofMatrix (Matrix.of fun i _ ↦ x (e (a, i))))) ⟨0, hNpos⟩
        have hEq : (∑ a : Fin k, ∑ b : Fin k,
                star (CStarMatrix.ofMatrix (Matrix.of fun i (_ : Fin N) ↦ x (e (a, i)))) * M a b *
                CStarMatrix.ofMatrix (Matrix.of fun i (_ : Fin N) ↦ x (e (b, i))))
                ⟨0, hNpos⟩ ⟨0, hNpos⟩ =
              ∑ p : Fin (k * N), ∑ q : Fin (k * N), star (x p) * flatM p q * x q := by
          simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
            CStarMatrix.ofMatrix_apply, Matrix.of_apply, Finset.sum_mul]
          rw [← e.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          calc ∑ b, ∑ j, ∑ i, star (x (e (a, i))) * M a b i j * x (e (b, j))
              = ∑ b, ∑ i, ∑ j, star (x (e (a, i))) * M a b i j * x (e (b, j)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i, ∑ b, ∑ j, star (x (e (a, i))) * M a b i j * x (e (b, j)) := Finset.sum_comm
            _ = ∑ i, ∑ q : Fin (k * N), star (x (e (a, i))) * flatM (e (a, i)) q * x q := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← e.sum_comp, Fintype.sum_prod_type]
                exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [flatM]
        rwa [hEq] at hdiag
      have hflatB : 0 ≤ flatM.map φ := φ.map_cstarMatrix_nonneg flatM hflatM
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro X
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      let y : Fin (k * N) → B := fun p ↦ ∑ r : Fin N, X (e.symm p).1 (e.symm p).2 r * v r
      have hEq2 : ∑ r : Fin N, ∑ t : Fin N, star (v r) * (∑ a : Fin k, ∑ b : Fin k,
            star (X a) * (M a b).map φ * X b) r t * v t =
          ∑ p : Fin (k * N), ∑ q : Fin (k * N), star (y p) * (flatM.map φ) p q * y q := by
        rw [matrix_quad_sum_eq X v (fun a b ↦ (M a b).map φ), ← e.sum_comp, Fintype.sum_prod_type]
        symm; refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hinner (i : Fin N) :
            ∑ q : Fin (k * N), star (y (e (a, i))) * (flatM.map φ) (e (a, i)) q * y q =
              ∑ b : Fin k, ∑ j : Fin N, star (∑ r : Fin N, X a i r * v r) *
                ((M a b).map φ i j) * (∑ t : Fin N, X b j t * v t) := by
          rw [← e.sum_comp, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [y, flatM]
        simp_rw [hinner]; exact Finset.sum_comm
      change 0 ≤ ∑ r : Fin N, ∑ t : Fin N, star (v r) *
        (∑ a : Fin k, ∑ b : Fin k, star (X a) * (M a b).map φ * X b) r t * v t
      rw [hEq2]; exact (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hflatB) y

/-- Entrywise application of a completely positive map `φ : A →CP B` preserves positivity on block
matrices `CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin N) (Fin N) A)`. -/
theorem cstarMatrixMap_cstarMatrix_nonneg {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {k N : ℕ} (φ : A →CP B)
    {M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin N) (Fin N) A)} (hM : 0 ≤ M) :
    0 ≤ M.map (fun X ↦ X.map φ) := (matrixMapCP N φ).map_cstarMatrix_nonneg M hM

/-- Entrywise application of `φ : A →CP B` sends `1` to `1` whenever `φ 1 = 1`. -/
theorem cstarMatrixMap_one {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (N : ℕ) (φ : A →CP B) (h1 : φ 1 = 1) :
    (1 : CStarMatrix (Fin N) (Fin N) A).map φ = 1 := by
  ext i j; by_cases hij : i = j <;> simp [CStarMatrix.one_apply, hij, h1]

/-- Entrywise application of `φ : A →CP B` satisfies `(1 : M_N(A)).map φ ≤ 1` whenever `φ 1 ≤ 1`. -/
theorem cstarMatrixMap_one_le_one {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (N : ℕ) (φ : A →CP B) (h1 : φ 1 ≤ 1) :
    (1 : CStarMatrix (Fin N) (Fin N) A).map φ ≤ 1 := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h1)
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        star (x i) * ((1 : CStarMatrix (Fin N) (Fin N) B) -
          (1 : CStarMatrix (Fin N) (Fin N) A).map φ) i j * x j) =
      ∑ i : Fin N, star (r * x i) * (r * x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hr, star_mul, mul_assoc]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]; exact Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

/-- Entrywise matrix amplification `M ↦ M.map φ` of a sub-unital completely positive map
`φ : A →CP B` (`φ 1 ≤ 1`) is contractive (`‖M.map φ‖ ≤ ‖M‖`). -/
theorem norm_cstarMatrixMap_le_of_map_one_le_one {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {N : ℕ} (φ : A →CP B) (h1 : φ 1 ≤ 1) (M : CStarMatrix (Fin N) (Fin N) A) :
    ‖M.map φ‖ ≤ ‖M‖ := norm_completelyPositiveMap_le_of_map_one_le_one (matrixMapCP N φ)
      (cstarMatrixMap_one_le_one N φ h1) M

section RegularCompress
variable {G A H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma regularCompress_quad_eq_norm_sq {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) {m k : ℕ} (s : Fin m → G)
    (M R : CStarMatrix (Fin k) (Fin k) (unitalRegularCrossedProduct α ρ))
    (hR : M = star R * R) (w : Fin k → Fin m → A) (u : H) :
    ⟪u, ρ (∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin m, ∑ j : Fin m,
        star (w a i) *
          α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)) *
          w b j) u⟫_ℂ =
      ∑ c : Fin k, (‖∑ a : Fin k, ((R c a : unitalRegularCrossedProduct α ρ) :
          Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G))
          (∑ i : Fin m, indicatorConstLp 2 (measurableSet_singleton (s i)) (by simp)
            (ρ (w a i) u))‖ ^ 2 : ℂ) := by
  let Op := Lp H 2 (Measure.count : Measure G) →L[ℂ] Lp H 2 (Measure.count : Measure G)
  let ξ : Fin k → Lp H 2 (Measure.count : Measure G) := fun a ↦
    ∑ i : Fin m, indicatorConstLp 2 (measurableSet_singleton (s i)) (by simp) (ρ (w a i) u)
  have h1 : ⟪u, ρ (∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin m, ∑ j : Fin m, star (w a i) *
          α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)) * w b j) u⟫_ℂ =
        ∑ a : Fin k, ∑ b : Fin k,
          ⟪ξ a, ((M a b : unitalRegularCrossedProduct α ρ) : Op) (ξ b)⟫_ℂ := by
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [ξ]; simp_rw [sum_inner, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, map_star, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      unitalRegularCrossedProductFourier_eq]
    exact (CStarAction.RegularCrossedProduct.inner_single_fourierCoeff α ρ.toNonUnitalStarAlgHom
      hρ (toRegular (M a b)) (s i) (s j) (ρ (w a i) u) (ρ (w b j) u)).symm
  have hMab (a b : Fin k) : ((M a b : unitalRegularCrossedProduct α ρ) : Op) =
      ∑ c : Fin k, ContinuousLinearMap.adjoint ((R c a : unitalRegularCrossedProduct α ρ) : Op) *
        ((R c b : unitalRegularCrossedProduct α ρ) : Op) := by
    simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint]
      using congrArg (fun N : CStarMatrix (Fin k) (Fin k) (unitalRegularCrossedProduct α ρ)
        ↦ ((N a b : unitalRegularCrossedProduct α ρ) : Op)) hR
  rw [h1]; simp_rw [hMab, FunLike.coe_sum, Finset.sum_apply, inner_sum,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  calc ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ⟪((R c a : unitalRegularCrossedProduct α ρ) : Op)
        (ξ a), ((R c b : unitalRegularCrossedProduct α ρ) : Op) (ξ b)⟫_ℂ
      = ∑ a : Fin k, ∑ c : Fin k, ∑ b : Fin k, ⟪((R c a : unitalRegularCrossedProduct α ρ) : Op)
          (ξ a), ((R c b : unitalRegularCrossedProduct α ρ) : Op) (ξ b)⟫_ℂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : Fin k, ∑ a : Fin k, ∑ b : Fin k, ⟪((R c a : unitalRegularCrossedProduct α ρ) : Op)
          (ξ a), ((R c b : unitalRegularCrossedProduct α ρ) : Op) (ξ b)⟫_ℂ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ ↦ by
        rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sum_inner]
        simp_rw [inner_sum]; rfl

omit [PartialOrder A] [StarOrderedRing A] in
private lemma regularCompress_quad_isSelfAdjoint {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) {m k : ℕ} (s : Fin m → G)
    {M : CStarMatrix (Fin k) (Fin k) (unitalRegularCrossedProduct α ρ)}
    (hM_star : ∀ a b : Fin k, star (M b a) = M a b) (w : Fin k → Fin m → A) :
    IsSelfAdjoint (∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin m, ∑ j : Fin m,
      star (w a i) *
        α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)) * w b j) := by
  let T : Fin k → Fin k → Fin m → Fin m → A := fun a b i j ↦ star (w a i) *
    α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)) * w b j
  have hT_star (a b : Fin k) (i j : Fin m) : star (T a b i j) = T b a j i := by
    have hact (z : A) : α (s j)⁻¹ (α (s j * (s i)⁻¹) z) = α (s i)⁻¹ z := by
      rw [← CStarAction.mul_apply, inv_mul_cancel_left]
    have hf := congrArg (α (s j)⁻¹)
      (unitalRegularCrossedProductFourier_star hρ (s j * (s i)⁻¹) (M a b))
    rw [hM_star b a, mul_inv_rev, inv_inv, hact, map_star] at hf
    dsimp only [T]; rw [star_mul, star_mul, star_star, ← hf, mul_assoc]
  rw [IsSelfAdjoint]
  calc star (∑ a, ∑ b, ∑ i, ∑ j, T a b i j)
      = ∑ a, ∑ b, ∑ i, ∑ j, T b a j i := by simp only [star_sum, hT_star]
    _ = ∑ b, ∑ a, ∑ i, ∑ j, T b a j i := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ j, ∑ i, T b a j i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma regularCrossedProductCompressCP_nonneg {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) {m : ℕ} (s : Fin m → G)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (unitalRegularCrossedProduct α ρ)) (hM : 0 ≤ M) :
    0 ≤ M.map (fun x ↦ CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) x)) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hM_star : ∀ a b : Fin k, star (M b a) = M a b := fun a b ↦ by
    have hsa : star M = M := by rw [hR, star_mul, star_star]
    simpa [CStarMatrix.star_apply] using congrArg
      (fun N : CStarMatrix (Fin k) (Fin k) (unitalRegularCrossedProduct α ρ) ↦ N a b) hsa
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro X
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
  rw [← NonUnitalStarAlgHom.map_le_map_iff ρ.toNonUnitalStarAlgHom hρ, map_zero]
  let w : Fin k → Fin m → A := fun a i ↦ ∑ r : Fin m, X a i r * v r
  have hsum :
      (∑ r : Fin m, ∑ t : Fin m, star (v r) * (∑ a : Fin k, ∑ b : Fin k, star (X a) *
        (M.map (fun x ↦ CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
          α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) x)) a b) *
        X b) r t * v t) =
      ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin m, ∑ j : Fin m, star (w a i) *
        α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)) * w b j := by
    simpa only [CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply] using
      matrix_quad_sum_eq X v (fun a b ↦ CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
        α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)))
  have hpos :
      0 ≤ ρ.toNonUnitalStarAlgHom (∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin m, ∑ j : Fin m,
        star (w a i) * α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) (M a b)) *
          w b j) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨((regularCompress_quad_isSelfAdjoint hρ s hM_star w).map
      ρ.toNonUnitalStarAlgHom).isSymmetric, fun u ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]; change 0 ≤ (⟪u, ρ _ u⟫_ℂ).re
    rw [regularCompress_quad_eq_norm_sq hρ s M R hR w u, Complex.re_sum]
    exact Finset.sum_nonneg fun c _ ↦ by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
  change 0 ≤ ρ.toNonUnitalStarAlgHom _; rw [hsum]; exact hpos

/-- Spatial finite-window matrix compression
`x ↦ (α (s i)⁻¹ (fourierCoeff (s i * (s j)⁻¹) x))_{i,j}` from `unitalRegularCrossedProduct α ρ`
into `CStarMatrix (Fin m) (Fin m) A`. -/
def regularCrossedProductCompressCP {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) {m : ℕ} (s : Fin m → G) :
    unitalRegularCrossedProduct α ρ →CP CStarMatrix (Fin m) (Fin m) A where
  toFun x := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_cstarMatrix_nonneg' := regularCrossedProductCompressCP_nonneg hρ s

/-- Entrywise evaluation of `regularCrossedProductCompressCP`. -/
@[simp, grind =]
theorem regularCrossedProductCompressCP_apply {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) {m : ℕ} (s : Fin m → G)
    (x : unitalRegularCrossedProduct α ρ) (i j : Fin m) :
    regularCrossedProductCompressCP hρ s x i j =
      α (s i)⁻¹ (unitalRegularCrossedProductFourier hρ (s i * (s j)⁻¹) x) := by
  rw [regularCrossedProductCompressCP]; rfl

/-- `regularCrossedProductCompressCP` is unital whenever `s : Fin m → G` is injective. -/
theorem regularCrossedProductCompressCP_unital {α : CStarAction G A} {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) {m : ℕ} {s : Fin m → G} (hs : Function.Injective s) :
    regularCrossedProductCompressCP (α := α) hρ s 1 = 1 := by
  classical
  ext i j
  rw [regularCrossedProductCompressCP_apply,
    show (1 : unitalRegularCrossedProduct α ρ) = unitalRegularCrossedProductIncl α ρ 1 from
      (map_one (unitalRegularCrossedProductIncl α ρ)).symm,
    unitalRegularCrossedProductFourier_incl]
  by_cases hij : i = j
  · subst hij; simp [map_one]
  · have hne : s i * (s j)⁻¹ ≠ 1 := fun h ↦ hij (hs (mul_inv_eq_one.mp h)); simp [hij, hne]

/-- Følner/Toeplitz `(N + 1) × (N + 1)` matrix compression on the integer crossed product. -/
def crossedProductZCompressCP {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (α : A ≃⋆ₐ[ℂ] A) (N : ℕ) :
    unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ →CP
      CStarMatrix (Fin (N + 1)) (Fin (N + 1)) A :=
  regularCrossedProductCompressCP (α := cstarActionOfIntAutomorphism α) hρ
    (fun i : Fin (N + 1) ↦ Multiplicative.ofAdd (i : ℤ))

/-- Entrywise formula for `crossedProductZCompressCP hρ α N`. -/
@[simp, grind =]
theorem crossedProductZ_compressCP_apply {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (α : A ≃⋆ₐ[ℂ] A) (N : ℕ)
    (x : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) (i j : Fin (N + 1)) :
    crossedProductZCompressCP hρ α N x i j =
      (α ^ (-(i : ℤ))) (unitalRegularCrossedProductFourier hρ
        (Multiplicative.ofAdd ((i : ℤ) - (j : ℤ))) x) := by
  rw [crossedProductZCompressCP, regularCrossedProductCompressCP_apply]
  simp_rw [← ofAdd_neg]; rw [← ofAdd_add, cstarActionOfIntAutomorphism_ofAdd, sub_eq_add_neg]

/-- `crossedProductZCompressCP hρ α N` is unital. -/
@[simp]
theorem crossedProductZ_compressCP_unital {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (α : A ≃⋆ₐ[ℂ] A) (N : ℕ) : crossedProductZCompressCP hρ α N 1 = 1 :=
  regularCrossedProductCompressCP_unital (α := cstarActionOfIntAutomorphism α) hρ
    (s := fun i : Fin (N + 1) ↦ Multiplicative.ofAdd (i : ℤ)) fun _ _ hij ↦
      Fin.ext <| Int.ofNat.inj <| Multiplicative.ofAdd.injective hij

/-- `crossedProductZCompressCP hρ α N` is contractive (`‖φ x‖ ≤ ‖x‖`). -/
theorem crossedProductZ_compressCP_contractive {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A) (N : ℕ)
    (x : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) :
    ‖crossedProductZCompressCP hρ α N x‖ ≤ ‖x‖ :=
  norm_completelyPositiveMap_le_of_map_one_le_one (crossedProductZCompressCP hρ α N)
    (crossedProductZ_compressCP_unital hρ α N).le x

/-- Continuous linear map packaging `crossedProductZCompressCP hρ α N`. -/
def crossedProductZCompressCLM {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (α : A ≃⋆ₐ[ℂ] A) (N : ℕ) :
    unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ →L[ℂ]
      CStarMatrix (Fin (N + 1)) (Fin (N + 1)) A :=
  (crossedProductZCompressCP hρ α N).toLinearMap.mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact crossedProductZ_compressCP_contractive hρ α N x

/-- Evaluation of `crossedProductZCompressCLM`. -/
@[simp]
theorem crossedProductZ_compressCLM_apply {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (α : A ≃⋆ₐ[ℂ] A) (N : ℕ)
    (x : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) :
    crossedProductZCompressCLM hρ α N x = crossedProductZCompressCP hρ α N x := by
  rw [crossedProductZCompressCLM]; rfl

/-- Exact operator norm `‖crossedProductZCompressCLM hρ α N‖ = 1` when `A` is nontrivial. -/
theorem norm_crossedProductZ_compressCLM [Nontrivial A] {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A) (N : ℕ) :
    ‖crossedProductZCompressCLM hρ α N‖ = 1 := by
  apply le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact crossedProductZ_compressCP_contractive hρ α N x)
  have : Nontrivial (unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) :=
    (isometry_unitalRegularCrossedProductIncl _ hρ).injective.nontrivial
  have : Nontrivial (CStarMatrix (Fin (N + 1)) (Fin (N + 1)) A) :=
    ⟨⟨1, 0, fun h0 ↦ by simpa using congrArg (fun M : CStarMatrix _ _ A ↦ M 0 0) h0⟩⟩
  have hle := ContinuousLinearMap.le_opNorm (crossedProductZCompressCLM hρ α N) 1
  rwa [crossedProductZ_compressCLM_apply, crossedProductZ_compressCP_unital, norm_one, norm_one,
    mul_one] at hle

/-- Composing entrywise matrix amplification `M ↦ M.map φ` of a sub-unital completely positive
map (`φ 1 ≤ 1`) with `crossedProductZCompressCP hρ α N` remains contractive. -/
theorem cstarMatrixMap_comp_compressCP_contractive {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A) (N : ℕ)
    {φ : A →CP B} (hφ : φ 1 ≤ 1)
    (x : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) :
    ‖(crossedProductZCompressCP hρ α N x).map φ‖ ≤ ‖x‖ :=
  (norm_cstarMatrixMap_le_of_map_one_le_one φ hφ _).trans
    (crossedProductZ_compressCP_contractive hρ α N x)

end RegularCompress
end Compressions

/-! ### Section 5: Canonical Faithful Degree-Zero Conditional Expectation -/

section ConditionalExpectation
variable {G A H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma regularConditionalExpect_map_one (α : CStarAction G A)
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) :
    unitalRegularCrossedProductFourier hρ 1 (1 : unitalRegularCrossedProduct α ρ) = 1 := by
  classical
  have h1 : (1 : unitalRegularCrossedProduct α ρ) = unitalRegularCrossedProductIncl α ρ 1 :=
    (map_one (unitalRegularCrossedProductIncl α ρ)).symm
  rw [h1, unitalRegularCrossedProductFourier_incl]; simp

private lemma regularConditionalExpect_monotone (α : CStarAction G A)
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (x y : unitalRegularCrossedProduct α ρ) (hxy : x ≤ y) :
    unitalRegularCrossedProductFourier hρ 1 x ≤ unitalRegularCrossedProductFourier hρ 1 y := by
  have hsub : (0 : CStarAction.regularAlgebra α ρ.toNonUnitalStarAlgHom Measure.count) ≤
      toRegular (y - x) := Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hxy))
  have hpos := CStarAction.RegularCrossedProduct.fourierCoeff_one_nonneg α
    ρ.toNonUnitalStarAlgHom hρ (toRegular (y - x)) hsub
  rw [← unitalRegularCrossedProductFourier_eq, map_sub] at hpos; exact sub_nonneg.mp hpos

omit [PartialOrder A] [StarOrderedRing A] in
private lemma regularConditionalExpect_map_mul_right (α : CStarAction G A)
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (x : unitalRegularCrossedProduct α ρ) (a : A) :
    unitalRegularCrossedProductFourier hρ 1 (x * unitalRegularCrossedProductIncl α ρ a) =
      unitalRegularCrossedProductFourier hρ 1 x * a := by
  rw [unitalRegularCrossedProductFourier_mul_incl, CStarAction.one_apply]

/-- Canonical faithful C*-conditional expectation `E : unitalRegularCrossedProduct α ρ → A`
sending each element to its identity Fourier coefficient. -/
def regularCrossedProductConditionalExpect {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) :
    TauCeti.CStarConditionalExpectation (unitalRegularCrossedProductIncl α ρ) where
  toPositiveLinearMap :=
    { toFun := unitalRegularCrossedProductFourier hρ 1
      map_add' := fun x y ↦ map_add (unitalRegularCrossedProductFourier hρ 1) x y
      map_smul' := fun c x ↦ map_smul (unitalRegularCrossedProductFourier hρ 1) c x
      monotone' := fun x y hxy ↦ regularConditionalExpect_monotone α hρ x y hxy }
  map_one' := regularConditionalExpect_map_one α hρ
  map_mul_left' a x := unitalRegularCrossedProductFourier_incl_mul hρ 1 a x
  map_mul_right' := regularConditionalExpect_map_mul_right α hρ

/-- Evaluation of `regularCrossedProductConditionalExpect` as the identity Fourier coefficient. -/
@[simp, grind =]
theorem regularCrossedProductConditionalExpect_apply {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (x : unitalRegularCrossedProduct α ρ) :
    regularCrossedProductConditionalExpect (α := α) hρ x =
      unitalRegularCrossedProductFourier hρ 1 x := by
  rw [regularCrossedProductConditionalExpect]; rfl

/-- Faithfulness of `regularCrossedProductConditionalExpect`: `E (star x * x) = 0 ↔ x = 0`. -/
theorem regularCrossedProductConditionalExpect_faithful {α : CStarAction G A}
    {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ) (x : unitalRegularCrossedProduct α ρ) :
    regularCrossedProductConditionalExpect (α := α) hρ (star x * x) = 0 ↔ x = 0 := by
  have hiff : CStarAction.RegularCrossedProduct.fourierCoeff α ρ.toNonUnitalStarAlgHom hρ 1
      (star (toRegular x) * toRegular x) = 0 ↔ toRegular x = 0 :=
    CStarAction.RegularCrossedProduct.fourierCoeff_one_star_mul_self_eq_zero_iff
      α ρ.toNonUnitalStarAlgHom hρ (toRegular x)
  rw [regularCrossedProductConditionalExpect_apply, unitalRegularCrossedProductFourier_eq,
    toRegular_mul, toRegular_star, hiff]
  exact ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h), fun h ↦ by subst h; exact Subtype.ext rfl⟩

/-- Canonical faithful degree-zero C*-conditional expectation on the integer regular crossed
product `unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ`. -/
def crossedProductZConditionalExpect {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A) :
    TauCeti.CStarConditionalExpectation
      (unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α) ρ) :=
  regularCrossedProductConditionalExpect (α := cstarActionOfIntAutomorphism α) hρ

/-- `crossedProductZConditionalExpect` coincides with the `(0, 0)`-entry of the `1 × 1`
compression `crossedProductZCompressCP hρ α 0`. -/
theorem crossedProductZ_conditionalExpect_entryZero {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A)
    (x : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) :
    crossedProductZConditionalExpect hρ α x = (crossedProductZCompressCP hρ α 0 x) 0 0 := by
  rw [crossedProductZConditionalExpect, crossedProductZ_compressCP_apply,
    regularCrossedProductConditionalExpect_apply (α := cstarActionOfIntAutomorphism α) hρ]
  simp [StarAlgEquiv.one_apply]

/-- Action of `crossedProductZConditionalExpect` on shifted monomials `u_k * incl a`. -/
theorem crossedProductZ_conditionalExpect_shift_mul_incl {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    crossedProductZConditionalExpect hρ α
        ((unitalRegularCrossedProductShift (cstarActionOfIntAutomorphism α) ρ
            (Multiplicative.ofAdd k) :
            unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) *
          unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α) ρ a) =
      if k = 0 then a else 0 := by
  rw [crossedProductZConditionalExpect,
    regularCrossedProductConditionalExpect_apply (α := cstarActionOfIntAutomorphism α) hρ,
    unitalRegularCrossedProductFourier_shift_mul_incl (α := cstarActionOfIntAutomorphism α) hρ]
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd k := fun h ↦
      hk (Multiplicative.ofAdd.injective h.symm); simp [hk, hne]

/-- Exact operator norm `‖(crossedProductZConditionalExpect hρ α).toContinuousLinearMap‖ = 1`
when `A` is nontrivial. -/
theorem norm_crossedProductZ_conditionalExpect_eq_one [Nontrivial A] {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A) :
    ‖(crossedProductZConditionalExpect hρ α).toContinuousLinearMap‖ = 1 :=
  (crossedProductZConditionalExpect hρ α).norm_eq_one

/-- Faithfulness of `crossedProductZConditionalExpect`: `E (star x * x) = 0 ↔ x = 0`. -/
theorem crossedProductZ_conditionalExpect_faithful {ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hρ : Function.Injective ρ) (α : A ≃⋆ₐ[ℂ] A)
    (x : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ) :
    crossedProductZConditionalExpect hρ α (star x * x) = 0 ↔ x = 0 :=
  regularCrossedProductConditionalExpect_faithful (α := cstarActionOfIntAutomorphism α) hρ x

end ConditionalExpectation

/-! ### Section 6: Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Coordinate-swap `*`-automorphism `(z₁, z₂, z₃) ↦ (z₂, z₁, z₃)` on `ℂ × ℂ × ℂ`. -/
def prodThreeSwapAut : (ℂ × ℂ × ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ × ℂ) where
  toFun x := (x.2.1, x.1, x.2.2); invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_star' _ := rfl

/-- Evaluation of `prodThreeSwapAut` swaps the first two coordinates. -/
@[simp, grind =]
theorem prodThreeSwapAut_apply (x : ℂ × ℂ × ℂ) : prodThreeSwapAut x = (x.2.1, x.1, x.2.2) := by
  rw [prodThreeSwapAut]; rfl

/-- `prodThreeSwapAut` is an involution (`symm = self`). -/
@[simp]
theorem prodThreeSwapAut_symm : prodThreeSwapAut.symm = prodThreeSwapAut :=
  StarAlgEquiv.ext fun x ↦ prodThreeSwapAut.injective <| by
    change prodThreeSwapAut (prodThreeSwapAut.symm x) = prodThreeSwapAut (prodThreeSwapAut x)
    rw [StarAlgEquiv.apply_symm_apply, prodThreeSwapAut_apply, prodThreeSwapAut_apply]

/-- Closed two-sided ideal `{0} × {0} × ℂ` inside `ℂ × ℂ × ℂ`. -/
def prodThreeThirdIdeal : TwoSidedIdeal (ℂ × ℂ × ℂ) :=
  TwoSidedIdeal.mk' {x : ℂ × ℂ × ℂ | x.1 = 0 ∧ x.2.1 = 0} ⟨rfl, rfl⟩
    (fun ⟨h1, h2⟩ ⟨k1, k2⟩ ↦ ⟨by simp [h1, k1], by simp [h2, k2]⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩) (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩)

/-- Membership in `prodThreeThirdIdeal` characterizes vanishing of the first two coordinates. -/
@[simp, grind =]
theorem mem_prodThreeThirdIdeal_iff {x : ℂ × ℂ × ℂ} :
    x ∈ prodThreeThirdIdeal ↔ x.1 = 0 ∧ x.2.1 = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- The ideal `prodThreeThirdIdeal` is norm-closed in `ℂ × ℂ × ℂ`. -/
instance isClosed_prodThreeThirdIdeal : IsClosed (prodThreeThirdIdeal : Set (ℂ × ℂ × ℂ)) := by
  have hset : (prodThreeThirdIdeal : Set (ℂ × ℂ × ℂ)) =
      (fun x : ℂ × ℂ × ℂ ↦ (x.1, x.2.1)) ⁻¹' {(0, 0)} := by ext x; simp [Prod.ext_iff]
  exact hset ▸ isClosed_singleton.preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- Concrete witness for `cstarActionOfIntAutomorphism`, `IsInvariant.restrictIdeal`, and
`equivariantHom_preimage_invariantIdeal` on `ℂ × ℂ × ℂ`. -/
theorem witness_prodThreeSwapAction_invariantIdeal :
    let α := cstarActionOfIntAutomorphism prodThreeSwapAut
    let I := prodThreeThirdIdeal
    α (Multiplicative.ofAdd 1) (1, 0, 0) ≠ (1, 0, 0) ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
      _root_.IsInvariant (fun g a ↦ α g a) (I : Set (ℂ × ℂ × ℂ)) ∧
      _root_.IsInvariant (fun g a ↦ α g a)
        (TwoSidedIdeal.comap (CStarAction.Hom.id α).toNonUnitalStarAlgHom I : Set (ℂ × ℂ × ℂ)) ∧
      Nontrivial I ∧ ∀ (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set (ℂ × ℂ × ℂ)))
        (g : Multiplicative ℤ) (x : I), hI.restrictIdeal g x = x := by
  intro α I
  have hinv : _root_.IsInvariant (fun g a ↦ α g a) (I : Set (ℂ × ℂ × ℂ)) := by
    rw [isInvariant_cstarActionOfIntAutomorphism_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;>
      · rw [SetLike.mem_coe, mem_prodThreeThirdIdeal_iff] at ha ⊢; simpa using And.symm ha
  refine ⟨fun h ↦ by have h1 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.1) h; simp [α] at h1,
    fun hbot ↦ by
      have hmem : ((0, 0, 1) : ℂ × ℂ × ℂ) ∈ (⊥ : TwoSidedIdeal (ℂ × ℂ × ℂ)) := hbot ▸ by simp [I]
      rw [TwoSidedIdeal.mem_bot] at hmem; exact one_ne_zero (congrArg (fun p ↦ p.2.2) hmem),
    fun htop ↦ one_ne_zero (mem_prodThreeThirdIdeal_iff.mp (htop ▸ trivial : (1, 0, 0) ∈ I)).1,
    hinv, equivariantHom_preimage_invariantIdeal (CStarAction.Hom.id α) hinv,
    ⟨⟨0, I.zero_mem⟩, ⟨(0, 0, 1), by simp [I]⟩, fun h ↦
      zero_ne_one (congrArg (fun x : I ↦ (x : ℂ × ℂ × ℂ).2.2) h)⟩, fun hI g x ↦ Subtype.ext <| by
        have hx := mem_prodThreeThirdIdeal_iff.mp x.2
        have h1 : prodThreeSwapAut (x : ℂ × ℂ × ℂ) = (x : ℂ × ℂ × ℂ) := by ext <;> simp [hx.1, hx.2]
        have hinv1 : (prodThreeSwapAut⁻¹) (x : ℂ × ℂ × ℂ) = (x : ℂ × ℂ × ℂ) :=
          (prodThreeSwapAut_symm ▸ h1 : prodThreeSwapAut.symm _ = _)
        rw [IsInvariant.coe_restrictIdeal_apply]
        change α g (x : ℂ × ℂ × ℂ) = (x : ℂ × ℂ × ℂ); rw [cstarActionOfIntAutomorphism_apply]
        induction Multiplicative.toAdd g using Int.induction_on with
        | zero => simp [StarAlgEquiv.one_apply]
        | succ m ih => rw [zpow_add_one, StarAlgEquiv.mul_apply, h1, ih]
        | pred m ih => rw [zpow_sub_one, StarAlgEquiv.mul_apply, hinv1, ih]⟩

private def scalarMulRep : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun z := z • ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' z w := ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearMap.mul_def]; ring
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := ContinuousLinearMap.ext fun _ ↦ by
    simp only [ContinuousLinearMap.star_eq_adjoint, smul_apply, ContinuousLinearMap.id_apply]
    apply ext_inner_left ℂ; intro v; rw [ContinuousLinearMap.adjoint_inner_right]; simp; ring

private lemma scalarMulRep_injective : Function.Injective scalarMulRep := fun _ _ h ↦ by
  simpa [scalarMulRep] using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h

private lemma scalarMulRep_shift_expect_zero :
    let hρ := scalarMulRep_injective
    let α := StarAlgEquiv.refl ℂ ℂ
    let u : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) scalarMulRep :=
      (unitalRegularCrossedProductShift (cstarActionOfIntAutomorphism α) scalarMulRep
        (Multiplicative.ofAdd 1)).1
    crossedProductZConditionalExpect hρ α u = 0 ∧
      crossedProductZConditionalExpect hρ α (star u) = 0 := by
  intro hρ α u; have hEu : crossedProductZConditionalExpect hρ α u = 0 := by
    have hincl1 : unitalRegularCrossedProductIncl (cstarActionOfIntAutomorphism α)
        scalarMulRep (1 : ℂ) = 1 := map_one _
    have h0 := crossedProductZ_conditionalExpect_shift_mul_incl hρ α 1 (1 : ℂ)
    rw [hincl1, mul_one] at h0; simpa using h0
  refine ⟨hEu, ?_⟩
  have hstar : crossedProductZConditionalExpect hρ α (star u) =
      star (crossedProductZConditionalExpect hρ α u) := by
    rw [crossedProductZConditionalExpect,
      regularCrossedProductConditionalExpect_apply (α := cstarActionOfIntAutomorphism α) hρ,
      regularCrossedProductConditionalExpect_apply (α := cstarActionOfIntAutomorphism α) hρ,
      unitalRegularCrossedProductFourier_star, inv_one, CStarAction.one_apply]
  rw [hstar, hEu, star_zero]

private lemma one_add_star_mul_self {R : Type*} [Ring R] [StarRing R] (u : R)
    (hu : star u * u = 1) : star (1 + u) * (1 + u) = (2 : ℕ) • (1 : R) + u + star u := by
  rw [star_add, star_one, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hu, two_nsmul]
  abel

private lemma scalarMulRep_x0_norm_sq :
    let hρ := scalarMulRep_injective
    let α := StarAlgEquiv.refl ℂ ℂ
    let u : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) scalarMulRep :=
      (unitalRegularCrossedProductShift (cstarActionOfIntAutomorphism α) scalarMulRep
        (Multiplicative.ofAdd 1)).1
    let x₀ := 1 + u
    crossedProductZConditionalExpect hρ α (star x₀ * x₀) = 2 := by
  intro hρ α u x₀; obtain ⟨hEu, hEstaru⟩ := scalarMulRep_shift_expect_zero
  have hmul := one_add_star_mul_self u <| Unitary.star_mul_self_of_mem
    (unitalRegularCrossedProductShift (cstarActionOfIntAutomorphism α) scalarMulRep
      (Multiplicative.ofAdd 1)).2
  rw [hmul, map_add, map_add, map_nsmul, map_one, hEu, hEstaru]; norm_num

/-- Concrete witness on the integer regular crossed product of `ℂ` via the faithful scalar
multiplication representation `z ↦ z • id`: the `2 × 2` matrix compression is unital and
contractive of norm `= 1`, `crossedProductZConditionalExpect` has norm `= 1` and agrees with the
`(0, 0)`-entry of the `1 × 1` compression, and on `x₀ = 1 + u₁` we have `x₀ ≠ 0` and
`E (star x₀ * x₀) = 2 ≠ 0`. -/
theorem witness_crossedProductZ_complexScalarRep :
    ∃ (ρ : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)) (hρ : Function.Injective ρ), (∀ z w : ℂ, ρ z w = z * w) ∧
      let α := StarAlgEquiv.refl ℂ ℂ
      let φ := crossedProductZCompressCP hρ α 1
      let E := crossedProductZConditionalExpect hρ α
      let u : unitalRegularCrossedProduct (cstarActionOfIntAutomorphism α) ρ :=
        (unitalRegularCrossedProductShift (cstarActionOfIntAutomorphism α) ρ
          (Multiplicative.ofAdd 1)).1
      let x₀ := 1 + u
      φ 1 = 1 ∧ (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ ‖crossedProductZCompressCLM hρ α 1‖ = 1 ∧
        ‖E.toContinuousLinearMap‖ = 1 ∧
        (∀ x, E x = (crossedProductZCompressCP hρ α 0 x) 0 0) ∧
        x₀ ≠ 0 ∧ E (star x₀ * x₀) = 2 ∧ E (star x₀ * x₀) ≠ 0 := by
  refine ⟨scalarMulRep, scalarMulRep_injective, fun _ _ ↦ by simp [scalarMulRep], ?_⟩
  intro α φ E u x₀; have hEsq : E (star x₀ * x₀) = 2 := scalarMulRep_x0_norm_sq
  have hx₀_ne : x₀ ≠ 0 := fun hx0 ↦ by
    have h0 : E (star x₀ * x₀) = E (star 0 * 0) := by rw [hx0]
    rw [star_zero, mul_zero, map_zero, hEsq] at h0; norm_num at h0
  exact ⟨crossedProductZ_compressCP_unital scalarMulRep_injective α 1,
    crossedProductZ_compressCP_contractive scalarMulRep_injective α 1,
    norm_crossedProductZ_compressCLM scalarMulRep_injective α 1,
    norm_crossedProductZ_conditionalExpect_eq_one scalarMulRep_injective α,
    fun x ↦ crossedProductZ_conditionalExpect_entryZero scalarMulRep_injective α x,
    hx₀_ne, hEsq, by rw [hEsq]; norm_num⟩

end Witnesses

end Analysis.CStarActionCrossedInterop
