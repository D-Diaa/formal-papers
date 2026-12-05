/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.Schlessinger
public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology
public import PaperLib.NumberTheory.GaloisDeformation.TangentSpace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polarized Framed Liftings, Deformation Functors, and Tangent Cohomology

Building on `PolarizedGroup`, `Schlessinger`, `TangentSpace`, and `TangentCohomology`, this module
develops Clozel--Harris--Taylor polarized Galois deformation functors with fixed multiplier over
`TauCeti.Deformation.ArtinLocalAlg` under standard Lean axioms, establishing Schlessinger's
conditions `(H_0)`–`(H_2)` and `(H_4)` via Artinian socle centralizer rigidity, canonical
$k$-linear tangent isomorphisms with $Z^1(\Gamma, \mathrm{ad}(r_0))$ and
$H^1(\Gamma, \mathrm{ad}(r_0))$, comparison with Mazur's $\mathrm{GL}_n$-deformations on purely even
representations, concrete rational witnesses, and an `(H_4)` sharpness counterexample.

## Main declarations

* `GaloisDeformation.PolarizedFramedLift`, `GaloisDeformation.ArePolarizedStrictlyEquivalent`,
  `GaloisDeformation.polarizedStrictEquivSetoid`, `GaloisDeformation.PolarizedDeformation`,
  `GaloisDeformation.polarizedFramedFunctor`, `GaloisDeformation.polarizedDeformationFunctor`,
  `GaloisDeformation.toPolarizedDeformationNatTrans`.
* `GaloisDeformation.smul_polarizedFramedLift_eq_self_iff_of_polarizedCentralizerTrivial`,
  `GaloisDeformation.satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial`,
  `GaloisDeformation.satisfiesH4_polarizedDeformationFunctor_of_hasScalarCentralizer_evenRep`.
* `GaloisDeformation.polarizedFramedTangentEquiv`,
  `GaloisDeformation.arePolarizedStrictlyEquivalent_framedTangent_iff`,
  `GaloisDeformation.polarizedDeformationTangentEquiv`.
* `GaloisDeformation.ofGLPolarizedFramedNatIso`,
  `GaloisDeformation.ofGLPolarizedDeformationNatIso`,
  `GaloisDeformation.satisfiesH4_zmodTwoJRep_rat`,
  `GaloisDeformation.satisfiesH4_dihedralPolarizedRep_rat`,
  `GaloisDeformation.exists_arePolarizedStrictlyEquivalent_and_ne`,
  `GaloisDeformation.exists_not_arePolarizedStrictlyEquivalent`,
  `GaloisDeformation.not_satisfiesH4_polarizedDeformationFunctor_multiplicative_int`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), 1–181, §2.2.
* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, Math. Sci.
  Res. Inst. Publ. 16, Springer, New York, 1989, 385–437.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation DualNumber TrivSqZeroExt
open Matrix (GeneralLinearGroup)
open scoped Matrix

universe uG

open GaloisDeformation

namespace PaperLib.GaloisDeformation

/-! ### 1. Polarized Framed Liftings, Strict Equivalence, and Deformation Functors -/

section PolarizedDeformations
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
/-- A polarized framed lifting of `(r₀, χ)` to `A : ArtinLocalAlg Λ k`. -/
@[ext] structure PolarizedFramedLift (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    (A : ArtinLocalAlg Λ k) where
  /-- Underlying group homomorphism `Γ →* CHTGroup n A`. -/
  hom : Γ →* CHTGroup n A.obj.left
  /-- Augmentation recovers `r₀`. -/
  augmentation_map : ∀ γ : Γ, CHTGroup.map A.augmentation.toRingHom (hom γ) = r₀ γ
  /-- Multiplier equals `algebraMap Λ A ∘ χ`. -/
  multiplier_map : ∀ γ : Γ,
    CHTGroup.multiplier (hom γ) = Units.map (algebraMap Λ A.obj.left).toMonoidHom (χ γ)

section PolarizedFramedAPI
variable {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} {A B C : ArtinLocalAlg Λ k}
/-- Every polarized framed lifting preserves the residual parity character. -/
@[simp] theorem PolarizedFramedLift.parity_hom_apply (r : PolarizedFramedLift r₀ χ A) (γ : Γ) :
    (r.hom γ).parity = (r₀ γ).parity :=
  congrArg CHTGroup.parity (r.augmentation_map γ)

/-- Two polarized framed liftings over `A` are equal iff their matrix components agree. -/
theorem PolarizedFramedLift.ext_mat {r₁ r₂ : PolarizedFramedLift r₀ χ A}
    (h : ∀ γ : Γ, (r₁.hom γ).mat = (r₂.hom γ).mat) : r₁ = r₂ := by
  refine PolarizedFramedLift.ext (MonoidHom.ext fun γ ↦ ?_)
  have hp : (r₁.hom γ).parity = (r₂.hom γ).parity :=
    (r₁.parity_hom_apply γ).trans (r₂.parity_hom_apply γ).symm
  have hm : (r₁.hom γ).mult = (r₂.hom γ).mult := by
    rw [CHTGroup.mult_eq_of_multiplier (r₁.hom γ), CHTGroup.mult_eq_of_multiplier (r₂.hom γ), hp,
      r₁.multiplier_map γ, r₂.multiplier_map γ]
  exact CHTGroup.ext (h γ) hm hp

/-- Functorial pushforward of polarized framed liftings along `f : A ⟶ B`. -/
@[expose] def PolarizedFramedLift.map (f : A ⟶ B) (r : PolarizedFramedLift r₀ χ A) :
    PolarizedFramedLift r₀ χ B where
  hom := (CHTGroup.map f.hom.left.hom.toRingHom).comp r.hom
  augmentation_map γ := by
    rw [MonoidHom.comp_apply]
    refine CHTGroup.ext (GeneralLinearGroup.ext fun i j ↦ ?_) ?_ (r.parity_hom_apply γ)
    · exact (ArtinLocalAlg.augmentation_hom_apply f _).trans
        (congrArg (fun z : CHTGroup n k ↦ z.mat.val i j) (r.augmentation_map γ))
    · exact Units.ext ((ArtinLocalAlg.augmentation_hom_apply f _).trans
        (congrArg (fun z : CHTGroup n k ↦ z.mult.val) (r.augmentation_map γ)))
  multiplier_map γ := by
    rw [MonoidHom.comp_apply, CHTGroup.multiplier_map, r.multiplier_map γ]
    exact Units.ext (f.hom.left.hom.commutes (χ γ).val)

/-- Evaluation of `(PolarizedFramedLift.map f r).hom` at `γ`. -/
@[simp] theorem PolarizedFramedLift.map_hom_apply (f : A ⟶ B)
    (r : PolarizedFramedLift r₀ χ A) (γ : Γ) :
    (PolarizedFramedLift.map f r).hom γ = CHTGroup.map f.hom.left.hom.toRingHom (r.hom γ) := (rfl)

/-- Pushforward of a polarized framed lifting along `𝟙 A` is the identity. -/
@[simp] theorem PolarizedFramedLift.map_id (r : PolarizedFramedLift r₀ χ A) :
    PolarizedFramedLift.map (𝟙 A) r = r :=
  PolarizedFramedLift.ext_mat fun _ ↦ GeneralLinearGroup.ext fun _ _ ↦ rfl

/-- Pushforward of polarized framed liftings respects composition in `ArtinLocalAlg Λ k`. -/
@[simp] theorem PolarizedFramedLift.map_comp (f : A ⟶ B) (f' : B ⟶ C)
    (r : PolarizedFramedLift r₀ χ A) :
    PolarizedFramedLift.map (f ≫ f') r = PolarizedFramedLift.map f' (PolarizedFramedLift.map f r) :=
  PolarizedFramedLift.ext_mat fun _ ↦ GeneralLinearGroup.ext fun _ _ ↦ rfl
end PolarizedFramedAPI
/-- Covariant polarized framed deformation functor `Lift^{pol}_{r₀, χ}`. -/
@[expose] def polarizedFramedFunctor (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) :
    ArtinLocalAlg Λ k ⥤ Type _ where
  obj A := PolarizedFramedLift r₀ χ A
  map f := TypeCat.ofHom (PolarizedFramedLift.map f)
  map_id _ := by
    ext : 2
    funext r
    exact PolarizedFramedLift.map_id r
  map_comp f g := by
    ext : 2
    funext r
    exact PolarizedFramedLift.map_comp f g r

/-- Conjugation action of `kerAugmentationGL n A` on `PolarizedFramedLift r₀ χ A` via `ofGL`. -/
instance instMulActionKerAugmentationGLPolarizedFramedLift (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    (A : ArtinLocalAlg Λ k) : MulAction (kerAugmentationGL n A) (PolarizedFramedLift r₀ χ A) where
  smul u r :=
    { hom :=
        { toFun := fun γ ↦ CHTGroup.ofGL u.1 * r.hom γ * (CHTGroup.ofGL u.1)⁻¹
          map_one' := by simp
          map_mul' := fun γ₁ γ₂ ↦ by
            rw [map_mul]
            simp [mul_assoc] }
      augmentation_map γ := by
        have hu : GeneralLinearGroup.map A.augmentation.toRingHom u.1 = 1 :=
          mem_kerAugmentationGL_iff_map.mp u.2
        change CHTGroup.map A.augmentation.toRingHom
          (CHTGroup.ofGL u.1 * r.hom γ * (CHTGroup.ofGL u.1)⁻¹) = r₀ γ
        rw [map_mul, map_mul, map_inv, CHTGroup.map_ofGL, hu, map_one, one_mul, inv_one, mul_one,
          r.augmentation_map γ]
      multiplier_map γ := by
        change CHTGroup.multiplier (CHTGroup.ofGL u.1 * r.hom γ * (CHTGroup.ofGL u.1)⁻¹) = _
        rw [map_mul, map_mul, map_inv, CHTGroup.multiplier_ofGL, one_mul, inv_one, mul_one,
          r.multiplier_map γ] }
  one_smul r := PolarizedFramedLift.ext_mat fun γ ↦ by
    change (CHTGroup.ofGL (1 : kerAugmentationGL n A).1 * r.hom γ *
      (CHTGroup.ofGL (1 : kerAugmentationGL n A).1)⁻¹).mat = (r.hom γ).mat
    simp
  mul_smul u v r := PolarizedFramedLift.ext_mat fun γ ↦ by
    change (CHTGroup.ofGL (u * v).1 * r.hom γ * (CHTGroup.ofGL (u * v).1)⁻¹).mat =
      (CHTGroup.ofGL u.1 * (CHTGroup.ofGL v.1 * r.hom γ * (CHTGroup.ofGL v.1)⁻¹) *
        (CHTGroup.ofGL u.1)⁻¹).mat
    simp [mul_assoc]

/-- Evaluating `(u • r).hom` at `γ` conjugates `r.hom γ` by `CHTGroup.ofGL u.1`. -/
@[simp] theorem PolarizedFramedLift.smul_hom_apply {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} (u : kerAugmentationGL n A) (r : PolarizedFramedLift r₀ χ A) (γ : Γ) :
    (u • r).hom γ = CHTGroup.ofGL u.1 * r.hom γ * (CHTGroup.ofGL u.1)⁻¹ := (rfl)

/-- Pushforward of polarized framed liftings is equivariant with respect to
`mapKerAugmentationGL f`. -/
@[simp] theorem PolarizedFramedLift.map_smul {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (u : kerAugmentationGL n A)
    (r : PolarizedFramedLift r₀ χ A) :
    PolarizedFramedLift.map f (u • r) = mapKerAugmentationGL f u • PolarizedFramedLift.map f r :=
  PolarizedFramedLift.ext_mat fun _ ↦ by simp

/-- Strict $\widehat{\mathrm{GL}}_n(A)$-equivalence of polarized framed liftings. -/
@[expose]
def ArePolarizedStrictlyEquivalent {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r₁ r₂ : PolarizedFramedLift r₀ χ A) : Prop :=
  ∃ u : kerAugmentationGL n A, u • r₁ = r₂

/-- Unfolding iff for `ArePolarizedStrictlyEquivalent`. -/
theorem arePolarizedStrictlyEquivalent_iff {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} {r₁ r₂ : PolarizedFramedLift r₀ χ A} :
    ArePolarizedStrictlyEquivalent r₁ r₂ ↔ ∃ u : kerAugmentationGL n A, u • r₁ = r₂ := Iff.rfl

/-- Reflexivity of `ArePolarizedStrictlyEquivalent`. -/
theorem ArePolarizedStrictlyEquivalent.refl {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} (r : PolarizedFramedLift r₀ χ A) :
    ArePolarizedStrictlyEquivalent r r := ⟨1, one_smul _ r⟩

/-- Symmetry of `ArePolarizedStrictlyEquivalent`. -/
theorem ArePolarizedStrictlyEquivalent.symm {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} {r₁ r₂ : PolarizedFramedLift r₀ χ A}
    (h : ArePolarizedStrictlyEquivalent r₁ r₂) : ArePolarizedStrictlyEquivalent r₂ r₁ :=
  let ⟨u, hu⟩ := h
  ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩

/-- Transitivity of `ArePolarizedStrictlyEquivalent`. -/
theorem ArePolarizedStrictlyEquivalent.trans {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} {r₁ r₂ r₃ : PolarizedFramedLift r₀ χ A}
    (h₁₂ : ArePolarizedStrictlyEquivalent r₁ r₂) (h₂₃ : ArePolarizedStrictlyEquivalent r₂ r₃) :
    ArePolarizedStrictlyEquivalent r₁ r₃ :=
  let ⟨u, hu⟩ := h₁₂
  let ⟨v, hv⟩ := h₂₃
  ⟨v * u, by rw [mul_smul, hu, hv]⟩

/-- Functoriality of `ArePolarizedStrictlyEquivalent` along morphisms in `ArtinLocalAlg Λ k`. -/
theorem ArePolarizedStrictlyEquivalent.map {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) {r₁ r₂ : PolarizedFramedLift r₀ χ A}
    (h : ArePolarizedStrictlyEquivalent r₁ r₂) :
    ArePolarizedStrictlyEquivalent (PolarizedFramedLift.map f r₁) (PolarizedFramedLift.map f r₂) :=
  let ⟨u, hu⟩ := h
  ⟨mapKerAugmentationGL f u, by rw [← hu, PolarizedFramedLift.map_smul]⟩

/-- Setoid of polarized strict equivalence on `PolarizedFramedLift r₀ χ A`. -/
@[expose]
def polarizedStrictEquivSetoid (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (A : ArtinLocalAlg Λ k) :
    Setoid (PolarizedFramedLift r₀ χ A) where
  r := ArePolarizedStrictlyEquivalent
  iseqv :=
    ⟨ArePolarizedStrictlyEquivalent.refl,
     ArePolarizedStrictlyEquivalent.symm,
     ArePolarizedStrictlyEquivalent.trans⟩

/-- Polarized deformations `Def^{pol}_{r₀, χ}(A)` modulo strict $\widehat{\mathrm{GL}}_n(A)$-action.
-/
@[expose]
def PolarizedDeformation (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (A : ArtinLocalAlg Λ k) : Type _ :=
  Quotient (polarizedStrictEquivSetoid r₀ χ A)

/-- Equivalence class of a polarized framed lifting in `PolarizedDeformation r₀ χ A`. -/
@[expose] def PolarizedDeformation.mk {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r : PolarizedFramedLift r₀ χ A) : PolarizedDeformation r₀ χ A :=
  Quotient.mk (polarizedStrictEquivSetoid r₀ χ A) r

/-- Surjectivity of `PolarizedDeformation.mk`. -/
theorem PolarizedDeformation.mk_surjective {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} :
    Function.Surjective (PolarizedDeformation.mk (r₀ := r₀) (χ := χ) (A := A)) :=
  Quotient.mk_surjective

/-- Equality of deformation classes iff `ArePolarizedStrictlyEquivalent`. -/
@[simp] theorem PolarizedDeformation.mk_eq_mk_iff {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    {A : ArtinLocalAlg Λ k} {r₁ r₂ : PolarizedFramedLift r₀ χ A} :
    PolarizedDeformation.mk r₁ = PolarizedDeformation.mk r₂ ↔
      ArePolarizedStrictlyEquivalent r₁ r₂ := Quotient.eq

/-- Pushforward of polarized deformations along `f : A ⟶ B`. -/
@[expose]
def PolarizedDeformation.map {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) : PolarizedDeformation r₀ χ A → PolarizedDeformation r₀ χ B :=
  Quotient.map (PolarizedFramedLift.map f) fun _ _ h ↦ h.map f

/-- Covariant polarized deformation functor `Def^{pol}_{r₀, χ} : ArtinLocalAlg Λ k ⥤ Type _`. -/
@[expose] def polarizedDeformationFunctor (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) :
    ArtinLocalAlg Λ k ⥤ Type _ where
  obj A := PolarizedDeformation r₀ χ A
  map f := TypeCat.ofHom (PolarizedDeformation.map f)
  map_id _ := by
    ext x
    obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
    exact congrArg PolarizedDeformation.mk (PolarizedFramedLift.map_id r)
  map_comp f g := by
    ext x
    obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
    exact congrArg PolarizedDeformation.mk (PolarizedFramedLift.map_comp f g r)

/-- Surjective quotient natural transformation `Lift^{pol}_{r₀, χ} ⟶ Def^{pol}_{r₀, χ}`. -/
@[expose] def toPolarizedDeformationNatTrans (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) :
    polarizedFramedFunctor (Λ := Λ) r₀ χ ⟶ polarizedDeformationFunctor (Λ := Λ) r₀ χ where
  app _ := TypeCat.ofHom PolarizedDeformation.mk

/-- Evaluation of `toPolarizedDeformationNatTrans`. -/
@[simp] theorem toPolarizedDeformationNatTrans_app_apply (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    (A : ArtinLocalAlg Λ k) (r : PolarizedFramedLift r₀ χ A) :
    (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ).app A r = PolarizedDeformation.mk r := (rfl)

/-! ### 2. Schlessinger Conditions and Artinian Socle Rigidity -/

section SchlessingerPolarized
/-- Canonical polarized framed lifting over `residue Λ k` when `χ` lifts `multiplier ∘ r₀`. -/
@[expose] def residuePolarizedFramedLift (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    [hχ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)] :
    PolarizedFramedLift r₀ χ (ArtinLocalAlg.residue Λ k) where
  hom := r₀
  augmentation_map γ := by
    rw [ArtinLocalAlg.augmentation_residue]
    exact CHTGroup.ext (GeneralLinearGroup.ext fun _ _ ↦ rfl) (Units.ext rfl) rfl
  multiplier_map γ := (DFunLike.congr_fun hχ.out γ).symm

/-- Uniqueness of polarized framed liftings over `residue Λ k`. -/
instance instSubsingletonResiduePolarizedFramedLift (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) :
    Subsingleton (PolarizedFramedLift r₀ χ (ArtinLocalAlg.residue Λ k)) :=
  ⟨fun r₁ r₂ ↦ PolarizedFramedLift.ext_mat fun γ ↦ by
    have h₁ := congrArg CHTGroup.mat (r₁.augmentation_map γ)
    have h₂ := congrArg CHTGroup.mat (r₂.augmentation_map γ)
    rw [ArtinLocalAlg.augmentation_residue] at h₁ h₂
    exact h₁.trans h₂.symm⟩

/-- `polarizedFramedFunctor r₀ χ` satisfies Schlessinger's `(H_0)`. -/
scoped instance instIsPredeformationFunctorPolarizedFramedFunctor (r₀ : Γ →* CHTGroup n k)
    (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)] :
    IsPredeformationFunctor (polarizedFramedFunctor (Λ := Λ) r₀ χ) :=
  ⟨⟨residuePolarizedFramedLift r₀ χ⟩, instSubsingletonResiduePolarizedFramedLift r₀ χ⟩

/-- `polarizedDeformationFunctor r₀ χ` satisfies Schlessinger's `(H_0)`. -/
scoped instance instIsPredeformationFunctorPolarizedDeformationFunctor (r₀ : Γ →* CHTGroup n k)
    (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)] :
    IsPredeformationFunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  ⟨⟨PolarizedDeformation.mk (residuePolarizedFramedLift r₀ χ)⟩,
   ⟨fun x₁ x₂ ↦ by
     obtain ⟨r₁, rfl⟩ := PolarizedDeformation.mk_surjective x₁
     obtain ⟨r₂, rfl⟩ := PolarizedDeformation.mk_surjective x₂
     rw [Subsingleton.elim r₁ r₂]⟩⟩

/-- Fiber-product equivalence on `PolarizedFramedLift r₀ χ`. -/
@[expose] def polarizedFramedPullbackEquiv (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    PolarizedFramedLift r₀ χ (ArtinLocalAlg.pullback f g hg) ≃
      FiberProductSet (polarizedFramedFunctor r₀ χ) f g where
  toFun z := pullbackComparison (polarizedFramedFunctor r₀ χ) f g hg z
  invFun p :=
    { hom := (chtPullbackMulEquiv n f g hg).symm.toMonoidHom.comp
        ((p.1.1.hom.prod p.1.2.hom).codRestrict (chtPullbackSubgroup n f g) fun γ ↦
          congrArg (fun r : PolarizedFramedLift r₀ χ A ↦ r.hom γ) p.2)
      augmentation_map γ := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        set w := (chtPullbackMulEquiv n f g hg).symm
          ⟨(p.1.1.hom γ, p.1.2.hom γ),
            congrArg (fun r : PolarizedFramedLift r₀ χ A ↦ r.hom γ) p.2⟩
        have hw1 : CHTGroup.map (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom w =
            p.1.1.hom γ := map_pullbackFst_chtPullbackMulEquiv_symm n f g hg _
        refine CHTGroup.ext (GeneralLinearGroup.ext fun i j ↦ ?_) (Units.ext ?_)
          ((congrArg CHTGroup.parity hw1).trans (p.1.1.parity_hom_apply γ))
        · exact (ArtinLocalAlg.augmentation_hom_apply
            (ArtinLocalAlg.pullbackFst f g hg) (w.mat.val i j)).symm.trans
            ((congrArg (fun z : CHTGroup n A'.obj.left ↦ A'.augmentation (z.mat.val i j))
              hw1).trans (congrArg (fun z : CHTGroup n k ↦ z.mat.val i j)
              (p.1.1.augmentation_map γ)))
        · exact (ArtinLocalAlg.augmentation_hom_apply
            (ArtinLocalAlg.pullbackFst f g hg) w.mult.val).symm.trans
            ((congrArg (fun z : CHTGroup n A'.obj.left ↦ A'.augmentation z.mult.val) hw1).trans
              (congrArg (fun z : CHTGroup n k ↦ z.mult.val) (p.1.1.augmentation_map γ)))
      multiplier_map γ := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        set w := (chtPullbackMulEquiv n f g hg).symm
          ⟨(p.1.1.hom γ, p.1.2.hom γ),
            congrArg (fun r : PolarizedFramedLift r₀ χ A ↦ r.hom γ) p.2⟩
        have hw1 := map_pullbackFst_chtPullbackMulEquiv_symm n f g hg
          ⟨(p.1.1.hom γ, p.1.2.hom γ),
            congrArg (fun r : PolarizedFramedLift r₀ χ A ↦ r.hom γ) p.2⟩
        have hw2 := map_pullbackSnd_chtPullbackMulEquiv_symm n f g hg
          ⟨(p.1.1.hom γ, p.1.2.hom γ),
            congrArg (fun r : PolarizedFramedLift r₀ χ A ↦ r.hom γ) p.2⟩
        have hfst : (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom (CHTGroup.multiplier w).val =
            (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom
              (algebraMap Λ (ArtinLocalAlg.pullback f g hg).obj.left (χ γ).val) := by
          have h1 := congrArg (fun z ↦ (CHTGroup.multiplier z).val) hw1
          rw [CHTGroup.multiplier_map] at h1
          exact h1.trans ((congrArg Units.val (p.1.1.multiplier_map γ)).trans
            ((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.commutes (χ γ).val).symm)
        have hsnd : (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom (CHTGroup.multiplier w).val =
            (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom
              (algebraMap Λ (ArtinLocalAlg.pullback f g hg).obj.left (χ γ).val) := by
          have h2 := congrArg (fun z ↦ (CHTGroup.multiplier z).val) hw2
          rw [CHTGroup.multiplier_map] at h2
          exact h2.trans ((congrArg Units.val (p.1.2.multiplier_map γ)).trans
            ((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.commutes (χ γ).val).symm)
        simp only [ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
          ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at hfst hsnd
        exact Units.ext (Subtype.ext (Prod.ext hfst hsnd)) }
  left_inv z := PolarizedFramedLift.ext <| MonoidHom.ext fun γ ↦
    (chtPullbackMulEquiv n f g hg).symm_apply_apply (z.hom γ)
  right_inv p := Subtype.ext <| Prod.ext
    (PolarizedFramedLift.ext <| MonoidHom.ext fun _ ↦
      map_pullbackFst_chtPullbackMulEquiv_symm n f g hg _)
    (PolarizedFramedLift.ext <| MonoidHom.ext fun _ ↦
      map_pullbackSnd_chtPullbackMulEquiv_symm n f g hg _)

/-- `polarizedFramedFunctor r₀ χ` preserves all surjective pullbacks. -/
scoped instance instPreservesSurjectivePullbacksPolarizedFramedFunctor (r₀ : Γ →* CHTGroup n k)
    (χ : Γ →* Λˣ) : PreservesSurjectivePullbacks (polarizedFramedFunctor (Λ := Λ) r₀ χ) :=
  ⟨fun f g hg ↦ (polarizedFramedPullbackEquiv r₀ χ f g hg).bijective⟩

/-- `polarizedDeformationFunctor r₀ χ` satisfies `HasSurjectivePullbackLifting` (hence `(H_1)`). -/
scoped instance instHasSurjectivePullbackLiftingPolarizedDeformationFunctor
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) :
    HasSurjectivePullbackLifting (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  ⟨fun f g hg ↦ by
    rintro ⟨⟨x', x''⟩, hp⟩
    obtain ⟨r', rfl⟩ := PolarizedDeformation.mk_surjective x'
    obtain ⟨r'', rfl⟩ := PolarizedDeformation.mk_surjective x''
    change PolarizedDeformation.mk (PolarizedFramedLift.map f r') =
      PolarizedDeformation.mk (PolarizedFramedLift.map g r'') at hp
    obtain ⟨u, hu⟩ := PolarizedDeformation.mk_eq_mk_iff.mp hp
    obtain ⟨u'', hu''⟩ := mapKerAugmentationGL_surjective_of_surjective (n := n) g hg u⁻¹
    have hglue : PolarizedFramedLift.map f r' = PolarizedFramedLift.map g (u'' • r'') := by
      rw [PolarizedFramedLift.map_smul, hu'', ← hu, inv_smul_smul]
    let z := (polarizedFramedPullbackEquiv r₀ χ f g hg).symm ⟨(r', u'' • r''), hglue⟩
    have hz1 : PolarizedFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z = r' :=
      congrArg (fun q ↦ q.1.1) ((polarizedFramedPullbackEquiv r₀ χ f g hg).apply_symm_apply _)
    have hz2 : PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z = u'' • r'' :=
      congrArg (fun q ↦ q.1.2) ((polarizedFramedPullbackEquiv r₀ χ f g hg).apply_symm_apply _)
    exact ⟨PolarizedDeformation.mk z, Subtype.ext (Prod.ext
      (congrArg PolarizedDeformation.mk hz1)
      ((congrArg PolarizedDeformation.mk hz2).trans
        (PolarizedDeformation.mk_eq_mk_iff.mpr ⟨u''⁻¹, inv_smul_smul u'' r''⟩)))⟩⟩

private theorem polarizedDeformationPullbackBijective_of_centralizer_surj
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (hsurj : ∀ (r'' : PolarizedFramedLift r₀ χ A'') (w : kerAugmentationGL n A),
      w • PolarizedFramedLift.map g r'' = PolarizedFramedLift.map g r'' →
        ∃ v'' : kerAugmentationGL n A'', v'' • r'' = r'' ∧ mapKerAugmentationGL g v'' = w) :
    Function.Bijective (pullbackComparison (polarizedDeformationFunctor r₀ χ) f g hg) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_,
    HasSurjectivePullbackLifting.surjective_pullbackComparison f g hg⟩
  obtain ⟨z₁, rfl⟩ := PolarizedDeformation.mk_surjective x₁
  obtain ⟨z₂, rfl⟩ := PolarizedDeformation.mk_surjective x₂
  obtain ⟨u', hu'⟩ := PolarizedDeformation.mk_eq_mk_iff.mp (congrArg (fun q ↦ q.1.1) hx)
  obtain ⟨u'', hu''⟩ := PolarizedDeformation.mk_eq_mk_iff.mp (congrArg (fun q ↦ q.1.2) hx)
  set r'₁ := PolarizedFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z₁
  set r''₁ := PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₁
  have hbase₁ : PolarizedFramedLift.map f r'₁ = PolarizedFramedLift.map g r''₁ :=
    (pullbackComparison (polarizedFramedFunctor r₀ χ) f g hg z₁).2
  have hbase₂ : PolarizedFramedLift.map f (u' • r'₁) = PolarizedFramedLift.map g (u'' • r''₁) := by
    rw [hu', hu'']
    exact (pullbackComparison (polarizedFramedFunctor r₀ χ) f g hg z₂).2
  obtain ⟨v'', hv''fix, hv''map⟩ := hsurj r''₁
    ((mapKerAugmentationGL f u')⁻¹ * mapKerAugmentationGL g u'')
    (by rw [mul_smul, ← PolarizedFramedLift.map_smul g, ← hbase₂, PolarizedFramedLift.map_smul f,
          hbase₁, inv_smul_smul])
  let u''tilde : kerAugmentationGL n A'' := u'' * v''⁻¹
  have hu''tilde : u''tilde • r''₁ =
      PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₂ := by
    have hv''inv : v''⁻¹ • r''₁ = r''₁ := by
      nth_rw 1 [← hv''fix]
      exact inv_smul_smul v'' r''₁
    rw [mul_smul, hv''inv, hu'']
  have hcompat : (u', u''tilde) ∈ kerAugmentationGLPullbackSubgroup n f g := by
    rw [mem_kerAugmentationGLPullbackSubgroup_iff, map_mul, map_inv, hv''map, mul_inv_rev, inv_inv,
      mul_inv_cancel_left]
  let u := (kerAugmentationGLPullbackMulEquiv n f g hg).symm ⟨(u', u''tilde), hcompat⟩
  refine PolarizedDeformation.mk_eq_mk_iff.mpr ⟨u, ?_⟩
  apply (polarizedFramedPullbackEquiv r₀ χ f g hg).injective
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change PolarizedFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) (u • z₁) = _
    rw [PolarizedFramedLift.map_smul, mapKerAugmentationGL_pullbackFst_symm]
    exact hu'
  · change PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) (u • z₁) = _
    rw [PolarizedFramedLift.map_smul, mapKerAugmentationGL_pullbackSnd_symm]
    exact hu''tilde

/-- `polarizedDeformationFunctor r₀ χ` unconditionally satisfies Schlessinger's `(H_2)`. -/
scoped instance instSatisfiesH2PolarizedDeformationFunctor (r₀ : Γ →* CHTGroup n k)
    (χ : Γ →* Λˣ) :
    SatisfiesH2 (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  ⟨fun A' ↦ polarizedDeformationPullbackBijective_of_centralizer_surj r₀ χ
    (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
    (ArtinLocalAlg.toResidue_surjective _) fun _ w _ ↦
      ⟨1, one_smul _ _, (map_one _).trans (Subsingleton.elim 1 w)⟩⟩

omit [DecidableEq n] [Fintype n] in
private lemma exists_smul_socle_polarized {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ (m : ℕ) {X : Matrix n n R}, (∀ s ∈ I ^ m, s • X = 0) → X ≠ 0 →
      ∃ s : R, s • X ≠ 0 ∧ ∀ a ∈ I, a • (s • X) = 0
  | 0, _, h0, hX => False.elim <| hX <| by
      have htop : (1 : R) ∈ I ^ 0 := by
        rw [pow_zero, Ideal.one_eq_top]
        trivial
      simpa using h0 1 htop
  | m + 1, X, hm, hX => by
      classical
      by_cases hk : ∀ s ∈ I ^ m, s • X = 0
      · exact exists_smul_socle_polarized I m hk hX
      · push Not at hk
        obtain ⟨s, hs, hsX⟩ := hk
        exact ⟨s, hsX, fun a ha ↦ by
          rw [smul_smul, mul_comm]
          exact hm (s * a) (pow_succ I m ▸ Ideal.mul_mem_mul hs ha)⟩

private def polArtinSocle (A : ArtinLocalAlg Λ k) : Submodule A.obj.left A.obj.left where
  carrier := { z : A.obj.left | ∀ m ∈ maximalIdeal A.obj.left, m * z = 0 }
  zero_mem' m _ := mul_zero m
  add_mem' {x y} hx hy m hm := by rw [mul_add, hx m hm, hy m hm, add_zero]
  smul_mem' c {x} hx m hm := by
    rw [smul_eq_mul, ← mul_assoc, mul_comm m c, mul_assoc, hx m hm, mul_zero]

private lemma mul_eq_surjInv_polArtinSocle {A : ArtinLocalAlg Λ k} (a : A.obj.left)
    (z : polArtinSocle A) :
    a * z.1 = Function.surjInv A.augmentation_surjective (A.augmentation a) * z.1 := by
  have hm : a - Function.surjInv A.augmentation_surjective (A.augmentation a) ∈
      maximalIdeal A.obj.left := by
    rw [← A.augmentation_eq_zero_iff, map_sub, Function.surjInv_eq A.augmentation_surjective,
      sub_self]
  exact sub_eq_zero.mp (by simpa [sub_mul] using z.2 _ hm)

private noncomputable instance instModulePolArtinSocle (A : ArtinLocalAlg Λ k) :
    Module k (polArtinSocle A) where
  smul c z := ⟨Function.surjInv A.augmentation_surjective c * z.1, (polArtinSocle A).smul_mem _ z.2⟩
  one_smul z := Subtype.ext <| by
    change Function.surjInv A.augmentation_surjective 1 * z.1 = z.1
    rw [← map_one A.augmentation, ← mul_eq_surjInv_polArtinSocle, one_mul]
  mul_smul c₁ c₂ z := Subtype.ext <| by
    let s₁ := Function.surjInv A.augmentation_surjective c₁
    let s₂ := Function.surjInv A.augmentation_surjective c₂
    have hs : A.augmentation (s₁ * s₂) = c₁ * c₂ := by
      rw [map_mul, Function.surjInv_eq A.augmentation_surjective c₁,
        Function.surjInv_eq A.augmentation_surjective c₂]
    change Function.surjInv A.augmentation_surjective (c₁ * c₂) * z.1 = s₁ * (s₂ * z.1)
    rw [← hs, ← mul_eq_surjInv_polArtinSocle, mul_assoc]
  smul_zero _ := Subtype.ext (mul_zero _)
  smul_add _ z₁ z₂ := Subtype.ext (mul_add _ z₁.1 z₂.1)
  add_smul c₁ c₂ z := Subtype.ext <| by
    let s₁ := Function.surjInv A.augmentation_surjective c₁
    let s₂ := Function.surjInv A.augmentation_surjective c₂
    have hs : A.augmentation (s₁ + s₂) = c₁ + c₂ := by
      rw [map_add, Function.surjInv_eq A.augmentation_surjective c₁,
        Function.surjInv_eq A.augmentation_surjective c₂]
    change Function.surjInv A.augmentation_surjective (c₁ + c₂) * z.1 = s₁ * z.1 + s₂ * z.1
    rw [← hs, ← mul_eq_surjInv_polArtinSocle, add_mul]
  zero_smul z := Subtype.ext <| by
    change Function.surjInv A.augmentation_surjective 0 * z.1 = 0
    rw [← map_zero A.augmentation, ← mul_eq_surjInv_polArtinSocle, zero_mul]

omit [DecidableEq n] in
private lemma mul_socle_mul_mem {A : ArtinLocalAlg Λ k}
    (G H : Matrix n n A.obj.left) (Z : n → n → polArtinSocle A) (i j : n) :
    (G * Matrix.of (fun a b ↦ (Z a b).1) * H) i j ∈ polArtinSocle A := by
  intro m hm
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hz := (Z q l).2 m hm
  linear_combination (G i q * H l j) * hz

private lemma phi_mul_socle_mul {A : ArtinLocalAlg Λ k} (φ : Module.Dual k (polArtinSocle A))
    (G H : Matrix n n A.obj.left) (Z : n → n → polArtinSocle A) (i j : n) :
    φ ⟨(G * Matrix.of (fun a b ↦ (Z a b).1) * H) i j, mul_socle_mul_mem G H Z i j⟩ =
      (A.augmentation.toRingHom.mapMatrix G * Matrix.of (fun a b ↦ φ (Z a b)) *
        A.augmentation.toRingHom.mapMatrix H) i j := by
  have hterm : ∀ q l : n,
      (⟨G i q * (Z q l).1 * H l j, fun m hm ↦ by
        have hz := (Z q l).2 m hm
        linear_combination (G i q * H l j) * hz⟩ : polArtinSocle A) =
      (A.augmentation (G i q) * A.augmentation (H l j)) • Z q l := fun q l ↦ Subtype.ext <| by
    change G i q * (Z q l).1 * H l j =
      Function.surjInv A.augmentation_surjective
        (A.augmentation (G i q) * A.augmentation (H l j)) * (Z q l).1
    rw [← map_mul, ← mul_eq_surjInv_polArtinSocle]
    ring
  have hsum : (⟨(G * Matrix.of (fun a b ↦ (Z a b).1) * H) i j,
      mul_socle_mul_mem G H Z i j⟩ : polArtinSocle A) =
      ∑ l : n, ∑ q : n, (A.augmentation (G i q) * A.augmentation (H l j)) • Z q l := by
    apply Subtype.ext
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦
      congrArg Subtype.val (hterm q l)
  rw [hsum, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  change A.augmentation (G i q) * A.augmentation (H l j) * φ (Z q l) =
    A.augmentation (G i q) * φ (Z q l) * A.augmentation (H l j)
  ring

/-- **Artinian socle centralizer rigidity for polarized framed lifts**: if
`PolarizedCentralizerTrivial r₀` holds, then `kerAugmentationGL n A` acts freely on
`PolarizedFramedLift r₀ χ A`. -/
theorem smul_polarizedFramedLift_eq_self_iff_of_polarizedCentralizerTrivial
    {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} (hcent : PolarizedCentralizerTrivial r₀)
    {A : ArtinLocalAlg Λ k} (r : PolarizedFramedLift r₀ χ A) (u : kerAugmentationGL n A) :
    u • r = r ↔ u = 1 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [hu, one_smul]⟩
  set W : Matrix n n A.obj.left := u.1.val - 1
  have hWmem : ∀ i j, W i j ∈ maximalIdeal A.obj.left :=
    (mem_kerAugmentationGL_iff (u := u.1)).mp u.2
  have huW : u.1.val = 1 + W := (add_sub_cancel 1 u.1.val).symm
  suffices hW0 : W = 0 by
    refine Subtype.ext (Units.ext ?_)
    rw [huW, hW0, add_zero]
    rfl
  by_contra hW0
  obtain ⟨N, hN⟩ : IsNilpotent (maximalIdeal A.obj.left) :=
    ringJacobson_eq_maximalIdeal A.obj.left ▸ IsArtinianRing.isNilpotent_jacobson A.obj.left
  obtain ⟨s, hsW, hsoc⟩ := exists_smul_socle_polarized (maximalIdeal A.obj.left) N
    (fun s hs ↦ by
      rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hs
      rw [hs, zero_smul]) hW0
  set Y : Matrix n n A.obj.left := s • W
  let Ys : n → n → polArtinSocle A := fun i j ↦
    ⟨Y i j, fun m hm ↦ by simpa using congrFun (congrFun (hsoc m hm) i) j⟩
  have hY0 : ∃ i₁ j₁ : n, Ys i₁ j₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsW (Matrix.ext fun i j ↦ congrArg Subtype.val (hall i j))
  obtain ⟨i₁, j₁, hY₁⟩ := hY0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hY₁
  let Ybar : Matrix n n k := Matrix.of fun i j ↦ φ (Ys i j)
  have hYbar_fixed : ∀ γ : Γ, chtAdjointAction (r₀ γ) Ybar = Ybar := fun γ ↦ by
    set G : GeneralLinearGroup n A.obj.left := (r.hom γ).mat
    have hGmat : GeneralLinearGroup.map A.augmentation.toRingHom G = (r₀ γ).mat :=
      congrArg CHTGroup.mat (r.augmentation_map γ)
    have hGaug : A.augmentation.toRingHom.mapMatrix G.val = (r₀ γ).mat.val :=
      congrArg Units.val hGmat
    have hGinv_aug : A.augmentation.toRingHom.mapMatrix G⁻¹.val = (r₀ γ).mat⁻¹.val := by
      have hinv := congrArg Inv.inv hGmat
      rw [← map_inv (GeneralLinearGroup.map A.augmentation.toRingHom) G] at hinv
      exact congrArg Units.val hinv
    have hmat_eq := congrArg (fun r' : PolarizedFramedLift r₀ χ A ↦ (r'.hom γ).mat) hu
    rw [PolarizedFramedLift.smul_hom_apply, ← map_inv CHTGroup.ofGL u.1] at hmat_eq
    have hp : (r.hom γ).parity = (r₀ γ).parity := r.parity_hom_apply γ
    cases hb : (r₀ γ).parity
    · simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
        hp, hb, Bool.bne_false, Bool.false_eq_true, ↓reduceIte] at hmat_eq
      have hcomm : G.val * u.1.val = u.1.val * G.val :=
        (congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hmat_eq)).symm
      rw [huW, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
        add_left_cancel_iff] at hcomm
      have hYconj : G.val * Y * G⁻¹.val = Y := by
        have hYcomm : G.val * Y = Y * G.val := by
          simp only [Y, Matrix.mul_smul, Matrix.smul_mul, hcomm]
        rw [hYcomm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [chtAdjointAction_of_parity_false hb, ← hGaug, ← hGinv_aug]
      ext i j
      rw [← phi_mul_socle_mul φ G.val G⁻¹.val Ys i j]
      exact congrArg φ (Subtype.ext (congrFun (congrFun hYconj i) j))
    · simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
        CHTGroup.ofGL_mult, hp, hb, Bool.false_bne, Bool.false_eq_true, ↓reduceIte, map_one,
        one_mul] at hmat_eq
      have htheta : (glInvTranspose n A.obj.left u.1⁻¹).val = 1 + Wᵀ := by
        rw [val_glInvTranspose, inv_inv, huW, Matrix.transpose_add, Matrix.transpose_one]
      have hval := congrArg Units.val hmat_eq
      simp only [Units.val_mul, htheta] at hval
      rw [huW] at hval
      have hexp : W * G.val + G.val * Wᵀ + W * G.val * Wᵀ = 0 := by
        have hmul : (1 + W) * G.val * (1 + Wᵀ) =
            G.val + (W * G.val + G.val * Wᵀ + W * G.val * Wᵀ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
        have hvalG : (1 + W) * G.val * (1 + Wᵀ) = G.val := hval
        exact add_left_cancel (a := G.val) (by rw [← hmul, hvalG, add_zero])
      have hsmul0 := congrArg (s • ·) hexp
      simp only [smul_add, smul_zero] at hsmul0
      have hWG : s • (W * G.val) = Y * G.val := (Matrix.smul_mul s W G.val).symm
      have hGWT : s • (G.val * Wᵀ) = G.val * Yᵀ := by
        change s • (G.val * Wᵀ) = G.val * (s • W)ᵀ
        rw [Matrix.transpose_smul, Matrix.mul_smul]
      have hWGWT : s • (W * G.val * Wᵀ) = W * G.val * Yᵀ := by
        change s • (W * G.val * Wᵀ) = W * G.val * (s • W)ᵀ
        rw [Matrix.transpose_smul, Matrix.mul_smul]
      have hkill : W * G.val * Yᵀ = 0 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hz := (Ys b l).2 (W a q) (hWmem a q)
        linear_combination G.val q l * hz
      rw [hWG, hGWT, hWGWT, hkill, add_zero] at hsmul0
      have hYconj : -(G.val * Yᵀ * G⁻¹.val) = Y := by
        have hmul : Y + G.val * Yᵀ * G⁻¹.val = 0 := by
          have h0 := congrArg (· * G⁻¹.val) hsmul0
          rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc Y, Units.mul_inv,
            Matrix.mul_one] at h0
          exact h0
        exact neg_eq_iff_add_eq_zero.mpr ((add_comm _ _).trans hmul)
      rw [chtAdjointAction_of_parity_true hb, ← hGaug, ← hGinv_aug]
      ext i j
      let YsT : n → n → polArtinSocle A := fun a b ↦ Ys b a
      have hYbarT : Ybarᵀ = Matrix.of (fun a b ↦ φ (YsT a b)) := rfl
      rw [Matrix.neg_apply, hYbarT, ← phi_mul_socle_mul φ G.val G⁻¹.val YsT i j, ← map_neg]
      exact congrArg φ (Subtype.ext (congrFun (congrFun hYconj i) j))
  have hYbar0 := hcent Ybar hYbar_fixed
  exact hφ (by simpa [Ybar] using congrFun (congrFun hYbar0 i₁) j₁)

/-- Under `PolarizedCentralizerTrivial r₀`, `polarizedDeformationFunctor r₀ χ` preserves all
surjective pullbacks. -/
theorem preservesSurjectivePullbacks_polarizedDeformationFunctor_of_polarizedCentralizerTrivial
    {r₀ : Γ →* CHTGroup n k} (χ : Γ →* Λˣ) (hcent : PolarizedCentralizerTrivial r₀) :
    PreservesSurjectivePullbacks (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  ⟨fun f g hg ↦ polarizedDeformationPullbackBijective_of_centralizer_surj r₀ χ f g hg
    fun r'' w hw ↦ ⟨1, one_smul _ r'', (map_one _).trans
      ((smul_polarizedFramedLift_eq_self_iff_of_polarizedCentralizerTrivial hcent _ w).mp hw).symm⟩⟩

/-- Under `PolarizedCentralizerTrivial r₀`, `polarizedDeformationFunctor r₀ χ` satisfies `(H_4)`. -/
theorem satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial
    {r₀ : Γ →* CHTGroup n k} (χ : Γ →* Λˣ) (hcent : PolarizedCentralizerTrivial r₀) :
    SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀ χ) := by
  let _ := preservesSurjectivePullbacks_polarizedDeformationFunctor_of_polarizedCentralizerTrivial
    (Λ := Λ) χ hcent
  infer_instance

private def evenFramedLift {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r : PolarizedFramedLift r₀ χ A) : FramedLift (evenRep r₀) A where
  hom :=
    { toFun := fun γ ↦ (r.hom γ.1).mat
      map_one' := by
        change (r.hom 1).mat = 1
        rw [map_one]
        rfl
      map_mul' := fun γ₁ γ₂ ↦ by
        have h₁ : (r.hom γ₁.1).parity = false :=
          (r.parity_hom_apply γ₁.1).trans (mem_evenSubgroup_iff.mp γ₁.2)
        change (r.hom (γ₁.1 * γ₂.1)).mat = (r.hom γ₁.1).mat * (r.hom γ₂.1).mat
        rw [map_mul, CHTGroup.mul_mat, h₁]
        simp }
  augmentation_map γ := congrArg CHTGroup.mat (r.augmentation_map γ.1)

/-- Over a field `k` with `(2 : k) ≠ 0`, if `evenRep r₀` has scalar centralizer, then
`polarizedDeformationFunctor r₀ χ` satisfies Schlessinger's `(H_4)`. -/
theorem satisfiesH4_polarizedDeformationFunctor_of_hasScalarCentralizer_evenRep
    (h2 : (2 : k) ≠ 0) {r₀ : Γ →* CHTGroup n k} (χ : Γ →* Λˣ)
    (hscal : HasScalarCentralizer (evenRep r₀)) :
    SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀ χ) := by
  by_cases hn : Nonempty n
  · by_cases hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true
    · exact satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial χ
        (polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2 hscal hodd)
    · push Not at hodd
      have hall_even : ∀ γ : Γ, (r₀ γ).parity = false := fun γ ↦
        Bool.eq_false_iff.mpr (hodd γ)
      let hp : PreservesSurjectivePullbacks (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
        ⟨fun {A' A'' A} f g hg ↦ polarizedDeformationPullbackBijective_of_centralizer_surj r₀ χ
          f g hg fun r'' w hw ↦ by
            have hw_ev : w • FramedLift.map g (evenFramedLift r'') =
                FramedLift.map g (evenFramedLift r'') :=
              FramedLift.ext <| MonoidHom.ext fun γ ↦ by
                have hγ := congrArg (fun r' ↦ (r'.hom γ.1).mat) hw
                have hpγ : ((PolarizedFramedLift.map g r'').hom γ.1).parity = false :=
                  ((PolarizedFramedLift.map g r'').parity_hom_apply γ.1).trans (hall_even γ.1)
                rw [PolarizedFramedLift.smul_hom_apply, ← map_inv CHTGroup.ofGL w.1] at hγ
                simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity,
                  CHTGroup.ofGL_mat, hpγ, Bool.bne_false, Bool.false_eq_true, ↓reduceIte] at hγ
                rw [FramedLift.smul_hom_apply, FramedLift.map_hom_apply]
                exact hγ
            obtain ⟨m, hm, rfl⟩ := (smul_framedLift_eq_self_iff hscal).mp hw_ev
            obtain ⟨m'', hm'', hm''_eq⟩ := maximalIdeal_map_surjective_of_surjective g hg m hm
            refine ⟨scalarOneAddMaximal A'' m'' hm'', PolarizedFramedLift.ext_mat fun γ ↦ ?_, ?_⟩
            · have hpγ : (r''.hom γ).parity = false :=
                (r''.parity_hom_apply γ).trans (hall_even γ)
              rw [PolarizedFramedLift.smul_hom_apply,
                ← map_inv CHTGroup.ofGL (scalarOneAddMaximal A'' m'' hm'').1]
              simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity,
                CHTGroup.ofGL_mat, hpγ, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
              rw [scalarOneAddMaximal_comm, mul_inv_cancel_right]
            · rw [mapKerAugmentationGL_scalarOneAddMaximal]
              exact Subtype.ext <| Units.ext <| by
                rw [val_coe_scalarOneAddMaximal, val_coe_scalarOneAddMaximal, hm''_eq]⟩
      infer_instance
  · have hisEmpty : IsEmpty n := not_nonempty_iff.mp hn
    let hp : PreservesSurjectivePullbacks (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
      ⟨fun f g hg ↦ polarizedDeformationPullbackBijective_of_centralizer_surj r₀ χ f g hg
        fun r'' w _ ↦ ⟨1, one_smul _ r'', Subtype.ext <| GeneralLinearGroup.ext fun i _ ↦
          IsEmpty.elim hisEmpty i⟩⟩
    infer_instance
end SchlessingerPolarized

/-! ### 3. Polarized Tangent Space Isomorphisms -/

section PolarizedTangentCohomology
private theorem ofGL_oneAddEps_mul_base_mul (r₀ : Γ →* CHTGroup n k)
    (X₁ X₂ : Matrix n n k) (γ₁ γ₂ : Γ) :
    (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps X₁) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ₁)) *
      (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps X₂) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ₂)) =
      CHTGroup.ofGL (R := k[ε])
        (GeneralLinearGroup.oneAddEps (X₁ + chtAdjointAction (r₀ γ₁) X₂)) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ (γ₁ * γ₂)) := by
  set b₁ := CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ₁)
  set b₂ := CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ₂)
  have hconj : b₁ * CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps X₂) =
      CHTGroup.ofGL (R := k[ε])
        (GeneralLinearGroup.oneAddEps (chtAdjointAction (r₀ γ₁) X₂)) * b₁ :=
    eq_mul_of_mul_inv_eq (CHTGroup.map_inlHom_mul_ofGL_oneAddEps_mul_inv (r₀ γ₁) X₂)
  rw [map_mul r₀ γ₁ γ₂, map_mul (CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k)),
    mul_assoc, ← mul_assoc b₁, hconj]
  simp only [← mul_assoc, ← map_mul CHTGroup.ofGL, GeneralLinearGroup.oneAddEps_add]
  rfl

private theorem ofGL_oneAddEps_conj_mul_base (r₀ : Γ →* CHTGroup n k)
    (Y X : Matrix n n k) (γ : Γ) :
    CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps Y) *
      (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps X) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)) *
      (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps Y))⁻¹ =
      CHTGroup.ofGL (R := k[ε])
        (GeneralLinearGroup.oneAddEps (Y + X + chtAdjointAction (r₀ γ) (-Y))) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ) := by
  set b := CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)
  have hconj : b * CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (-Y)) =
      CHTGroup.ofGL (R := k[ε])
        (GeneralLinearGroup.oneAddEps (chtAdjointAction (r₀ γ) (-Y))) * b :=
    eq_mul_of_mul_inv_eq (CHTGroup.map_inlHom_mul_ofGL_oneAddEps_mul_inv (r₀ γ) (-Y))
  rw [← map_inv CHTGroup.ofGL, GeneralLinearGroup.inv_oneAddEps, mul_assoc, mul_assoc _ b, hconj]
  simp only [← mul_assoc, ← map_mul CHTGroup.ofGL, GeneralLinearGroup.oneAddEps_add]

/-- Infinitesimal lift $\Gamma \to^* \mathcal{G}_n(k[\varepsilon])$ attached to a polarized
$1$-cocycle $z \in Z^1(\Gamma, \mathrm{ad}(r_0))$. -/
@[expose] def polarizedInfinitesimalLiftOfCocycle (r₀ : Γ →* CHTGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :
    Γ →* CHTGroup n k[ε] where
  toFun γ := CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) *
    CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)
  map_one' := by
    have hz1 : (z.1 1).toMatrix = 0 :=
      congrArg PolarizedAdjointModule.toMatrix (NumberTheory.IsOneCocycle.map_one z.2)
    rw [hz1, GeneralLinearGroup.oneAddEps_zero, map_one, map_one, map_one, one_mul]
  map_mul' γ₁ γ₂ := by
    have hzc : (z.1 (γ₁ * γ₂)).toMatrix =
        (z.1 γ₁).toMatrix + chtAdjointAction (r₀ γ₁) (z.1 γ₂).toMatrix :=
      congrArg PolarizedAdjointModule.toMatrix (z.2 γ₁ γ₂)
    rw [ofGL_oneAddEps_mul_base_mul, hzc]

private theorem map_fstHom_polarizedInfinitesimalLiftOfCocycle (r₀ : Γ →* CHTGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) (γ : Γ) :
    CHTGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k)
      (polarizedInfinitesimalLiftOfCocycle r₀ z γ) = r₀ γ := by
  change CHTGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k)
    (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) *
      CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)) = r₀ γ
  rw [map_mul, CHTGroup.map_ofGL, GeneralLinearGroup.map_fstHom_oneAddEps, map_one, one_mul,
    ← MonoidHom.comp_apply, ← CHTGroup.map_comp]
  have hcomp : (TrivSqZeroExt.fstHom k k k : k[ε] →+* k).comp (TrivSqZeroExt.inlHom k k) =
      RingHom.id k := RingHom.ext fun _ ↦ rfl
  rw [hcomp, CHTGroup.map_id, MonoidHom.id_apply]

private theorem fst_polarizedInfinitesimalLiftOfCocycle {r₀ : Γ →* CHTGroup n k}
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) (γ : Γ) (i j : n) :
    ((polarizedInfinitesimalLiftOfCocycle r₀ z γ).mat.val i j).fst = (r₀ γ).mat.val i j :=
  congrArg (fun x : CHTGroup n k ↦ x.mat.val i j)
    (map_fstHom_polarizedInfinitesimalLiftOfCocycle r₀ z γ)

private theorem snd_polarizedInfinitesimalLiftOfCocycle {r₀ : Γ →* CHTGroup n k}
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) (γ : Γ) (i j : n) :
    ((polarizedInfinitesimalLiftOfCocycle r₀ z γ).mat.val i j).snd =
      ((z.1 γ).toMatrix * (r₀ γ).mat.val) i j := by
  change ((((1 : Matrix n n k[ε]) + (z.1 γ).toMatrix.map (inr : k → k[ε])) *
    (r₀ γ).mat.val.map (inl : k → k[ε])) i j).snd = _
  rw [add_mul, one_mul, Matrix.add_apply, snd_add, Matrix.map_apply, snd_inl, zero_add,
    Matrix.mul_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp

private theorem dualNumbers_aug_eq_fstHom :
    ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k) =
      (TrivSqZeroExt.fstHom k k k).toRingHom :=
  congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_dualNumbers (Λ := Λ) (k := k))

/-- Underlying homomorphism `Γ →* CHTGroup n k[ε]` of a polarized framed lifting over
`dualNumbers Λ k`. -/
@[expose] def PolarizedFramedLift.dualHom {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ}
    (r : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k)) :
    Γ →* CHTGroup n k[ε] := r.hom

section WithMultiplierLift
variable (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
  [hχ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
/-- Polarized framed lifting over `dualNumbers Λ k` attached to
$z \in Z^1(\Gamma, \mathrm{ad}(r_0))$. -/
@[expose] def polarizedDualLiftOfCocycle
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :
    PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k) where
  hom := polarizedInfinitesimalLiftOfCocycle r₀ z
  augmentation_map γ := by
    change CHTGroup.map ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k)
      (polarizedInfinitesimalLiftOfCocycle r₀ z γ) = r₀ γ
    rw [dualNumbers_aug_eq_fstHom (Λ := Λ) (k := k)]
    exact map_fstHom_polarizedInfinitesimalLiftOfCocycle r₀ z γ
  multiplier_map γ := Units.ext <| by
    have h1 : (CHTGroup.multiplier (polarizedInfinitesimalLiftOfCocycle r₀ z γ)).val =
        TrivSqZeroExt.inl (CHTGroup.multiplier (r₀ γ)).val := by
      change (CHTGroup.multiplier
        (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) *
          CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ))).val = _
      rw [map_mul, CHTGroup.multiplier_ofGL, one_mul, CHTGroup.multiplier_map]
      rfl
    have hχγ : (CHTGroup.multiplier (r₀ γ)).val = algebraMap Λ k (χ γ).val :=
      congrArg Units.val (DFunLike.congr_fun hχ.out γ).symm
    exact h1.trans ((congrArg TrivSqZeroExt.inl hχγ).trans
      ((ArtinLocalAlg.fromResidueDualNumbers_hom_left_hom_apply
        (algebraMap Λ k (χ γ).val)).symm.trans
        ((ArtinLocalAlg.fromResidueDualNumbers Λ k).hom.left.hom.commutes (χ γ).val)))

private theorem eq_ofGL_oneAddEps_mul_inl
    (r : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k)) (γ : Γ) :
    r.dualHom γ =
      CHTGroup.ofGL (R := k[ε])
        (GeneralLinearGroup.oneAddEps
          ((r.dualHom γ *
              (CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ))⁻¹).mat.val.map
            TrivSqZeroExt.snd)) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ) := by
  let rD : CHTGroup n k[ε] := r.dualHom γ
  let b : CHTGroup n k[ε] := CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)
  let w : CHTGroup n k[ε] := rD * b⁻¹
  have hb_aug : CHTGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k) b = r₀ γ := by
    change ((CHTGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k)).comp
      (CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k))) (r₀ γ) = r₀ γ
    rw [← CHTGroup.map_comp]
    have hcomp : (TrivSqZeroExt.fstHom k k k : k[ε] →+* k).comp (TrivSqZeroExt.inlHom k k) =
        RingHom.id k := RingHom.ext fun _ ↦ rfl
    rw [hcomp, CHTGroup.map_id, MonoidHom.id_apply]
  have hr_aug : CHTGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k) rD = r₀ γ := by
    have h := r.augmentation_map γ
    rwa [dualNumbers_aug_eq_fstHom (Λ := Λ) (k := k)] at h
  have hw_aug : CHTGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k) w = 1 := by
    rw [map_mul, map_inv, hr_aug, hb_aug, mul_inv_cancel]
  have hw_par : w.parity = false := congrArg CHTGroup.parity hw_aug
  have hb_mult : CHTGroup.multiplier b = CHTGroup.multiplier rD := Units.ext <| by
    have hb1 : (CHTGroup.multiplier b).val =
        TrivSqZeroExt.inl (algebraMap Λ k (χ γ).val) := by
      rw [CHTGroup.multiplier_map]
      exact congrArg TrivSqZeroExt.inl
        (congrArg Units.val (DFunLike.congr_fun hχ.out γ).symm)
    have hr1 : (CHTGroup.multiplier rD).val =
        algebraMap Λ (ArtinLocalAlg.dualNumbers Λ k).obj.left (χ γ).val :=
      congrArg Units.val (r.multiplier_map γ)
    exact hb1.trans (((ArtinLocalAlg.fromResidueDualNumbers_hom_left_hom_apply
      (algebraMap Λ k (χ γ).val)).symm.trans
      ((ArtinLocalAlg.fromResidueDualNumbers Λ k).hom.left.hom.commutes (χ γ).val)).trans
      hr1.symm)
  have hw_mult : w.mult = 1 := by
    have hm : CHTGroup.multiplier w = 1 := by
      change CHTGroup.multiplier (rD * b⁻¹) = 1
      rw [map_mul, map_inv, ← hb_mult, mul_inv_cancel]
    rw [CHTGroup.mult_eq_of_multiplier w, hw_par, hm]
    rfl
  have hw_mat_aug : GeneralLinearGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k) w.mat = 1 :=
    congrArg CHTGroup.mat hw_aug
  have hw_eq : w = CHTGroup.ofGL (R := k[ε])
      (GeneralLinearGroup.oneAddEps (w.mat.val.map TrivSqZeroExt.snd)) :=
    CHTGroup.ext (GeneralLinearGroup.eq_oneAddEps_map_snd_of_map_fstHom_eq_one hw_mat_aug)
      hw_mult hw_par
  exact (inv_mul_cancel_right rD b).symm.trans (congrArg (· * b) hw_eq)

/-- Inverse $1$-cocycle in $Z^1(\Gamma, \mathrm{ad}(r_0))$ extracted from a polarized framed
lifting over `dualNumbers Λ k`. -/
@[expose] def cocycleOfPolarizedDualLift
    (r : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k)) :
    NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀) :=
  let X : Γ → Matrix n n k := fun γ ↦
    ((r.dualHom γ *
      (CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ))⁻¹).mat.val.map
      TrivSqZeroExt.snd)
  ⟨fun γ ↦ ⟨X γ⟩, fun γ₁ γ₂ ↦ PolarizedAdjointModule.ext <| by
    have h12 : r.dualHom (γ₁ * γ₂) = r.dualHom γ₁ * r.dualHom γ₂ := map_mul r.dualHom γ₁ γ₂
    rw [eq_ofGL_oneAddEps_mul_inl r₀ χ r (γ₁ * γ₂), eq_ofGL_oneAddEps_mul_inl r₀ χ r γ₁,
      eq_ofGL_oneAddEps_mul_inl r₀ χ r γ₂, ofGL_oneAddEps_mul_base_mul] at h12
    have hmat : GeneralLinearGroup.oneAddEps (X (γ₁ * γ₂)) =
        GeneralLinearGroup.oneAddEps (X γ₁ + chtAdjointAction (r₀ γ₁) (X γ₂)) := by
      simpa only [CHTGroup.ofGL_mat] using congrArg CHTGroup.mat (mul_right_cancel h12)
    exact GeneralLinearGroup.oneAddEps_injective hmat⟩

/-- **Polarized framed tangent isomorphism**: canonical $k$-linear equivalence
$Z^1(\Gamma, \mathrm{ad}(r_0)) \simeq_k t_{\mathrm{Lift}^{\mathrm{pol}}_{r_0, \chi}}$. -/
@[expose] noncomputable def polarizedFramedTangentEquiv :
    NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀) ≃ₗ[k]
      TangentSpace (polarizedFramedFunctor (Λ := Λ) r₀ χ) where
  toFun z := ⟨polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ z⟩
  invFun v := cocycleOfPolarizedDualLift (Λ := Λ) r₀ χ v.val
  map_add' z₁ z₂ := by
    apply TangentSpace.ext
    rw [TangentSpace.toDualNumbers_add]
    let F := polarizedFramedFunctor (Λ := Λ) r₀ χ
    let D := ArtinLocalAlg.dualNumbers Λ k
    let r₁ := polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ z₁
    let r₂ := polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ z₂
    let w : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      (dualNumbersPairEquiv F D).symm (r₁, r₂)
    have hw1 : PolarizedFramedLift.map (ArtinLocalAlg.dualNumbersPullbackFst Λ k) w = r₁ :=
      map_pullbackFst_dualNumbersPairEquiv_symm F D (r₁, r₂)
    have hw2 : PolarizedFramedLift.map (ArtinLocalAlg.dualNumbersPullbackSnd Λ k) w = r₂ :=
      map_pullbackSnd_dualNumbersPairEquiv_symm F D (r₁, r₂)
    change polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ (z₁ + z₂) =
      PolarizedFramedLift.map (ArtinLocalAlg.addDualNumbers Λ k) w
    refine PolarizedFramedLift.ext_mat fun γ ↦ GeneralLinearGroup.ext fun i j ↦ ?_
    let xpb : (ArtinLocalAlg.dualNumbersPullback Λ k).obj.left := (w.hom γ).mat.val i j
    have hmap1 : (((PolarizedFramedLift.map (ArtinLocalAlg.dualNumbersPullbackFst Λ k) w).hom
        γ).mat.val i j : k[ε]) = (xpb.1.1 : k[ε]) :=
      ArtinLocalAlg.dualNumbersPullbackFst_hom_left_hom_apply xpb
    have hmap2 : (((PolarizedFramedLift.map (ArtinLocalAlg.dualNumbersPullbackSnd Λ k) w).hom
        γ).mat.val i j : k[ε]) = (xpb.1.2 : k[ε]) :=
      ArtinLocalAlg.dualNumbersPullbackSnd_hom_left_hom_apply xpb
    have h1 : (xpb.1.1 : k[ε]) = ((r₁.hom γ).mat.val i j : k[ε]) :=
      hmap1.symm.trans (congrArg (fun r' : PolarizedFramedLift r₀ χ D ↦
        ((r'.hom γ).mat.val i j : k[ε])) hw1)
    have h2 : (xpb.1.2 : k[ε]) = ((r₂.hom γ).mat.val i j : k[ε]) :=
      hmap2.symm.trans (congrArg (fun r' : PolarizedFramedLift r₀ χ D ↦
        ((r'.hom γ).mat.val i j : k[ε])) hw2)
    have hadd : (((PolarizedFramedLift.map (ArtinLocalAlg.addDualNumbers Λ k) w).hom γ).mat.val
        i j : k[ε]) = ((ArtinLocalAlg.addDualNumbers Λ k).hom.left.hom xpb : k[ε]) := rfl
    change ((polarizedInfinitesimalLiftOfCocycle r₀ (z₁ + z₂) γ).mat.val i j : k[ε]) = _
    rw [hadd, ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, h1, h2]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_polarizedInfinitesimalLiftOfCocycle, fst_add, fst_inl, fst_inr, add_zero]
      exact (fst_polarizedInfinitesimalLiftOfCocycle z₁ γ i j).symm
    · rw [snd_polarizedInfinitesimalLiftOfCocycle, snd_add, snd_inl, snd_inr, zero_add]
      change (((z₁.1 γ).toMatrix + (z₂.1 γ).toMatrix) * (r₀ γ).mat.val) i j = _
      rw [Matrix.add_mul, Matrix.add_apply]
      exact congrArg₂ (· + ·) (snd_polarizedInfinitesimalLiftOfCocycle z₁ γ i j).symm
        (snd_polarizedInfinitesimalLiftOfCocycle z₂ γ i j).symm
  map_smul' c z := by
    rw [RingHom.id_apply]
    apply TangentSpace.ext
    rw [TangentSpace.smul_val]
    change polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ (c • z) =
      PolarizedFramedLift.map (ArtinLocalAlg.scaleDualNumbers Λ c)
        (polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ z)
    refine PolarizedFramedLift.ext_mat fun γ ↦ GeneralLinearGroup.ext fun i j ↦ ?_
    let xd : (ArtinLocalAlg.dualNumbers Λ k).obj.left :=
      ((polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ z).hom γ).mat.val i j
    have hsc : (((PolarizedFramedLift.map (ArtinLocalAlg.scaleDualNumbers Λ c)
        (polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ z)).hom γ).mat.val i j : k[ε]) =
        ((ArtinLocalAlg.scaleDualNumbers Λ c).hom.left.hom xd : k[ε]) := rfl
    change ((polarizedInfinitesimalLiftOfCocycle r₀ (c • z) γ).mat.val i j : k[ε]) = _
    rw [hsc, ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_polarizedInfinitesimalLiftOfCocycle, fst_add, fst_inl, fst_inr, add_zero]
      exact (fst_polarizedInfinitesimalLiftOfCocycle z γ i j).symm
    · rw [snd_polarizedInfinitesimalLiftOfCocycle, snd_add, snd_inl, snd_inr, zero_add]
      change ((c • (z.1 γ).toMatrix) * (r₀ γ).mat.val) i j = c * (xd : k[ε]).snd
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (snd_polarizedInfinitesimalLiftOfCocycle z γ i j).symm
  left_inv z := Subtype.ext <| funext fun γ ↦ PolarizedAdjointModule.ext <| by
    change (((CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) *
      CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)) *
      (CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ))⁻¹).mat.val.map
      TrivSqZeroExt.snd) = (z.1 γ).toMatrix
    rw [mul_inv_cancel_right]
    exact GeneralLinearGroup.snd_map_val_oneAddEps (z.1 γ).toMatrix
  right_inv v := by
    apply TangentSpace.ext
    let r : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k) := v.val
    change polarizedDualLiftOfCocycle (Λ := Λ) r₀ χ (cocycleOfPolarizedDualLift (Λ := Λ) r₀ χ r) = r
    exact PolarizedFramedLift.ext <| MonoidHom.ext fun γ ↦
      (eq_ofGL_oneAddEps_mul_inl r₀ χ r γ).symm

/-- Explicit dual-number formula for `polarizedFramedTangentEquiv r₀ χ z`. -/
@[simp] theorem polarizedFramedTangentEquiv_apply_hom
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) (γ : Γ) :
    (((polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z).val :
        PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k)).hom γ : CHTGroup n k[ε]) =
      CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) *
        CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ) := (rfl)

/-- Two framed tangent lifts $r_{z_1}, r_{z_2}$ are polarized strictly equivalent iff
$z_2 - z_1 \in B^1(\Gamma, \mathrm{ad}(r_0))$. -/
theorem arePolarizedStrictlyEquivalent_framedTangent_iff
    (z₁ z₂ : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :
    ArePolarizedStrictlyEquivalent
        (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z₁).val
        (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z₂).val ↔
      (z₂ - z₁ : Γ → PolarizedAdjointModule r₀) ∈
        NumberTheory.oneCoboundarySubmodule k Γ (PolarizedAdjointModule r₀) := by
  let r₁ : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k) :=
    (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z₁).val
  let r₂ : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k) :=
    (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z₂).val
  change ArePolarizedStrictlyEquivalent r₁ r₂ ↔ _
  rw [arePolarizedStrictlyEquivalent_iff, NumberTheory.mem_oneCoboundarySubmodule_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨X, hX⟩ ↦ ?_⟩
  · let uGL : GeneralLinearGroup n k[ε] := u.1
    have hu_fst : GeneralLinearGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k) uGL = 1 := by
      have h : GeneralLinearGroup.map
          ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k) uGL = 1 :=
        mem_kerAugmentationGL_iff_map.mp u.2
      rwa [dualNumbers_aug_eq_fstHom (Λ := Λ) (k := k)] at h
    set Y : Matrix n n k := uGL.val.map TrivSqZeroExt.snd
    have huY : uGL = GeneralLinearGroup.oneAddEps Y :=
      GeneralLinearGroup.eq_oneAddEps_map_snd_of_map_fstHom_eq_one hu_fst
    refine ⟨⟨-Y⟩, funext fun γ ↦ PolarizedAdjointModule.ext ?_⟩
    have hγ0 := congrArg (fun r' : PolarizedFramedLift r₀ χ _ ↦ r'.hom γ) hu
    rw [PolarizedFramedLift.smul_hom_apply] at hγ0
    have hγ : CHTGroup.ofGL (R := k[ε]) uGL *
        (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z₁.1 γ).toMatrix) *
          CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)) *
        (CHTGroup.ofGL (R := k[ε]) uGL)⁻¹ =
        CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z₂.1 γ).toMatrix) *
          CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ) := hγ0
    change chtAdjointAction (r₀ γ) (-Y) - (-Y) = (z₂.1 γ).toMatrix - (z₁.1 γ).toMatrix
    rw [huY, ofGL_oneAddEps_conj_mul_base] at hγ
    have hmat : GeneralLinearGroup.oneAddEps
        (Y + (z₁.1 γ).toMatrix + chtAdjointAction (r₀ γ) (-Y)) =
        GeneralLinearGroup.oneAddEps (z₂.1 γ).toMatrix := by
      simpa only [CHTGroup.ofGL_mat] using congrArg CHTGroup.mat (mul_right_cancel hγ)
    have heq := GeneralLinearGroup.oneAddEps_injective hmat
    rw [← heq]
    abel
  · let Y : Matrix n n k := -X.toMatrix
    let uD : GeneralLinearGroup n (ArtinLocalAlg.dualNumbers Λ k).obj.left :=
      GeneralLinearGroup.oneAddEps Y
    have huD : uD ∈ kerAugmentationGL n (ArtinLocalAlg.dualNumbers Λ k) := by
      rw [mem_kerAugmentationGL_iff_map]
      change GeneralLinearGroup.map
        ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k)
        (GeneralLinearGroup.oneAddEps Y) = 1
      rw [dualNumbers_aug_eq_fstHom (Λ := Λ) (k := k)]
      exact GeneralLinearGroup.map_fstHom_oneAddEps Y
    refine ⟨⟨uD, huD⟩, PolarizedFramedLift.ext <| MonoidHom.ext fun γ ↦ ?_⟩
    have hgoal : CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps Y) *
        (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z₁.1 γ).toMatrix) *
          CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ)) *
        (CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps Y))⁻¹ =
        CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z₂.1 γ).toMatrix) *
          CHTGroup.map (S := k[ε]) (TrivSqZeroExt.inlHom k k) (r₀ γ) := by
      rw [ofGL_oneAddEps_conj_mul_base]
      have hXγ : chtAdjointAction (r₀ γ) X.toMatrix - X.toMatrix =
          (z₂.1 γ).toMatrix - (z₁.1 γ).toMatrix :=
        congrArg (fun f : Γ → PolarizedAdjointModule r₀ ↦ (f γ).toMatrix) hX
      have hYγ : Y + (z₁.1 γ).toMatrix + chtAdjointAction (r₀ γ) (-Y) = (z₂.1 γ).toMatrix := by
        have hneg : -Y = X.toMatrix := neg_neg X.toMatrix
        have hz2 : (z₂.1 γ).toMatrix =
            chtAdjointAction (r₀ γ) X.toMatrix - X.toMatrix + (z₁.1 γ).toMatrix :=
          sub_eq_iff_eq_add.mp hXγ.symm
        rw [hneg, hz2]
        dsimp only [Y]
        abel
      rw [hYγ]
    rw [PolarizedFramedLift.smul_hom_apply]
    exact hgoal

/-- Surjectivity of the differential of `toPolarizedDeformationNatTrans` composed with
`polarizedFramedTangentEquiv`. -/
theorem surjective_toPolarizedDefTangentComp :
    Function.Surjective
      ((tangentLinearMap (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ)).comp
        (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).toLinearMap) := fun w ↦ by
  let xD : PolarizedDeformation r₀ χ (ArtinLocalAlg.dualNumbers Λ k) := w.val
  obtain ⟨r, hr⟩ := PolarizedDeformation.mk_surjective xD
  refine ⟨(polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).symm ⟨r⟩, TangentSpace.ext ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    tangentLinearMap_apply_toDualNumbers, toPolarizedDeformationNatTrans_app_apply]
  exact hr

/-- Kernel identification for the differential of `toPolarizedDeformationNatTrans` composed with
`polarizedFramedTangentEquiv`. -/
theorem ker_toPolarizedDefTangentComp :
    LinearMap.ker
        ((tangentLinearMap (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ)).comp
          (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).toLinearMap) =
      LinearMap.ker (NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀)) := by
  let φ := (tangentLinearMap (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ)).comp
    (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).toLinearMap
  ext z
  rw [LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap]
  have hzero : φ z = 0 ↔ φ 0 = φ z := by rw [map_zero, eq_comm]
  let r0lift : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k) :=
    (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ 0).val
  let rzlift : PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k) :=
    (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z).val
  let x₀ : PolarizedDeformation r₀ χ (ArtinLocalAlg.dualNumbers Λ k) := (φ 0).val
  let xz : PolarizedDeformation r₀ χ (ArtinLocalAlg.dualNumbers Λ k) := (φ z).val
  have hmk : (φ 0).val = (φ z).val ↔ ArePolarizedStrictlyEquivalent r0lift rzlift := by
    have h0 : x₀ = PolarizedDeformation.mk r0lift :=
      toPolarizedDeformationNatTrans_app_apply (Λ := Λ) r₀ χ
        (ArtinLocalAlg.dualNumbers Λ k) r0lift
    have hz : xz = PolarizedDeformation.mk rzlift :=
      toPolarizedDeformationNatTrans_app_apply (Λ := Λ) r₀ χ
        (ArtinLocalAlg.dualNumbers Λ k) rzlift
    change x₀ = xz ↔ _
    rw [h0, hz, PolarizedDeformation.mk_eq_mk_iff]
  rw [hzero, TangentSpace.ext_iff, hmk]
  exact (arePolarizedStrictlyEquivalent_framedTangent_iff (Λ := Λ) r₀ χ 0 z).trans (by simp)

/-- **Polarized deformation tangent isomorphism**: canonical $k$-linear equivalence
$H^1(\Gamma, \mathrm{ad}(r_0)) \simeq_k t_{\mathrm{Def}^{\mathrm{pol}}_{r_0, \chi}}$. -/
@[expose] noncomputable def polarizedDeformationTangentEquiv :
    NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀) ≃ₗ[k]
      TangentSpace (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  (((NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀)).quotKerEquivOfSurjective
    NumberTheory.firstCohomologyLinearMk_surjective).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_toPolarizedDefTangentComp (Λ := Λ) r₀ χ).symm)).trans
    (((tangentLinearMap (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ)).comp
      (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).toLinearMap).quotKerEquivOfSurjective
      (surjective_toPolarizedDefTangentComp (Λ := Λ) r₀ χ))

/-- Evaluation of `polarizedDeformationTangentEquiv` on a cocycle class `[z]`. -/
theorem polarizedDeformationTangentEquiv_apply_mk
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :
    polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ
        (NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀) z) =
      tangentLinearMap (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ)
        (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z) := by
  let e1 := (NumberTheory.firstCohomologyLinearMk k Γ
    (PolarizedAdjointModule r₀)).quotKerEquivOfSurjective
    NumberTheory.firstCohomologyLinearMk_surjective
  let e2 := Submodule.quotEquivOfEq _ _ (ker_toPolarizedDefTangentComp (Λ := Λ) r₀ χ).symm
  let e3 := ((tangentLinearMap (toPolarizedDeformationNatTrans (Λ := Λ) r₀ χ)).comp
    (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).toLinearMap).quotKerEquivOfSurjective
    (surjective_toPolarizedDefTangentComp (Λ := Λ) r₀ χ)
  change ((e1.symm.trans e2).trans e3) _ = _
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have hsymm : e1.symm (NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀) z) =
      Submodule.Quotient.mk z :=
    e1.injective ((e1.apply_symm_apply _).trans rfl)
  rw [hsymm]
  rfl
end WithMultiplierLift
end PolarizedTangentCohomology
end PolarizedDeformations

/-! ### 4. Purely Even Comparison, Concrete Polarized Witnesses, and `(H_4)` Sharpness -/

section PurelyEvenComparison
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
/-- Equivalence between `FramedLift ρ₀ A` and `PolarizedFramedLift (ofGL.comp ρ₀) 1 A`. -/
@[expose] def ofGLPolarizedFramedEquiv (ρ₀ : Γ →* GeneralLinearGroup n k) (A : ArtinLocalAlg Λ k) :
    FramedLift ρ₀ A ≃ PolarizedFramedLift (CHTGroup.ofGL.comp ρ₀) (1 : Γ →* Λˣ) A where
  toFun ρ :=
    { hom := CHTGroup.ofGL.comp ρ.hom
      augmentation_map γ := by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, CHTGroup.map_ofGL, ρ.augmentation_map γ]
      multiplier_map _ := by simp }
  invFun r :=
    { hom :=
        { toFun := fun γ ↦ (r.hom γ).mat
          map_one' := by
            change (r.hom 1).mat = 1
            rw [map_one]
            rfl
          map_mul' := fun γ₁ γ₂ ↦ by
            have hp : (r.hom γ₁).parity = false := r.parity_hom_apply γ₁
            change (r.hom (γ₁ * γ₂)).mat = (r.hom γ₁).mat * (r.hom γ₂).mat
            rw [map_mul, CHTGroup.mul_mat, hp]
            simp }
      augmentation_map γ := congrArg CHTGroup.mat (r.augmentation_map γ) }
  left_inv _ := FramedLift.ext rfl
  right_inv _ := PolarizedFramedLift.ext_mat fun _ ↦ rfl

/-- Natural isomorphism between `framedDeformationFunctor ρ₀` and
`polarizedFramedFunctor (CHTGroup.ofGL.comp ρ₀) 1`. -/
@[expose] def ofGLPolarizedFramedNatIso (ρ₀ : Γ →* GeneralLinearGroup n k) :
    framedDeformationFunctor (Λ := Λ) ρ₀ ≅
      polarizedFramedFunctor (Λ := Λ) (CHTGroup.ofGL.comp ρ₀) 1 :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (ofGLPolarizedFramedEquiv ρ₀ A))
    (fun {_ _} f ↦ by
      ext : 2
      funext ρ
      exact PolarizedFramedLift.ext_mat fun γ ↦ FramedLift.map_hom_apply f ρ γ)

/-- Equivalence between `Deformation ρ₀ A` and `PolarizedDeformation (ofGL.comp ρ₀) 1 A`. -/
@[expose] def ofGLPolarizedDeformationEquiv (ρ₀ : Γ →* GeneralLinearGroup n k)
    (A : ArtinLocalAlg Λ k) :
    Deformation ρ₀ A ≃ PolarizedDeformation (CHTGroup.ofGL.comp ρ₀) (1 : Γ →* Λˣ) A where
  toFun := Quotient.map (ofGLPolarizedFramedEquiv ρ₀ A) fun ρ₁ ρ₂ h ↦ by
    change strictEquivSetoid ρ₀ A ρ₁ ρ₂ at h
    rw [strictEquivSetoid_rel, areStrictlyEquivalent_iff] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨u, PolarizedFramedLift.ext_mat fun γ ↦ by
      have hγ := congrArg (fun ρ ↦ ρ.hom γ) hu
      rw [FramedLift.smul_hom_apply] at hγ
      change (CHTGroup.ofGL u.1 * CHTGroup.ofGL (ρ₁.hom γ) * (CHTGroup.ofGL u.1)⁻¹).mat =
        ρ₂.hom γ
      rw [← map_inv CHTGroup.ofGL, ← map_mul CHTGroup.ofGL, ← map_mul CHTGroup.ofGL]
      exact hγ⟩
  invFun := Quotient.map (ofGLPolarizedFramedEquiv ρ₀ A).symm fun r₁ r₂ h ↦ by
    obtain ⟨u, hu⟩ := h
    change strictEquivSetoid ρ₀ A _ _
    rw [strictEquivSetoid_rel, areStrictlyEquivalent_iff]
    exact ⟨u, FramedLift.ext <| MonoidHom.ext fun γ ↦ by
      have hγ := congrArg (fun r ↦ (r.hom γ).mat) hu
      have hp : (r₁.hom γ).parity = false := r₁.parity_hom_apply γ
      rw [PolarizedFramedLift.smul_hom_apply, ← map_inv CHTGroup.ofGL] at hγ
      simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
        hp, Bool.bne_false, Bool.false_eq_true, ↓reduceIte] at hγ
      exact hγ⟩
  left_inv x := by
    obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective x
    rw [Deformation.mk_def, Quotient.map_mk, Quotient.map_mk,
      (ofGLPolarizedFramedEquiv ρ₀ A).symm_apply_apply]
  right_inv x := by
    obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
    exact congrArg PolarizedDeformation.mk ((ofGLPolarizedFramedEquiv ρ₀ A).apply_symm_apply r)

/-- Natural isomorphism between `deformationFunctor ρ₀` and
`polarizedDeformationFunctor (CHTGroup.ofGL.comp ρ₀) 1`. -/
@[expose] def ofGLPolarizedDeformationNatIso (ρ₀ : Γ →* GeneralLinearGroup n k) :
    deformationFunctor (Λ := Λ) ρ₀ ≅
      polarizedDeformationFunctor (Λ := Λ) (CHTGroup.ofGL.comp ρ₀) 1 :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (ofGLPolarizedDeformationEquiv ρ₀ A))
    (fun {A B} f ↦ by
      ext x
      obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective x
      change ofGLPolarizedDeformationEquiv ρ₀ B (Deformation.map f (Deformation.mk ρ)) =
        PolarizedDeformation.map f (ofGLPolarizedDeformationEquiv ρ₀ A (Deformation.mk ρ))
      rw [Deformation.map_mk, Deformation.mk_def, Deformation.mk_def]
      exact congrArg PolarizedDeformation.mk
        (PolarizedFramedLift.ext_mat fun γ ↦ FramedLift.map_hom_apply f ρ γ))
end PurelyEvenComparison

section ConcreteDeformationWitnesses
/-- Concrete Schlessinger `(H_4)` producer #1: rank-one odd involution `zmodTwoJRep (Fin 1) ℚ`. -/
theorem satisfiesH4_zmodTwoJRep_rat : SatisfiesH4 (polarizedDeformationFunctor (Λ := ℚ)
    (zmodTwoJRep (Fin 1) ℚ) (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 1) ℚ))) :=
  satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _
    polarizedCentralizerTrivial_zmodTwoJRep_rat

/-- Concrete Schlessinger `(H_4)` producer #2: rank-two infinite-dihedral `dihedralPolarizedRep ℚ`.
-/
theorem satisfiesH4_dihedralPolarizedRep_rat : SatisfiesH4 (polarizedDeformationFunctor (Λ := ℚ)
    (dihedralPolarizedRep ℚ) (CHTGroup.multiplier.comp (dihedralPolarizedRep ℚ))) :=
  satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _
    polarizedCentralizerTrivial_dihedralPolarizedRep_rat

/-- Closed ground `PolarizedFramedLift` #1: residue-field lift of `zmodTwoJRep (Fin 1) ℚ`. -/
@[expose] noncomputable def zmodTwoResiduePolarizedLift :
    PolarizedFramedLift (zmodTwoJRep (Fin 1) ℚ)
      (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 1) ℚ)) (ArtinLocalAlg.residue ℚ ℚ) :=
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp
      (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 1) ℚ)) =
      CHTGroup.multiplier.comp (zmodTwoJRep (Fin 1) ℚ)) := ⟨rfl⟩
  residuePolarizedFramedLift _ _

/-- Closed ground `PolarizedFramedLift` #2: zero-cocycle lift of `zmodTwoJRep (Fin 2) ℚ`. -/
@[expose] noncomputable def zmodTwoDualZeroPolarizedLift :
    PolarizedFramedLift (zmodTwoJRep (Fin 2) ℚ)
      (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 2) ℚ)) (ArtinLocalAlg.dualNumbers ℚ ℚ) :=
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp
      (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 2) ℚ)) =
      CHTGroup.multiplier.comp (zmodTwoJRep (Fin 2) ℚ)) := ⟨rfl⟩
  (polarizedFramedTangentEquiv (Λ := ℚ) _ _ 0).val

/-- Closed ground `PolarizedFramedLift` #3: coboundary lift of `zmodTwoJRep (Fin 2) ℚ`. -/
@[expose] noncomputable def zmodTwoDualCoboundaryPolarizedLift :
    PolarizedFramedLift (zmodTwoJRep (Fin 2) ℚ)
      (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 2) ℚ)) (ArtinLocalAlg.dualNumbers ℚ ℚ) :=
  let r₀ := zmodTwoJRep (Fin 2) ℚ
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp (CHTGroup.multiplier.comp r₀) =
      CHTGroup.multiplier.comp r₀) := ⟨rfl⟩
  let X : PolarizedAdjointModule r₀ := ⟨-1⟩
  (polarizedFramedTangentEquiv (Λ := ℚ) r₀ (CHTGroup.multiplier.comp r₀)
    ⟨NumberTheory.principalOneCoboundary _ X,
      NumberTheory.isOneCocycle_principalOneCoboundary X⟩).val

/-- Closed ground `ArePolarizedStrictlyEquivalent` witness #1 on `residue ℚ ℚ`. -/
theorem arePolarizedStrictlyEquivalent_zmodTwoResidue :
    ArePolarizedStrictlyEquivalent zmodTwoResiduePolarizedLift zmodTwoResiduePolarizedLift :=
  ArePolarizedStrictlyEquivalent.refl _

/-- Closed ground `ArePolarizedStrictlyEquivalent` witness #2 on `dualNumbers ℚ ℚ`. -/
theorem arePolarizedStrictlyEquivalent_zmodTwoDualCoboundary :
    ArePolarizedStrictlyEquivalent zmodTwoDualZeroPolarizedLift
      zmodTwoDualCoboundaryPolarizedLift := by
  let r₀ := zmodTwoJRep (Fin 2) ℚ
  let χ := CHTGroup.multiplier.comp r₀
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp χ =
      CHTGroup.multiplier.comp r₀) := ⟨rfl⟩
  let X : PolarizedAdjointModule r₀ := ⟨-1⟩
  let z : NumberTheory.oneCocycleSubmodule ℚ (Multiplicative (ZMod 2))
      (PolarizedAdjointModule r₀) :=
    ⟨NumberTheory.principalOneCoboundary _ X, NumberTheory.isOneCocycle_principalOneCoboundary X⟩
  refine (arePolarizedStrictlyEquivalent_framedTangent_iff (Λ := ℚ) r₀ χ 0 z).mpr ?_
  rw [Submodule.coe_zero, sub_zero, NumberTheory.mem_oneCoboundarySubmodule_iff]
  exact ⟨X, rfl⟩

/-- Concrete nontrivial positive witness over `dualNumbers ℚ ℚ`: two distinct polarized framed
liftings of `zmodTwoJRep (Fin 2) ℚ` that are polarized strictly equivalent. -/
theorem exists_arePolarizedStrictlyEquivalent_and_ne :
    ∃ r₁ r₂ : PolarizedFramedLift (zmodTwoJRep (Fin 2) ℚ)
        (CHTGroup.multiplier.comp (zmodTwoJRep (Fin 2) ℚ)) (ArtinLocalAlg.dualNumbers ℚ ℚ),
      ArePolarizedStrictlyEquivalent r₁ r₂ ∧ r₁ ≠ r₂ := by
  let r₀ := zmodTwoJRep (Fin 2) ℚ
  let χ := CHTGroup.multiplier.comp r₀
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp χ =
      CHTGroup.multiplier.comp r₀) := ⟨rfl⟩
  let X : PolarizedAdjointModule r₀ := ⟨-1⟩
  let z : NumberTheory.oneCocycleSubmodule ℚ (Multiplicative (ZMod 2))
      (PolarizedAdjointModule r₀) :=
    ⟨NumberTheory.principalOneCoboundary _ X, NumberTheory.isOneCocycle_principalOneCoboundary X⟩
  refine ⟨zmodTwoDualZeroPolarizedLift, zmodTwoDualCoboundaryPolarizedLift,
    arePolarizedStrictlyEquivalent_zmodTwoDualCoboundary, fun heq ↦ ?_⟩
  have hz0 : (0 : NumberTheory.oneCocycleSubmodule ℚ (Multiplicative (ZMod 2))
      (PolarizedAdjointModule r₀)) = z :=
    (polarizedFramedTangentEquiv (Λ := ℚ) r₀ χ).injective (TangentSpace.ext heq)
  let γ₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h00 := congrArg
    (fun w : NumberTheory.oneCocycleSubmodule ℚ (Multiplicative (ZMod 2))
      (PolarizedAdjointModule r₀) ↦ (w.1 γ₀).toMatrix 0 0) hz0
  have hact : (γ₀ • X).toMatrix = 1 := by
    rw [PolarizedAdjointModule.smul_toMatrix]
    have hr₀ : r₀ γ₀ = CHTGroup.jElem (Fin 2) ℚ := zmodTwoJRep_ofAdd_one (Fin 2) ℚ
    change chtAdjointAction (r₀ γ₀) (-1) = 1
    rw [hr₀, chtAdjointAction_of_parity_true rfl, CHTGroup.jElem_mat, inv_one,
      GeneralLinearGroup.coe_one, Matrix.transpose_neg, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, neg_neg]
  change (0 : ℚ) = (NumberTheory.principalOneCoboundary _ X γ₀).toMatrix 0 0 at h00
  rw [NumberTheory.principalOneCoboundary_apply, PolarizedAdjointModule.toMatrix_sub, hact] at h00
  change (0 : ℚ) = ((1 : Matrix (Fin 2) (Fin 2) ℚ) - (-1)) 0 0 at h00
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  have h2 : (2 : ℚ) = 0 := by linear_combination -h00
  exact two_ne_zero h2

/-- Concrete negative witness over `dualNumbers ℚ ℚ`: two polarized framed liftings of
`1 : Multiplicative ℤ →* CHTGroup (Fin 1) ℚ` that are not polarized strictly equivalent. -/
theorem exists_not_arePolarizedStrictlyEquivalent :
    ∃ r₁ r₂ : PolarizedFramedLift (1 : Multiplicative ℤ →* CHTGroup (Fin 1) ℚ)
        (1 : Multiplicative ℤ →* ℚˣ) (ArtinLocalAlg.dualNumbers ℚ ℚ),
      ¬ ArePolarizedStrictlyEquivalent r₁ r₂ := by
  let r₀ : Multiplicative ℤ →* CHTGroup (Fin 1) ℚ := 1
  let χ : Multiplicative ℤ →* ℚˣ := 1
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp χ =
      CHTGroup.multiplier.comp r₀) := ⟨MonoidHom.ext fun _ ↦ rfl⟩
  let z : NumberTheory.oneCocycleSubmodule ℚ (Multiplicative ℤ) (PolarizedAdjointModule r₀) :=
    ⟨fun γ ↦ ⟨((Multiplicative.toAdd γ : ℤ) : ℚ) • 1⟩,
      fun γ₁ γ₂ ↦ PolarizedAdjointModule.ext <| by
        change ((Multiplicative.toAdd (γ₁ * γ₂) : ℤ) : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) =
          ((Multiplicative.toAdd γ₁ : ℤ) : ℚ) • 1 +
            chtAdjointAction (r₀ γ₁) (((Multiplicative.toAdd γ₂ : ℤ) : ℚ) • 1)
        have hr : r₀ γ₁ = 1 := rfl
        rw [hr, chtAdjointAction_of_parity_false rfl, CHTGroup.one_mat, inv_one,
          GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one, toAdd_mul, Int.cast_add,
          add_smul]⟩
  refine ⟨(polarizedFramedTangentEquiv (Λ := ℚ) r₀ χ 0).val,
    (polarizedFramedTangentEquiv (Λ := ℚ) r₀ χ z).val, fun heq ↦ ?_⟩
  have hcob := (arePolarizedStrictlyEquivalent_framedTangent_iff (Λ := ℚ) r₀ χ 0 z).mp heq
  rw [Submodule.coe_zero, sub_zero, NumberTheory.mem_oneCoboundarySubmodule_iff] at hcob
  obtain ⟨X, hX⟩ := hcob
  have h1 := congrArg (fun f : Multiplicative ℤ → PolarizedAdjointModule r₀ ↦
      (f (Multiplicative.ofAdd 1)).toMatrix 0 0) hX
  have hact : (Multiplicative.ofAdd (1 : ℤ) • X).toMatrix = X.toMatrix := by
    rw [PolarizedAdjointModule.smul_toMatrix]
    have hr : r₀ (Multiplicative.ofAdd 1) = 1 := rfl
    rw [hr, chtAdjointAction_of_parity_false rfl, CHTGroup.one_mat, inv_one,
      GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
  simp only [NumberTheory.principalOneCoboundary_apply, PolarizedAdjointModule.toMatrix_sub,
    hact, sub_self, Matrix.zero_apply] at h1
  have hz1 : (z.1 (Multiplicative.ofAdd 1)).toMatrix 0 0 = 1 := by
    change (((1 : ℤ) : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) 0 0 = 1
    simp
  rw [hz1] at h1
  exact one_ne_zero h1.symm

/-- **Sharpness of centralizer control for `(H_4)`**: over every field `k`, the polarized
deformation functor of the trivial rank-two representation `1 : Multiplicative ℤ →* CHTGroup
(Fin 2) k` with trivial multiplier `1` fails Schlessinger's Condition `(H_4)`. -/
theorem not_satisfiesH4_polarizedDeformationFunctor_multiplicative_int (k : Type*) [Field k] :
    ¬ SatisfiesH4
      (polarizedDeformationFunctor (Λ := k)
        (1 : Multiplicative ℤ →* CHTGroup (Fin 2) k) 1) := by
  intro hpol
  apply not_satisfiesH4_deformationFunctor_trivial k
  have hcomp : CHTGroup.ofGL.comp (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k) = 1 :=
    MonoidHom.ext fun _ ↦ rfl
  let iso := ofGLPolarizedDeformationNatIso (Λ := k)
    (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k)
  have hpol' : SatisfiesH4
      (polarizedDeformationFunctor (Λ := k)
        (CHTGroup.ofGL.comp (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k)) 1) :=
    hcomp ▸ hpol
  refine ⟨fun {A' A} f hf ↦ ⟨fun w₁ w₂ hw ↦ ?_,
    HasSurjectivePullbackLifting.surjective_pullbackComparison f f hf.surjective⟩⟩
  have hbij_pol := hpol'.bijective_self_smallExtension f hf
  have hnat := pullbackComparison_naturality iso.hom f f hf.surjective
  have hiso_pb : Function.Bijective (iso.hom.app (ArtinLocalAlg.pullback f f hf.surjective)) :=
    ConcreteCategory.bijective_of_isIso (iso.hom.app _)
  have hpol_eq : pullbackComparison _ f f hf.surjective (iso.hom.app _ w₁) =
      pullbackComparison _ f f hf.surjective (iso.hom.app _ w₂) := by
    apply Subtype.ext
    rw [hnat w₁, hnat w₂, hw]
  exact hiso_pb.1 (hbij_pol.1 hpol_eq)
end ConcreteDeformationWitnesses
end PaperLib.GaloisDeformation
