module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbProjSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# The Morphism from `Hilb^{m+1}(ℙ^N_R)` to `Gr(m + 1, H^0(ℙ^N_R, O(m + 1)))`

This module constructs the canonical `Spec R`-morphism
`hilbProjToGrass R N m : (hilbPointsRepProj R N (m + 1)).scheme ⟶
  Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1)`
by gluing the chart morphisms `hilbProjChartToGrass` over the open cover `hilbProjCoprimeOpenCover`
of `(hilbPointsRepProj R N (m + 1)).scheme` indexed by coprime-degree homogeneous pairs `(F₁, F₂)`
of degrees `(D, D + 1)`.

## Main declarations

- `TauCeti.AlgebraicGeometry.hilbProjGrassPoint`: Grassmannian point associated to an affine
  length-`(m + 1)` Hilbert point on `Away (ProjHomog R N) (F₁ * F₂)`.
- `TauCeti.AlgebraicGeometry.hilbProjChartToGrass`: chart morphism from the affine Hilbert scheme
  on `D_+(F₁ * F₂)` to `Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1)`.
- `TauCeti.AlgebraicGeometry.hilbProjChartι`: canonical open immersion of the affine Hilbert
  scheme on `D_+(F)` into `(hilbPointsRepProj R N n).scheme`.
- `TauCeti.AlgebraicGeometry.hilbProjGrassPoint_overlap_eq`: overlap compatibility of
  `hilbProjGrassPoint` across two coprime-degree charts.
- `TauCeti.AlgebraicGeometry.hilbProjCoprimeOpenCover`: open cover of
  `(hilbPointsRepProj R N (m + 1)).scheme` by coprime-degree affine Hilbert charts.
- `TauCeti.AlgebraicGeometry.hilbProjToGrass`: global `Spec R`-morphism from
  `(hilbPointsRepProj R N (m + 1)).scheme` to the Grassmannian scheme.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Point-Level Grassmannian Map and Naturality -/

section PointMap

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Given a coprime-degree homogeneous pair `(F₁, F₂)` of degrees `(D, D + 1)` and a length-`(m+1)`
affine Hilbert point `Nsub` on `Away (ProjHomog R N) (F₁ * F₂)` over `A`, the induced Grassmannian
point in `G(m + 1, A ⊗[R] ProjHomog R N (m + 1); A)` is the kernel of the surjective twisted
section map `A ⊗[R] ProjHomog R N (m + 1) → (A ⊗[R] Away (ProjHomog R N) (F₁ * F₂)) ⧸ Nsub`. -/
noncomputable def hilbProjGrassPoint {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) :
    G(m + 1, A ⊗[R] ProjHomog R N (m + 1); A) :=
  have _ : Module.Finite A ((A ⊗[R] Away (ProjHomog R N) (F₁ * F₂)) ⧸ Nsub.toSubmodule) :=
    Nsub.finite_quotient
  have _ : Module.Projective A ((A ⊗[R] Away (ProjHomog R N) (F₁ * F₂)) ⧸ Nsub.toSubmodule) :=
    Nsub.projective_quotient
  Module.Grassmannian.ofSurjective
    (Nsub.toSubmodule.mkQ ∘ₗ LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂))
    (surjective_projSectionMap_quotient hF₁ hF₂ Nsub hN)
    Nsub.rankAtStalk_eq

/-- Membership characterization of `(hilbProjGrassPoint hF₁ hF₂ Nsub hN).toSubmodule` as the
preimage of `Nsub.toSubmodule` under the base-changed twisted section map. -/
theorem mem_toSubmodule_hilbProjGrassPoint_iff {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) (z : A ⊗[R] ProjHomog R N (m + 1)) :
    z ∈ (hilbProjGrassPoint hF₁ hF₂ Nsub hN).toSubmodule ↔
      LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂) z ∈ Nsub.toSubmodule := by
  rw [hilbProjGrassPoint, Module.Grassmannian.toSubmodule_ofSurjective, LinearMap.mem_ker,
    LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Membership characterization of `(hilbProjGrassPoint hF₁ hF₂ Nsub hN).toSubmodule` as the
preimage of the ideal `Nsub.hilbIdeal hN` under the base-changed twisted section map. -/
theorem mem_toSubmodule_hilbProjGrassPoint_iff_hilbIdeal {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) (z : A ⊗[R] ProjHomog R N (m + 1)) :
    z ∈ (hilbProjGrassPoint hF₁ hF₂ Nsub hN).toSubmodule ↔
      LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂) z ∈ Nsub.hilbIdeal hN := by
  rw [mem_toSubmodule_hilbProjGrassPoint_iff]
  rfl

private theorem grassmannian_eq_of_toSubmodule_le {C : Type*} [CommRing C] {P : Type*}
    [AddCommGroup P] [Module C P] {k : ℕ} {N₁ N₂ : G(k, P; C)}
    (hle : N₁.toSubmodule ≤ N₂.toSubmodule) : N₁ = N₂ := by
  ext1
  have _ : Module.Finite C (P ⧸ N₁.toSubmodule) := N₁.finite_quotient
  have _ : Module.Projective C (P ⧸ N₁.toSubmodule) := N₁.projective_quotient
  have _ : Module.Finite C (P ⧸ N₂.toSubmodule) := N₂.finite_quotient
  have _ : Module.Projective C (P ⧸ N₂.toSubmodule) := N₂.projective_quotient
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq (Submodule.factor_surjective hle)
    fun q _ ↦ by rw [N₁.rankAtStalk_eq, N₂.rankAtStalk_eq]
  refine le_antisymm hle fun z hz ↦ (Submodule.Quotient.mk_eq_zero _).mp <| hbij.injective ?_
  exact ((Submodule.Quotient.mk_eq_zero _).mpr hz).trans (map_zero _).symm

/-- Naturality of `hilbProjGrassPoint` under scalar extension `f : A →ₐ[R] B`. -/
theorem map_hilbProjGrassPoint {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (f : A →ₐ[R] B) (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) :
    Module.Grassmannian.map f (hilbProjGrassPoint hF₁ hF₂ Nsub hN) =
      hilbProjGrassPoint hF₁ hF₂ (Module.Grassmannian.map f Nsub)
        (Module.Grassmannian.hilbIdealLocus_map_eq_bot hN f) := by
  refine grassmannian_eq_of_toSubmodule_le ?_
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  rw [← hf, Module.Grassmannian.map_toAlgHom_toSubmodule, Module.Grassmannian.ker_baseChangeMkQ,
    Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_toSubmodule_hilbProjGrassPoint_iff]
  have hcomm : ∀ w : A ⊗[R] ProjHomog R N (m + 1),
      LinearMap.baseChange B (projSectionMap R N (m + 1) hF₁ hF₂)
        ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor _ w) =
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor _
        (LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂) w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a P => simp [LinearMap.baseChange_tmul]
  rw [hcomm z, Module.Grassmannian.map_toAlgHom_toSubmodule, Module.Grassmannian.ker_baseChangeMkQ]
  exact Submodule.subset_span
    ⟨_, (mem_toSubmodule_hilbProjGrassPoint_iff hF₁ hF₂ Nsub hN z).mp hz, rfl⟩

end PointMap

/-! ### 2. Chart Morphism `hilbScheme R (Away 𝒜 (F₁ * F₂)) (m + 1) ⟶ Grassmannian` -/

section ChartMorphism

private noncomputable def hilbProjSpecToGrass {R A : Type u} [CommRing R] [CommRing A]
    {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    Spec (.of A) ⟶ Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1) :=
  let _ : Algebra R A :=
    (Spec.preimage (h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1))).hom.toAlgebra
  have hh : h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    (Spec.map_preimage _).symm
  let Nsub := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm ⟨h, hh⟩
  Module.Grassmannian.toSchemeHom (hilbProjGrassPoint hF₁ hF₂ Nsub.1 Nsub.2)

private lemma hilbProjSpecToGrass_eq_of_alg_eq {R A : Type u} [CommRing R] [CommRing A]
    (inst₁ inst₂ : Algebra R A) (hinst : inst₁ = inst₂)
    {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1))
    (hh₁ : h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (@algebraMap R A _ _ inst₁)))
    (hh₂ : h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (@algebraMap R A _ _ inst₂))) :
    @Module.Grassmannian.toSchemeHom R _ (ProjHomog R N (m + 1)) _ _ (m + 1) A _ inst₁
        (@hilbProjGrassPoint R A _ _ inst₁ N m D F₁ F₂ hF₁ hF₂
          ((@Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ _ _ _ (m + 1) A _ inst₁).symm
            ⟨h, hh₁⟩).1
          ((@Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ _ _ _ (m + 1) A _ inst₁).symm
            ⟨h, hh₁⟩).2) =
      @Module.Grassmannian.toSchemeHom R _ (ProjHomog R N (m + 1)) _ _ (m + 1) A _ inst₂
        (@hilbProjGrassPoint R A _ _ inst₂ N m D F₁ F₂ hF₁ hF₂
          ((@Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ _ _ _ (m + 1) A _ inst₂).symm
            ⟨h, hh₂⟩).1
          ((@Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ _ _ _ (m + 1) A _ inst₂).symm
            ⟨h, hh₂⟩).2) := by
  subst hinst
  rfl

private lemma hilbProjSpecToGrass_eq_toSchemeHom {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1))
    (hh : h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    hilbProjSpecToGrass hF₁ hF₂ h =
      Module.Grassmannian.toSchemeHom (hilbProjGrassPoint hF₁ hF₂
        ((Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm ⟨h, hh⟩).1
        ((Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm ⟨h, hh⟩).2) := by
  have hmap : Spec.preimage (h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1)) =
      CommRingCat.ofHom (algebraMap R A) :=
    Spec.map_injective ((Spec.map_preimage _).trans hh)
  have hinst : (Spec.preimage (h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1))).hom.toAlgebra =
      ‹Algebra R A› := by
    apply Algebra.algebra_ext
    intro r
    exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of A ↦ g.hom r) hmap
  exact hilbProjSpecToGrass_eq_of_alg_eq _ _ hinst hF₁ hF₂ h (Spec.map_preimage _).symm hh

private lemma hilbProjSpecToGrass_toSpec {R A : Type u} [CommRing R] [CommRing A] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    hilbProjSpecToGrass hF₁ hF₂ h ≫
        Module.Grassmannian.toSpec R (ProjHomog R N (m + 1)) (m + 1) =
      h ≫ Module.Grassmannian.hilbToSpec R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1) := by
  let _ : Algebra R A :=
    (Spec.preimage (h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1))).hom.toAlgebra
  have hh : h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := (Spec.map_preimage _).symm
  rw [hilbProjSpecToGrass_eq_toSchemeHom hF₁ hF₂ h hh, Module.Grassmannian.toSchemeHom_toSpec,
    ← hh]

private lemma specMap_comp_hilbProjSpecToGrass {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (φ : A →+* B)
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    Spec.map (CommRingCat.ofHom φ) ≫ hilbProjSpecToGrass hF₁ hF₂ h =
      hilbProjSpecToGrass hF₁ hF₂ (Spec.map (CommRingCat.ofHom φ) ≫ h) := by
  let _ : Algebra R A :=
    (Spec.preimage (h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1))).hom.toAlgebra
  let _ : Algebra R B :=
    (Spec.preimage ((Spec.map (CommRingCat.ofHom φ) ≫ h) ≫
      Module.Grassmannian.hilbToSpec R _ (m + 1))).hom.toAlgebra
  have hhA : h ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := (Spec.map_preimage _).symm
  have hhB : (Spec.map (CommRingCat.ofHom φ) ≫ h) ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := (Spec.map_preimage _).symm
  have hcomm : CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom (algebraMap R B) :=
    Spec.map_injective (by rw [Spec.map_comp, ← hhA, ← Category.assoc, hhB])
  let f : A →ₐ[R] B :=
    AlgHom.mk φ fun r ↦ congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of B ↦ g.hom r) hcomm
  let Nsub := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm ⟨h, hhA⟩
  let Nsub' := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) B).symm
    ⟨Spec.map (CommRingCat.ofHom φ) ≫ h, hhB⟩
  have hNmap : Nsub' = ⟨Module.Grassmannian.map f Nsub.1,
      Module.Grassmannian.hilbIdealLocus_map_eq_bot Nsub.2 f⟩ := by
    apply (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) B).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, Module.Grassmannian.schemeHilbIdealLocusHomEquiv_map]
    change Spec.map (CommRingCat.ofHom φ) ≫ h =
      Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A Nsub).1
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hilbProjSpecToGrass_eq_toSchemeHom hF₁ hF₂ h hhA,
    hilbProjSpecToGrass_eq_toSchemeHom hF₁ hF₂ (Spec.map (CommRingCat.ofHom φ) ≫ h) hhB]
  change Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
      Module.Grassmannian.toSchemeHom (hilbProjGrassPoint hF₁ hF₂ Nsub.1 Nsub.2) =
    Module.Grassmannian.toSchemeHom (hilbProjGrassPoint hF₁ hF₂ Nsub'.1 Nsub'.2)
  rw [← Module.Grassmannian.toSchemeHom_map, map_hilbProjGrassPoint, hNmap]

private noncomputable def hilbProjAffineToGrass {R : Type u} [CommRing R] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    {C : Scheme.{u}} [IsAffine C]
    (h : C ⟶ Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    C ⟶ Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1) :=
  C.isoSpec.hom ≫ hilbProjSpecToGrass hF₁ hF₂ (C.isoSpec.inv ≫ h)

private lemma hilbProjAffineToGrass_toSpec {R : Type u} [CommRing R] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    {C : Scheme.{u}} [IsAffine C]
    (h : C ⟶ Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    hilbProjAffineToGrass hF₁ hF₂ h ≫
        Module.Grassmannian.toSpec R (ProjHomog R N (m + 1)) (m + 1) =
      h ≫ Module.Grassmannian.hilbToSpec R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1) := by
  rw [hilbProjAffineToGrass, Category.assoc, hilbProjSpecToGrass_toSpec, ← Category.assoc,
    Iso.hom_inv_id_assoc]

private lemma comp_hilbProjAffineToGrass {R : Type u} [CommRing R] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    {C₁ C₂ : Scheme.{u}} [IsAffine C₁] [IsAffine C₂] (g : C₁ ⟶ C₂)
    (h : C₂ ⟶ Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    g ≫ hilbProjAffineToGrass hF₁ hF₂ h = hilbProjAffineToGrass hF₁ hF₂ (g ≫ h) := by
  let φ : Γ(C₂, ⊤) →+* Γ(C₁, ⊤) :=
    (Spec.preimage (C₁.isoSpec.inv ≫ g ≫ C₂.isoSpec.hom)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = C₁.isoSpec.inv ≫ g ≫ C₂.isoSpec.hom :=
    Spec.map_preimage _
  have h1 : g ≫ C₂.isoSpec.hom = C₁.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [hφ, Iso.hom_inv_id_assoc]
  have h2 : Spec.map (CommRingCat.ofHom φ) ≫ C₂.isoSpec.inv ≫ h = C₁.isoSpec.inv ≫ g ≫ h := by
    rw [hφ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  dsimp only [hilbProjAffineToGrass]
  rw [← Category.assoc, h1, Category.assoc, specMap_comp_hilbProjSpecToGrass, h2]

private lemma hilbProjAffineToGrass_spec {R A : Type u} [CommRing R] [CommRing A] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    hilbProjAffineToGrass hF₁ hF₂ h = hilbProjSpecToGrass hF₁ hF₂ h := by
  let φ : Γ(Spec (.of A), ⊤) →+* A := (Spec.preimage (Spec (.of A)).isoSpec.hom).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = (Spec (.of A)).isoSpec.hom := Spec.map_preimage _
  dsimp only [hilbProjAffineToGrass]
  rw [← hφ, specMap_comp_hilbProjSpecToGrass, hφ, Iso.hom_inv_id_assoc]

/-- The chart morphism
`hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1) ⟶
  Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1)`
glued across the affine open cover of the affine Hilbert scheme. -/
noncomputable def hilbProjChartToGrass (R : Type u) [CommRing R] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1) ⟶
      Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1) :=
  let H := Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)
  H.affineCover.glueMorphisms
    (fun i ↦ hilbProjAffineToGrass hF₁ hF₂ (H.affineCover.f i))
    (fun i j ↦
      let f₁ := H.affineCover.f i
      let f₂ := H.affineCover.f j
      (pullback f₁ f₂).affineCover.hom_ext _ _ fun l ↦ by
        change (pullback f₁ f₂).affineCover.f l ≫ pullback.fst f₁ f₂ ≫
            hilbProjAffineToGrass hF₁ hF₂ f₁ =
          (pullback f₁ f₂).affineCover.f l ≫ pullback.snd f₁ f₂ ≫
            hilbProjAffineToGrass hF₁ hF₂ f₂
        rw [← Category.assoc, ← Category.assoc, comp_hilbProjAffineToGrass,
          comp_hilbProjAffineToGrass, Category.assoc, Category.assoc, pullback.condition])

private lemma comp_hilbProjChartToGrass {R A : Type u} [CommRing R] [CommRing A] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)) :
    h ≫ hilbProjChartToGrass R hF₁ hF₂ = hilbProjSpecToGrass hF₁ hF₂ h := by
  rw [← hilbProjAffineToGrass_spec]
  let H := Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)
  refine Scheme.Cover.hom_ext (H.affineCover.pullback₂ h) _ _ fun i ↦ ?_
  let i' : H.affineCover.I₀ := i
  refine (pullback (H.affineCover.f i') h).affineCover.hom_ext _ _ fun l ↦ ?_
  let c := (pullback (H.affineCover.f i') h).affineCover.f l
  change c ≫ pullback.snd (H.affineCover.f i') h ≫ h ≫ hilbProjChartToGrass R hF₁ hF₂ =
    c ≫ pullback.snd (H.affineCover.f i') h ≫ hilbProjAffineToGrass hF₁ hF₂ h
  have hrhs : c ≫ pullback.snd (H.affineCover.f i') h ≫ hilbProjAffineToGrass hF₁ hF₂ h =
      hilbProjAffineToGrass hF₁ hF₂ ((c ≫ pullback.snd (H.affineCover.f i') h) ≫ h) := by
    rw [← Category.assoc, comp_hilbProjAffineToGrass]
  have hlhs : c ≫ pullback.snd (H.affineCover.f i') h ≫ h ≫ hilbProjChartToGrass R hF₁ hF₂ =
      hilbProjAffineToGrass hF₁ hF₂ ((c ≫ pullback.fst (H.affineCover.f i') h) ≫
        H.affineCover.f i') := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc c, ← pullback.condition,
      ← Category.assoc, Category.assoc _ (H.affineCover.f i'),
      hilbProjChartToGrass, H.affineCover.ι_glueMorphisms, comp_hilbProjAffineToGrass]
  rw [hlhs, hrhs, Category.assoc, Category.assoc, pullback.condition]

/-- Evaluating `hilbProjChartToGrass` on an affine `Spec A`-point `⟨Nsub, hN⟩` recovers the
Grassmannian morphism `toSchemeHom (hilbProjGrassPoint hF₁ hF₂ Nsub hN)`. -/
@[reassoc (attr := simp)]
theorem schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) :
    (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A ⟨Nsub, hN⟩).1 ≫
        hilbProjChartToGrass R hF₁ hF₂ =
      Module.Grassmannian.toSchemeHom (hilbProjGrassPoint hF₁ hF₂ Nsub hN) := by
  let h := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A ⟨Nsub, hN⟩
  rw [comp_hilbProjChartToGrass, hilbProjSpecToGrass_eq_toSchemeHom hF₁ hF₂ h.1 h.2]
  have hsym : (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm h =
      ⟨Nsub, hN⟩ := Equiv.symm_apply_apply _ _
  rw [hsym]

/-- The chart morphism `hilbProjChartToGrass R hF₁ hF₂` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem hilbProjChartToGrass_toSpec (R : Type u) [CommRing R] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    hilbProjChartToGrass R hF₁ hF₂ ≫
        Module.Grassmannian.toSpec R (ProjHomog R N (m + 1)) (m + 1) =
      Module.Grassmannian.hilbToSpec R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1) := by
  let H := Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (F₁ * F₂)) (m + 1)
  refine H.affineCover.hom_ext _ _ fun i ↦ ?_
  rw [hilbProjChartToGrass, ← Category.assoc, H.affineCover.ι_glueMorphisms,
    hilbProjAffineToGrass_toSpec]

end ChartMorphism

/-! ### 3. Open Chart Embeddings into `(hilbPointsRepProj R N n).scheme` -/

section ChartEmbedding

/-- Canonical pullback isomorphism identifying `T ×_{Spec R} D_+(F)` with
`T ×_{Spec R} Spec (Away (ProjHomog R N) F)` using `Proj.awayι_toSpecCoeff`. -/
noncomputable def pullbackAwayCoeffIso (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d)
    (T : Over (Spec (.of R))) :
    pullback T.hom (Proj.awayι (ProjHomog R N) F hF hd ≫ Proj.toSpecCoeff (ProjHomog R N)) ≅
      pullback T.hom (Spec.map (CommRingCat.ofHom (algebraMap R (Away (ProjHomog R N) F)))) :=
  pullback.congrHom rfl (Proj.awayι_toSpecCoeff (ProjHomog R N) hF hd)

private lemma pullback_congrHom_nat {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} (hf : f₂ = f₁)
    {T₁ T₂ : Over S} (φ : T₁ ⟶ T₂) :
    ((Over.pullback f₂).map φ).left ≫ (pullback.congrHom (rfl : T₂.hom = T₂.hom) hf).hom =
      (pullback.congrHom (rfl : T₁.hom = T₁.hom) hf).hom ≫ ((Over.pullback f₁).map φ).left := by
  refine pullback.hom_ext ?_ ?_ <;> simp

private lemma isFiniteFlatLengthN_comap_congrHom {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} {n : ℕ}
    (hf : f₂ = f₁) {T : Over S} (I : (pullback T.hom f₁).IdealSheafData)
    (hI : IsFiniteFlatLengthN f₁ n I) :
    IsFiniteFlatLengthN f₂ n (I.comap (pullback.congrHom (rfl : T.hom = T.hom) hf).hom) := by
  subst hf
  have hid : (pullback.congrHom (rfl : T.hom = T.hom) (rfl : f₂ = f₂)).hom = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_ <;> simp
  rw [hid, Scheme.IdealSheafData.comap_id]
  exact hI

private lemma isFiniteFlatLengthN_comap_congrHom_inv {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} {n : ℕ}
    (hf : f₂ = f₁) {T : Over S} (J : (pullback T.hom f₂).IdealSheafData)
    (hJ : IsFiniteFlatLengthN f₂ n J) :
    IsFiniteFlatLengthN f₁ n (J.comap (pullback.congrHom (rfl : T.hom = T.hom) hf).inv) := by
  subst hf
  have hid : (pullback.congrHom (rfl : T.hom = T.hom) (rfl : f₂ = f₂)).inv = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_ <;> simp
  rw [hid, Scheme.IdealSheafData.comap_id]
  exact hJ

/-- Canonical `Over S` isomorphism between representing schemes of equal morphisms `f₂ = f₁`. -/
private noncomputable def hilbRepEqIso {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} {n : ℕ} (hf : f₂ = f₁)
    (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    Over.mk R₁.toBase ≅ Over.mk R₂.toBase :=
  let fwd : Over.mk R₁.toBase ⟶ Over.mk R₂.toBase :=
    R₂.classify (T := Over.mk R₁.toBase)
      (R₁.univIdeal.comap (pullback.congrHom (rfl : (Over.mk R₁.toBase).hom = R₁.toBase) hf).hom)
      (isFiniteFlatLengthN_comap_congrHom hf (T := Over.mk R₁.toBase) R₁.univIdeal R₁.univ_valid)
  let bwd : Over.mk R₂.toBase ⟶ Over.mk R₁.toBase :=
    R₁.classify (T := Over.mk R₂.toBase)
      (R₂.univIdeal.comap (pullback.congrHom (rfl : (Over.mk R₂.toBase).hom = R₂.toBase) hf).inv)
      (isFiniteFlatLengthN_comap_congrHom_inv hf (T := Over.mk R₂.toBase)
        R₂.univIdeal R₂.univ_valid)
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    refine R₁.hom_ext ?_
    have hcomp : ((Over.pullback f₁).map (fwd ≫ bwd)).left =
        ((Over.pullback f₁).map fwd).left ≫ ((Over.pullback f₁).map bwd).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hnat_inv :
        ((Over.pullback f₁).map fwd).left ≫
          (pullback.congrHom (rfl : R₂.toBase = R₂.toBase) hf).inv =
        (pullback.congrHom (rfl : R₁.toBase = R₁.toBase) hf).inv ≫
          ((Over.pullback f₂).map fwd).left := by
      rw [Iso.comp_inv_eq, Category.assoc, pullback_congrHom_nat hf fwd, Iso.inv_hom_id_assoc]
    rw [hcomp, Scheme.IdealSheafData.comap_comp, R₁.comap_classify,
      ← Scheme.IdealSheafData.comap_comp, hnat_inv, Scheme.IdealSheafData.comap_comp,
      R₂.comap_classify, ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id, CategoryTheory.Functor.map_id, Over.id_left,
      Scheme.IdealSheafData.comap_id]
  have hbf : bwd ≫ fwd = 𝟙 _ := by
    refine R₂.hom_ext ?_
    have hcomp : ((Over.pullback f₂).map (bwd ≫ fwd)).left =
        ((Over.pullback f₂).map bwd).left ≫ ((Over.pullback f₂).map fwd).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [hcomp, Scheme.IdealSheafData.comap_comp, R₂.comap_classify,
      ← Scheme.IdealSheafData.comap_comp, pullback_congrHom_nat hf bwd,
      Scheme.IdealSheafData.comap_comp, R₁.comap_classify,
      ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id,
      CategoryTheory.Functor.map_id, Over.id_left, Scheme.IdealSheafData.comap_id]
  ⟨fwd, bwd, hfb, hbf⟩

private lemma comap_hilbRepEqIso_univIdeal {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} {n : ℕ}
    (hf : f₂ = f₁) (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    R₂.univIdeal.comap ((Over.pullback f₂).map (hilbRepEqIso hf R₁ R₂).hom).left =
      R₁.univIdeal.comap (pullback.congrHom (rfl : R₁.toBase = R₁.toBase) hf).hom :=
  R₂.comap_classify _ _

/-- Canonical `Over (Spec R)` isomorphism identifying `hilbScheme R (Away (ProjHomog R N) F) n`
with the open subscheme `hilbPointsRepOpen (hilbPointsRepProj R N n) (Proj.awayι ... F)`. -/
noncomputable def hilbProjChartIso (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) (n : ℕ) :
    Over.mk (Module.Grassmannian.hilbToSpec R (Away (ProjHomog R N) F) n) ≅
      Over.mk (hilbPointsRepOpen (hilbPointsRepProj R N n)
        (Proj.awayι (ProjHomog R N) F hF hd)).toBase :=
  (hilbPointsRepAffineIso R (Away (ProjHomog R N) F) n).symm ≪≫
    hilbRepEqIso (Proj.awayι_toSpecCoeff (ProjHomog R N) hF hd)
      (hilbPointsRepAffine R (Away (ProjHomog R N) F) n)
      (hilbPointsRepOpen (hilbPointsRepProj R N n) (Proj.awayι (ProjHomog R N) F hF hd))

private lemma comap_hilbProjChartIso_univIdeal (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) (n : ℕ) :
    let R_open := hilbPointsRepOpen (hilbPointsRepProj R N n) (Proj.awayι (ProjHomog R N) F hF hd)
    let f_open := Proj.awayι (ProjHomog R N) F hF hd ≫ Proj.toSpecCoeff (ProjHomog R N)
    R_open.univIdeal.comap ((Over.pullback f_open).map (hilbProjChartIso R hF hd n).hom).left =
      (Module.Grassmannian.hilbFamilyToAmbient R (Away (ProjHomog R N) F) n).ker.comap
        (pullbackAwayCoeffIso R hF hd
          (Over.mk (Module.Grassmannian.hilbToSpec R (Away (ProjHomog R N) F) n))).hom := by
  intro R_open f_open
  let S_F := Away (ProjHomog R N) F
  let R_aff := hilbPointsRepAffine R S_F n
  let e_aff := (hilbPointsRepAffineIso R S_F n).symm
  let hf := Proj.awayι_toSpecCoeff (ProjHomog R N) hF hd
  have hcomp : ((Over.pullback f_open).map (hilbProjChartIso R hF hd n).hom).left =
      ((Over.pullback f_open).map e_aff.hom).left ≫
        ((Over.pullback f_open).map (hilbRepEqIso hf R_aff R_open).hom).left := by
    rw [hilbProjChartIso, Iso.trans_hom, CategoryTheory.Functor.map_comp]; rfl
  rw [hcomp, Scheme.IdealSheafData.comap_comp, comap_hilbRepEqIso_univIdeal hf R_aff R_open,
    ← Scheme.IdealSheafData.comap_comp, pullback_congrHom_nat hf e_aff.hom,
    Scheme.IdealSheafData.comap_comp]
  congr 1
  exact comap_hilbPointsRepAffine_univIdeal_iso R S_F n

/-- The canonical open immersion
`hilbScheme R (Away (ProjHomog R N) F) n ⟶ (hilbPointsRepProj R N n).scheme`. -/
noncomputable def hilbProjChartι (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) (n : ℕ) :
    Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) F) n ⟶
      (hilbPointsRepProj R N n).scheme :=
  (hilbProjChartIso R hF hd n).hom.left ≫
    openSubfunctorι (hilbPointsRepProj R N n) (Proj.awayι (ProjHomog R N) F hF hd)

/-- The chart morphism `hilbProjChartι R hF hd n` is an open immersion. -/
instance isOpenImmersion_hilbProjChartι (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) (n : ℕ) :
    IsOpenImmersion (hilbProjChartι R hF hd n) := by
  have : IsIso (hilbProjChartIso R hF hd n).hom.left :=
    (Over.forget _).map_isIso (hilbProjChartIso R hF hd n).hom
  dsimp only [hilbProjChartι]
  infer_instance

/-- The open chart embedding `hilbProjChartι R hF hd n` commutes with the structure morphisms to
`Spec R`. -/
@[reassoc (attr := simp)]
theorem hilbProjChartι_toBase (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) (n : ℕ) :
    hilbProjChartι R hF hd n ≫ (hilbPointsRepProj R N n).toBase =
      Module.Grassmannian.hilbToSpec R (Away (ProjHomog R N) F) n := by
  dsimp only [hilbProjChartι]
  rw [Category.assoc, openSubfunctorι_toBase]
  exact Over.w (hilbProjChartIso R hF hd n).hom

/-- The set-theoretic image of `hilbProjChartι R hF hd n` is the open subfunctor locus
`openSubfunctorOpen (hilbPointsRepProj R N n) (Proj.awayι (ProjHomog R N) F hF hd)`. -/
theorem range_hilbProjChartι (R : Type u) [CommRing R] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) (n : ℕ) :
    Set.range (hilbProjChartι R hF hd n) =
      (openSubfunctorOpen (hilbPointsRepProj R N n) (Proj.awayι (ProjHomog R N) F hF hd) :
        Set (hilbPointsRepProj R N n).scheme) := by
  have hcomp : ⇑(hilbProjChartι R hF hd n) =
      openSubfunctorι (hilbPointsRepProj R N n) (Proj.awayι (ProjHomog R N) F hF hd) ∘
        (hilbProjChartIso R hF hd n).hom.left :=
    funext fun x ↦ Scheme.Hom.comp_apply _ _ x
  have hsurj : Function.Surjective (hilbProjChartIso R hF hd n).hom.left := fun y ↦
    ⟨(hilbProjChartIso R hF hd n).inv.left y, by
      rw [← Scheme.Hom.comp_apply]
      change ((hilbProjChartIso R hF hd n).inv ≫ (hilbProjChartIso R hF hd n).hom).left y = y
      rw [Iso.inv_hom_id]; rfl⟩
  rw [hcomp, Set.range_comp, hsurj.range_eq, Set.image_univ, range_openSubfunctorι]

/-- Pulling back the universal family of `hilbScheme R S n` over `Spec A` gives the kernel ideal
sheaf of `Spec.map (Ideal.Quotient.mk (N.hilbIdeal hN))`. -/
private lemma comap_hilbFamily_over_spec' {R S A : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] {n : ℕ}
    (N : G(n, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let h := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R S n A ⟨N, hN⟩
    let φ : Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n) := Over.homMk h.1 h.2
    ((Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback fS).map φ).left).comap (pullbackSpecIso R A S).inv =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN)))).ker := by
  intro fS fA h φ
  have hfst : ((Over.pullback fS).map φ).left ≫
      pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS = pullback.fst fA fS ≫ h.1 :=
    overPullback_map_left_fst fS φ
  have hsnd : ((Over.pullback fS).map φ).left ≫
      pullback.snd (Module.Grassmannian.hilbToSpec R S n) fS = pullback.snd fA fS :=
    pullback.lift_snd _ _ _
  have hcomm : Module.Grassmannian.toHilbFamily N hN ≫
      Module.Grassmannian.hilbFamilyToAmbient R S n =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        (pullbackSpecIso R A S).inv ≫ ((Over.pullback fS).map φ).left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hfst,
        pullbackSpecIso_inv_fst'_assoc, Module.Grassmannian.hilbFamilyToAmbient_fst,
        Module.Grassmannian.toHilbFamily_hilbFamilyHom, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
    · rw [Category.assoc, Category.assoc, Category.assoc, hsnd,
        pullbackSpecIso_inv_snd, Module.Grassmannian.hilbFamilyToAmbient_snd,
        Module.Grassmannian.toHilbFamily_ι_subschemeι_assoc]
      congr 1
      exact Module.Grassmannian.toPullbackHom_snd _ _
  have hpb_bottom : IsPullback ((pullbackSpecIso R A S).inv ≫ ((Over.pullback fS).map φ).left)
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
      (pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS) h.1 := by
    have h1 : IsPullback (pullbackSpecIso R A S).inv
        (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
        (pullback.fst fA fS) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, pullbackSpecIso_inv_fst']⟩
    have h2 : IsPullback ((Over.pullback fS).map φ).left
        (pullback.fst fA fS)
        (pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS) h.1 :=
      isPullback_overPullback_hilb fS φ
    simpa only [Category.id_comp] using h1.paste_horiz h2
  have hpb_total : IsPullback
      (Module.Grassmannian.toHilbFamily N hN)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
      (Module.Grassmannian.hilbFamilyToAmbient R S n ≫
        pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS) h.1 := by
    rw [Module.Grassmannian.hilbFamilyToAmbient_fst]
    have hcomp : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))) =
        Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hcomp]
    exact Module.Grassmannian.isPullback_hilbFamilyHom N hN
  have hpb := (IsPullback.of_bot hpb_total hcomm hpb_bottom).flip
  rw [← Scheme.IdealSheafData.comap_comp]
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback
    (Module.Grassmannian.hilbFamilyToAmbient R S n) hpb).symm

/-- Open immersion `Spec (A ⊗[R] Away (ProjHomog R N) F) ⟶ Spec A ×_{Spec R} ℙ^N_R`. -/
noncomputable def specTensorAwayToProjPullback {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R}
    (hF : F ∈ ProjHomog R N d) (hd : 0 < d) :
    Spec (.of (A ⊗[R] Away (ProjHomog R N) F)) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Proj.toSpecCoeff (ProjHomog R N)) :=
  (pullbackSpecIso R A (Away (ProjHomog R N) F)).inv ≫
    (pullbackAwayCoeffIso R hF hd (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))).inv ≫
      pullbackMap (Proj.toSpecCoeff (ProjHomog R N)) (Proj.awayι (ProjHomog R N) F hF hd)
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))

/-- Composing `specTensorAwayToProjPullback` with the first projection to `Spec A` gives
`Spec.map` of `algebraMap A (A ⊗[R] Away (ProjHomog R N) F)`. -/
@[reassoc]
lemma specTensorAwayToProjPullback_fst {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R}
    (hF : F ∈ ProjHomog R N d) (hd : 0 < d) :
    specTensorAwayToProjPullback (A := A) hF hd ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] Away (ProjHomog R N) F))) := by
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hpb : pullbackMap (Proj.toSpecCoeff (ProjHomog R N))
        (Proj.awayι (ProjHomog R N) F hF hd) (Over.mk fA) ≫
      pullback.fst fA (Proj.toSpecCoeff (ProjHomog R N)) = pullback.fst fA _ :=
    pullbackMap_fst _ _ (Over.mk fA)
  dsimp only [specTensorAwayToProjPullback]
  rw [Category.assoc, Category.assoc, hpb]
  have h1 : (pullbackAwayCoeffIso R hF hd (Over.mk fA)).inv ≫
      pullback.fst fA _ = pullback.fst fA _ := by
    simp [pullbackAwayCoeffIso]
  rw [h1, pullbackSpecIso_inv_fst']

/-- Composing `specTensorAwayToProjPullback` with the second projection to `ℙ^N_R` factors
through `Proj.awayι` via the right tensor inclusion. -/
@[reassoc]
lemma specTensorAwayToProjPullback_snd {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R}
    (hF : F ∈ ProjHomog R N d) (hd : 0 < d) :
    specTensorAwayToProjPullback (A := A) hF hd ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : Away (ProjHomog R N) F →ₐ[R] _).toRingHom)) ≫
        Proj.awayι (ProjHomog R N) F hF hd := by
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hpb : pullbackMap (Proj.toSpecCoeff (ProjHomog R N))
        (Proj.awayι (ProjHomog R N) F hF hd) (Over.mk fA) ≫
      pullback.snd fA (Proj.toSpecCoeff (ProjHomog R N)) =
      pullback.snd fA _ ≫ Proj.awayι (ProjHomog R N) F hF hd :=
    pullbackMap_snd _ _ (Over.mk fA)
  dsimp only [specTensorAwayToProjPullback]
  rw [Category.assoc, Category.assoc, hpb, ← Category.assoc, ← Category.assoc]
  congr 1
  have h1 : (pullbackAwayCoeffIso R hF hd (Over.mk fA)).inv ≫
      pullback.snd fA _ = pullback.snd fA _ := by
    simp [pullbackAwayCoeffIso]
  rw [Category.assoc, h1, pullbackSpecIso_inv_snd]
  rfl

/-- The canonical morphism `specTensorAwayToProjPullback (A := A) hF hd` is an open immersion. -/
instance isOpenImmersion_specTensorAwayToProjPullback {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R}
    (hF : F ∈ ProjHomog R N d) (hd : 0 < d) :
    IsOpenImmersion (specTensorAwayToProjPullback (A := A) hF hd) := by
  dsimp only [specTensorAwayToProjPullback]
  infer_instance

/-- The image of `specTensorAwayToProjPullback (A := A) hF hd` is the preimage under the second
projection of the basic open range of `Proj.awayι (ProjHomog R N) F hF hd`. -/
theorem range_specTensorAwayToProjPullback {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d) :
    Set.range (specTensorAwayToProjPullback (A := A) hF hd) =
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Proj.toSpecCoeff (ProjHomog R N))) ⁻¹' Set.range (Proj.awayι (ProjHomog R N) F hF hd) := by
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let e_inv := (pullbackSpecIso R A (Away (ProjHomog R N) F)).inv ≫
    (pullbackAwayCoeffIso R hF hd (Over.mk fA)).inv
  let e_hom := (pullbackAwayCoeffIso R hF hd (Over.mk fA)).hom ≫
    (pullbackSpecIso R A (Away (ProjHomog R N) F)).hom
  have hsurj : Function.Surjective e_inv := fun y ↦ ⟨e_hom y, by
    rw [← Scheme.Hom.comp_apply]
    have hid : e_hom ≫ e_inv = 𝟙 _ := by
      dsimp only [e_hom, e_inv]
      rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [hid]; rfl⟩
  have hcomp : ⇑(specTensorAwayToProjPullback (A := A) hF hd) =
      pullbackMap (Proj.toSpecCoeff (ProjHomog R N))
        (Proj.awayι (ProjHomog R N) F hF hd) (Over.mk fA) ∘ e_inv := funext fun x ↦ by
    have h : specTensorAwayToProjPullback (A := A) hF hd = e_inv ≫
        pullbackMap (Proj.toSpecCoeff (ProjHomog R N))
          (Proj.awayι (ProjHomog R N) F hF hd) (Over.mk fA) := by
      dsimp only [specTensorAwayToProjPullback, e_inv]
      rw [Category.assoc]
    rw [h, Scheme.Hom.comp_apply]; rfl
  rw [hcomp, Set.range_comp, hsurj.range_eq, Set.image_univ, range_pullbackMap]
  rfl

/-- On `Spec A ×_{Spec R} D_+(F) ≅ Spec (A ⊗[R] Away 𝒜 F)`, pulling back the universal ideal sheaf
of `hilbPointsRepProj R N n` along a chart point `N` yields the kernel of `Ideal.Quotient.mk`. -/
lemma comap_hilbProj_univIdeal_chart {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {N d n : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d)
    (Nsub : G(n, A ⊗[R] Away (ProjHomog R N) F; A)) (hN : Nsub.hilbIdealLocus = ⊥) :
    let R_proj := hilbPointsRepProj R N n
    let f_proj := Proj.toSpecCoeff (ProjHomog R N)
    let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let h := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ n A ⟨Nsub, hN⟩
    let ψ : Over.mk fA ⟶ Over.mk R_proj.toBase :=
      Over.homMk (h.1 ≫ hilbProjChartι R hF hd n)
        (by dsimp only [Over.mk_hom]; rw [Category.assoc, hilbProjChartι_toBase, h.2])
    (R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ).left).comap
        (specTensorAwayToProjPullback (A := A) hF hd) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Nsub.hilbIdeal hN)))).ker := by
  intro R_proj f_proj fA h ψ
  let S_F := Away (ProjHomog R N) F
  let j := Proj.awayι (ProjHomog R N) F hF hd
  let R_open := hilbPointsRepOpen R_proj j
  let φ_aff : Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S_F n) := Over.homMk h.1 h.2
  let φ_open : Over.mk fA ⟶ Over.mk R_open.toBase := φ_aff ≫ (hilbProjChartIso R hF hd n).hom
  have hψ_eq : ψ = φ_open ≫ openSubfunctorOver R_proj j := by
    ext1; rfl
  have h1 : (R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ).left).comap
      (pullbackMap f_proj j (Over.mk fA)) =
      R_open.univIdeal.comap ((Over.pullback (j ≫ f_proj)).map φ_open).left := by
    have hmap2 : ((Over.pullback f_proj).map (φ_open ≫ openSubfunctorOver R_proj j)).left =
        ((Over.pullback f_proj).map φ_open).left ≫
          ((Over.pullback f_proj).map (openSubfunctorOver R_proj j)).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hcomm : pullbackMap f_proj j (Over.mk fA) ≫
        ((Over.pullback f_proj).map (φ_open ≫ openSubfunctorOver R_proj j)).left =
        ((Over.pullback (j ≫ f_proj)).map φ_open).left ≫
          pullbackMap f_proj j (Over.mk R_open.toBase) ≫
            ((Over.pullback f_proj).map (openSubfunctorOver R_proj j)).left := by
      rw [hmap2, ← Category.assoc, ← overPullback_map_left_pullbackMap f_proj j φ_open,
        Category.assoc]
    rw [hψ_eq, ← Scheme.IdealSheafData.comap_comp, hcomm, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, comap_openSubfunctorOver_univIdeal]
  have h2 : R_open.univIdeal.comap ((Over.pullback (j ≫ f_proj)).map φ_open).left =
      ((Module.Grassmannian.hilbFamilyToAmbient R S_F n).ker.comap
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S_F)))).map φ_aff).left).comap
          (pullbackAwayCoeffIso R hF hd (Over.mk fA)).hom := by
    have hcomp : ((Over.pullback (j ≫ f_proj)).map φ_open).left =
        ((Over.pullback (j ≫ f_proj)).map φ_aff).left ≫
          ((Over.pullback (j ≫ f_proj)).map (hilbProjChartIso R hF hd n).hom).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hnat : ((Over.pullback (j ≫ f_proj)).map φ_aff).left ≫
        (pullbackAwayCoeffIso R hF hd
          (Over.mk (Module.Grassmannian.hilbToSpec R S_F n))).hom =
        (pullbackAwayCoeffIso R hF hd (Over.mk fA)).hom ≫
          ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S_F)))).map φ_aff).left :=
      pullback_congrHom_nat (Proj.awayι_toSpecCoeff (ProjHomog R N) hF hd) φ_aff
    rw [hcomp, Scheme.IdealSheafData.comap_comp, comap_hilbProjChartIso_univIdeal R hF hd n,
      ← Scheme.IdealSheafData.comap_comp, hnat, Scheme.IdealSheafData.comap_comp]
  dsimp only [specTensorAwayToProjPullback]
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h1, h2]
  change ((((Module.Grassmannian.hilbFamilyToAmbient R S_F n).ker.comap
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S_F)))).map φ_aff).left).comap
        (pullbackAwayCoeffIso R hF hd (Over.mk fA)).hom).comap
      (pullbackAwayCoeffIso R hF hd (Over.mk fA)).inv).comap (pullbackSpecIso R A S_F).inv = _
  rw [← Scheme.IdealSheafData.comap_comp _ (pullbackAwayCoeffIso R hF hd (Over.mk fA)).inv,
    Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  exact comap_hilbFamily_over_spec' Nsub hN

end ChartEmbedding

/-! ### 4. Overlap Compatibility and Gluing of `hilbProjToGrass` -/

section Gluing

/-- Index type of coprime-degree homogeneous pairs `(F₁, F₂)` of degrees `(D, D + 1)`. -/
structure CoprimeProjIdx (R : Type u) [CommRing R] (N : ℕ) where
  /-- Base degree `D` of the first homogeneous form `F₁`. -/
  D : ℕ
  /-- Homogeneous polynomial of degree `D`. -/
  F₁ : MvPolynomial (Fin (N + 1)) R
  /-- Homogeneous polynomial of degree `D + 1`. -/
  F₂ : MvPolynomial (Fin (N + 1)) R
  /-- Homogeneity proof for `F₁`. -/
  hF₁ : F₁ ∈ ProjHomog R N D
  /-- Homogeneity proof for `F₂`. -/
  hF₂ : F₂ ∈ ProjHomog R N (D + 1)

private noncomputable def awayMapAlgHom {R : Type u} [CommRing R] {N d₁ d₂ : ℕ}
    {F G FG : MvPolynomial (Fin (N + 1)) R}
    (hF : F ∈ ProjHomog R N d₁) (hd₁ : 0 < d₁)
    (hG : G ∈ ProjHomog R N d₂) (hmul : FG = F * G) :
    Away (ProjHomog R N) F →ₐ[R] Away (ProjHomog R N) FG :=
  let φ := HomogeneousLocalization.awayMap (ProjHomog R N) hG hmul
  have hR : φ.comp (algebraMap R (Away (ProjHomog R N) F)) =
      algebraMap R (Away (ProjHomog R N) FG) := by
    have hspec : Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Away (ProjHomog R N) F))) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Away (ProjHomog R N) FG))) := by
      rw [← Proj.awayι_toSpecCoeff (ProjHomog R N) hF hd₁, ← Category.assoc,
        Proj.SpecMap_awayMap_awayι (ProjHomog R N) hF hd₁ hG hmul,
        Proj.awayι_toSpecCoeff]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hspec
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  AlgHom.mk φ fun r ↦ RingHom.congr_fun hR r

/-- Two ideals of a ring `B` coincide if the corresponding `Spec.map (Ideal.Quotient.mk _)` have
the same kernel ideal sheaf. -/
private lemma ringHom_ker_eq_of_specMap_ker_eq {B C₁ C₂ : Type u} [CommRing B] [CommRing C₁]
    [CommRing C₂] (r₁ : B →+* C₁) (r₂ : B →+* C₂)
    (h : (Spec.map (CommRingCat.ofHom r₁)).ker = (Spec.map (CommRingCat.ofHom r₂)).ker) :
    RingHom.ker r₁ = RingHom.ker r₂ := by
  rw [Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom] at h
  have ht := congrArg (fun K : (Spec (.of B)).IdealSheafData ↦
    K.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at ht
  let e := (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
  ext x
  have hx : e x ∈ Ideal.map e.toRingHom (RingHom.ker r₁) ↔
      e x ∈ Ideal.map e.toRingHom (RingHom.ker r₂) :=
    iff_of_eq (congrArg (fun K ↦ e x ∈ K) ht)
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective,
    Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx
  exact ⟨fun hm ↦ by obtain ⟨y, hy, hyx⟩ := hx.1 ⟨x, hm, rfl⟩; rwa [← e.injective hyx],
    fun hm ↦ by obtain ⟨y, hy, hyx⟩ := hx.2 ⟨x, hm, rfl⟩; rwa [← e.injective hyx]⟩

/-- **Overlap compatibility of `hilbProjGrassPoint`**: if two affine Hilbert points `N₁, N₂` on
coprime-degree charts `(F₁, F₂)` and `(G₁, G₂)` induce the same `Spec A`-point of
`(hilbPointsRepProj R N (m + 1)).scheme`, then they define the exact same Grassmannian point in
`G(m + 1, A ⊗[R] ProjHomog R N (m + 1); A)`. -/
theorem hilbProjGrassPoint_overlap_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {N m D₁ D₂ : ℕ}
    {F₁ F₂ G₁ G₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D₁) (hF₂ : F₂ ∈ ProjHomog R N (D₁ + 1))
    (hG₁ : G₁ ∈ ProjHomog R N D₂) (hG₂ : G₂ ∈ ProjHomog R N (D₂ + 1))
    (N₁ : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A)) (hN₁ : N₁.hilbIdealLocus = ⊥)
    (N₂ : G(m + 1, A ⊗[R] Away (ProjHomog R N) (G₁ * G₂); A)) (hN₂ : N₂.hilbIdealLocus = ⊥)
    (heq : (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A ⟨N₁, hN₁⟩).1 ≫
        hilbProjChartι R (coprime_mul_deg hF₁ hF₂) (Nat.succ_pos _) (m + 1) =
      (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A ⟨N₂, hN₂⟩).1 ≫
        hilbProjChartι R (coprime_mul_deg hG₁ hG₂) (Nat.succ_pos _) (m + 1)) :
    hilbProjGrassPoint hF₁ hF₂ N₁ hN₁ = hilbProjGrassPoint hG₁ hG₂ N₂ hN₂ := by
  let 𝒜 := ProjHomog R N
  let F := F₁ * F₂
  let G := G₁ * G₂
  let FG := F * G
  have hF : F ∈ 𝒜 (2 * D₁ + 1) := coprime_mul_deg hF₁ hF₂
  have hG : G ∈ 𝒜 (2 * D₂ + 1) := coprime_mul_deg hG₁ hG₂
  have hFG : FG ∈ 𝒜 ((2 * D₁ + 1) + (2 * D₂ + 1)) := mul_mem_projHomog hF hG
  have hFpos : 0 < 2 * D₁ + 1 := Nat.succ_pos _
  have hGpos : 0 < 2 * D₂ + 1 := Nat.succ_pos _
  have hFGpos : 0 < (2 * D₁ + 1) + (2 * D₂ + 1) := by omega
  let R_proj := hilbPointsRepProj R N (m + 1)
  let f_proj := Proj.toSpecCoeff 𝒜
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let h₁ := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R (Away 𝒜 F) (m + 1) A ⟨N₁, hN₁⟩
  let h₂ := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R (Away 𝒜 G) (m + 1) A ⟨N₂, hN₂⟩
  let ψ₁ : Over.mk fA ⟶ Over.mk R_proj.toBase :=
    Over.homMk (h₁.1 ≫ hilbProjChartι R hF hFpos (m + 1))
      (by dsimp only [Over.mk_hom]; rw [Category.assoc, hilbProjChartι_toBase, h₁.2])
  let ψ₂ : Over.mk fA ⟶ Over.mk R_proj.toBase :=
    Over.homMk (h₂.1 ≫ hilbProjChartι R hG hGpos (m + 1))
      (by dsimp only [Over.mk_hom]; rw [Category.assoc, hilbProjChartι_toBase, h₂.2])
  have hψ : ψ₁ = ψ₂ := Over.OverMorphism.ext heq
  let I_proj : (pullback fA f_proj).IdealSheafData :=
    R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ₁).left
  let u_F := specTensorAwayToProjPullback (A := A) hF hFpos
  let u_G := specTensorAwayToProjPullback (A := A) hG hGpos
  let u_FG := specTensorAwayToProjPullback (A := A) hFG hFGpos
  let J₁ : Ideal (A ⊗[R] Away 𝒜 F) := N₁.hilbIdeal hN₁
  let J₂ : Ideal (A ⊗[R] Away 𝒜 G) := N₂.hilbIdeal hN₂
  let c_F : Spec (.of ((A ⊗[R] Away 𝒜 F) ⧸ J₁)) ⟶ Spec (.of (A ⊗[R] Away 𝒜 F)) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₁))
  let c_G : Spec (.of ((A ⊗[R] Away 𝒜 G) ⧸ J₂)) ⟶ Spec (.of (A ⊗[R] Away 𝒜 G)) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₂))
  have hc_F_ker : c_F.ker = I_proj.comap u_F :=
    (comap_hilbProj_univIdeal_chart hF hFpos N₁ hN₁).symm
  have hc_G_ker : c_G.ker = I_proj.comap u_G := by
    change c_G.ker = (R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ₁).left).comap u_G
    rw [hψ]
    exact (comap_hilbProj_univIdeal_chart hG hGpos N₂ hN₂).symm
  -- Localization maps `A ⊗[R] Away 𝒜 F →ₐ[A] A ⊗[R] Away 𝒜 FG` and similarly for `G`.
  let α₁ : Away 𝒜 F →ₐ[R] Away 𝒜 FG := awayMapAlgHom hF hFpos hG rfl
  let α₂ : Away 𝒜 G →ₐ[R] Away 𝒜 FG := awayMapAlgHom hG hGpos hF (mul_comm F G)
  let Aα₁ : A ⊗[R] Away 𝒜 F →ₐ[A] A ⊗[R] Away 𝒜 FG :=
    Algebra.TensorProduct.map (AlgHom.id A A) α₁
  let Aα₂ : A ⊗[R] Away 𝒜 G →ₐ[A] A ⊗[R] Away 𝒜 FG :=
    Algebra.TensorProduct.map (AlgHom.id A A) α₂
  let ι₁ : Spec (.of (A ⊗[R] Away 𝒜 FG)) ⟶ Spec (.of (A ⊗[R] Away 𝒜 F)) :=
    Spec.map (CommRingCat.ofHom Aα₁.toRingHom)
  let ι₂ : Spec (.of (A ⊗[R] Away 𝒜 FG)) ⟶ Spec (.of (A ⊗[R] Away 𝒜 G)) :=
    Spec.map (CommRingCat.ofHom Aα₂.toRingHom)
  have hι₁_u : ι₁ ≫ u_F = u_FG := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, specTensorAwayToProjPullback_fst, specTensorAwayToProjPullback_fst,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext a; exact Aα₁.commutes a
    · rw [Category.assoc, specTensorAwayToProjPullback_snd, specTensorAwayToProjPullback_snd,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hinc : Aα₁.toRingHom.comp
          (Algebra.TensorProduct.includeRight : Away 𝒜 F →ₐ[R] _).toRingHom =
          ((Algebra.TensorProduct.includeRight : Away 𝒜 FG →ₐ[R] _).toRingHom).comp
            (HomogeneousLocalization.awayMap 𝒜 hG rfl) := by
        ext s; rfl
      rw [hinc, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      congr 1
      exact Proj.SpecMap_awayMap_awayι 𝒜 hF hFpos hG rfl
  have hι₂_u : ι₂ ≫ u_G = u_FG := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, specTensorAwayToProjPullback_fst, specTensorAwayToProjPullback_fst,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext a; exact Aα₂.commutes a
    · rw [Category.assoc, specTensorAwayToProjPullback_snd, specTensorAwayToProjPullback_snd,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hinc : Aα₂.toRingHom.comp
          (Algebra.TensorProduct.includeRight : Away 𝒜 G →ₐ[R] _).toRingHom =
          ((Algebra.TensorProduct.includeRight : Away 𝒜 FG →ₐ[R] _).toRingHom).comp
            (HomogeneousLocalization.awayMap 𝒜 hF (mul_comm F G)) := by
        ext s; rfl
      rw [hinc, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      congr 1
      exact Proj.SpecMap_awayMap_awayι 𝒜 hG hGpos hF (mul_comm F G)
  have hι₁_open : IsOpenImmersion ι₁ := by
    have : IsOpenImmersion (ι₁ ≫ u_F) := hι₁_u ▸ inferInstance
    exact IsOpenImmersion.of_comp ι₁ u_F
  have hι₂_open : IsOpenImmersion ι₂ := by
    have : IsOpenImmersion (ι₂ ≫ u_G) := hι₂_u ▸ inferInstance
    exact IsOpenImmersion.of_comp ι₂ u_G
  -- Both `c_F` and `c_G` land inside the overlap `Spec (A ⊗[R] Away 𝒜 FG)`.
  have hsupp_F : ∀ z : I_proj.subscheme,
      pullback.snd fA f_proj (I_proj.subschemeι z) ∈ Set.range (Proj.awayι 𝒜 F hF hFpos) :=
    (exists_comp_openSubfunctorOver_iff R_proj (Proj.awayι 𝒜 F hF hFpos) ψ₁).mp
      ⟨(Over.homMk h₁.1 h₁.2 :
          Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R (Away 𝒜 F) (m + 1))) ≫
        (hilbProjChartIso R hF hFpos (m + 1)).hom, Over.OverMorphism.ext rfl⟩
  have hsupp_G : ∀ z : I_proj.subscheme,
      pullback.snd fA f_proj (I_proj.subschemeι z) ∈ Set.range (Proj.awayι 𝒜 G hG hGpos) := by
    have h := (exists_comp_openSubfunctorOver_iff R_proj (Proj.awayι 𝒜 G hG hGpos) ψ₂).mp
      ⟨(Over.homMk h₂.1 h₂.2 :
          Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R (Away 𝒜 G) (m + 1))) ≫
        (hilbProjChartIso R hG hGpos (m + 1)).hom, Over.OverMorphism.ext rfl⟩
    rw [← hψ] at h
    exact h
  have hrange_uFG : Set.range u_FG =
      (pullback.snd fA f_proj) ⁻¹' Set.range (Proj.awayι 𝒜 FG hFG hFGpos) :=
    range_specTensorAwayToProjPullback (A := A) hFG hFGpos
  have hrange_c_F : Set.range c_F ⊆ Set.range ι₁ := by
    rintro x ⟨z, rfl⟩
    have hmem_supp : u_F (c_F z) ∈ I_proj.support := by
      have h1 : c_F z ∈ c_F.ker.support := c_F.range_subset_ker_support ⟨z, rfl⟩
      rw [hc_F_ker, Scheme.IdealSheafData.support_comap] at h1
      exact h1
    obtain ⟨w, hw⟩ : u_F (c_F z) ∈ Set.range I_proj.subschemeι := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    have hFG_mem :
        pullback.snd fA f_proj (u_F (c_F z)) ∈ Set.range (Proj.awayι 𝒜 FG hFG hFGpos) := by
      rw [← hw]
      have h1 := hsupp_F w
      have h2 := hsupp_G w
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι] at h1 h2 ⊢
      change _ ∈ Proj.basicOpen 𝒜 (F * G)
      rw [Proj.basicOpen_mul]
      exact ⟨h1, h2⟩
    have huFG_mem : u_F (c_F z) ∈ Set.range u_FG := hrange_uFG.symm ▸ hFG_mem
    obtain ⟨y, hy⟩ := huFG_mem
    refine ⟨y, u_F.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hι₁_u, hy]
  have hrange_c_G : Set.range c_G ⊆ Set.range ι₂ := by
    rintro x ⟨z, rfl⟩
    have hmem_supp : u_G (c_G z) ∈ I_proj.support := by
      have h1 : c_G z ∈ c_G.ker.support := c_G.range_subset_ker_support ⟨z, rfl⟩
      rw [hc_G_ker, Scheme.IdealSheafData.support_comap] at h1
      exact h1
    obtain ⟨w, hw⟩ : u_G (c_G z) ∈ Set.range I_proj.subschemeι := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    have hFG_mem :
        pullback.snd fA f_proj (u_G (c_G z)) ∈ Set.range (Proj.awayι 𝒜 FG hFG hFGpos) := by
      rw [← hw]
      have h1 := hsupp_F w
      have h2 := hsupp_G w
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι] at h1 h2 ⊢
      change _ ∈ Proj.basicOpen 𝒜 (F * G)
      rw [Proj.basicOpen_mul]
      exact ⟨h1, h2⟩
    have huFG_mem : u_G (c_G z) ∈ Set.range u_FG := hrange_uFG.symm ▸ hFG_mem
    obtain ⟨y, hy⟩ := huFG_mem
    refine ⟨y, u_G.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hι₂_u, hy]
  -- Lift `c_F` and `c_G` to closed immersions into `Spec (A ⊗[R] Away 𝒜 FG)` with the same kernel.
  let c₁ : Spec (.of ((A ⊗[R] Away 𝒜 F) ⧸ J₁)) ⟶ Spec (.of (A ⊗[R] Away 𝒜 FG)) :=
    IsOpenImmersion.lift ι₁ c_F hrange_c_F
  let c₂ : Spec (.of ((A ⊗[R] Away 𝒜 G) ⧸ J₂)) ⟶ Spec (.of (A ⊗[R] Away 𝒜 FG)) :=
    IsOpenImmersion.lift ι₂ c_G hrange_c_G
  have hc₁_fac : c₁ ≫ ι₁ = c_F := IsOpenImmersion.lift_fac ι₁ c_F hrange_c_F
  have hc₂_fac : c₂ ≫ ι₂ = c_G := IsOpenImmersion.lift_fac ι₂ c_G hrange_c_G
  have : IsClosedImmersion c_F :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion c_G :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hpb₁ : IsPullback c₁ (𝟙 _) ι₁ c_F :=
    IsOpenImmersion.isPullback_lift_id c_F ι₁ hrange_c_F
  have hpb₂ : IsPullback c₂ (𝟙 _) ι₂ c_G :=
    IsOpenImmersion.isPullback_lift_id c_G ι₂ hrange_c_G
  have : IsClosedImmersion c₁ := MorphismProperty.of_isPullback hpb₁.flip inferInstance
  have : IsClosedImmersion c₂ := MorphismProperty.of_isPullback hpb₂.flip inferInstance
  have hc_ker_eq : c₁.ker = c₂.ker := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback c_F hpb₁, hc_F_ker,
      ← Scheme.IdealSheafData.comap_comp I_proj ι₁ u_F, hι₁_u,
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback c_G hpb₂, hc_G_ker,
      ← Scheme.IdealSheafData.comap_comp I_proj ι₂ u_G, hι₂_u]
  let r₁ : A ⊗[R] Away 𝒜 FG →+* (A ⊗[R] Away 𝒜 F) ⧸ J₁ := (Spec.preimage c₁).hom
  let r₂ : A ⊗[R] Away 𝒜 FG →+* (A ⊗[R] Away 𝒜 G) ⧸ J₂ := (Spec.preimage c₂).hom
  have hr₁_spec : Spec.map (CommRingCat.ofHom r₁) = c₁ := Spec.map_preimage c₁
  have hr₂_spec : Spec.map (CommRingCat.ofHom r₂) = c₂ := Spec.map_preimage c₂
  have hr₁_comp : r₁.comp Aα₁.toRingHom = Ideal.Quotient.mk J₁ :=
    congrArg CommRingCat.Hom.hom <| Spec.map_injective
      (show Spec.map (CommRingCat.ofHom (r₁.comp Aα₁.toRingHom)) =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₁)) by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, hr₁_spec]; exact hc₁_fac)
  have hr₂_comp : r₂.comp Aα₂.toRingHom = Ideal.Quotient.mk J₂ :=
    congrArg CommRingCat.Hom.hom <| Spec.map_injective
      (show Spec.map (CommRingCat.ofHom (r₂.comp Aα₂.toRingHom)) =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₂)) by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, hr₂_spec]; exact hc₂_fac)
  have hker_eq : RingHom.ker r₁ = RingHom.ker r₂ :=
    ringHom_ker_eq_of_specMap_ker_eq r₁ r₂ (by rw [hr₁_spec, hr₂_spec, hc_ker_eq])
  -- Compare submodules via the invertible overlap transition factor `projOverlapUnit`.
  let w : A ⊗[R] Away 𝒜 FG :=
    (1 : A) ⊗ₜ[R] (projOverlapUnit hF₁ hF₂ hG₁ hG₂ ^ (m + 1))
  have hw_unit : IsUnit w := by
    have hu : IsUnit (projOverlapUnit hF₁ hF₂ hG₁ hG₂ ^ (m + 1)) :=
      (isUnit_projOverlapUnit hF₁ hF₂ hG₁ hG₂).pow (m + 1)
    exact hu.map (Algebra.TensorProduct.includeRight : Away 𝒜 FG →ₐ[R] A ⊗[R] Away 𝒜 FG).toRingHom
  have hoverlap : ∀ z : A ⊗[R] ProjHomog R N (m + 1),
      w * Aα₁ (LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂) z) =
        Aα₂ (LinearMap.baseChange A (projSectionMap R N (m + 1) hG₁ hG₂) z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, mul_add, hx, hy]
    | tmul a P =>
      simp only [LinearMap.baseChange_tmul, Aα₁, Aα₂, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, w, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 1
      exact projOverlapUnit_pow_mul_awayMap hF₁ hF₂ hG₁ hG₂ P
  refine grassmannian_eq_of_toSubmodule_le fun z hz ↦ ?_
  rw [mem_toSubmodule_hilbProjGrassPoint_iff_hilbIdeal] at hz ⊢
  have h1 : r₁ (Aα₁ (LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂) z)) = 0 := by
    have hcomp := RingHom.congr_fun hr₁_comp
      (LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂) z)
    rw [RingHom.comp_apply] at hcomp
    change r₁ (Aα₁.toRingHom _) = 0
    rw [hcomp, Ideal.Quotient.eq_zero_iff_mem]
    exact hz
  have h2 : r₁ (Aα₂ (LinearMap.baseChange A (projSectionMap R N (m + 1) hG₁ hG₂) z)) = 0 := by
    rw [← hoverlap z, map_mul, h1, mul_zero]
  have h3 : r₂ (Aα₂ (LinearMap.baseChange A (projSectionMap R N (m + 1) hG₁ hG₂) z)) = 0 := by
    have hm : Aα₂ (LinearMap.baseChange A (projSectionMap R N (m + 1) hG₁ hG₂) z) ∈
        RingHom.ker r₂ := hker_eq ▸ h2
    exact hm
  have h4 := RingHom.congr_fun hr₂_comp
    (LinearMap.baseChange A (projSectionMap R N (m + 1) hG₁ hG₂) z)
  rw [RingHom.comp_apply] at h4
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h4]
  exact h3

/-- The coprime-degree open cover of `(hilbPointsRepProj R N (m + 1)).scheme`. -/
@[expose] noncomputable def hilbProjCoprimeOpenCover (R : Type u) [CommRing R] (N m : ℕ) :
    (hilbPointsRepProj R N (m + 1)).scheme.OpenCover :=
  Scheme.Cover.mkOfCovers (CoprimeProjIdx R N)
    (fun idx ↦ Module.Grassmannian.hilbScheme R (Away (ProjHomog R N) (idx.F₁ * idx.F₂)) (m + 1))
    (fun idx ↦ hilbProjChartι R (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1))
    (fun h ↦ by
      classical
      let R_proj := hilbPointsRepProj R N (m + 1)
      let f_proj := Proj.toSpecCoeff (ProjHomog R N)
      let p := R_proj.univIdeal.subschemeι ≫ pullback.fst R_proj.toBase f_proj
      have : IsFinite p := R_proj.univ_valid.1
      have hfin : (p ⁻¹' {h}).Finite := p.finite_preimage_singleton h
      let s : Finset (Proj (ProjHomog R N)) :=
        (hfin.image (R_proj.univIdeal.subschemeι ≫ pullback.snd R_proj.toBase f_proj)).toFinset
      obtain ⟨E₀, _, hF⟩ := exists_homogeneous_avoiding_finset_subset_open N ⊤ s (fun _ _ ↦ trivial)
      obtain ⟨F₁, hF₁, hsF₁, _⟩ := hF E₀ le_rfl
      obtain ⟨F₂, hF₂, hsF₂, _⟩ := hF (E₀ + 1) (Nat.le_succ E₀)
      let idx : CoprimeProjIdx R N := ⟨E₀, F₁, F₂, hF₁, hF₂⟩
      have hmem : h ∈ Set.range
          (hilbProjChartι R (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1)) := by
        rw [range_hilbProjChartι, mem_openSubfunctorOpen_iff]
        intro z hz
        have hzs : (R_proj.univIdeal.subschemeι ≫ pullback.snd R_proj.toBase f_proj) z ∈ s := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨z, hz, rfl⟩
        rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
        change _ ∈ Proj.basicOpen (ProjHomog R N) (F₁ * F₂)
        rw [Proj.basicOpen_mul]
        exact ⟨hsF₁ _ hzs, hsF₂ _ hzs⟩
      obtain ⟨x, hx⟩ := hmem
      exact ⟨idx, x, hx⟩)

private lemma hilbProjChartToGrass_glue_eq (R : Type u) [CommRing R] (N m : ℕ)
    (idx₁ idx₂ : CoprimeProjIdx R N) :
    let f₁ := hilbProjChartι R (coprime_mul_deg idx₁.hF₁ idx₁.hF₂) (Nat.succ_pos _) (m + 1)
    let f₂ := hilbProjChartι R (coprime_mul_deg idx₂.hF₁ idx₂.hF₂) (Nat.succ_pos _) (m + 1)
    pullback.fst f₁ f₂ ≫ hilbProjChartToGrass R idx₁.hF₁ idx₁.hF₂ =
      pullback.snd f₁ f₂ ≫ hilbProjChartToGrass R idx₂.hF₁ idx₂.hF₂ := by
  intro f₁ f₂
  refine (pullback f₁ f₂).affineCover.hom_ext _ _ fun l ↦ ?_
  let C := (pullback f₁ f₂).affineCover.X l
  let g₁ : C ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (idx₁.F₁ * idx₁.F₂)) (m + 1) :=
    (pullback f₁ f₂).affineCover.f l ≫ pullback.fst f₁ f₂
  let g₂ : C ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (idx₂.F₁ * idx₂.F₂)) (m + 1) :=
    (pullback f₁ f₂).affineCover.f l ≫ pullback.snd f₁ f₂
  have hg_eq : g₁ ≫ f₁ = g₂ ≫ f₂ := by
    dsimp only [g₁, g₂]
    rw [Category.assoc, Category.assoc]
    exact congrArg ((pullback f₁ f₂).affineCover.f l ≫ ·) pullback.condition
  let A : CommRingCat.{u} := Γ(C, ⊤)
  let g₁' : Spec A ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (idx₁.F₁ * idx₁.F₂)) (m + 1) := C.isoSpec.inv ≫ g₁
  let g₂' : Spec A ⟶ Module.Grassmannian.hilbScheme R
      (Away (ProjHomog R N) (idx₂.F₁ * idx₂.F₂)) (m + 1) := C.isoSpec.inv ≫ g₂
  have hg'_eq : g₁' ≫ f₁ = g₂' ≫ f₂ := by
    change (C.isoSpec.inv ≫ g₁) ≫ f₁ = (C.isoSpec.inv ≫ g₂) ≫ f₂
    rw [Category.assoc C.isoSpec.inv g₁ f₁, Category.assoc C.isoSpec.inv g₂ f₂, hg_eq]
  let _ : Algebra R A :=
    (Spec.preimage (g₁' ≫ Module.Grassmannian.hilbToSpec R _ (m + 1))).hom.toAlgebra
  have hh₁ : g₁' ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := (Spec.map_preimage _).symm
  have hh₂ : g₂' ≫ Module.Grassmannian.hilbToSpec R _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [← hilbProjChartι_toBase R (coprime_mul_deg idx₂.hF₁ idx₂.hF₂) (Nat.succ_pos _) (m + 1),
      ← Category.assoc]
    change (g₂' ≫ f₂) ≫ _ = _
    rw [← hg'_eq, Category.assoc]
    change g₁' ≫ hilbProjChartι R (coprime_mul_deg idx₁.hF₁ idx₁.hF₂) (Nat.succ_pos _) (m + 1) ≫
      _ = _
    rw [hilbProjChartι_toBase, hh₁]
  let N₁ := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm ⟨g₁', hh₁⟩
  let N₂ := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A).symm ⟨g₂', hh₂⟩
  have hg₁_eq : (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A
      ⟨N₁.1, N₁.2⟩).1 = g₁' := by
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  have hg₂_eq : (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) A
      ⟨N₂.1, N₂.2⟩).1 = g₂' := by
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  change g₁ ≫ hilbProjChartToGrass R idx₁.hF₁ idx₁.hF₂ =
    g₂ ≫ hilbProjChartToGrass R idx₂.hF₁ idx₂.hF₂
  refine (cancel_epi C.isoSpec.inv).mp ?_
  change g₁' ≫ hilbProjChartToGrass R idx₁.hF₁ idx₁.hF₂ =
    g₂' ≫ hilbProjChartToGrass R idx₂.hF₁ idx₂.hF₂
  rw [← hg₁_eq, ← hg₂_eq,
    schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass,
    schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass]
  congr 1
  exact hilbProjGrassPoint_overlap_eq idx₁.hF₁ idx₁.hF₂ idx₂.hF₁ idx₂.hF₂
    N₁.1 N₁.2 N₂.1 N₂.2 (by rw [hg₁_eq, hg₂_eq]; exact hg'_eq)

/-- **The global morphism from `Hilb^{m+1}(ℙ^N_R)` to `Gr(m + 1, H^0(ℙ^N_R, O(m + 1)))`**,
glued across the coprime-degree open cover `hilbProjCoprimeOpenCover R N m`. -/
noncomputable def hilbProjToGrass (R : Type u) [CommRing R] (N m : ℕ) :
    (hilbPointsRepProj R N (m + 1)).scheme ⟶
      Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1) :=
  (hilbProjCoprimeOpenCover R N m).glueMorphisms
    (fun (idx : CoprimeProjIdx R N) ↦ hilbProjChartToGrass R idx.hF₁ idx.hF₂)
    (fun (idx₁ idx₂ : CoprimeProjIdx R N) ↦ hilbProjChartToGrass_glue_eq R N m idx₁ idx₂)

/-- Restricting `hilbProjToGrass R N m` along the coprime-degree chart `hilbProjChartι` recovers
the chart morphism `hilbProjChartToGrass R hF₁ hF₂`. -/
@[reassoc (attr := simp)]
theorem hilbProjChartι_comp_hilbProjToGrass (R : Type u) [CommRing R] {N m D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    hilbProjChartι R (coprime_mul_deg hF₁ hF₂) (Nat.succ_pos _) (m + 1) ≫
        hilbProjToGrass R N m =
      hilbProjChartToGrass R hF₁ hF₂ :=
  (hilbProjCoprimeOpenCover R N m).ι_glueMorphisms _ _ ⟨D, F₁, F₂, hF₁, hF₂⟩

/-- The global morphism `hilbProjToGrass R N m` commutes with the structure morphisms to
`Spec R`. -/
@[reassoc (attr := simp)]
theorem hilbProjToGrass_toSpec (R : Type u) [CommRing R] (N m : ℕ) :
    hilbProjToGrass R N m ≫ Module.Grassmannian.toSpec R (ProjHomog R N (m + 1)) (m + 1) =
      (hilbPointsRepProj R N (m + 1)).toBase := by
  refine (hilbProjCoprimeOpenCover R N m).hom_ext _ _ fun (idx : CoprimeProjIdx R N) ↦ ?_
  change (hilbProjChartι R (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1) ≫
      hilbProjToGrass R N m) ≫ _ =
    hilbProjChartι R (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1) ≫
      (hilbPointsRepProj R N (m + 1)).toBase
  rw [hilbProjChartι_comp_hilbProjToGrass R idx.hF₁ idx.hF₂, hilbProjChartToGrass_toSpec,
    hilbProjChartι_toBase]

end Gluing

end TauCeti.AlgebraicGeometry
