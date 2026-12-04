/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Homological algebra for Ferrand patching

This module isolates the homological algebra and diagram chases underlying Ferrand's flatness
criterion for the pullback algebra `B = B₁ ×_{B₀} B₂` across a Cartesian square of rings
`R → R₁ × R₂ → R₀` with `R₂ → R₀` surjective:

- `lTensor_rTensor_apply`: commutation of `lTensor` and `rTensor` on tensor elements.
- `complexBoundaries` and `complexHomology`: boundaries and homology `ker f / im g` of a
  3-term complex `A →ₗ[S] C →ₗ[S] D`.
- `homologyLTensorEquiv`: flat left tensoring commutes with homology of a 3-term complex.
- `homologyBaseChangeMap` and `homologyRTensorMap`: functorial maps on homology induced by
  base change `S → T` and by `R`-linear maps `M₁ →ₗ[R] M₀`.
- `ferrandMap1`, `ferrandMap2`, and `ferrand_diff_inj_surj`: if `f₁ - f₂ : T₁ × T₂ → T₀` is
  injective (resp. bijective) and `B₁`, `B₂` are flat with `θ : R₀ ⊗[R₁] B₁ ≃ₐ[R₀] R₀ ⊗[R₂] B₂`,
  then the induced base-change difference map
  `(B₁ ⊗[R₁] T₁) × (B₂ ⊗[R₂] T₂) → (R₀ ⊗[R₂] B₂) ⊗[R₀] T₀` is injective (resp. surjective).
- `ferrand_ring_homology_exact`: diagram chase on a 3-step exact complex of flat `R`-modules
  giving injectivity on `H₁` and bijectivity on `H₂` for `R → R₁ × R₂ → R₀`.
-/

public section

open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-! ### Homology of 3-term complexes and flat base change -/

section HomologyFlat

/-- Commutation of `lTensor` and `rTensor` on elements. -/
lemma lTensor_rTensor_apply {R M P N Q : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    [AddCommMonoid N] [Module R N] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q) (x : M ⊗[R] N) :
    g.lTensor P (f.rTensor N x) = f.rTensor Q (g.lTensor M x) := by
  change ((g.lTensor P).comp (f.rTensor N)) x = ((f.rTensor Q).comp (g.lTensor M)) x
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- The image of `g` pulled back to `ker f` inside a complex `A --g--> C --f--> D`. -/
@[expose] def complexBoundaries {S : Type u} [CommRing S]
    {A C D : Type u} [AddCommGroup A] [Module S A]
    [AddCommGroup C] [Module S C] [AddCommGroup D] [Module S D]
    (g : A →ₗ[S] C) (f : C →ₗ[S] D) : Submodule S (LinearMap.ker f) :=
  (LinearMap.range g).comap (LinearMap.ker f).subtype

/-- The homology module `ker f / im g` of a sequence `A --g--> C --f--> D` with `f ∘ g = 0`. -/
abbrev complexHomology {S : Type u} [CommRing S]
    {A C D : Type u} [AddCommGroup A] [Module S A]
    [AddCommGroup C] [Module S C] [AddCommGroup D] [Module S D]
    (g : A →ₗ[S] C) (f : C →ₗ[S] D) : Type u :=
  LinearMap.ker f ⧸ complexBoundaries g f

/-- For a flat `S`-module `M`, left tensoring with `M` commutes with taking homology of a
complex `A --g--> C --f--> D` of `S`-modules. -/
noncomputable def homologyLTensorEquiv {S : Type u} [CommRing S]
    (M : Type u) [AddCommGroup M] [Module S M] [Module.Flat S M]
    {A C D : Type u} [AddCommGroup A] [Module S A] [AddCommGroup C] [Module S C]
    [AddCommGroup D] [Module S D]
    (g : A →ₗ[S] C) (f : C →ₗ[S] D) (hfg : f.comp g = 0) :
    (M ⊗[S] complexHomology g f) ≃ₗ[S] complexHomology (g.lTensor M) (f.lTensor M) := by
  let K := LinearMap.ker f
  let B := complexBoundaries g f
  have hK_inj : Function.Injective (K.subtype.lTensor M) :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective
  have hK_range : LinearMap.range (K.subtype.lTensor M) = LinearMap.ker (f.lTensor M) := by
    let f' : C →ₗ[S] LinearMap.range f := f.rangeRestrict
    have hf'_surj : Function.Surjective f' := fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩
    have hex_K : Function.Exact K.subtype f' := by
      rw [LinearMap.exact_iff]
      ext c
      simp [K, f', LinearMap.mem_ker]
    have hlt_ex : Function.Exact (K.subtype.lTensor M) (f'.lTensor M) :=
      lTensor_exact M hex_K hf'_surj
    have hsub_inj : Function.Injective ((LinearMap.range f).subtype.lTensor M) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hfac : f.lTensor M = ((LinearMap.range f).subtype.lTensor M).comp (f'.lTensor M) := by
      rw [← LinearMap.lTensor_comp]
      rfl
    rw [hfac, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hsub_inj),
      hlt_ex.linearMap_ker_eq]
  let eK : (M ⊗[S] K) ≃ₗ[S] LinearMap.ker (f.lTensor M) :=
    (LinearEquiv.ofInjective (K.subtype.lTensor M) hK_inj).trans (LinearEquiv.ofEq _ _ hK_range)
  let gK : A →ₗ[S] K := LinearMap.codRestrict K g fun a ↦ by
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun hfg a
  have hex_H : Function.Exact gK B.mkQ := by
    rw [LinearMap.exact_iff]
    ext ⟨k, hk⟩
    rw [Submodule.ker_mkQ]
    simp [B, complexBoundaries, gK, Subtype.ext_iff]
  have hlt_H : Function.Exact (gK.lTensor M) (B.mkQ.lTensor M) :=
    lTensor_exact M hex_H B.mkQ_surjective
  have hsurj_H : Function.Surjective (B.mkQ.lTensor M) :=
    LinearMap.lTensor_surjective M B.mkQ_surjective
  have hmap_B : Submodule.map eK.toLinearMap (LinearMap.ker (B.mkQ.lTensor M)) =
      complexBoundaries (g.lTensor M) (f.lTensor M) := by
    rw [hlt_H.linearMap_ker_eq, ← LinearMap.range_comp]
    ext ⟨x, hx⟩
    simp only [complexBoundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      LinearMap.comp_apply]
    have hcomp : K.subtype.lTensor M ∘ₗ gK.lTensor M = g.lTensor M := by
      rw [← LinearMap.lTensor_comp]; rfl
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have hval : K.subtype.lTensor M (gK.lTensor M a) = x := congrArg Subtype.val ha
      exact (LinearMap.congr_fun hcomp a).symm.trans hval
    · rintro ⟨a, ha⟩
      refine ⟨a, Subtype.ext ?_⟩
      exact (LinearMap.congr_fun hcomp a).trans ha
  exact (LinearMap.quotKerEquivOfSurjective (B.mkQ.lTensor M) hsurj_H).symm.trans
    (Submodule.Quotient.equiv _ _ eK hmap_B)

lemma homologyLTensorEquiv_tmul {S : Type u} [CommRing S]
    (M : Type u) [AddCommGroup M] [Module S M] [Module.Flat S M]
    {A C D : Type u} [AddCommGroup A] [Module S A] [AddCommGroup C] [Module S C]
    [AddCommGroup D] [Module S D]
    (g : A →ₗ[S] C) (f : C →ₗ[S] D) (hfg : f.comp g = 0)
    (m : M) (c : LinearMap.ker f) :
    homologyLTensorEquiv M g f hfg (m ⊗ₜ[S] Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨m ⊗ₜ[S] c.1, by
        change m ⊗ₜ[S] f c.1 = 0
        rw [LinearMap.mem_ker.mp c.2, TensorProduct.tmul_zero]⟩ := by
  dsimp only [homologyLTensorEquiv, LinearEquiv.trans_apply]
  have h1 : (LinearMap.quotKerEquivOfSurjective ((complexBoundaries g f).mkQ.lTensor M)
      (LinearMap.lTensor_surjective M (complexBoundaries g f).mkQ_surjective)).symm
      (m ⊗ₜ[S] Submodule.Quotient.mk c) = Submodule.Quotient.mk (m ⊗ₜ[S] c) := by
    apply (LinearMap.quotKerEquivOfSurjective _ _).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

/-- `S`-linear map on homology induced by base change `S → T` of an `R`-module complex. -/
noncomputable def homologyBaseChangeMap
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {A C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D]
    (g : A →ₗ[R] C) (f : C →ₗ[R] D) :
    complexHomology (g.baseChange S) (f.baseChange S) →ₗ[S]
      complexHomology (g.baseChange T) (f.baseChange T) := by
  let q : S →ₗ[R] T := (Algebra.linearMap S T).restrictScalars R
  let mapC : (S ⊗[R] C) →ₗ[S] (T ⊗[R] C) :=
    TensorProduct.AlgebraTensorModule.rTensor R C (Algebra.linearMap S T)
  let onKer : LinearMap.ker (f.baseChange S) →ₗ[S] LinearMap.ker (f.baseChange T) := {
    toFun := fun x ↦ ⟨mapC x.1, by
      rw [LinearMap.mem_ker]
      change (f.lTensor T) (q.rTensor C x.1) = 0
      rw [lTensor_rTensor_apply]
      have hx : f.lTensor S x.1 = 0 := LinearMap.mem_ker.mp x.2
      rw [hx, map_zero]⟩
    map_add' := fun x y ↦ Subtype.ext (map_add mapC x.1 y.1)
    map_smul' := fun s x ↦ Subtype.ext (map_smul mapC s x.1)
  }
  refine Submodule.liftQ (complexBoundaries (g.baseChange S) (f.baseChange S))
    (((complexBoundaries (g.baseChange T) (f.baseChange T)).mkQ.restrictScalars S).comp onKer) ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk (onKer ⟨x, hx⟩) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨q.rTensor A y, ?_⟩
  change (g.lTensor T) (q.rTensor A y) = q.rTensor C x
  rw [lTensor_rTensor_apply]
  exact congrArg (q.rTensor C) hy

lemma homologyBaseChangeMap_mk
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {A C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D]
    (g : A →ₗ[R] C) (f : C →ₗ[R] D) (x : LinearMap.ker (f.baseChange S)) :
    homologyBaseChangeMap (S := S) (T := T) g f (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨((Algebra.linearMap S T).restrictScalars R).rTensor C x.1, by
          rw [LinearMap.mem_ker]
          change (f.lTensor T) (((Algebra.linearMap S T).restrictScalars R).rTensor C x.1) = 0
          rw [lTensor_rTensor_apply]
          have hx : f.lTensor S x.1 = 0 := LinearMap.mem_ker.mp x.2
          rw [hx, map_zero]⟩ := by
  rfl

/-- `R`-linear map on homology induced by an `R`-linear map `q : M₁ →ₗ[R] M₀` on heterobasic
left-tensored complexes `AlgebraTensorModule.lTensor Sᵢ Mᵢ`. -/
noncomputable def homologyRTensorMap
    {R S₁ S₀ M₁ M₀ : Type u} [CommRing R] [CommRing S₁] [CommRing S₀]
    [Algebra R S₁] [Algebra R S₀]
    [AddCommGroup M₁] [Module R M₁] [Module S₁ M₁] [IsScalarTower R S₁ M₁]
    [AddCommGroup M₀] [Module R M₀] [Module S₀ M₀] [IsScalarTower R S₀ M₀]
    (q : M₁ →ₗ[R] M₀)
    {A C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D]
    (g : A →ₗ[R] C) (f : C →ₗ[R] D) :
    complexHomology (TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ g)
      (TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ f) →ₗ[R]
    complexHomology (TensorProduct.AlgebraTensorModule.lTensor S₀ M₀ g)
      (TensorProduct.AlgebraTensorModule.lTensor S₀ M₀ f) := by
  let g₁ := TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ g
  let f₁ := TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ f
  let g₀ := TensorProduct.AlgebraTensorModule.lTensor S₀ M₀ g
  let f₀ := TensorProduct.AlgebraTensorModule.lTensor S₀ M₀ f
  let onKer : LinearMap.ker f₁ →ₗ[R] LinearMap.ker f₀ := {
    toFun := fun x ↦ ⟨q.rTensor C x.1, by
      rw [LinearMap.mem_ker]
      change (f.lTensor M₀) (q.rTensor C x.1) = 0
      rw [lTensor_rTensor_apply]
      have hx : f.lTensor M₁ x.1 = 0 := LinearMap.mem_ker.mp x.2
      rw [hx, map_zero]⟩
    map_add' := fun x y ↦ Subtype.ext (map_add (q.rTensor C) x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (map_smul (q.rTensor C) r x.1)
  }
  refine Submodule.liftQ ((complexBoundaries g₁ f₁).restrictScalars R)
    (((complexBoundaries g₀ f₀).mkQ.restrictScalars R).comp onKer) ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk (onKer ⟨x, hx⟩) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨q.rTensor A y, ?_⟩
  change (g.lTensor M₀) (q.rTensor A y) = q.rTensor C x
  rw [lTensor_rTensor_apply]
  exact congrArg (q.rTensor C) hy

lemma homologyRTensorMap_mk
    {R S₁ S₀ M₁ M₀ : Type u} [CommRing R] [CommRing S₁] [CommRing S₀]
    [Algebra R S₁] [Algebra R S₀]
    [AddCommGroup M₁] [Module R M₁] [Module S₁ M₁] [IsScalarTower R S₁ M₁]
    [AddCommGroup M₀] [Module R M₀] [Module S₀ M₀] [IsScalarTower R S₀ M₀]
    (q : M₁ →ₗ[R] M₀)
    {A C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D]
    (g : A →ₗ[R] C) (f : C →ₗ[R] D)
    (x : LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ f)) :
    homologyRTensorMap (S₁ := S₁) (S₀ := S₀) q g f (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨q.rTensor C x.1, by
        rw [LinearMap.mem_ker]
        change (f.lTensor M₀) (q.rTensor C x.1) = 0
        rw [lTensor_rTensor_apply]
        have hx : f.lTensor M₁ x.1 = 0 := LinearMap.mem_ker.mp x.2
        rw [hx, map_zero]⟩ := by
  rfl

end HomologyFlat

/-! ### Core Ferrand algebraic difference lemma and ring homology chase -/

section FerrandHomologyChase

variable {R R₁ R₂ R₀ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₀]
  [Algebra R R₁] [Algebra R R₂] [Algebra R R₀] [Algebra R₁ R₀] [Algebra R₂ R₀]
  [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀]
  {B₁ B₂ : Type u} [CommRing B₁] [Algebra R₁ B₁] [CommRing B₂] [Algebra R₂ B₂]

/-- Base-change map `(B₁ ⊗[R₁] T₁) → ((R₀ ⊗[R₂] B₂) ⊗[R₀] T₀)` induced by `θ` and
`f₁ : T₁ →ₗ[R₁] T₀`. -/
noncomputable def ferrandMap1
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    {T₁ T₀ : Type u} [AddCommGroup T₁] [Module R₁ T₁]
    [AddCommGroup T₀] [Module R₀ T₀] [Module R₁ T₀] [IsScalarTower R₁ R₀ T₀]
    (f₁ : T₁ →ₗ[R₁] T₀) :
    (B₁ ⊗[R₁] T₁) →ₗ[R₁] ((R₀ ⊗[R₂] B₂) ⊗[R₀] T₀) :=
  TensorProduct.lift {
    toFun := fun b₁ ↦ {
      toFun := fun t₁ ↦ θ (1 ⊗ₜ[R₁] b₁) ⊗ₜ[R₀] f₁ t₁
      map_add' := fun x y ↦ by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun r₁ x ↦ by
        simp only [RingHom.id_apply, map_smul]
        rw [← IsScalarTower.algebraMap_smul R₀ r₁ (f₁ x), TensorProduct.tmul_smul,
          IsScalarTower.algebraMap_smul R₀]
    }
    map_add' := fun a b ↦ by
      ext t₁
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.tmul_add,
        map_add, TensorProduct.add_tmul]
    map_smul' := fun r₁ a ↦ by
      ext t₁
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul R₀ r₁ ((1 : R₀) ⊗ₜ[R₁] a),
        map_smul, TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul R₀]
  }

/-- Base-change map `(B₂ ⊗[R₂] T₂) → ((R₀ ⊗[R₂] B₂) ⊗[R₀] T₀)` induced by `f₂ : T₂ →ₗ[R₂] T₀`. -/
noncomputable def ferrandMap2
    {T₂ T₀ : Type u} [AddCommGroup T₂] [Module R₂ T₂]
    [AddCommGroup T₀] [Module R₀ T₀] [Module R₂ T₀] [IsScalarTower R₂ R₀ T₀]
    (f₂ : T₂ →ₗ[R₂] T₀) :
    (B₂ ⊗[R₂] T₂) →ₗ[R₂] ((R₀ ⊗[R₂] B₂) ⊗[R₀] T₀) :=
  TensorProduct.lift {
    toFun := fun b₂ ↦ {
      toFun := fun t₂ ↦ ((1 : R₀) ⊗ₜ[R₂] b₂) ⊗ₜ[R₀] f₂ t₂
      map_add' := fun x y ↦ by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun r₂ x ↦ by
        simp only [RingHom.id_apply, map_smul]
        rw [← IsScalarTower.algebraMap_smul R₀ r₂ (f₂ x), TensorProduct.tmul_smul,
          IsScalarTower.algebraMap_smul R₀]
    }
    map_add' := fun a b ↦ by
      ext t₂
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.tmul_add,
        TensorProduct.add_tmul]
    map_smul' := fun r₂ a ↦ by
      ext t₂
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul R₀ r₂ ((1 : R₀) ⊗ₜ[R₂] a),
        ← TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul R₀]
  }

@[simp]
lemma ferrandMap1_tmul (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    {T₁ T₀ : Type u} [AddCommGroup T₁] [Module R₁ T₁]
    [AddCommGroup T₀] [Module R₀ T₀] [Module R₁ T₀] [IsScalarTower R₁ R₀ T₀]
    (f₁ : T₁ →ₗ[R₁] T₀) (b₁ : B₁) (t₁ : T₁) :
    ferrandMap1 θ f₁ (b₁ ⊗ₜ[R₁] t₁) = θ (1 ⊗ₜ[R₁] b₁) ⊗ₜ[R₀] f₁ t₁ := by
  rfl

@[simp]
lemma ferrandMap2_tmul
    {T₂ T₀ : Type u} [AddCommGroup T₂] [Module R₂ T₂]
    [AddCommGroup T₀] [Module R₀ T₀] [Module R₂ T₀] [IsScalarTower R₂ R₀ T₀]
    (f₂ : T₂ →ₗ[R₂] T₀) (b₂ : B₂) (t₂ : T₂) :
    ferrandMap2 (B₂ := B₂) f₂ (b₂ ⊗ₜ[R₂] t₂) = ((1 : R₀) ⊗ₜ[R₂] b₂) ⊗ₜ[R₀] f₂ t₂ := by
  rfl

/-- Core Ferrand algebraic lemma: if `(t₁, t₂) ↦ f₁ t₁ - f₂ t₂` is injective (resp. bijective),
then `(u, v) ↦ ferrandMap1 θ f₁ u - ferrandMap2 f₂ v` is injective (resp. surjective). -/
lemma ferrand_diff_inj_surj
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    [Module.Flat R₁ B₁] [Module.Flat R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    {T₁ T₂ T₀ : Type u} [AddCommGroup T₁] [Module R₁ T₁]
    [AddCommGroup T₂] [Module R₂ T₂] [AddCommGroup T₀] [Module R₀ T₀]
    [Module R₁ T₀] [IsScalarTower R₁ R₀ T₀]
    [Module R₂ T₀] [IsScalarTower R₂ R₀ T₀]
    (f₁ : T₁ →ₗ[R₁] T₀) (f₂ : T₂ →ₗ[R₂] T₀)
    (hinj : Function.Injective (fun p : T₁ × T₂ ↦ f₁ p.1 - f₂ p.2)) :
    let α : (B₁ ⊗[R₁] T₁) × (B₂ ⊗[R₂] T₂) → ((R₀ ⊗[R₂] B₂) ⊗[R₀] T₀) :=
      fun p ↦ ferrandMap1 θ f₁ p.1 - ferrandMap2 f₂ p.2
    Function.Injective α ∧
      (Function.Surjective (fun p : T₁ × T₂ ↦ f₁ p.1 - f₂ p.2) → Function.Surjective α) := by
  intro α
  -- 1. `f₂` is injective, so `J = ker(R₂ → R₀)` kills `T₂`, giving `T₂` an `R₀`-module structure.
  have hf2_inj : Function.Injective f₂ := fun x y hxy ↦ by
    have h0 : ((0 : T₁), x) = ((0 : T₁), y) := @hinj (0, x) (0, y) (congrArg (f₁ 0 - ·) hxy)
    exact (Prod.mk.inj h0).2
  have hJ_ann : ∀ r₂ : R₂, algebraMap R₂ R₀ r₂ = 0 → ∀ t₂ : T₂, r₂ • t₂ = 0 := fun r₂ hr₂ t₂ ↦ by
    apply hf2_inj
    rw [map_smul, map_zero, ← IsScalarTower.algebraMap_smul R₀, hr₂, zero_smul]
  let smulT₂ : SMul R₀ T₂ := {
    smul := fun r₀ t₂ ↦ (Classical.choose (hq₂_surj r₀)) • t₂
  }
  have hsmulT₂ : ∀ (r₂ : R₂) (t₂ : T₂), (algebraMap R₂ R₀ r₂) • t₂ = r₂ • t₂ := fun r₂ t₂ ↦ by
    change Classical.choose (hq₂_surj (algebraMap R₂ R₀ r₂)) • t₂ = r₂ • t₂
    rw [← sub_eq_zero, ← sub_smul]
    exact hJ_ann _ (by rw [map_sub, Classical.choose_spec (hq₂_surj _), sub_self]) t₂
  let modR₀_T₂ : Module R₀ T₂ := {
    smul := smulT₂.smul
    one_smul := fun t₂ ↦ by
      have h1 : (1 : R₀) = algebraMap R₂ R₀ 1 := (map_one _).symm
      rw [h1, hsmulT₂, one_smul]
    mul_smul := fun a b t₂ ↦ by
      obtain ⟨r, rfl⟩ := hq₂_surj a
      obtain ⟨s, rfl⟩ := hq₂_surj b
      rw [← map_mul, hsmulT₂, hsmulT₂, hsmulT₂, mul_smul]
    smul_zero := fun a ↦ by
      obtain ⟨r, rfl⟩ := hq₂_surj a; rw [hsmulT₂, smul_zero]
    smul_add := fun a x y ↦ by
      obtain ⟨r, rfl⟩ := hq₂_surj a; rw [hsmulT₂, hsmulT₂, hsmulT₂, smul_add]
    add_smul := fun a b x ↦ by
      obtain ⟨r, rfl⟩ := hq₂_surj a; obtain ⟨s, rfl⟩ := hq₂_surj b
      rw [← map_add, hsmulT₂, hsmulT₂, hsmulT₂, add_smul]
    zero_smul := fun x ↦ by
      have h0 : (0 : R₀) = algebraMap R₂ R₀ 0 := (map_zero _).symm
      rw [h0, hsmulT₂, zero_smul]
  }
  let _ : Module R₀ T₂ := modR₀_T₂
  have _ : IsScalarTower R₂ R₀ T₂ := IsScalarTower.of_algebraMap_smul hsmulT₂
  let f₂₀ : T₂ →ₗ[R₀] T₀ := {
    toFun := f₂
    map_add' := f₂.map_add
    map_smul' := fun r₀ t₂ ↦ by
      obtain ⟨r₂, rfl⟩ := hq₂_surj r₀
      change f₂ (algebraMap R₂ R₀ r₂ • t₂) = algebraMap R₂ R₀ r₂ • f₂ t₂
      rw [hsmulT₂, map_smul, IsScalarTower.algebraMap_smul R₀]
  }
  -- 2. Identify `B₂ ⊗[R₂] T₂ ≃ (R₀ ⊗[R₂] B₂) ⊗[R₀] T₂` and factor `ferrandMap2 f₂`
  let B₀ := R₀ ⊗[R₂] B₂
  have _ : Module.Flat R₀ B₀ := inferInstance
  let eT₂ : (B₂ ⊗[R₂] T₂) ≃ₗ[R₂] (B₀ ⊗[R₀] T₂) :=
    (TensorProduct.comm R₂ B₂ T₂) ≪≫ₗ
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R₂ R₀ R₀ T₂ B₂).symm.restrictScalars
      R₂) ≪≫ₗ
    (TensorProduct.comm R₀ T₂ B₀).restrictScalars R₂
  have hmap2_eq : ∀ v : B₂ ⊗[R₂] T₂,
      ferrandMap2 (B₂ := B₂) f₂ v = f₂₀.lTensor B₀ (eT₂ v) := fun v ↦ by
    refine TensorProduct.inductionOn v (fun b₂ t₂ ↦ ?_) (fun a c ha hc ↦ by
      simp only [map_add, ha, hc])
    rfl
  have hf2_lTensor_inj : Function.Injective (f₂₀.lTensor B₀) :=
    Module.Flat.lTensor_preserves_injective_linearMap f₂₀ hf2_inj
  -- 3. Quotient `Q := T₀ ⧸ range f₂₀` (an `R₀`-module) and `f̄₁ : T₁ →ₗ[R₁] Q`
  let Q := T₀ ⧸ LinearMap.range f₂₀
  let π : T₀ →ₗ[R₀] Q := (LinearMap.range f₂₀).mkQ
  let f1bar : T₁ →ₗ[R₁] Q := (π.restrictScalars R₁).comp f₁
  have hf1bar_inj : Function.Injective f1bar := fun x y hxy ↦ by
    have hmem : f₁ (x - y) ∈ LinearMap.range f₂₀ := by
      rw [← Submodule.ker_mkQ (LinearMap.range f₂₀), LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨t₂, ht₂⟩ := hmem
    have h0 : f₁ (x - y) - f₂ t₂ = 0 := sub_eq_zero.mpr ht₂.symm
    have heq : (x - y, t₂) = (0, 0) := hinj (by simpa using h0)
    exact sub_eq_zero.mp (Prod.mk.inj heq).1
  -- 4. Identify `B₀ ⊗[R₀] Q ≃ B₁ ⊗[R₁] Q` via `θ.symm` and `cancelBaseChange`
  let eQ : (B₀ ⊗[R₀] Q) ≃ₗ[R₁] (B₁ ⊗[R₁] Q) :=
    ((TensorProduct.congr θ.symm.toLinearEquiv (.refl R₀ Q)).restrictScalars R₁) ≪≫ₗ
    ((TensorProduct.comm R₀ (R₀ ⊗[R₁] B₁) Q).restrictScalars R₁) ≪≫ₗ
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R₁ R₀ R₀ Q B₁).restrictScalars R₁) ≪≫ₗ
    (TensorProduct.comm R₁ Q B₁)
  have heQ_map1 : ∀ u : B₁ ⊗[R₁] T₁,
      eQ (π.lTensor B₀ (ferrandMap1 θ f₁ u)) = f1bar.lTensor B₁ u := fun u ↦ by
    refine TensorProduct.inductionOn u (fun b₁ t₁ ↦ ?_) (fun a c ha hc ↦ by
      simp only [map_add, ha, hc])
    change eQ (θ (1 ⊗ₜ[R₁] b₁) ⊗ₜ[R₀] π (f₁ t₁)) = b₁ ⊗ₜ[R₁] π (f₁ t₁)
    simp only [eQ, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv, AlgEquiv.symm_apply_apply,
      LinearEquiv.refl_apply, TensorProduct.comm_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hf1bar_lTensor_inj : Function.Injective (f1bar.lTensor B₁) :=
    Module.Flat.lTensor_preserves_injective_linearMap f1bar hf1bar_inj
  have hex_B0 : Function.Exact (f₂₀.lTensor B₀) (π.lTensor B₀) :=
    lTensor_exact B₀ (by
      rw [LinearMap.exact_iff]
      exact Submodule.ker_mkQ (LinearMap.range f₂₀)) (Submodule.mkQ_surjective _)
  -- 5. Prove injectivity of `α` and (when `β` is surjective) surjectivity of `α`
  refine ⟨?_, ?_⟩
  · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have hdiff : ferrandMap1 θ f₁ (u₁ - u₂) = ferrandMap2 (B₂ := B₂) f₂ (v₁ - v₂) := by
      simp only [map_sub]
      have h1 : ferrandMap1 θ f₁ u₁ - ferrandMap2 (B₂ := B₂) f₂ v₁ =
          ferrandMap1 θ f₁ u₂ - ferrandMap2 (B₂ := B₂) f₂ v₂ := heq
      rw [← sub_eq_zero] at h1 ⊢
      rw [← h1]
      abel
    have hu0 : f1bar.lTensor B₁ (u₁ - u₂) = 0 := by
      rw [← heQ_map1, hdiff, hmap2_eq,
        show π.lTensor B₀ (f₂₀.lTensor B₀ (eT₂ (v₁ - v₂))) = 0 from
          hex_B0.apply_apply_eq_zero _, map_zero]
    have hu : u₁ = u₂ := sub_eq_zero.mp (hf1bar_lTensor_inj (hu0.trans (map_zero _).symm))
    have hv0 : f₂₀.lTensor B₀ (eT₂ (v₁ - v₂)) = 0 := by
      rw [← hmap2_eq, ← hdiff, hu, sub_self, map_zero]
    have hv : v₁ = v₂ := sub_eq_zero.mp (eT₂.injective
      ((hf2_lTensor_inj (hv0.trans (map_zero _).symm)).trans eT₂.map_zero.symm))
    exact Prod.ext hu hv
  · intro hsurj w
    have hf1bar_surj : Function.Surjective f1bar := fun q ↦ by
      obtain ⟨t₀, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨⟨t₁, t₂⟩, ht⟩ := hsurj t₀
      refine ⟨t₁, ?_⟩
      change π (f₁ t₁) = π t₀
      rw [← ht, map_sub]
      have : π (f₂ t₂) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨t₂, rfl⟩
      rw [this, sub_zero]
    obtain ⟨u, hu⟩ := LinearMap.lTensor_surjective B₁ hf1bar_surj (eQ (π.lTensor B₀ w))
    have hker : w - ferrandMap1 θ f₁ u ∈ LinearMap.ker (π.lTensor B₀) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      apply eQ.injective
      rw [heQ_map1, hu]
    rw [hex_B0.linearMap_ker_eq] at hker
    obtain ⟨v', hv'⟩ := hker
    refine ⟨(u, -(eT₂.symm v')), ?_⟩
    dsimp only [α]
    rw [map_neg, sub_neg_eq_add, hmap2_eq, LinearEquiv.apply_symm_apply, hv']
    abel

/-- Standard diagram chase for `0 → R → R₁ × R₂ → R₀ → 0` on a 3-step exact free resolution
`F₃ --d₃--> F₂ --d₂--> F₁ --d₁--> F₀`. -/
lemma ferrand_ring_homology_exact
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂)
    {F₃ F₂ F₁ F₀ : Type u}
    [AddCommGroup F₃] [Module R F₃] [Module.Flat R F₃]
    [AddCommGroup F₂] [Module R F₂] [Module.Flat R F₂]
    [AddCommGroup F₁] [Module R F₁] [Module.Flat R F₁]
    [AddCommGroup F₀] [Module R F₀] [Module.Flat R F₀]
    (d₃ : F₃ →ₗ[R] F₂) (d₂ : F₂ →ₗ[R] F₁) (d₁ : F₁ →ₗ[R] F₀)
    (hex32 : Function.Exact d₃ d₂) (hex21 : Function.Exact d₂ d₁) :
    Function.Injective (fun p : complexHomology (d₂.baseChange R₁) (d₁.baseChange R₁) ×
        complexHomology (d₂.baseChange R₂) (d₁.baseChange R₂) ↦
        homologyBaseChangeMap (S := R₁) (T := R₀) d₂ d₁ p.1 -
          homologyBaseChangeMap (S := R₂) (T := R₀) d₂ d₁ p.2) ∧
    Function.Bijective (fun p : complexHomology (d₃.baseChange R₁) (d₂.baseChange R₁) ×
        complexHomology (d₃.baseChange R₂) (d₂.baseChange R₂) ↦
        homologyBaseChangeMap (S := R₁) (T := R₀) d₃ d₂ p.1 -
          homologyBaseChangeMap (S := R₂) (T := R₀) d₃ d₂ p.2) := by
  let q₁ : R₁ →ₗ[R] R₀ := (Algebra.linearMap R₁ R₀).restrictScalars R
  let q₂ : R₂ →ₗ[R] R₀ := (Algebra.linearMap R₂ R₀).restrictScalars R
  have hq₂_lin_surj : Function.Surjective q₂ := hq₂_surj
  let h1_map1 := homologyBaseChangeMap (S := R₁) (T := R₀) d₂ d₁
  let h1_map2 := homologyBaseChangeMap (S := R₂) (T := R₀) d₂ d₁
  let h2_map1 := homologyBaseChangeMap (S := R₁) (T := R₀) d₃ d₂
  let h2_map2 := homologyBaseChangeMap (S := R₂) (T := R₀) d₃ d₂
  -- Short exact sequence `0 → R --ι--> R₁ × R₂ --π--> R₀ → 0`
  let ιR : R →ₗ[R] (R₁ × R₂) :=
    (Algebra.linearMap R R₁).prod (Algebra.linearMap R R₂)
  let πR : (R₁ × R₂) →ₗ[R] R₀ := q₁.coprod (-q₂)
  have hιR_inj : Function.Injective ιR := fun a b hab ↦ sub_eq_zero.mp (hker (a - b)
    (by rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst hab)
    (by rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd hab))
  have hπR_surj : Function.Surjective πR := fun r₀ ↦ by
    obtain ⟨r₂, hr₂⟩ := hq₂_surj (-r₀)
    exact ⟨(0, r₂), by simp [πR, q₁, q₂, hr₂]⟩
  have hex_R : Function.Exact ιR πR := by
    rw [LinearMap.exact_iff]
    ext ⟨r₁, r₂⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, πR, ιR, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.prod_apply, q₁, q₂]
    constructor
    · intro h
      have h' : algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ :=
        sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)
      obtain ⟨r, hr1, hr2⟩ := hpb r₁ r₂ h'
      exact ⟨r, Prod.ext hr1 hr2⟩
    · rintro ⟨r, hr⟩
      have h1 : algebraMap R R₁ r = r₁ := congrArg Prod.fst hr
      have h2 : algebraMap R R₂ r = r₂ := congrArg Prod.snd hr
      rw [← h1, ← h2]
      change algebraMap R₁ R₀ (algebraMap R R₁ r) + -(algebraMap R₂ R₀ (algebraMap R R₂ r)) = 0
      rw [← IsScalarTower.algebraMap_apply R R₁ R₀, ← IsScalarTower.algebraMap_apply R R₂ R₀,
        add_neg_cancel]
  -- For any flat `M`, `M --iM--> (R₁ ⊗ M) × (R₂ ⊗ M) --pM--> R₀ ⊗ M → 0` is short exact
  have hses : ∀ {M : Type u} [AddCommGroup M] [Module R M] [Module.Flat R M],
      let iM : M →ₗ[R] ((R₁ ⊗[R] M) × (R₂ ⊗[R] M)) :=
        ((Algebra.linearMap R R₁).rTensor M |>.comp (TensorProduct.lid R M).symm.toLinearMap).prod
          ((Algebra.linearMap R R₂).rTensor M |>.comp (TensorProduct.lid R M).symm.toLinearMap)
      let pM : ((R₁ ⊗[R] M) × (R₂ ⊗[R] M)) →ₗ[R] (R₀ ⊗[R] M) :=
        (q₁.rTensor M).coprod (-(q₂.rTensor M))
      Function.Injective iM ∧ Function.Exact iM pM ∧ Function.Surjective pM ∧
        (∀ m : M, iM m = ((1 : R₁) ⊗ₜ[R] m, (1 : R₂) ⊗ₜ[R] m)) := by
    intro M _ _ _ iM pM
    let eP : ((R₁ × R₂) ⊗[R] M) ≃ₗ[R] ((R₁ ⊗[R] M) × (R₂ ⊗[R] M)) :=
      TensorProduct.prodLeft R R R₁ R₂ M
    have hi : iM = eP.toLinearMap.comp
        ((ιR.rTensor M).comp (TensorProduct.lid R M).symm.toLinearMap) := by
      ext m
      · change (algebraMap R R₁ 1) ⊗ₜ[R] m = (algebraMap R R₁ 1) ⊗ₜ[R] m; rfl
      · change (algebraMap R R₂ 1) ⊗ₜ[R] m = (algebraMap R R₂ 1) ⊗ₜ[R] m; rfl
    have hp : pM.comp eP.toLinearMap = πR.rTensor M := by
      refine TensorProduct.ext' fun ⟨r₁, r₂⟩ m ↦ ?_
      change q₁ r₁ ⊗ₜ[R] m + -(q₂ r₂ ⊗ₜ[R] m) = (q₁ r₁ + -q₂ r₂) ⊗ₜ[R] m
      rw [TensorProduct.add_tmul, TensorProduct.neg_tmul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hi]
      exact eP.injective.comp ((Module.Flat.rTensor_preserves_injective_linearMap ιR hιR_inj).comp
        (TensorProduct.lid R M).symm.injective)
    · rw [LinearMap.exact_iff]
      ext z
      rw [← eP.apply_symm_apply z, LinearMap.mem_ker]
      have h1 : pM (eP (eP.symm z)) = πR.rTensor M (eP.symm z) :=
        LinearMap.congr_fun hp (eP.symm z)
      rw [h1, ← LinearMap.mem_ker,
        (rTensor_exact M hex_R hπR_surj).linearMap_ker_eq, LinearMap.mem_range,
        LinearMap.mem_range]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨TensorProduct.lid R M w, ?_⟩
        simp only [hi, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hw]
      · rintro ⟨m, hm⟩
        rw [hi, LinearMap.comp_apply, LinearMap.comp_apply] at hm
        exact ⟨(TensorProduct.lid R M).symm m, eP.injective hm⟩
    · intro z
      obtain ⟨w, hw⟩ := LinearMap.rTensor_surjective M hπR_surj z
      exact ⟨eP w, (LinearMap.congr_fun hp w).trans hw⟩
    · intro m
      apply Prod.ext
      · change algebraMap R R₁ 1 ⊗ₜ[R] m = (1 : R₁) ⊗ₜ[R] m; rw [map_one]
      · change algebraMap R R₂ 1 ⊗ₜ[R] m = (1 : R₂) ⊗ₜ[R] m; rw [map_one]
  -- Helper for diagram chase: `H_k` map injectivity when `H_k(F) = 0`
  have hinj_chase : ∀ {A C D : Type u} [AddCommGroup A] [Module R A] [Module.Flat R A]
      [AddCommGroup C] [Module R C] [Module.Flat R C]
      [AddCommGroup D] [Module R D] [Module.Flat R D]
      (g : A →ₗ[R] C) (f : C →ₗ[R] D) (hex : Function.Exact g f),
      ∀ (x₁ : LinearMap.ker (f.baseChange R₁)) (x₂ : LinearMap.ker (f.baseChange R₂)),
      q₁.rTensor C x₁.1 - q₂.rTensor C x₂.1 ∈ LinearMap.range (g.baseChange R₀) →
      x₁.1 ∈ LinearMap.range (g.baseChange R₁) ∧ x₂.1 ∈ LinearMap.range (g.baseChange R₂) := by
    intro A C D _ _ _ _ _ _ _ _ _ g f hex x₁ x₂ ⟨y₀, hy₀⟩
    obtain ⟨y₂, hy₂⟩ := (LinearMap.rTensor_surjective A hq₂_lin_surj) y₀
    have hdiff_0 : q₁.rTensor C x₁.1 - q₂.rTensor C (x₂.1 + g.lTensor R₂ y₂) = 0 := by
      rw [map_add, ← lTensor_rTensor_apply, hy₂]
      have hy₀' : g.lTensor R₀ y₀ = q₁.rTensor C x₁.1 - q₂.rTensor C x₂.1 := hy₀
      rw [hy₀']
      abel
    have hmem_im : (x₁.1, x₂.1 + g.lTensor R₂ y₂) ∈
        LinearMap.ker ((q₁.rTensor C).coprod (-(q₂.rTensor C))) := by
      rw [LinearMap.mem_ker]
      simpa [sub_eq_add_neg] using hdiff_0
    obtain ⟨_, hC_ex, _, hiC⟩ := hses (M := C)
    obtain ⟨hD_inj, _, _, hiD⟩ := hses (M := D)
    rw [hC_ex.linearMap_ker_eq] at hmem_im
    obtain ⟨c, hc⟩ := hmem_im
    rw [hiC] at hc
    have hc1 : (1 : R₁) ⊗ₜ[R] c = x₁.1 := congrArg Prod.fst hc
    have hc2 : (1 : R₂) ⊗ₜ[R] c = x₂.1 + g.lTensor R₂ y₂ := congrArg Prod.snd hc
    have hx1_ker : f.lTensor R₁ x₁.1 = 0 := LinearMap.mem_ker.mp x₁.2
    have hx2_ker : f.lTensor R₂ x₂.1 = 0 := LinearMap.mem_ker.mp x₂.2
    have hfc : f c = 0 := by
      apply hD_inj
      rw [map_zero, hiD]
      apply Prod.ext
      · change (1 : R₁) ⊗ₜ[R] f c = 0
        have : (1 : R₁) ⊗ₜ[R] f c = f.lTensor R₁ ((1 : R₁) ⊗ₜ[R] c) := rfl
        rw [this, hc1, hx1_ker]
      · change (1 : R₂) ⊗ₜ[R] f c = 0
        have : (1 : R₂) ⊗ₜ[R] f c = f.lTensor R₂ ((1 : R₂) ⊗ₜ[R] c) := rfl
        rw [this, hc2, map_add, hx2_ker, zero_add]
        have hfg : f.comp g = 0 := by
          ext a; exact hex.apply_apply_eq_zero a
        have hfg2 : (f.lTensor R₂).comp (g.lTensor R₂) = 0 := by
          rw [← LinearMap.lTensor_comp, hfg, LinearMap.lTensor_zero]
        exact LinearMap.congr_fun hfg2 y₂
    obtain ⟨a, ha⟩ : c ∈ LinearMap.range g := by
      rw [← hex.linearMap_ker_eq]; exact hfc
    refine ⟨⟨(1 : R₁) ⊗ₜ[R] a, ?_⟩, ⟨(1 : R₂) ⊗ₜ[R] a - y₂, ?_⟩⟩
    · change (1 : R₁) ⊗ₜ[R] g a = x₁.1
      rw [ha, hc1]
    · change g.lTensor R₂ ((1 : R₂) ⊗ₜ[R] a - y₂) = x₂.1
      rw [map_sub]
      change (1 : R₂) ⊗ₜ[R] g a - g.lTensor R₂ y₂ = x₂.1
      rw [ha, hc2, add_sub_cancel_right]
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · -- Injectivity of `h1_map1 - h1_map2`
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    obtain ⟨x₁, hx₁⟩ := Submodule.Quotient.mk_surjective _ (a₁ - b₁)
    obtain ⟨x₂, hx₂⟩ := Submodule.Quotient.mk_surjective _ (a₂ - b₂)
    have hdiff : h1_map1 (Submodule.Quotient.mk x₁) - h1_map2 (Submodule.Quotient.mk x₂) = 0 := by
      rw [hx₁, hx₂, map_sub, map_sub]
      have h1 : h1_map1 a₁ - h1_map2 a₂ = h1_map1 b₁ - h1_map2 b₂ := heq
      rw [← sub_eq_zero] at h1
      rw [← h1]
      abel
    have hmem : q₁.rTensor F₁ x₁.1 - q₂.rTensor F₁ x₂.1 ∈ LinearMap.range (d₂.baseChange R₀) := by
      have hq : Submodule.Quotient.mk
          (p := complexBoundaries (d₂.baseChange R₀) (d₁.baseChange R₀))
          ⟨q₁.rTensor F₁ x₁.1 - q₂.rTensor F₁ x₂.1, by
            rw [LinearMap.mem_ker]
            change d₁.lTensor R₀ (q₁.rTensor F₁ x₁.1 - q₂.rTensor F₁ x₂.1) = 0
            have h1 : d₁.lTensor R₁ x₁.1 = 0 := LinearMap.mem_ker.mp x₁.2
            have h2 : d₁.lTensor R₂ x₂.1 = 0 := LinearMap.mem_ker.mp x₂.2
            rw [map_sub, lTensor_rTensor_apply, lTensor_rTensor_apply, h1, h2,
              map_zero, map_zero, sub_self]⟩ = 0 :=
        hdiff
      have hmem' := (Submodule.Quotient.mk_eq_zero _).mp hq
      exact hmem'
    obtain ⟨hx1_bd, hx2_bd⟩ := hinj_chase d₂ d₁ hex21 x₁ x₂ hmem
    have ha1 : a₁ = b₁ := sub_eq_zero.mp (by
      rw [← hx₁]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx1_bd)
    have ha2 : a₂ = b₂ := sub_eq_zero.mp (by
      rw [← hx₂]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx2_bd)
    exact Prod.ext ha1 ha2
  · -- Injectivity of `h2_map1 - h2_map2`
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    obtain ⟨x₁, hx₁⟩ := Submodule.Quotient.mk_surjective _ (a₁ - b₁)
    obtain ⟨x₂, hx₂⟩ := Submodule.Quotient.mk_surjective _ (a₂ - b₂)
    have hdiff : h2_map1 (Submodule.Quotient.mk x₁) - h2_map2 (Submodule.Quotient.mk x₂) = 0 := by
      rw [hx₁, hx₂, map_sub, map_sub]
      have h1 : h2_map1 a₁ - h2_map2 a₂ = h2_map1 b₁ - h2_map2 b₂ := heq
      rw [← sub_eq_zero] at h1
      rw [← h1]
      abel
    have hmem : q₁.rTensor F₂ x₁.1 - q₂.rTensor F₂ x₂.1 ∈ LinearMap.range (d₃.baseChange R₀) := by
      have hq : Submodule.Quotient.mk
          (p := complexBoundaries (d₃.baseChange R₀) (d₂.baseChange R₀))
          ⟨q₁.rTensor F₂ x₁.1 - q₂.rTensor F₂ x₂.1, by
            rw [LinearMap.mem_ker]
            change d₂.lTensor R₀ (q₁.rTensor F₂ x₁.1 - q₂.rTensor F₂ x₂.1) = 0
            have h1 : d₂.lTensor R₁ x₁.1 = 0 := LinearMap.mem_ker.mp x₁.2
            have h2 : d₂.lTensor R₂ x₂.1 = 0 := LinearMap.mem_ker.mp x₂.2
            rw [map_sub, lTensor_rTensor_apply, lTensor_rTensor_apply, h1, h2,
              map_zero, map_zero, sub_self]⟩ = 0 :=
        hdiff
      have hmem' := (Submodule.Quotient.mk_eq_zero _).mp hq
      exact hmem'
    obtain ⟨hx1_bd, hx2_bd⟩ := hinj_chase d₃ d₂ hex32 x₁ x₂ hmem
    have ha1 : a₁ = b₁ := sub_eq_zero.mp (by
      rw [← hx₁]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx1_bd)
    have ha2 : a₂ = b₂ := sub_eq_zero.mp (by
      rw [← hx₂]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx2_bd)
    exact Prod.ext ha1 ha2
  · -- Surjectivity of `h2_map1 - h2_map2` (uses `H₁(F) = 0`, i.e., `hex21`)
    intro z0
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z0
    obtain ⟨y₂, hy₂⟩ := LinearMap.rTensor_surjective F₂ hq₂_lin_surj z
    have hz_ker : d₂.lTensor R₀ z = 0 := LinearMap.mem_ker.mp hz
    have hd₂_zero : q₁.rTensor F₁ 0 - q₂.rTensor F₁ (d₂.lTensor R₂ y₂) = 0 := by
      rw [map_zero, zero_sub, ← lTensor_rTensor_apply, hy₂, hz_ker, neg_zero]
    obtain ⟨_, hF1_ex, _, hiF1⟩ := hses (M := F₁)
    obtain ⟨hF0_inj, _, _, hiF0⟩ := hses (M := F₀)
    have hmem1 : (0, d₂.lTensor R₂ y₂) ∈
        LinearMap.ker ((q₁.rTensor F₁).coprod (-(q₂.rTensor F₁))) := by
      rw [LinearMap.mem_ker]
      simpa [sub_eq_add_neg] using hd₂_zero
    rw [hF1_ex.linearMap_ker_eq] at hmem1
    obtain ⟨c₁, hc₁⟩ := hmem1
    rw [hiF1] at hc₁
    have hc1_1 : (1 : R₁) ⊗ₜ[R] c₁ = 0 := congrArg Prod.fst hc₁
    have hc1_2 : (1 : R₂) ⊗ₜ[R] c₁ = d₂.lTensor R₂ y₂ := congrArg Prod.snd hc₁
    have hd1_c1 : d₁ c₁ = 0 := by
      apply hF0_inj
      rw [map_zero, hiF0]
      apply Prod.ext
      · change (1 : R₁) ⊗ₜ[R] d₁ c₁ = 0
        have : (1 : R₁) ⊗ₜ[R] d₁ c₁ = d₁.lTensor R₁ ((1 : R₁) ⊗ₜ[R] c₁) := rfl
        rw [this, hc1_1, map_zero]
      · change (1 : R₂) ⊗ₜ[R] d₁ c₁ = 0
        have : (1 : R₂) ⊗ₜ[R] d₁ c₁ = d₁.lTensor R₂ ((1 : R₂) ⊗ₜ[R] c₁) := rfl
        rw [this, hc1_2]
        have h12 : d₁.comp d₂ = 0 := by ext x; exact hex21.apply_apply_eq_zero x
        have h12' : (d₁.lTensor R₂).comp (d₂.lTensor R₂) = 0 := by
          rw [← LinearMap.lTensor_comp, h12, LinearMap.lTensor_zero]
        exact LinearMap.congr_fun h12' y₂
    obtain ⟨c₂, hc₂⟩ : c₁ ∈ LinearMap.range d₂ := by
      rw [← hex21.linearMap_ker_eq]; exact hd1_c1
    let x₁ : LinearMap.ker (d₂.baseChange R₁) := ⟨(1 : R₁) ⊗ₜ[R] c₂, by
      rw [LinearMap.mem_ker]
      change (1 : R₁) ⊗ₜ[R] d₂ c₂ = 0
      rw [hc₂, hc1_1]⟩
    let x₂ : LinearMap.ker (d₂.baseChange R₂) := ⟨(1 : R₂) ⊗ₜ[R] c₂ - y₂, by
      rw [LinearMap.mem_ker]
      change d₂.lTensor R₂ ((1 : R₂) ⊗ₜ[R] c₂ - y₂) = 0
      rw [map_sub]
      change (1 : R₂) ⊗ₜ[R] d₂ c₂ - d₂.lTensor R₂ y₂ = 0
      rw [hc₂, hc1_2, sub_self]⟩
    refine ⟨(Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂), ?_⟩
    change Submodule.Quotient.mk (p := complexBoundaries (d₃.baseChange R₀) (d₂.baseChange R₀))
        ⟨q₁.rTensor F₂ x₁.1 - q₂.rTensor F₂ x₂.1, _⟩ =
      Submodule.Quotient.mk ⟨z, hz⟩
    congr 1
    apply Subtype.ext
    change q₁.rTensor F₂ ((1 : R₁) ⊗ₜ[R] c₂) - q₂.rTensor F₂ ((1 : R₂) ⊗ₜ[R] c₂ - y₂) = z
    rw [map_sub]
    have hq1_one : q₁.rTensor F₂ ((1 : R₁) ⊗ₜ[R] c₂) = (1 : R₀) ⊗ₜ[R] c₂ := by
      change algebraMap R₁ R₀ 1 ⊗ₜ[R] c₂ = (1 : R₀) ⊗ₜ[R] c₂
      rw [map_one]
    have hq2_one : q₂.rTensor F₂ ((1 : R₂) ⊗ₜ[R] c₂) = (1 : R₀) ⊗ₜ[R] c₂ := by
      change algebraMap R₂ R₀ 1 ⊗ₜ[R] c₂ = (1 : R₀) ⊗ₜ[R] c₂
      rw [map_one]
    rw [hq1_one, hq2_one, hy₂]
    abel

end FerrandHomologyChase

end AlgebraicGeometry.Scheme.Hom
