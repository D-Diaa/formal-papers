/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Hom
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Semisimple.HomDimension
import TauCeti.RingTheory.Semisimple.Multiplicity
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Gelfand--Graev Multiplicity One for Finite General Linear Groups

Abstract twisted Hecke algebra formalism, Gelfand--Kazhdan anti-involution commutativity
criterion, and Gelfand--Graev multiplicity one for `GL_n(𝔽_q)`, with concrete small-rank ground
evaluations and drop-one sharpness counterexamples when genericity is dropped.

## References
* I. M. Gelfand and M. I. Graev, Dokl. Akad. Nauk SSSR 147 (1962), 529--532, MR0148765.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. AMS 80 (1968), §§11, 14, MR0230728.
* R. W. Carter, *Finite Groups of Lie Type*, Wiley, 1985, §§1.17--1.19, 8.1, MR0794307.
-/

public section
namespace PaperLib.RepresentationTheory.GelfandGraev
open scoped MonoidAlgebra Pointwise
open TauCeti

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private abbrev UGL (n : ℕ) (R : Type*) [CommRing R] := upperUnitriangularGroup (Fin n) R

/-! ### Part 1: Abstract Gelfand--Graev Representation and Anti-Involution Criterion -/
section AbstractGelfandGraev
open Representation MonoidAlgebra
/-- The Gelfand--Graev representation `Γ_ψ = Ind_U^G ψ` induced from a linear character
`ψ : U →* ℂˣ`. -/
noncomputable abbrev gelfandGraevRep {G : Type*} [Group G] (U : Subgroup G)
    (ψ : U →* ℂˣ) : Representation ℂ G (IndV U.subtype (ofLinearCharacter ψ)) :=
  (ofLinearCharacter ψ).ind U.subtype

/-- The character averaging idempotent `e_ψ = |U|⁻¹ ∑_{u ∈ U} ψ(u)⁻¹ [u]` in `ℂ[G]`. -/
@[expose] noncomputable def gelfandGraevIdempotent {G : Type*} [Group G] (U : Subgroup G)
    [Fintype U] (ψ : U →* ℂˣ) : ℂ[G] :=
  ((Fintype.card U : ℂ)⁻¹) • ∑ u : U, single (u : G) ((ψ u)⁻¹ : ℂ)

/-- The `(U, ψ)`-isotypic (Whittaker) subspace `{v ∈ V | ∀ u ∈ U, π u v = ψ u • v}`. -/
@[expose] def whittakerSubmodule {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (U : Subgroup G) (ψ : U →* ℂˣ) (π : Representation ℂ G V) : Submodule ℂ V where
  carrier := {v : V | ∀ u : U, π u v = (ψ u : ℂ) • v}
  zero_mem' _ := by rw [map_zero, smul_zero]
  add_mem' hx hy u := by rw [map_add, smul_add, hx u, hy u]
  smul_mem' _ {_} hx u := by rw [map_smul, hx u, smul_comm]

private theorem ggIdem_eq_map {G : Type*} [Group G] (U : Subgroup G) [Fintype U] (ψ : U →* ℂˣ) :
    gelfandGraevIdempotent U ψ = mapDomainAlgHom ℂ ℂ U.subtype (charIdempotent ψ) := by
  rw [gelfandGraevIdempotent, charIdempotent_eq_sum, map_smul, map_sum,
    Nat.card_eq_fintype_card, Ring.inverse_eq_inv']
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    simp [mapDomainAlgHom_apply, mapDomain_single])

/-- Left and right absorption of elements `u₀ ∈ U` into the character idempotent `e_ψ`. -/
theorem single_mul_gelfandGraevIdempotent {G : Type*} [Group G] (U : Subgroup G) [Fintype U]
    (ψ : U →* ℂˣ) (u₀ : U) :
    single (u₀ : G) (1 : ℂ) * gelfandGraevIdempotent U ψ =
        (ψ u₀ : ℂ) • gelfandGraevIdempotent U ψ ∧
      gelfandGraevIdempotent U ψ * single (u₀ : G) (1 : ℂ) =
        (ψ u₀ : ℂ) • gelfandGraevIdempotent U ψ := by
  have hs : single (u₀ : G) (1 : ℂ) = mapDomainAlgHom ℂ ℂ U.subtype (single u₀ 1) := by
    simp [mapDomainAlgHom_apply, mapDomain_single]
  rw [ggIdem_eq_map, hs, ← map_mul, ← map_mul]
  exact ⟨by rw [single_mul_charIdempotent, map_smul], by rw [charIdempotent_mul_single, map_smul]⟩

/-- The character averaging element `e_ψ` is an idempotent in `ℂ[G]`. -/
theorem isIdempotentElem_gelfandGraevIdempotent {G : Type*} [Group G] (U : Subgroup G) [Fintype U]
    (ψ : U →* ℂˣ) : IsIdempotentElem (gelfandGraevIdempotent U ψ) := by
  rw [ggIdem_eq_map]
  exact (isIdempotentElem_charIdempotent ψ).map (mapDomainAlgHom ℂ ℂ U.subtype)

/-- Action of `u ∈ U` on the canonical cyclic generator `1 ⊗ 1` of `Γ_ψ`. -/
theorem gelfandGraevRep_apply_generator {G : Type*} [Group G] (U : Subgroup G) (ψ : U →* ℂˣ)
    (u : U) :
    gelfandGraevRep U ψ u (IndV.mk U.subtype (ofLinearCharacter ψ) 1 (1 : ℂ)) =
      (ψ u : ℂ) • IndV.mk U.subtype (ofLinearCharacter ψ) 1 (1 : ℂ) := by
  have hrel := Coinvariants.mk_self_apply (tprod ((leftRegular ℂ G).comp U.subtype)
    (ofLinearCharacter ψ)) u⁻¹ (single (1 : G) (1 : ℂ) ⊗ₜ[ℂ] (ψ u : ℂ))
  have hlr : leftRegular ℂ G (u : G)⁻¹ (single (1 : G) (1 : ℂ)) = single (u : G)⁻¹ 1 := by
    simp [leftRegular]
  rw [tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Subgroup.coe_inv, hlr, ofLinearCharacter_apply, map_inv, Units.val_inv_eq_inv_val,
    inv_mul_cancel₀ (Units.ne_zero _)] at hrel
  rw [show gelfandGraevRep U ψ u _ = IndV.mk U.subtype (ofLinearCharacter ψ) (u : G)⁻¹ 1 by
      simp [gelfandGraevRep],
    show IndV.mk U.subtype (ofLinearCharacter ψ) (u : G)⁻¹ 1 =
      IndV.mk U.subtype (ofLinearCharacter ψ) 1 (ψ u : ℂ) from hrel, ← map_smul]
  simp

/-- **Frobenius reciprocity** for `Γ_ψ`: evaluation at the cyclic generator identifies
`Hom_G(Γ_ψ, π)` with `whittakerSubmodule U ψ π`. -/
@[expose] noncomputable def intertwiningMapGelfandGraevEquivWhittaker {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (U : Subgroup G) (ψ : U →* ℂˣ) (π : Representation ℂ G V) :
    IntertwiningMap (gelfandGraevRep U ψ) π ≃ₗ[ℂ] whittakerSubmodule U ψ π where
  toFun f := ⟨f (IndV.mk U.subtype (ofLinearCharacter ψ) 1 1),
    fun u ↦ by rw [← f.isIntertwining, gelfandGraevRep_apply_generator, map_smul]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun w :=
    { toLinearMap := Coinvariants.lift _ (TensorProduct.lift <| (Finsupp.lift _ _ _ fun h : G ↦
          π h⁻¹ ∘ₗ LinearMap.toSpanSingleton ℂ V w.1) ∘ₗ (coeffLinearEquiv ℂ).toLinearMap)
        fun u ↦ by
          apply TensorProduct.ext; apply lhom_ext'; intro h; ext
          have hw : π (u : G)⁻¹ w.1 = ((ψ u : ℂ))⁻¹ • w.1 := by
            simpa [map_inv, Units.val_inv_eq_inv_val] using w.2 u⁻¹
          simp [leftRegular, ofMulAction_single, mul_inv_rev, hw, smul_smul]
      isIntertwining' g := by
        apply IndV.hom_ext; intro h; ext; simp [gelfandGraevRep, mul_inv_rev, map_mul] }
  left_inv f := by
    apply IntertwiningMap.ext; apply IndV.hom_ext; intro h; ext
    have h1 : f (gelfandGraevRep U ψ h⁻¹ (IndV.mk U.subtype (ofLinearCharacter ψ) 1 1)) =
        π h⁻¹ (f (IndV.mk U.subtype (ofLinearCharacter ψ) 1 1)) := by rw [← f.isIntertwining]
    simpa [gelfandGraevRep] using h1.symm
  right_inv _ := Subtype.ext (by simp)

/-- **Hecke corner isomorphism**: `(e_ψ ℂ[G] e_ψ)ᵐᵒᵖ ≃ₐ[ℂ] End_G(Γ_ψ)`. -/
@[expose] noncomputable def heckeCornerAlgEquivEndGelfandGraev {G : Type*} [Group G]
    (U : Subgroup G) [Fintype U] (ψ : U →* ℂˣ) :
    ((isIdempotentElem_gelfandGraevIdempotent U ψ).Corner)ᵐᵒᵖ ≃ₐ[ℂ]
      IntertwiningMap (gelfandGraevRep U ψ) (gelfandGraevRep U ψ) := by
  let e := gelfandGraevIdempotent U ψ
  let he := isIdempotentElem_gelfandGraevIdempotent U ψ
  let v0 := IndV.mk U.subtype (ofLinearCharacter ψ) 1 (1 : ℂ)
  let v0' : (gelfandGraevRep U ψ).asModule := (gelfandGraevRep U ψ).asModuleEquiv.symm v0
  have hlr (g : G) (a : ℂ[G]) : leftRegular ℂ G g a = single g (1 : ℂ) * a := by
    simpa [leftRegular, asAlgebraHom_single_one] using
      asAlgebraHom_ofMulAction_smul_eq_mul (k := ℂ) (G := G) (single g 1) a
  let α := (intertwiningMapGelfandGraevEquivWhittaker U ψ (leftRegular ℂ G)).symm
    ⟨e, fun u ↦ by rw [hlr]; exact (single_mul_gelfandGraevIdempotent U ψ u).1⟩
  have hα0 : α v0 = e := congrArg Subtype.val
    ((intertwiningMapGelfandGraevEquivWhittaker U ψ _).apply_symm_apply _)
  have hα_smul (a : ℂ[G]) (v : (gelfandGraevRep U ψ).asModule) :
      α ((gelfandGraevRep U ψ).asModuleEquiv (a • v)) =
        a * α ((gelfandGraevRep U ψ).asModuleEquiv v) := by
    have h := congrArg (leftRegular ℂ G).asModuleEquiv
      ((IntertwiningMap.equivLinearMapAsModule _ _ α).map_smul a v)
    rw [asModuleEquiv_map_smul] at h
    exact (show α ((gelfandGraevRep U ψ).asModuleEquiv (a • v)) = (leftRegular ℂ G).asAlgebraHom a
      (α ((gelfandGraevRep U ψ).asModuleEquiv v)) from h).trans
        (asAlgebraHom_ofMulAction_smul_eq_mul a _)
  have hv0 : e • v0' = v0' := (gelfandGraevRep U ψ).asModuleEquiv.injective <| by
    simp only [e, gelfandGraevIdempotent, smul_assoc, Finset.sum_smul, map_smul, map_sum, v0',
      LinearEquiv.apply_symm_apply]
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [asModuleEquiv_map_smul, asAlgebraHom_single,
        LinearMap.smul_apply, LinearEquiv.apply_symm_apply, gelfandGraevRep_apply_generator,
        smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul], Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have hmk (h : G) : IndV.mk U.subtype (ofLinearCharacter ψ) h 1 = gelfandGraevRep U ψ h⁻¹ v0 := by
    simp [gelfandGraevRep, v0]
  have hα_mem (w) : α w ∈ (Ideal.span {e} : Ideal ℂ[G]) := Ideal.mem_span_singleton'.mpr ⟨α w,
    congrArg (fun f : _ →ₗ[ℂ] ℂ[G] ↦ f w) (show (LinearMap.mulRight ℂ e).comp α.toLinearMap =
      α.toLinearMap by apply IndV.hom_ext; intro h; ext; simp only [LinearMap.comp_apply,
        LinearMap.mulRight_apply, IntertwiningMap.coe_toLinearMap, hmk, α.isIntertwining, hα0,
        hlr, mul_assoc]; rw [show e * e = e from he.eq])⟩
  let eIdeal : (gelfandGraevRep U ψ).asModule ≃ₗ[ℂ[G]] (Ideal.span {e} : Ideal ℂ[G]) :=
    { toFun := fun w ↦ ⟨α ((gelfandGraevRep U ψ).asModuleEquiv w), hα_mem _⟩
      invFun := fun a ↦ (a : ℂ[G]) • v0'
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun a w ↦ Subtype.ext (hα_smul a w)
      left_inv := fun w ↦ (gelfandGraevRep U ψ).asModuleEquiv.injective <| by
        let act : _ →ₗ[ℂ] IndV U.subtype (ofLinearCharacter ψ) :=
          { toFun := fun x ↦ (gelfandGraevRep U ψ).asModuleEquiv (α x • v0')
            map_add' := fun _ _ ↦ by rw [map_add, add_smul, map_add]
            map_smul' := fun c x ↦ by
              change (gelfandGraevRep U ψ).asModuleEquiv (α (c • x) • v0') = _
              rw [map_smul α c x, smul_assoc, map_smul]; rfl }
        exact congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((gelfandGraevRep U ψ).asModuleEquiv w))
          (show act = LinearMap.id by
            apply IndV.hom_ext; intro h; ext
            simp only [act, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.id_apply, hmk, α.isIntertwining, hα0, hlr]
            rw [mul_smul, hv0, asModuleEquiv_map_smul, asAlgebraHom_single_one,
              LinearEquiv.apply_symm_apply])
      right_inv := fun a ↦ Subtype.ext <| by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp a.2
        change α ((gelfandGraevRep U ψ).asModuleEquiv ((a : ℂ[G]) • v0')) = (a : ℂ[G])
        rw [hα_smul, LinearEquiv.apply_symm_apply, hα0, ← hr, mul_assoc,
          show e * e = e from he.eq] }
  let eRing : he.Cornerᵐᵒᵖ ≃+* Module.End ℂ[G] (Ideal.span {e} : Ideal ℂ[G]) :=
    { toFun := fun x ↦ (he.endSpanSingletonRingEquiv.symm x.unop).unop
      invFun := fun f ↦ MulOpposite.op (he.endSpanSingletonRingEquiv (MulOpposite.op f))
      left_inv := fun _ ↦ (by simp)
      right_inv := fun _ ↦ (by simp)
      map_mul' := fun _ _ ↦ (by simp)
      map_add' := fun _ _ ↦ (by simp) }
  exact (AlgEquiv.ofRingEquiv (f := eRing) fun c ↦ by
    ext a
    have ha : (a : ℂ[G]) * gelfandGraevIdempotent U ψ = (a : ℂ[G]) := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp a.2; rw [← hr, mul_assoc, he.eq]
    simp [eRing, Algebra.algebraMap_eq_smul_one, ha]).trans
    ((eIdeal.symm.conjAlgEquiv ℂ).trans (IntertwiningMap.equivAlgEnd (gelfandGraevRep U ψ)).symm)

/-- **Anti-involution criterion for commutativity of twisted Hecke algebras**. -/
theorem commute_endGelfandGraev_of_antiInvolution {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) (ψ : U →* ℂˣ) (τ : G → G)
    (hτ_mul : ∀ g h : G, τ (g * h) = τ h * τ g) (hτ_inv : ∀ g : G, τ (τ g) = g)
    (hτ_U : ∀ u : G, u ∈ U → τ u ∈ U) (hτ_ψ : ∀ u : U, ψ ⟨τ u, hτ_U u u.2⟩ = ψ u)
    (hsupp : ∀ g : G, (∃ u₁ u₂ : U, (u₁ : G) * g = g * u₂ ∧ ψ u₁ ≠ ψ u₂) ∨
      (∃ u₁ u₂ : U, τ g = (u₁ : G) * g * u₂ ∧ ψ u₁ * ψ u₂ = 1)) :
    ∀ f₁ f₂ : IntertwiningMap (gelfandGraevRep U ψ) (gelfandGraevRep U ψ), f₁ * f₂ = f₂ * f₁ := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite U
  let he := isIdempotentElem_gelfandGraevIdempotent U ψ
  have hcm (g x : G) (c : ℂ) (a : ℂ[G]) : (single g c * a).coeff (g * x) = c * a.coeff x ∧
      (a * single g c).coeff (x * g) = a.coeff x * c := by
    induction a using induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [mul_add, add_mul, coeff_add, h₁, h₂]
    | single h r =>
      simp only [single_mul_single, coeff_single]; by_cases hh : h = x
      · subst hh; simp
      · simp [hh]
  let Θ : ℂ[G] →ₗ[ℂ] ℂ[G] := mapDomainLinearMap ℂ ℂ τ
  have hΘ_c (a : ℂ[G]) (g : G) : (Θ a).coeff g = a.coeff (τ g) := by
    induction a using induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [map_add, coeff_add, hx, hy]
    | single h c =>
      simp only [Θ, mapDomainLinearMap_single, coeff_single]
      by_cases h1 : τ h = g
      · rw [h1, show h = τ g by rw [← h1, hτ_inv]]; simp
      · simp [h1, show h ≠ τ g from fun heq ↦ h1 (by rw [heq, hτ_inv])]
  have hΘ_m (a b : ℂ[G]) : Θ (a * b) = Θ b * Θ a := by
    induction a using induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [add_mul, mul_add, map_add, hx, hy]
    | single g c =>
      induction b using induction_linear with
      | zero => simp
      | add _ _ hx hy => simp [mul_add, add_mul, map_add, hx, hy]
      | single h d =>
        simp only [Θ, single_mul_single, mapDomainLinearMap_single, hτ_mul, mul_comm c d]
  have hcl (a : he.Corner) (u : U) (g : G) :
      a.val.coeff ((u : G) * g) = ((ψ u : ℂ))⁻¹ * a.val.coeff g := by
    have h1 : single (u : G) (1 : ℂ) * a.val = (ψ u : ℂ) • a.val := by
      rw [← he.mul_corner_val a, ← mul_assoc, (single_mul_gelfandGraevIdempotent U ψ u).1,
        smul_mul_assoc, he.mul_corner_val a]
    have h2 := congrArg (fun x : ℂ[G] ↦ ((ψ u : ℂ))⁻¹ * x.coeff ((u : G) * g)) h1.symm
    rwa [(hcm _ _ _ _).1, one_mul, coeff_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero _), one_mul] at h2
  have hcr (a : he.Corner) (g : G) (u : U) :
      a.val.coeff (g * (u : G)) = a.val.coeff g * ((ψ u : ℂ))⁻¹ := by
    have h1 : a.val * single (u : G) (1 : ℂ) = (ψ u : ℂ) • a.val := by
      rw [← he.corner_val_mul a, mul_assoc, (single_mul_gelfandGraevIdempotent U ψ u).2,
        mul_smul_comm, he.corner_val_mul a]
    have h2 := congrArg (fun x : ℂ[G] ↦ x.coeff (g * (u : G)) * ((ψ u : ℂ))⁻¹) h1.symm
    rwa [(hcm _ _ _ _).2, mul_one, coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm (ψ u : ℂ),
      mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one] at h2
  have hzero (a : he.Corner) (g : G) (u₁ u₂ : U) (heq : (u₁ : G) * g = g * u₂)
      (hne : ψ u₁ ≠ ψ u₂) : a.val.coeff g = 0 := by
    have hv := congrArg (fun x ↦ a.val.coeff x) heq; rw [hcl, hcr] at hv
    exact (mul_eq_zero.mp (show (((ψ u₁ : ℂ))⁻¹ - ((ψ u₂ : ℂ))⁻¹) * a.val.coeff g = 0 by
      linear_combination hv)).resolve_left fun hd ↦
        hne (Units.ext (inv_injective (sub_eq_zero.mp hd)))
  have hfix (a : he.Corner) : Θ a.val = a.val := by
    apply coeff_injective; ext g; rw [hΘ_c]
    rcases hsupp g with ⟨u₁, u₂, heq, hne⟩ | ⟨u₁, u₂, hτg, hprod⟩
    · rw [hzero a (τ g) ⟨τ u₂, hτ_U u₂ u₂.2⟩ ⟨τ u₁, hτ_U u₁ u₁.2⟩
        (by simpa [hτ_mul] using (congrArg τ heq).symm) (by simpa [hτ_ψ] using hne.symm),
        hzero a g u₁ u₂ heq hne]
    · rw [hτg, hcr, hcl, mul_right_comm, ← mul_inv, ← Units.val_mul, hprod, Units.val_one, inv_one,
        one_mul]
  let e := heckeCornerAlgEquivEndGelfandGraev U ψ
  intro f₁ f₂; obtain ⟨x₁, rfl⟩ := e.surjective f₁; obtain ⟨x₂, rfl⟩ := e.surjective f₂
  rw [← map_mul, ← map_mul]; refine congrArg e (MulOpposite.unop_injective (Subtype.ext ?_))
  calc (x₂.unop * x₁.unop).val = Θ (x₂.unop.val * x₁.unop.val) := (hfix _).symm
    _ = Θ x₁.unop.val * Θ x₂.unop.val := hΘ_m _ _
    _ = (x₁.unop * x₂.unop).val := by rw [hfix, hfix]; rfl

private theorem exists_gg_decomp.{u} {G : Type u} [Group G] [Finite G] (U : Subgroup G)
    (ψ : U →* ℂˣ) : ∃ (r : ℕ) (m : Fin r → Ideal ℂ[G]), (∀ i, (m i).IsMaximal) ∧
      Nonempty ((gelfandGraevRep U ψ).asModule ≃ₗ[ℂ[G]] ∀ i : Fin r, ℂ[G] ⧸ m i) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite U
  have : NeZero (Nat.card G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero)⟩
  have : Module.Finite ℂ (TensorProduct ℂ ℂ[G] ℂ) := inferInstance
  have : FiniteDimensional ℂ (gelfandGraevRep U ψ).asModule :=
    Module.Finite.equiv (gelfandGraevRep U ψ).asModuleEquiv.symm
  have : Module.Finite ℂ[G] (gelfandGraevRep U ψ).asModule :=
    Module.Finite.of_restrictScalars_finite ℂ ℂ[G] _
  exact IsSemisimpleModule.exists_linearEquiv_pi_quotient (R := ℂ[G]) _

private theorem gg_finrank_eq.{u, v} {G : Type u} [Group G] [Finite G] {U : Subgroup G}
    {ψ : U →* ℂˣ} {r : ℕ} {m : Fin r → Ideal ℂ[G]} (hm : ∀ i, (m i).IsMaximal)
    (eD : (gelfandGraevRep U ψ).asModule ≃ₗ[ℂ[G]] ∀ i : Fin r, ℂ[G] ⧸ m i)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) [hπ : π.IsIrreducible] :
    Module.finrank ℂ (IntertwiningMap (gelfandGraevRep U ψ) π) =
      Nat.card {i : Fin r // Nonempty (π.asModule ≃ₗ[ℂ[G]] (ℂ[G] ⧸ m i))} := by
  classical
  let _ := Fintype.ofFinite G
  have : ∀ i, IsSimpleModule ℂ[G] (ℂ[G] ⧸ m i) := fun i ↦
    isSimpleModule_iff_isCoatom.mpr (hm i).out
  have : ∀ i, FiniteDimensional ℂ (ℂ[G] ⧸ m i) := fun _ ↦ inferInstance
  have : IsSimpleModule ℂ[G] π.asModule := (irreducible_iff_isSimpleModule_asModule π).mp hπ
  have : FiniteDimensional ℂ π.asModule := Module.Finite.trans ℂ[G] π.asModule
  have : IsSemisimpleModule ℂ[G] (gelfandGraevRep U ψ).asModule := IsSemisimpleModule.congr eD
  rw [(IntertwiningMap.equivLinearMapAsModule (gelfandGraevRep U ψ) π).finrank_eq,
    finrank_linearMap_comm_of_isSemisimpleModule (k := ℂ) (A := ℂ[G]) _ π.asModule,
    finrank_linearMap_eq_natCard_of_linearEquiv_pi eD]

/-- Commutativity of `End_G(Γ_ψ)` implies multiplicity one `dim_ℂ Hom_G(Γ_ψ, π) ≤ 1` for every
irreducible complex representation `π` in an arbitrary universe. -/
theorem finrank_intertwiningMap_gelfandGraev_le_one_of_commute.{u, v} {G : Type u} [Group G]
    [Finite G] (U : Subgroup G) (ψ : U →* ℂˣ)
    (hcomm : ∀ f₁ f₂ : IntertwiningMap (gelfandGraevRep U ψ) (gelfandGraevRep U ψ),
      f₁ * f₂ = f₂ * f₁)
    (V : Type v) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) [π.IsIrreducible] :
    Module.finrank ℂ (IntertwiningMap (gelfandGraevRep U ψ) π) ≤ 1 := by
  classical
  obtain ⟨r, m, hm, ⟨eD⟩⟩ := exists_gg_decomp U ψ
  let N (i : Fin r) : Type u := ℂ[G] ⧸ m i
  have : ∀ i, IsSimpleModule ℂ[G] (N i) := fun i ↦ isSimpleModule_iff_isCoatom.mpr (hm i).out
  rw [gg_finrank_eq hm eD π]; by_contra hgt; push Not at hgt
  have : Nontrivial {i : Fin r // Nonempty (π.asModule ≃ₗ[ℂ[G]] N i)} :=
    Finite.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨⟨i₀, ⟨e₀⟩⟩, ⟨i₁, ⟨e₁⟩⟩, hne⟩ :=
    exists_pair_ne {i : Fin r // Nonempty (π.asModule ≃ₗ[ℂ[G]] N i)}
  have hi01 : i₀ ≠ i₁ := fun h ↦ hne (Subtype.ext h); let e10 := e₁.symm.trans e₀
  let φ₁ : (∀ i, N i) →ₗ[ℂ[G]] (∀ i, N i) := (LinearMap.single ℂ[G] N i₀).comp (LinearMap.proj i₀)
  let φ₂ : (∀ i, N i) →ₗ[ℂ[G]] (∀ i, N i) :=
    (LinearMap.single ℂ[G] N i₀).comp (e10.toLinearMap.comp (LinearMap.proj i₁))
  let eEnd := (IntertwiningMap.equivAlgEnd (gelfandGraevRep U ψ)).trans (eD.conjAlgEquiv ℂ)
  have h12 : φ₁ * φ₂ = φ₂ * φ₁ := by
    simpa [map_mul] using congrArg eEnd (hcomm (eEnd.symm φ₁) (eEnd.symm φ₂))
  have : Nontrivial (N i₁) := IsSimpleModule.nontrivial ℂ[G] (N i₁)
  obtain ⟨z0, hz0⟩ := exists_ne (0 : N i₁)
  have hval := congrArg (fun φ : Module.End ℂ[G] (∀ i, N i) ↦ φ (Pi.single i₁ z0) i₀) h12
  simp only [mul_apply_eq_comp, φ₁, φ₂, LinearMap.comp_apply, LinearMap.single_apply,
    LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi01.symm, map_zero] at hval
  exact hz0 (e10.map_eq_zero_iff.mp hval)

/-- **Equivalence between Hecke commutativity and multiplicity one**. -/
theorem gelfandGraev_multiplicity_one_iff_commute_end.{u} {G : Type u} [Group G] [Finite G]
    (U : Subgroup G) (ψ : U →* ℂˣ) :
    (∀ f₁ f₂ : IntertwiningMap (gelfandGraevRep U ψ) (gelfandGraevRep U ψ), f₁ * f₂ = f₂ * f₁) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) [π.IsIrreducible],
        Module.finrank ℂ (IntertwiningMap (gelfandGraevRep U ψ) π) ≤ 1 := by
  refine ⟨fun hcomm V _ _ π _ ↦
    finrank_intertwiningMap_gelfandGraev_le_one_of_commute U ψ hcomm V π, fun hmult ↦ ?_⟩
  classical
  let _ := Fintype.ofFinite G; obtain ⟨r, m, hm, ⟨eD⟩⟩ := exists_gg_decomp U ψ
  let N (i : Fin r) : Type u := ℂ[G] ⧸ m i
  have : ∀ i, IsSimpleModule ℂ[G] (N i) := fun i ↦ isSimpleModule_iff_isCoatom.mpr (hm i).out
  have : ∀ i, FiniteDimensional ℂ (N i) := fun _ ↦ inferInstance
  have hdisj (i j : Fin r) (hij : i ≠ j) : IsEmpty (N i ≃ₗ[ℂ[G]] N j) := by
    rw [isEmpty_iff]; rintro eij
    let πi := ofModule' (k := ℂ) (G := G) (N i)
    let eπ := ofModule'AsModuleEquiv (k := ℂ) (G := G) (N i)
    have : πi.IsIrreducible := (isIrreducible_ofModule'_iff (N i)).mpr inferInstance
    have hle1 := hmult (N i) πi; rw [gg_finrank_eq hm eD πi] at hle1
    have hcard2 : 1 < Nat.card {k : Fin r // Nonempty (πi.asModule ≃ₗ[ℂ[G]] N k)} := by
      rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
      exact ⟨⟨i, ⟨eπ⟩⟩, ⟨j, ⟨eπ.trans eij⟩⟩, fun h ↦ hij (congrArg Subtype.val h)⟩
    change Nat.card {k : Fin r // Nonempty (πi.asModule ≃ₗ[ℂ[G]] N k)} ≤ 1 at hle1; omega
  have hdiag (φ : (∀ i, N i) →ₗ[ℂ[G]] (∀ i, N i)) (i : Fin r) :
      ∃ c : ℂ, ∀ z : N i, φ (Pi.single i z) = Pi.single i (c • z) := by
    refine ⟨endAlgEquivSelfOfIsSimpleModule (k := ℂ) (A := ℂ[G]) (S := N i)
      ((LinearMap.proj i).comp (φ.comp (LinearMap.single ℂ[G] N i))), fun z ↦ ?_⟩
    ext k; by_cases hk : k = i
    · subst hk; simp
    · simpa [Pi.single_eq_of_ne hk] using congrArg (fun f ↦ f z)
        (hom_eq_zero_of_isEmpty_linearEquiv (hdisj i k (Ne.symm hk))
          ((LinearMap.proj k).comp (φ.comp (LinearMap.single ℂ[G] N i))))
  let eEnd := (IntertwiningMap.equivAlgEnd (gelfandGraevRep U ψ)).trans (eD.conjAlgEquiv ℂ)
  intro f₁ f₂; apply eEnd.injective; rw [map_mul, map_mul]; apply LinearMap.ext; intro x
  rw [show x = ∑ i : Fin r, Pi.single i (x i) by ext k; simp [Finset.sum_apply],
    mul_apply_eq_comp, mul_apply_eq_comp, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨c₁, hc₁⟩ := hdiag (eEnd f₁) i; obtain ⟨c₂, hc₂⟩ := hdiag (eEnd f₂) i
  rw [hc₂ (x i), hc₁ (x i), hc₁ (c₂ • x i), hc₂ (c₁ • x i), smul_smul, smul_smul, mul_comm]

/-- Conjugating an anti-involution by an element `t ∈ N_G(U)` transfers Hecke commutativity from
a standard character `ψ'` to `ψ(u) = ψ'(t u t⁻¹)`. -/
theorem commute_endGelfandGraev_of_conj_antiInvolution {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) (ψ ψ' : U →* ℂˣ) (t : G)
    (ht_U : ∀ u : G, u ∈ U → t * u * t⁻¹ ∈ U) (ht_U_inv : ∀ u : G, u ∈ U → t⁻¹ * u * t ∈ U)
    (ht_ψ : ∀ u : U, ψ' ⟨t * u * t⁻¹, ht_U u u.2⟩ = ψ u)
    (τ : G → G) (hτ_mul : ∀ g h : G, τ (g * h) = τ h * τ g) (hτ_inv : ∀ g : G, τ (τ g) = g)
    (hτ_U : ∀ u : G, u ∈ U → τ u ∈ U) (hτ_ψ : ∀ u : U, ψ' ⟨τ u, hτ_U u u.2⟩ = ψ' u)
    (hsupp : ∀ g : G, (∃ u₁ u₂ : U, (u₁ : G) * g = g * u₂ ∧ ψ' u₁ ≠ ψ' u₂) ∨
      (∃ u₁ u₂ : U, τ g = (u₁ : G) * g * u₂ ∧ ψ' u₁ * ψ' u₂ = 1)) :
    ∀ f₁ f₂ : IntertwiningMap (gelfandGraevRep U ψ) (gelfandGraevRep U ψ), f₁ * f₂ = f₂ * f₁ := by
  let τ' : G → G := fun g ↦ t⁻¹ * τ (t * g * t⁻¹) * t
  have hτ'_U (u : G) (hu : u ∈ U) : τ' u ∈ U := ht_U_inv _ (hτ_U _ (ht_U u hu))
  have hback (u : U) : ψ ⟨t⁻¹ * u * t, ht_U_inv _ u.2⟩ = ψ' u := by
    rw [← ht_ψ ⟨t⁻¹ * u * t, ht_U_inv _ u.2⟩]; congr 1; ext; group
  refine commute_endGelfandGraev_of_antiInvolution U ψ τ'
    (fun g h ↦ by dsimp only [τ']; rw [show t * (g * h) * t⁻¹ = (t * g * t⁻¹) * (t * h * t⁻¹) by
      group, hτ_mul]; group)
    (fun g ↦ by dsimp only [τ']; rw [show t * (t⁻¹ * τ (t * g * t⁻¹) * t) * t⁻¹ = τ (t * g * t⁻¹)
      by group, hτ_inv]; group)
    hτ'_U (fun u ↦ by rw [← ht_ψ ⟨τ' u, hτ'_U u u.2⟩,
      show (⟨t * τ' u * t⁻¹, ht_U _ (hτ'_U u u.2)⟩ : U) = ⟨τ (t * u * t⁻¹), hτ_U _ (ht_U u u.2)⟩
        by ext; dsimp only [τ']; group,
      hτ_ψ ⟨t * u * t⁻¹, ht_U u u.2⟩, ht_ψ u]) fun g ↦ ?_
  rcases hsupp (t * g * t⁻¹) with ⟨u₁, u₂, heq, hne⟩ | ⟨u₁, u₂, hτg, hprod⟩
  · exact Or.inl ⟨⟨t⁻¹ * u₁ * t, ht_U_inv _ u₁.2⟩, ⟨t⁻¹ * u₂ * t, ht_U_inv _ u₂.2⟩,
      by simpa [mul_assoc] using congrArg (fun x ↦ t⁻¹ * x * t) heq, by rwa [hback, hback]⟩
  · exact Or.inr ⟨⟨t⁻¹ * u₁ * t, ht_U_inv _ u₁.2⟩, ⟨t⁻¹ * u₂ * t, ht_U_inv _ u₂.2⟩,
      by simp only [τ', hτg]; group, by rwa [hback, hback]⟩

/-- Double-coset reduction: if every `ψ`-compatible representative `m` of `U m U` is fixed by `τ`,
then every element `g = u₁ m u₂` satisfies the anti-involution support dichotomy. -/
theorem doubleCoset_support_of_fixed_rep {G : Type*} [Group G] (U : Subgroup G) (ψ : U →* ℂˣ)
    (τ : G → G) (hτ_mul : ∀ g h : G, τ (g * h) = τ h * τ g) (hτ_U : ∀ u : G, u ∈ U → τ u ∈ U)
    (hτ_ψ : ∀ u : U, ψ ⟨τ u, hτ_U u u.2⟩ = ψ u) {g m : G} (u₁ u₂ : U)
    (hg : g = (u₁ : G) * m * u₂)
    (hm : (∀ v₁ v₂ : U, (v₁ : G) * m = m * v₂ → ψ v₁ = ψ v₂) → τ m = m) :
    (∃ w₁ w₂ : U, (w₁ : G) * g = g * w₂ ∧ ψ w₁ ≠ ψ w₂) ∨
    (∃ w₁ w₂ : U, τ g = (w₁ : G) * g * w₂ ∧ ψ w₁ * ψ w₂ = 1) := by
  rw [hg]; by_cases hbad : ∃ v₁ v₂ : U, (v₁ : G) * m = m * v₂ ∧ ψ v₁ ≠ ψ v₂
  · left; obtain ⟨v₁, v₂, hvm, hne⟩ := hbad
    refine ⟨u₁ * v₁ * u₁⁻¹, u₂⁻¹ * v₂ * u₂, ?_,
      by simpa [map_mul, map_inv, mul_comm, mul_left_comm] using hne⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc (u₁ : G) * v₁ * (u₁ : G)⁻¹ * ((u₁ : G) * m * u₂) =
          (u₁ : G) * ((v₁ : G) * m) * u₂ := by group
      _ = (u₁ : G) * (m * v₂) * u₂ := by rw [hvm]
      _ = (u₁ : G) * m * u₂ * ((u₂ : G)⁻¹ * v₂ * u₂) := by group
  · push Not at hbad; right
    refine ⟨⟨τ u₂, hτ_U u₂ u₂.2⟩ * u₁⁻¹, u₂⁻¹ * ⟨τ u₁, hτ_U u₁ u₁.2⟩,
      by simp only [Subgroup.coe_mul, Subgroup.coe_inv, hτ_mul, hm hbad]; group,
      by simp only [map_mul, map_inv, hτ_ψ]
         rw [mul_assoc, mul_left_comm (ψ u₁)⁻¹, ← mul_assoc]; simp⟩

/-- A nontrivial character `ψ` of `U` admits no nonzero `G`-intertwining map from `Γ_ψ` to the
trivial representation `1_G`. -/
theorem finrank_intertwiningMap_gelfandGraev_trivial_eq_zero {G : Type*} [Group G]
    (U : Subgroup G) (ψ : U →* ℂˣ) (hψ : ∃ u : U, ψ u ≠ 1) :
    Module.finrank ℂ
      (IntertwiningMap (gelfandGraevRep U ψ) (Representation.trivial ℂ G ℂ)) = 0 := by
  rw [(intertwiningMapGelfandGraevEquivWhittaker U ψ (Representation.trivial ℂ G ℂ)).finrank_eq]
  have hsub : Subsingleton (whittakerSubmodule U ψ (Representation.trivial ℂ G ℂ)) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    obtain ⟨u, hu⟩ := hψ
    have h0 (z : whittakerSubmodule U ψ (Representation.trivial ℂ G ℂ)) : z.1 = 0 := by
      have hz : z.1 = (ψ u : ℂ) * z.1 := by simpa [Representation.trivial] using z.2 u
      have hmul : ((ψ u : ℂ) - 1) * z.1 = 0 := by linear_combination -hz
      exact (mul_eq_zero.mp hmul).resolve_left fun hd ↦ hu (Units.ext (sub_eq_zero.mp hd))
    rw [h0 x, h0 y]
  exact Module.finrank_zero_of_subsingleton

end AbstractGelfandGraev

/-! ### Part 2: Upper Unitriangular Matrix Lemmas and `GL_n(𝔽_q)` Multiplicity One -/
section GLn
variable {n : ℕ} {F : Type*}
/-- Every strict upper-triangular transvection `I + x E_{i,j}` (`i < j`) lies in `U_n(F)`. -/
theorem transvectionUnit_mem_upperUnitriangular [CommRing F] {i j : Fin n} (hij : i < j) (x : F) :
    transvectionUnit (Fin.ne_of_lt hij) x ∈ upperUnitriangularGroup (Fin n) F := by
  rw [UpperUnitriangularGroup.mem_iff, coe_transvectionUnit_eq_one_add_single,
    Matrix.isUpperUnitriangular_def]
  exact ⟨fun r s hrs ↦ by
    have hrs' : s < r := hrs
    have h2 : ¬(i = r ∧ j = s) := by rintro ⟨rfl, rfl⟩; exact absurd hrs' (not_lt.mpr hij.le)
    simp [ne_of_gt hrs', h2], fun r ↦ by
    have h2 : ¬(i = r ∧ j = r) := by rintro ⟨rfl, h⟩; exact absurd h.symm (Fin.ne_of_lt hij)
    simp [h2]⟩

/-- Upper-unitriangular transvection `I + x E_{i,j}` (`i < j`) as an element of `U_n(F)`. -/
abbrev transvectionUpper [CommRing F] {i j : Fin n} (hij : i < j) (x : F) :
    upperUnitriangularGroup (Fin n) F :=
  ⟨transvectionUnit (Fin.ne_of_lt hij) x, transvectionUnit_mem_upperUnitriangular hij x⟩

/-- Proof-irrelevant equality of transvection units with equal indices and entries. -/
theorem transvectionUnit_eq_of_eq [CommRing F] {a b a' b' : Fin n} (h1 : a ≠ b) (h2 : a' ≠ b')
    {x y : F} (ha : a = a') (hb : b = b') (hxy : x = y) :
    transvectionUnit h1 x = transvectionUnit h2 y :=
  Units.ext <| by ext r s; simp [coe_transvectionUnit_eq_one_add_single, ha, hb, hxy]

/-- Two transvection units with disjoint middle indices commute. -/
theorem transvectionUnit_comm [CommRing F] {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b ≠ c) (hda : d ≠ a) (x y : F) :
    transvectionUnit hab x * transvectionUnit hcd y =
      transvectionUnit hcd y * transvectionUnit hab x := by
  have h0 (p q r s : Fin n) (hqr : q ≠ r) (u v : F) :
      Matrix.single p q u * Matrix.single r s v = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun t _ ↦ by
      simp only [Matrix.single_apply]; split_ifs with h1 h2
      · exact absurd (h1.2.trans h2.1.symm) hqr
      all_goals simp
  apply Units.ext; simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h0 a b c d hbc, h0 c d a b hda,
    add_zero]
  abel

/-- Conjugation of a transvection unit by a monomial matrix `diagGL d * permutationGL w`. -/
theorem conj_monomial_transvectionUnit [Field F] (d : Fin n → Fˣ) (w : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) (x : F) :
    (diagGL d * permutationGL w) * transvectionUnit hij x * (diagGL d * permutationGL w)⁻¹ =
      transvectionUnit (w.injective.ne hij) ((d (w i) : F) * x * ((d (w j))⁻¹ : Fˣ)) := by
  have hp : permutationGL (k := F) w * transvectionUnit hij x * (permutationGL w)⁻¹ =
      transvectionUnit (w.injective.ne hij) x := by
    simpa [← map_inv] using
      permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := F) w⁻¹ hij x
  calc (diagGL d * permutationGL w) * transvectionUnit hij x * (diagGL d * permutationGL w)⁻¹ =
        diagGL d * (permutationGL w * transvectionUnit hij x * (permutationGL w)⁻¹) *
          (diagGL d)⁻¹ := by group
    _ = _ := by rw [hp, diagGL_mul_transvectionUnit_mul_inv]

/-- A character `ψ` of `U_n(F)` is generic (nondegenerate) if its restriction to every simple
root subgroup `{I + x E_{i,i+1}}` is nontrivial. -/
@[expose] def IsGenericGLChar [CommRing F] (ψ : upperUnitriangularGroup (Fin n) F →* ℂˣ) : Prop :=
  ∀ (i : Fin n) (hi : i.1 + 1 < n),
    ∃ x : F, ψ (transvectionUpper (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1) x) ≠ 1

/-- The antidiagonal-transpose anti-involution `τ(g) = w₀ gᵀ w₀⁻¹` on `GL_n(F)`. -/
@[expose] def glAntiInvolution [CommRing F] (g : GL (Fin n) F) : GL (Fin n) F where
  val := (g : Matrix (Fin n) (Fin n) F).antitranspose
  inv := ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).antitranspose
  val_inv := by rw [← Matrix.antitranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.antitranspose_one]
  inv_val := by rw [← Matrix.antitranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.antitranspose_one]

/-- `glAntiInvolution` fixes the identity matrix in `GL_n(F)`. -/
@[simp] theorem glAntiInvolution_one [CommRing F] :
    glAntiInvolution (1 : GL (Fin n) F) = 1 :=
  Units.ext Matrix.antitranspose_one

/-- Matrix entries of `glAntiInvolution g` are reversed transposed entries of `g`. -/
theorem glAntiInvolution_apply [CommRing F] (g : GL (Fin n) F) (i j : Fin n) :
    ((glAntiInvolution g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (g : Matrix (Fin n) (Fin n) F) j.rev i.rev :=
  Matrix.antitranspose_apply _ i j

/-- `glAntiInvolution` reverses multiplication in `GL_n(F)`. -/
theorem glAntiInvolution_mul [CommRing F] (g h : GL (Fin n) F) :
    glAntiInvolution (g * h) = glAntiInvolution h * glAntiInvolution g :=
  Units.ext (Matrix.antitranspose_mul _ _)

/-- `glAntiInvolution` is an involution on `GL_n(F)`. -/
@[simp] theorem glAntiInvolution_involutive [CommRing F] (g : GL (Fin n) F) :
    glAntiInvolution (glAntiInvolution g) = g :=
  Units.ext (Matrix.antitranspose_antitranspose _)

/-- `glAntiInvolution` stabilizes `U_n(F)`. -/
theorem glAntiInvolution_mem_upperUnitriangular [CommRing F] {g : GL (Fin n) F}
    (hg : g ∈ upperUnitriangularGroup (Fin n) F) :
    glAntiInvolution g ∈ upperUnitriangularGroup (Fin n) F := by
  rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hg ⊢
  exact ⟨fun _ _ hji ↦ by rw [glAntiInvolution_apply]; exact hg.1 (Fin.rev_lt_rev.mpr hji),
    fun i ↦ by rw [glAntiInvolution_apply]; exact hg.2 i.rev⟩

private theorem diagGL_conj_apply [CommRing F] (t : Fin n → Fˣ) (u : GL (Fin n) F) (i j : Fin n) :
    (((diagGL t * u * (diagGL t)⁻¹ : GL (Fin n) F) : Mat n F) i j) =
      (t i : F) * ((u : Mat n F) i j) * ((t j)⁻¹ : Fˣ) := by
  have hinv : (((diagGL t)⁻¹ : GL (Fin n) F) : Mat n F) =
      Matrix.diagonal fun a ↦ (((t a)⁻¹ : Fˣ) : F) := by
    rw [← map_inv diagGL t, diagGL_coe]; simp
  simp [Units.val_mul, diagGL_coe, hinv, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Diagonal matrices normalize `U_n(F)`. -/
theorem diagGL_conj_mem_upperUnitriangular [CommRing F] (t : Fin n → Fˣ) {u : GL (Fin n) F}
    (hu : u ∈ upperUnitriangularGroup (Fin n) F) :
    diagGL t * u * (diagGL t)⁻¹ ∈ upperUnitriangularGroup (Fin n) F := by
  rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hu ⊢
  exact ⟨fun i j hji ↦ by rw [diagGL_conj_apply, hu.1 hji, mul_zero, zero_mul],
    fun i ↦ by rw [diagGL_conj_apply, hu.2 i, mul_one]; exact (t i).mul_inv⟩

/-- Monomial fixed-point criterion for `glAntiInvolution`: if every adjacent rise `w i < w (i+1)`
is an adjacent step with equal diagonal entries, then `τ(diag(d) w) = diag(d) w`. -/
theorem glAntiInvolution_monomial_eq_self [Field F] (d : Fin n → Fˣ) (w : Equiv.Perm (Fin n))
    (hw : ∀ (i : Fin n) (hi : i.1 + 1 < n), w ⟨i.1 + 1, hi⟩ < w i ∨
      ((w ⟨i.1 + 1, hi⟩).1 = (w i).1 + 1 ∧ d (w i) = d (w ⟨i.1 + 1, hi⟩))) :
    glAntiInvolution (diagGL d * permutationGL w) = diagGL d * permutationGL w := by
  let σ : Equiv.Perm (Fin n) := w.trans Fin.revPerm
  have hσ_desc (i : Fin n) (hi : i.1 + 1 < n) (hlt : σ ⟨i.1 + 1, hi⟩ < σ i) :
      (σ i).1 = (σ ⟨i.1 + 1, hi⟩).1 + 1 ∧ d (w i) = d (w ⟨i.1 + 1, hi⟩) := by
    have h1 := Fin.val_rev (w i); have h2 := Fin.val_rev (w ⟨i.1 + 1, hi⟩)
    have hlt' : (σ ⟨i.1 + 1, hi⟩).1 < (σ i).1 := hlt
    have hw_lt : w i < w ⟨i.1 + 1, hi⟩ := by
      change (w i).1 < (w ⟨i.1 + 1, hi⟩).1; have := (w i).2; have := (w ⟨i.1 + 1, hi⟩).2
      change n - ((w ⟨i.1 + 1, hi⟩).1 + 1) < n - ((w i).1 + 1) at hlt'; omega
    rcases hw i hi with hbad | ⟨hinc, hd⟩
    · exact absurd hbad (not_lt.mpr (le_of_lt hw_lt))
    · have := (w ⟨i.1 + 1, hi⟩).2; exact ⟨by change n - _ = n - _ + 1; omega, hd⟩
  have hdec (k x : Fin n) (hkx : k < x) (hσx : σ x < σ k) :
      ∃ h1 : k.1 + 1 < n,
        (σ k).1 = (σ ⟨k.1 + 1, h1⟩).1 + 1 ∧ d (w k) = d (w ⟨k.1 + 1, h1⟩) := by
    have hk1 : k.1 + 1 < n := by have := x.2; have : k.1 < x.1 := hkx; omega
    refine ⟨hk1, hσ_desc k hk1 (by
      by_contra hle; have hlt : σ k < σ ⟨k.1 + 1, hk1⟩ :=
        lt_of_le_of_ne (not_lt.mp hle) (σ.injective.ne (Fin.ne_of_lt (Nat.lt_succ_self k.1)))
      have hall : ∀ m (hm : m < n), k.1 + 1 ≤ m → σ k < σ ⟨m, hm⟩ := fun m ↦ by
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro hm hge; rcases eq_or_lt_of_le hge with h | h
          · exact (Fin.ext h : (⟨k.1 + 1, hk1⟩ : Fin n) = ⟨m + 1, hm⟩) ▸ hlt
          · have hprev := ih (by omega) (by omega)
            by_cases hd : σ ⟨m + 1, hm⟩ < σ ⟨m, by omega⟩
            · have hstep : (σ ⟨m, by omega⟩).1 = (σ ⟨m + 1, hm⟩).1 + 1 :=
                (hσ_desc ⟨m, by omega⟩ hm hd).1
              have hne := Fin.val_ne_of_ne (σ.injective.ne (show k ≠ ⟨m + 1, hm⟩ from fun h' ↦ by
                have := congrArg Fin.val h'; dsimp at this; omega))
              change (σ k).1 < (σ ⟨m + 1, hm⟩).1; have : (σ k).1 < (σ ⟨m, by omega⟩).1 := hprev
              omega
            · exact lt_of_lt_of_le hprev (not_lt.mp hd)
      exact absurd hσx (not_lt.mpr (le_of_lt (hall x.1 x.2 hkx))))⟩
  have hrec : ∀ (rem a : ℕ), n - a = rem → (∀ x : Fin n, x.1 < a → (σ x).1 < a) →
      ∀ j : Fin n, a ≤ j.1 → σ (σ j) = j ∧ d (w (σ j)) = d (w j) := by
    intro rem; induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro a hrem hpref j hj; have ha : a < n := by omega
      let m := (σ ⟨a, ha⟩).1
      have hma : a ≤ m := by
        by_contra hlt; push Not at hlt
        have hsurj := Finset.eq_of_subset_of_card_le (s := (Finset.univ.filter fun x : Fin n ↦
            x.1 < a).image σ) (t := Finset.univ.filter fun y : Fin n ↦ y.1 < a) (fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref x (Finset.mem_filter.mp hx).2⟩)
          (by rw [Finset.card_image_of_injective _ σ.injective])
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hsurj.symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change m < a; omega⟩)
        have h1 := congrArg Fin.val (σ.injective hxe)
        have h2 := (Finset.mem_filter.mp hx).2; dsimp at h1; omega
      have hblk : ∀ (t : ℕ) (ht : a + t ≤ m),
          (σ ⟨a + t, by omega⟩).1 = m - t ∧ d (w ⟨a + t, by omega⟩) = d (w ⟨a, ha⟩) := by
        intro t; induction t using Nat.strong_induction_on with
        | ind t iht =>
          intro ht; cases t with
          | zero => exact ⟨by simp [m], rfl⟩
          | succ t =>
            obtain ⟨hval, hd⟩ := iht t (Nat.lt_succ_self t) (by omega)
            let x := σ.symm ⟨m - t - 1, by omega⟩; have hx1 : (σ x).1 = m - t - 1 := by simp [x]
            have hxa : a ≤ x.1 := by by_contra hlt; have := hpref x (not_le.mp hlt); omega
            have hxk : (⟨a + t, by omega⟩ : Fin n) < x := by
              change a + t < x.1; by_contra hle; push Not at hle
              have hx2 := (iht (x.1 - a) (by omega) (by omega)).1
              rw [show (⟨a + (x.1 - a), by omega⟩ : Fin n) = x from Fin.ext (by dsimp; omega)]
                at hx2
              omega
            obtain ⟨h1, hinc, hd'⟩ := hdec ⟨a + t, by omega⟩ x hxk
              (by change (σ x).1 < (σ ⟨a + t, by omega⟩).1; omega)
            rw [show (⟨(⟨a + t, by omega⟩ : Fin n).1 + 1, h1⟩ : Fin n) = ⟨a + (t + 1), by omega⟩
              from Fin.ext (by dsimp; omega)] at hinc hd'
            exact ⟨by omega, hd'.symm.trans hd⟩
      by_cases hjm : j.1 ≤ m
      · obtain ⟨h1, h2⟩ := hblk (j.1 - a) (by omega)
        rw [show (⟨a + (j.1 - a), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at h1 h2
        obtain ⟨h3, h4⟩ := hblk ((σ j).1 - a) (by omega)
        rw [show (⟨a + ((σ j).1 - a), by omega⟩ : Fin n) = σ j from Fin.ext (by dsimp; omega)]
          at h3 h4
        exact ⟨Fin.ext (by omega), h4.trans h2.symm⟩
      · exact ih (n - (m + 1)) (by omega) (m + 1) rfl (fun x hx ↦ by
          by_cases hxa : x.1 < a
          · have := hpref x hxa; omega
          · obtain ⟨h1, _⟩ := hblk (x.1 - a) (by omega)
            rw [show (⟨a + (x.1 - a), by omega⟩ : Fin n) = x from Fin.ext (by dsimp; omega)] at h1
            omega) j (by omega)
  have hpair (j : Fin n) : w (w j).rev = j.rev ∧ d j.rev = d (w j) := by
    obtain ⟨h1, h2⟩ := hrec n 0 (by omega) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) j
      (Nat.zero_le _)
    have h1' : w (w j).rev = j.rev := by simpa [σ] using congrArg Fin.rev h1
    exact ⟨h1', by simpa [σ, h1'] using h2⟩
  apply Units.ext; ext i j
  rw [glAntiInvolution_apply, coe_mul_permutationGL_apply, diagGL_apply,
    coe_mul_permutationGL_apply, diagGL_apply]
  by_cases hij : i = w j
  · subst hij; have hp := hpair j; rw [hp.1, hp.2]; simp
  · have hne : j.rev ≠ w i.rev := fun heq ↦ hij <| by
      have hp := (hpair i.rev).1; rw [← heq, Fin.rev_rev, Fin.rev_rev] at hp; exact hp.symm
    simp [hij, hne]

/-- Additivity of entries on superdiagonals up to distance `d` when the left factor vanishes on
strictly lower superdiagonals `< d`. -/
theorem upperUnitriangular_mul_apply_of_vanish_lt [CommRing F]
    {u v : upperUnitriangularGroup (Fin n) F} {d : ℕ}
    (hu : ∀ r s : Fin n, r < s → s.1 - r.1 < d → (u.1 : Matrix (Fin n) (Fin n) F) r s = 0)
    {i j : Fin n} (hij : i < j) (hdiff : j.1 - i.1 ≤ d) :
    (((u * v : upperUnitriangularGroup (Fin n) F).1 : Matrix (Fin n) (Fin n) F) i j) =
      (u.1 : Matrix (Fin n) (Fin n) F) i j + (v.1 : Matrix (Fin n) (Fin n) F) i j := by
  change ((u.1 : Mat n F) * (v.1 : Mat n F)) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_add i j (Fin.ne_of_lt hij) (fun k _ ⟨hki, hkj⟩ ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [UpperUnitriangularGroup.apply_diag u, UpperUnitriangularGroup.apply_diag v, one_mul,
      mul_one, add_comm]
  · by_cases h1 : k < i
    · rw [UpperUnitriangularGroup.isUpperTriangular u h1, zero_mul]
    · by_cases h2 : j < k
      · rw [UpperUnitriangularGroup.isUpperTriangular v h2, mul_zero]
      · rw [hu i k (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hki)) (by omega), zero_mul]

/-- Superdiagonal entries of `U_n(F)` are additive under multiplication. -/
theorem superDiagEntry_mul [CommRing F] (u v : upperUnitriangularGroup (Fin n) F) (i : Fin n)
    (hi : i.1 + 1 < n) :
    (((u * v : upperUnitriangularGroup (Fin n) F).1 : Matrix (Fin n) (Fin n) F) i ⟨i.1 + 1, hi⟩) =
      (u.1 : Matrix (Fin n) (Fin n) F) i ⟨i.1 + 1, hi⟩ +
        (v.1 : Matrix (Fin n) (Fin n) F) i ⟨i.1 + 1, hi⟩ :=
  upperUnitriangular_mul_apply_of_vanish_lt (d := 1) (fun _ _ _ h2 ↦ by omega)
    (Nat.lt_succ_self i.1) (by simp)

/-- Sum of superdiagonal entries `∑_{i+1 < n} u_{i,i+1}` on `U_n(F)`. -/
@[expose] def superDiagSum [CommRing F] (u : upperUnitriangularGroup (Fin n) F) : F :=
  ∑ i : {i : Fin n // i.1 + 1 < n}, (u.1 : Matrix (Fin n) (Fin n) F) i.1 ⟨i.1.1 + 1, i.2⟩

/-- Explicit sum expansion of `superDiagSum`. -/
theorem superDiagSum_eq_sum [CommRing F] (u : upperUnitriangularGroup (Fin n) F) :
    superDiagSum u =
      ∑ i : {i : Fin n // i.1 + 1 < n}, (u.1 : Matrix (Fin n) (Fin n) F) i.1 ⟨i.1.1 + 1, i.2⟩ :=
  rfl

/-- `superDiagSum` is a homomorphism `U_n(F) →+ F`. -/
@[simp] theorem superDiagSum_mul [CommRing F] (u v : upperUnitriangularGroup (Fin n) F) :
    superDiagSum (u * v) = superDiagSum u + superDiagSum v := by
  simp only [superDiagSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ superDiagEntry_mul u v i.1 i.2

/-- Evaluation of `superDiagSum` on a strict upper-triangular transvection. -/
theorem superDiagSum_transvectionUpper [CommRing F] {i j : Fin n} (hij : i < j) (x : F) :
    superDiagSum (transvectionUpper hij x) = if j.1 = i.1 + 1 then x else 0 := by
  simp only [superDiagSum]; by_cases heq : j.1 = i.1 + 1
  · have hi : i.1 + 1 < n := by omega
    have hj : j = ⟨i.1 + 1, hi⟩ := Fin.ext heq; subst hj; simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hki ↦ by
      have h1 : k.1 ≠ ⟨k.1.1 + 1, k.2⟩ := Fin.ne_of_lt (Nat.lt_succ_self k.1.1)
      have h2 : i ≠ k.1 := fun h ↦ hki (Subtype.ext h.symm)
      simp [coe_transvectionUnit_eq_one_add_single, h1, h2])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h1 : i ≠ ⟨i.1 + 1, hi⟩ := Fin.ne_of_lt (Nat.lt_succ_self i.1)
    simp [coe_transvectionUnit_eq_one_add_single, h1]
  · simp only [heq, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ ↦ by
      have h1 : k.1 ≠ ⟨k.1.1 + 1, k.2⟩ := Fin.ne_of_lt (Nat.lt_succ_self k.1.1)
      have h2 : ¬(i = k.1 ∧ j = ⟨k.1.1 + 1, k.2⟩) := by
        rintro ⟨rfl, h⟩; exact heq (congrArg Fin.val h)
      simp [coe_transvectionUnit_eq_one_add_single, h1, h2]

/-- Order-reversing involution `i ↦ (i + 1).rev` on superdiagonal indices `{i // i + 1 < n}`. -/
@[expose] def revShiftEquiv (n : ℕ) : {i : Fin n // i.1 + 1 < n} ≃ {i : Fin n // i.1 + 1 < n} where
  toFun i := ⟨(⟨i.1.1 + 1, i.2⟩ : Fin n).rev, by rw [Fin.val_rev]; dsimp; omega⟩
  invFun i := ⟨(⟨i.1.1 + 1, i.2⟩ : Fin n).rev, by rw [Fin.val_rev]; dsimp; omega⟩
  left_inv i := Subtype.ext (Fin.ext (by simp; omega))
  right_inv i := Subtype.ext (Fin.ext (by simp; omega))

/-- Underlying `Fin n` index of `revShiftEquiv n i`. -/
@[simp] theorem revShiftEquiv_coe (n : ℕ) (i : {i : Fin n // i.1 + 1 < n}) :
    (revShiftEquiv n i).1 = (⟨i.1.1 + 1, i.2⟩ : Fin n).rev :=
  rfl

/-- `superDiagSum` is invariant under the antidiagonal-transpose anti-involution. -/
theorem superDiagSum_glAntiInvolution [CommRing F] (u : upperUnitriangularGroup (Fin n) F) :
    superDiagSum ⟨glAntiInvolution u.1, glAntiInvolution_mem_upperUnitriangular u.2⟩ =
      superDiagSum u := by
  refine Fintype.sum_equiv (revShiftEquiv n) _ _ fun i ↦ ?_
  rw [glAntiInvolution_apply,
    show i.1.rev = ⟨(revShiftEquiv n i).1.1 + 1, (revShiftEquiv n i).2⟩ from
      Fin.ext (by simp [revShiftEquiv]; omega)]
  rfl

/-- Leading superdiagonal formula for commutators `[a, b]` in `U_n(F)` when `b` vanishes on all
superdiagonals `< d - 1` (`2 ≤ d`). -/
theorem commutator_upperUnitriangular_vanish_and_entry [CommRing F]
    {a b : upperUnitriangularGroup (Fin n) F} {d : ℕ} (hd : 2 ≤ d)
    (hb : ∀ r s : Fin n, r < s → s.1 - r.1 < d - 1 → (b.1 : Matrix (Fin n) (Fin n) F) r s = 0) :
    (∀ r s : Fin n, r < s → s.1 - r.1 < d →
      (((a * b * a⁻¹ * b⁻¹ : upperUnitriangularGroup (Fin n) F).1 :
        Matrix (Fin n) (Fin n) F) r s) = 0) ∧
    (∀ (i j : Fin n) (hij : i < j), j.1 - i.1 = d →
      (((a * b * a⁻¹ * b⁻¹ : upperUnitriangularGroup (Fin n) F).1 :
        Matrix (Fin n) (Fin n) F) i j) =
        (a.1 : Matrix (Fin n) (Fin n) F) i ⟨i.1 + 1, by have := j.2; omega⟩ *
          (b.1 : Matrix (Fin n) (Fin n) F) ⟨i.1 + 1, by have := j.2; omega⟩ j -
        (b.1 : Matrix (Fin n) (Fin n) F) i ⟨j.1 - 1, by have := j.2; omega⟩ *
          (a.1 : Matrix (Fin n) (Fin n) F) ⟨j.1 - 1, by have := j.2; omega⟩ j) := by
  let c : UGL n F := a * b * a⁻¹ * b⁻¹
  have heq : c * (b * a) = a * b := by simp only [c]; group
  have hab (r s : Fin n) (hrs : r < s) (hle : s.1 - r.1 ≤ d - 1) :
      ((a * b : UGL n F).1 : Mat n F) r s = (a.1 : Mat n F) r s + (b.1 : Mat n F) r s := by
    change ((a.1 : Mat n F) * (b.1 : Mat n F)) r s = _
    rw [Matrix.mul_apply, Finset.sum_eq_add r s (Fin.ne_of_lt hrs) (fun k _ ⟨hkr, hks⟩ ↦ by
      by_cases h1 : k < r
      · rw [UpperUnitriangularGroup.isUpperTriangular a h1, zero_mul]
      · by_cases h2 : s < k
        · rw [UpperUnitriangularGroup.isUpperTriangular b h2, mul_zero]
        · rw [hb k s (lt_of_le_of_ne (not_lt.mp h2) hks) (by omega), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      UpperUnitriangularGroup.apply_diag a, UpperUnitriangularGroup.apply_diag b, one_mul, mul_one,
      add_comm]
  have hvan : ∀ m : ℕ, m < d → ∀ r s : Fin n, r < s → s.1 - r.1 = m → (c.1 : Mat n F) r s = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmd r s hrs hsm
      have hcm := congrFun (congrFun (congrArg (fun x : UGL n F ↦ (x.1 : Mat n F)) heq) r) s
      rw [upperUnitriangular_mul_apply_of_vanish_lt
          (fun p q hpq hlt ↦ ih _ hlt (lt_trans hlt hmd) p q hpq rfl) hrs (le_of_eq hsm),
        upperUnitriangular_mul_apply_of_vanish_lt hb hrs (by omega), hab r s hrs (by omega),
        add_comm ((b.1 : Mat n F) r s)] at hcm
      exact add_eq_right.mp hcm
  have hvan' : ∀ r s : Fin n, r < s → s.1 - r.1 < d → (c.1 : Mat n F) r s = 0 :=
    fun r s hrs hlt ↦ hvan _ hlt r s hrs rfl
  refine ⟨hvan', fun i j hij hdiff ↦ ?_⟩
  have hcm := congrFun (congrFun (congrArg (fun x : UGL n F ↦ (x.1 : Mat n F)) heq) i) j
  rw [upperUnitriangular_mul_apply_of_vanish_lt hvan' hij (le_of_eq hdiff)] at hcm
  let i1 : Fin n := ⟨i.1 + 1, by have := j.2; have : i.1 < j.1 := hij; omega⟩
  let j1 : Fin n := ⟨j.1 - 1, by have := j.2; have : i.1 < j.1 := hij; omega⟩
  have hsum3 (u v : UGL n F) (m : Fin n) (hm1 : i ≠ m) (hm2 : j ≠ m)
      (hzero : ∀ k : Fin n, i < k → k < j → k ≠ m →
        (u.1 : Mat n F) i k * (v.1 : Mat n F) k j = 0) :
      ((u * v : UGL n F).1 : Mat n F) i j =
        (u.1 : Mat n F) i j + (v.1 : Mat n F) i j +
          (u.1 : Mat n F) i m * (v.1 : Mat n F) m j := by
    change ((u.1 : Mat n F) * (v.1 : Mat n F)) i j = _; rw [Matrix.mul_apply]
    have hs : ∑ k : Fin n, (u.1 : Mat n F) i k * (v.1 : Mat n F) k j =
        ∑ k ∈ ({i, j, m} : Finset (Fin n)), (u.1 : Mat n F) i k * (v.1 : Mat n F) k j :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        by_cases h1 : k < i
        · rw [UpperUnitriangularGroup.isUpperTriangular u h1, zero_mul]
        · by_cases h2 : j < k
          · rw [UpperUnitriangularGroup.isUpperTriangular v h2, mul_zero]
          · exact hzero k (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hk.1))
              (lt_of_le_of_ne (not_lt.mp h2) hk.2.1) hk.2.2).symm
    rw [hs, Finset.sum_insert (by simp [Fin.ne_of_lt hij, hm1]), Finset.sum_insert (by simp [hm2]),
      Finset.sum_singleton, UpperUnitriangularGroup.apply_diag u,
      UpperUnitriangularGroup.apply_diag v, one_mul, mul_one]; abel
  have hba_d := hsum3 b a j1 (by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega) fun k hik hkj hne ↦ by
      rw [hb i k hik (by have : k.1 ≠ j.1 - 1 := fun h ↦ hne (Fin.ext h); omega), zero_mul]
  have hab_d := hsum3 a b i1 (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega) fun k hik hkj hne ↦ by
      rw [hb k j hkj (by have : k.1 ≠ i.1 + 1 := fun h ↦ hne (Fin.ext h); omega), mul_zero]
  rw [hba_d, hab_d] at hcm; exact eq_sub_of_add_eq (add_right_cancel (show
    (c.1 : Mat n F) i j + (b.1 : Mat n F) i j1 * (a.1 : Mat n F) j1 j +
      ((a.1 : Mat n F) i j + (b.1 : Mat n F) i j) =
      (a.1 : Mat n F) i i1 * (b.1 : Mat n F) i1 j + ((a.1 : Mat n F) i j + (b.1 : Mat n F) i j) by
    calc _ = (c.1 : Mat n F) i j + ((b.1 : Mat n F) i j + (a.1 : Mat n F) i j +
          (b.1 : Mat n F) i j1 * (a.1 : Mat n F) j1 j) := by abel
      _ = _ := hcm.trans (by abel)))

/-- Superdiagonal-peeling principle for proving a character `φ : G →* ℂˣ` trivial on elements of a
subgroup embedded in `U_n(R)`. -/
theorem hom_eq_one_of_diag_peel {R G : Type*} [CommRing R] [Group G]
    (toU : G →* upperUnitriangularGroup (Fin n) R) (hinj : Function.Injective toU) (φ : G →* ℂˣ)
    {d0 : ℕ}
    (hstep : ∀ (d : ℕ) (u : G), d0 ≤ d → d < n →
      (∀ r s : Fin n, r < s → s.1 - r.1 < d → ((toU u).1 : Matrix (Fin n) (Fin n) R) r s = 0) →
      (∃ i j : Fin n, i < j ∧ j.1 - i.1 = d ∧ ((toU u).1 : Matrix (Fin n) (Fin n) R) i j ≠ 0) →
      ∃ w : G, φ w = 1 ∧
        (∀ r s : Fin n, r < s → s.1 - r.1 < d → ((toU w).1 : Matrix (Fin n) (Fin n) R) r s = 0) ∧
        (∀ r s : Fin n, r < s → s.1 - r.1 = d → ((toU u).1 : Matrix (Fin n) (Fin n) R) r s = 0 →
          ((toU w).1 : Matrix (Fin n) (Fin n) R) r s = 0) ∧
        (∃ r s : Fin n, r < s ∧ s.1 - r.1 = d ∧ ((toU u).1 : Matrix (Fin n) (Fin n) R) r s ≠ 0 ∧
          ((toU w).1 : Matrix (Fin n) (Fin n) R) r s +
            ((toU u).1 : Matrix (Fin n) (Fin n) R) r s = 0))
    (u : G)
    (hvan0 : ∀ r s : Fin n, r < s → s.1 - r.1 < d0 →
      ((toU u).1 : Matrix (Fin n) (Fin n) R) r s = 0) : φ u = 1 := by
  classical
  suffices h : ∀ (rem d : ℕ), n - d = rem → d0 ≤ d →
      ∀ v : G, (∀ r s : Fin n, r < s → s.1 - r.1 < d → ((toU v).1 : Mat n R) r s = 0) → φ v = 1
    from h (n - d0) d0 rfl le_rfl u hvan0
  intro rem; induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro d hrem hd; by_cases hdn : d < n
    · let S (v : G) := Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ p.2.1 - p.1.1 = d ∧ ((toU v).1 : Mat n R) p.1 p.2 ≠ 0
      suffices hinner : ∀ (c : ℕ) (v : G), (S v).card = c →
          (∀ r s : Fin n, r < s → s.1 - r.1 < d → ((toU v).1 : Mat n R) r s = 0) → φ v = 1
        from fun v hv ↦ hinner (S v).card v rfl hv
      intro c; induction c using Nat.strong_induction_on with
      | ind c ihc =>
        intro v hc hv; by_cases hne : (S v).Nonempty
        · obtain ⟨⟨i, j⟩, hij⟩ := hne
          obtain ⟨w, hφw, hvw, hpres, r, s, hrs, hrd, hvnz, hkill⟩ :=
            hstep d v hd hdn hv ⟨i, j, (Finset.mem_filter.mp hij).2⟩
          have hmul (a b : Fin n) (hab : a < b) (hdiff : b.1 - a.1 ≤ d) :
              ((toU (w * v)).1 : Mat n R) a b = ((toU w).1 : Mat n R) a b +
                ((toU v).1 : Mat n R) a b := by
            rw [map_mul]; exact upperUnitriangular_mul_apply_of_vanish_lt hvw hab hdiff
          have hss : S (w * v) ⊂ S v := ⟨fun p hp ↦ by
            obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, fun h0 ↦ h3 ?_⟩
            rw [hmul _ _ h1 (le_of_eq h2), hpres _ _ h1 h2 h0, h0, add_zero], fun hsub ↦
            (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (r, s), hrs, hrd,
              hvnz⟩))).2.2.2 (by rw [hmul _ _ hrs (le_of_eq hrd), hkill])⟩
          rw [show φ v = φ (w * v) by rw [map_mul, hφw, one_mul]]
          exact ihc _ (hc ▸ Finset.card_lt_card hss) (w * v) rfl fun a b hab hlt ↦ by
            rw [hmul _ _ hab (le_of_lt hlt), hvw _ _ hab hlt, hv _ _ hab hlt, add_zero]
        · exact ih (n - (d + 1)) (by omega) (d + 1) rfl (by omega) v fun r s hrs hlt ↦ by
            by_cases he : s.1 - r.1 = d
            · by_contra hnz
              exact hne ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs, he, hnz⟩⟩
            · exact hv r s hrs (by omega)
    · intro v hv; have hv1 : v = 1 := hinj (by
        rw [map_one]; exact UpperUnitriangularGroup.ext fun r s hrs ↦ by
          rw [hv r s hrs (by have := s.2; omega)]; simp [Fin.ne_of_lt hrs])
      rw [hv1, map_one]

/-- Every finite field admits a nontrivial complex additive character. -/
theorem exists_ne_one_addChar (K : Type*) [Field K] [Finite K] : ∃ χ : AddChar K ℂ, χ ≠ 1 := by
  let _ := Fintype.ofFinite K
  have : Nontrivial (AddChar K ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  exact exists_ne 1

/-- Values of a complex additive character viewed in `ℂˣ`. -/
@[expose] def addCharToUnits [AddGroup F] (χ : AddChar F ℂ) (x : F) : ℂˣ :=
  ⟨χ x, χ (-x), by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩

/-- `addCharToUnits` turns addition into multiplication in `ℂˣ`. -/
@[simp] theorem addCharToUnits_add [AddGroup F] (χ : AddChar F ℂ) (x y : F) :
    addCharToUnits χ (x + y) = addCharToUnits χ x * addCharToUnits χ y :=
  Units.ext (AddChar.map_add_eq_mul χ x y)

/-- A nontrivial additive character on a finite field has trivial multiplicative stabilizer. -/
theorem eq_one_of_addChar_mul_eq [Field F] [Finite F] {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    {a : F} (h : ∀ x : F, χ (a * x) = χ x) : a = 1 := by
  let _ := Fintype.ofFinite F
  exact (AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hχ))
    (DFunLike.ext _ _ fun x ↦ by simpa [AddChar.mulShift_apply, mul_comm] using h x)

/-- Transitivity of `Fˣ` on nontrivial complex additive characters of a finite field `F`. -/
theorem exists_mul_eq_addChar [Field F] [Finite F] {χ₁ χ₂ : AddChar F ℂ}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) : ∃ a : Fˣ, ∀ x : F, χ₂ x = χ₁ ((a : F) * x) := by
  let _ := Fintype.ofFinite F
  have hbij : Function.Bijective (AddChar.mulShift χ₁) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hχ₁),
        (AddChar.card_eq (α := F)).symm⟩
  obtain ⟨a, ha⟩ := hbij.2 χ₂
  have ha0 : a ≠ 0 := by rintro rfl; exact hχ₂ (by rw [← ha]; ext x; simp)
  exact ⟨Units.mk0 a ha0, fun x ↦ by
    simpa [AddChar.mulShift_apply, mul_comm] using DFunLike.congr_fun ha.symm x⟩

/-- The standard generic character `u ↦ χ(∑_i u_{i,i+1})` on `U_n(F)`. -/
@[expose] def glStandardChar [CommRing F] (χ : AddChar F ℂ) :
    upperUnitriangularGroup (Fin n) F →* ℂˣ :=
  MonoidHom.mk' (fun u ↦ addCharToUnits χ (superDiagSum u)) fun u v ↦ by
    rw [superDiagSum_mul, addCharToUnits_add]

private theorem gl_bruhat_support [Field F] [Finite F] {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (g : GL (Fin n) F) :
    (∃ u₁ u₂ : UGL n F, (u₁ : GL (Fin n) F) * g = g * u₂ ∧
      glStandardChar χ u₁ ≠ glStandardChar χ u₂) ∨
    (∃ u₁ u₂ : UGL n F, glAntiInvolution g = (u₁ : GL (Fin n) F) * g * u₂ ∧
      glStandardChar χ u₁ * glStandardChar χ u₂ = 1) := by
  obtain ⟨w, hw_mem⟩ := exists_mem_doubleCoset_permutationGL g
  obtain ⟨u₁, hu₁, b, hb, rfl⟩ := (mem_doubleCoset_permutationGL_iff w).mp hw_mem
  let d₂ := UpperTriangularGroup.diag ⟨b, hb⟩
  have hu₂' : b * (diagGL d₂)⁻¹ ∈ UGL n F :=
    (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b, hb⟩ d₂).mpr rfl
  let u₂ : UGL n F := ⟨(diagGL d₂)⁻¹ * (b * (diagGL d₂)⁻¹) * diagGL d₂, by
    simpa [← map_inv] using diagGL_conj_mem_upperUnitriangular d₂⁻¹ hu₂'⟩
  let d : Fin n → Fˣ := fun i ↦ d₂ (w⁻¹ i)
  have hfac : u₁ * permutationGL w * b =
      (⟨u₁, unitriangularInversionGroup_le_upperUnitriangularGroup w hu₁⟩ : UGL n F).1 *
        (diagGL d * permutationGL w) * u₂.1 := by
    have hmove : permutationGL (k := F) w * diagGL d₂ = diagGL d * permutationGL w := by
      rw [← permutationGL_mul_diagGL_mul_inv, inv_mul_cancel_right]
    calc u₁ * permutationGL w * b = u₁ * (permutationGL w * diagGL d₂) * u₂.1 := by
          simp only [u₂]; group
      _ = _ := by rw [hmove]
  refine doubleCoset_support_of_fixed_rep _ (glStandardChar χ) glAntiInvolution
    glAntiInvolution_mul (fun _ hu ↦ glAntiInvolution_mem_upperUnitriangular hu)
    (fun u ↦ Units.ext (congrArg χ (superDiagSum_glAntiInvolution u))) _ _ hfac
    fun hcompat ↦ glAntiInvolution_monomial_eq_self d w fun i hi ↦ ?_
  let j : Fin n := ⟨i.1 + 1, hi⟩; have hij : i < j := Nat.lt_succ_self i.1
  rcases lt_or_gt_of_ne (w.injective.ne (Fin.ne_of_lt hij)) with hlt | hgt
  · right
    have hconj (x : F) : (transvectionUpper hlt ((d (w i) : F) * x * ((d (w j))⁻¹ : Fˣ))).1 *
        (diagGL d * permutationGL w) =
          (diagGL d * permutationGL w) * (transvectionUpper hij x).1 := by
      have hc := conj_monomial_transvectionUnit d w (Fin.ne_of_lt hij) x
      calc (transvectionUpper hlt _).1 * (diagGL d * permutationGL w) =
            ((diagGL d * permutationGL w) * (transvectionUpper hij x).1 *
              (diagGL d * permutationGL w)⁻¹) * (diagGL d * permutationGL w) := by rw [hc]
        _ = _ := by group
    have hχeq (x : F) : (if (w j).1 = (w i).1 + 1 then
        χ ((d (w i) : F) * ((d (w j))⁻¹ : Fˣ) * x) else 1) = χ x := by
      have h := congrArg Units.val (hcompat _ _ (hconj x))
      change χ (superDiagSum (transvectionUpper hlt _)) =
        χ (superDiagSum (transvectionUpper hij x)) at h
      have hji : j.1 = i.1 + 1 := rfl
      rw [superDiagSum_transvectionUpper, superDiagSum_transvectionUpper] at h
      simp only [hji, ↓reduceIte] at h
      by_cases hst : (w j).1 = (w i).1 + 1
      · simp only [hst, ↓reduceIte] at h ⊢; simpa [mul_right_comm] using h
      · simp only [hst, ↓reduceIte] at h ⊢; simpa using h
    have hstep : (w j).1 = (w i).1 + 1 := by
      by_contra hne; apply hχ; ext x; simpa [hne] using (hχeq x).symm
    exact ⟨hstep, mul_inv_eq_one.mp (Units.ext
      (eq_one_of_addChar_mul_eq hχ fun x ↦ by simpa [hstep] using hχeq x))⟩
  · exact Or.inl hgt

/-- **Commutativity of the Gelfand--Graev Hecke algebra for `GL_n(𝔽_q)`**. -/
theorem commute_endGelfandGraev_gl [Field F] [Finite F]
    (ψ : upperUnitriangularGroup (Fin n) F →* ℂˣ) (hψ : IsGenericGLChar ψ) :
    ∀ f₁ f₂ : Representation.IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin n) F) ψ)
        (gelfandGraevRep (upperUnitriangularGroup (Fin n) F) ψ), f₁ * f₂ = f₂ * f₁ := by
  obtain ⟨χ, hχ⟩ := exists_ne_one_addChar F
  have hα (i : Fin n) (hi : i.1 + 1 < n) : ∃ a : Fˣ, ∀ x : F,
      (ψ (transvectionUpper (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1) x) : ℂ) =
        χ ((a : F) * x) := by
    have hij : i < ⟨i.1 + 1, hi⟩ := Nat.lt_succ_self i.1
    let χi : AddChar F ℂ :=
      { toFun := fun x ↦ ψ (transvectionUpper hij x)
        map_zero_eq_one' := by
          rw [show transvectionUpper hij (0 : F) = 1 from Subtype.ext (transvectionUnit_zero _),
            map_one, Units.val_one]
        map_add_eq_mul' := fun x y ↦ by
          rw [show transvectionUpper hij (x + y) =
                transvectionUpper hij x * transvectionUpper hij y from
              Subtype.ext (transvectionUnit_add _ x y), map_mul, Units.val_mul] }
    exact exists_mul_eq_addChar hχ fun h ↦ by
      obtain ⟨x, hx⟩ := hψ i hi
      have hx1 : χi x = 1 := DFunLike.congr_fun h x
      exact hx (Units.ext (by simpa [χi] using hx1))
  choose a ha using hα
  let t : Fin n → Fˣ := fun i ↦ Fin.foldl i.1 (fun acc k ↦ acc * (a ⟨k.1, lt_trans k.2 i.2⟩
    (by dsimp; have := k.2; have := i.2; omega))⁻¹) 1
  have ht_ratio (i : Fin n) (hi : i.1 + 1 < n) : t i * (t ⟨i.1 + 1, hi⟩)⁻¹ = a i hi := by
    have hstep : t ⟨i.1 + 1, hi⟩ = t i * (a i hi)⁻¹ := by
      simp only [t, Fin.foldl_succ_last]; congr 1
    rw [hstep, mul_inv_rev, inv_inv, mul_comm (a i hi), ← mul_assoc, mul_inv_cancel, one_mul]
  refine commute_endGelfandGraev_of_conj_antiInvolution _ ψ (glStandardChar χ) (diagGL t)
    (fun _ hu ↦ diagGL_conj_mem_upperUnitriangular t hu)
    (fun _ hu ↦ by simpa [← map_inv] using diagGL_conj_mem_upperUnitriangular t⁻¹ hu) (fun u ↦ ?_)
    glAntiInvolution glAntiInvolution_mul glAntiInvolution_involutive
    (fun _ hu ↦ glAntiInvolution_mem_upperUnitriangular hu)
    (fun u ↦ Units.ext (congrArg χ (superDiagSum_glAntiInvolution u))) (gl_bruhat_support hχ)
  let φ : UGL n F →* ℂˣ :=
    MonoidHom.mk' (fun v ↦ glStandardChar χ
      ⟨diagGL t * v.1 * (diagGL t)⁻¹, diagGL_conj_mem_upperUnitriangular t v.2⟩ * (ψ v)⁻¹)
      fun v w ↦ by
        rw [show (⟨diagGL t * (v * w).1 * (diagGL t)⁻¹,
            diagGL_conj_mem_upperUnitriangular t (v * w).2⟩ : UGL n F) =
          ⟨diagGL t * v.1 * (diagGL t)⁻¹, diagGL_conj_mem_upperUnitriangular t v.2⟩ *
            ⟨diagGL t * w.1 * (diagGL t)⁻¹, diagGL_conj_mem_upperUnitriangular t w.2⟩ by
          apply Subtype.ext; simp only [Subgroup.coe_mul]; group,
          map_mul, map_mul, mul_inv, mul_mul_mul_comm]
  have hvan (i j : Fin n) (hij : i < j) (x : F) : φ (transvectionUpper hij x) = 1 := by
    by_cases heq : j.1 = i.1 + 1
    · have hi : i.1 + 1 < n := by omega
      have hj : j = ⟨i.1 + 1, hi⟩ := Fin.ext heq; subst hj
      have hc : (⟨diagGL t * (transvectionUpper hij x).1 * (diagGL t)⁻¹,
          diagGL_conj_mem_upperUnitriangular t (transvectionUpper hij x).2⟩ : UGL n F) =
          transvectionUpper hij ((a i hi : F) * x) := by
        apply Subtype.ext; change diagGL t * transvectionUnit _ x * (diagGL t)⁻¹ = _
        rw [diagGL_mul_transvectionUnit_mul_inv, mul_right_comm, ← Units.val_mul, ht_ratio]
      change glStandardChar χ _ * (ψ _)⁻¹ = 1; rw [hc, mul_inv_eq_one]; apply Units.ext
      change χ (superDiagSum (transvectionUpper hij _)) = _
      rw [superDiagSum_transvectionUpper]; simp only [↓reduceIte]; exact (ha i hi x).symm
    · let k : Fin n := ⟨i.1 + 1, by omega⟩
      have hik : i < k := Nat.lt_succ_self i.1
      have hkj : k < j := by change i.1 + 1 < j.1; omega
      have hce : transvectionUpper hij x =
          transvectionUpper hik x * transvectionUpper hkj 1 *
            (transvectionUpper hik x)⁻¹ * (transvectionUpper hkj 1)⁻¹ := Subtype.ext <| by
        simpa [commutatorElement_def, mul_one] using (commutatorElement_transvectionUnit
          (Fin.ne_of_lt hik) (Fin.ne_of_lt hkj) (Fin.ne_of_lt hij) x (1 : F)).symm
      rw [hce, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm (φ (transvectionUpper hik x)), mul_assoc (φ (transvectionUpper hkj 1)),
        mul_inv_cancel, mul_one, mul_inv_cancel]
  suffices hφ : φ u = 1 by exact mul_inv_eq_one.mp hφ
  refine hom_eq_one_of_diag_peel (MonoidHom.id _) Function.injective_id φ (d0 := 1)
    (fun d v _ _ _ ⟨i, j, hij, hd, hnz⟩ ↦ ?_) u (fun _ _ _ h ↦ by omega)
  refine ⟨transvectionUpper hij (-(v.1 : Mat n F) i j), hvan i j hij _, fun r s hrs hlt ↦ ?_,
    fun r s hrs hrd h0 ↦ ?_, i, j, hij, hd, hnz, ?_⟩
  · have hne : ¬(i = r ∧ j = s) := by rintro ⟨rfl, rfl⟩; omega
    simp [coe_transvectionUnit_eq_one_add_single, Fin.ne_of_lt hrs, hne]
  · have hne : ¬(i = r ∧ j = s) := by rintro ⟨rfl, rfl⟩; exact hnz h0
    simp [coe_transvectionUnit_eq_one_add_single, Fin.ne_of_lt hrs, hne]
  · simp [coe_transvectionUnit_eq_one_add_single, Fin.ne_of_lt hij]

/-- **Gelfand--Graev multiplicity one for `GL_n(𝔽_q)`**: every irreducible complex representation
`π` satisfies `dim_ℂ Hom_G(Γ_ψ, π) ≤ 1` for every generic unipotent character `ψ`. -/
theorem gelfandGraev_multiplicity_one_gl.{u, v} {n : ℕ} {F : Type u} [Field F] [Finite F]
    (ψ : upperUnitriangularGroup (Fin n) F →* ℂˣ) (hψ : IsGenericGLChar ψ)
    (V : Type v) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) F) V) [π.IsIrreducible] :
    Module.finrank ℂ (Representation.IntertwiningMap
      (gelfandGraevRep (upperUnitriangularGroup (Fin n) F) ψ) π) ≤ 1 :=
  finrank_intertwiningMap_gelfandGraev_le_one_of_commute _ ψ
    (commute_endGelfandGraev_gl ψ hψ) V π

end GLn

/-! ### Part 3: Sharpness Criterion, Ground Evaluations, and `GL_n` Counterexamples -/
section SharpnessAndGround
open Representation MonoidAlgebra
/-- **Non-commutativity / multiplicity-one failure engine**: if a diagonal element `D ∈ G`
normalizes `U`, fixes `ψ`, and has unequal corner entries `d 0 ≠ d (n - 1)`, then the Hecke
elements supported on `U D U` and `U w₀ U` fail to commute, so multiplicity one fails for `Γ_ψ`. -/
theorem not_gelfandGraev_multiplicity_one_of_diag_ne.{u} {G : Type u} [Group G] [Finite G]
    {n : ℕ} (hn : 2 ≤ n) {E : Type*} [Field E]
    (toGL : G →* GL (Fin n) E) (hinj : Function.Injective toGL)
    (U : Subgroup G) (hU : ∀ u : G, u ∈ U → toGL u ∈ upperUnitriangularGroup (Fin n) E)
    (ψ : U →* ℂˣ) (D W : G) (d : Fin n → Eˣ)
    (hD : toGL D = diagGL d) (hW : toGL W = permutationGL Fin.revPerm)
    (hD_U : ∀ u : G, u ∈ U → D * u * D⁻¹ ∈ U)
    (hD_ψ : ∀ u : U, ψ ⟨D * u * D⁻¹, hD_U u u.2⟩ = ψ u)
    (hd_ne : d ⟨0, by omega⟩ ≠ d (⟨0, by omega⟩ : Fin n).rev) :
    ¬ ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ G V) [π.IsIrreducible],
      Module.finrank ℂ (IntertwiningMap (gelfandGraevRep U ψ) π) ≤ 1 := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite U
  rw [← gelfandGraev_multiplicity_one_iff_commute_end]
  intro hcomm
  let e := gelfandGraevIdempotent U ψ
  let he := isIdempotentElem_gelfandGraevIdempotent U ψ
  have hDe : single D (1 : ℂ) * e = e * single D 1 := by
    let f : U → U := fun u ↦ ⟨D * u * D⁻¹, hD_U u u.2⟩
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ Subtype.ext <| by
      have h1 : D * (u₁ : G) * D⁻¹ = D * (u₂ : G) * D⁻¹ := congrArg Subtype.val h
      exact mul_left_cancel (mul_right_cancel h1)
    let eD : U ≃ U := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    simp only [e, gelfandGraevIdempotent, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, single_mul_single, one_mul, mul_one]
    refine congrArg _ (Fintype.sum_equiv eD _ _ fun u ↦ ?_)
    have hψu : ψ (eD u) = ψ u := hD_ψ u
    have hgu : (eD u : G) * D = D * (u : G) := by change D * (u : G) * D⁻¹ * D = _; group
    rw [hψu, hgu]
  let A : he.Corner := he.compress (single D 1)
  let B : he.Corner := he.compress (single W 1)
  have hAB_val : (A * B).1 = e * single (D * W) 1 * e := by
    rw [show (A * B).1 = A.1 * B.1 from rfl, he.val_compress, he.val_compress]
    have hmul : (e * single D 1 * e) * (e * single W 1 * e) =
        (e * e) * (single D 1 * single W 1) * e := by
      calc _ = e * single D 1 * (e * e) * single W 1 * e := by simp only [mul_assoc]
        _ = e * (single D 1 * e) * single W 1 * e := by
              rw [show e * e = e from he.eq]; simp only [mul_assoc]
        _ = _ := by rw [hDe]; simp only [mul_assoc]
    rw [hmul, show e * e = e from he.eq, single_mul_single, one_mul]
  have hBA_val : (B * A).1 = e * single (W * D) 1 * e := by
    rw [show (B * A).1 = B.1 * A.1 from rfl, he.val_compress, he.val_compress]
    have hmul : (e * single W 1 * e) * (e * single D 1 * e) =
        e * (single W 1 * single D 1) * (e * e) := by
      calc _ = e * single W 1 * (e * e) * single D 1 * e := by simp only [mul_assoc]
        _ = e * single W 1 * (e * single D 1) * e := by
              rw [show e * e = e from he.eq]; simp only [mul_assoc]
        _ = _ := by rw [← hDe]; simp only [mul_assoc]
    rw [hmul, show e * e = e from he.eq, single_mul_single, one_mul]
  have hcoeff (g x : G) : (e * single g (1 : ℂ) * e).coeff x =
      ((Fintype.card U : ℂ)⁻¹ * (Fintype.card U : ℂ)⁻¹) *
        ∑ u₁ : U, ∑ u₂ : U, if (u₁ : G) * g * u₂ = x then ((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ)
          else 0 := by
    have hexp : e * single g (1 : ℂ) * e =
        ((Fintype.card U : ℂ)⁻¹ * (Fintype.card U : ℂ)⁻¹) •
          ∑ u₁ : U, ∑ u₂ : U, single ((u₁ : G) * g * u₂) (((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ)) := by
      simp only [e, gelfandGraevIdempotent, smul_mul_assoc, mul_smul_comm, smul_smul,
        Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₂ _ ↦ by simp [single_mul_single]
    let L : ℂ[G] →ₗ[ℂ] ℂ :=
      { toFun := fun a ↦ a.coeff x, map_add' := fun a b ↦ by simp [coeff_add]
        map_smul' := fun c a ↦ by simp [coeff_smul] }
    change L (e * single g 1 * e) = _; rw [hexp, map_smul, smul_eq_mul]; congr 1
    simp only [map_sum]; refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
    change (single _ _).coeff x = _; simp [coeff_single, Finsupp.single_apply]
  have hAB_eq_BA : A * B = B * A := by
    let eqv := heckeCornerAlgEquivEndGelfandGraev U ψ
    have hc := hcomm (eqv (MulOpposite.op B)) (eqv (MulOpposite.op A))
    rw [← map_mul, ← map_mul] at hc; exact congrArg MulOpposite.unop (eqv.injective hc)
  have hce := congrArg (fun z : he.Corner ↦ z.1.coeff (D * W)) hAB_eq_BA
  rw [hAB_val, hBA_val, hcoeff, hcoeff] at hce
  have h1 : ∀ u₁ u₂ : U, (u₁ : G) * (D * W) * u₂ = D * W ↔ u₁ = 1 ∧ u₂ = 1 := fun u₁ u₂ ↦ by
    refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
    have hconj : W⁻¹ * (D⁻¹ * (u₁ : G) * D) * W = ((u₂⁻¹ : U) : G) := by
      calc W⁻¹ * (D⁻¹ * (u₁ : G) * D) * W =
            (D * W)⁻¹ * ((u₁ : G) * (D * W) * u₂) * (u₂ : G)⁻¹ := by group
        _ = ((u₂⁻¹ : U) : G) := by rw [h]; simp
    have hu1_conj : toGL (D⁻¹ * (u₁ : G) * D) ∈ UGL n E := by
      rw [map_mul, map_mul, map_inv, hD]
      simpa [← map_inv] using diagGL_conj_mem_upperUnitriangular d⁻¹ (hU u₁ u₁.2)
    have hu2_u : (⟨toGL (u₂⁻¹ : U), hU _ (u₂⁻¹).2⟩ : UGL n E) = 1 :=
      UpperUnitriangularGroup.ext fun r s hrs ↦ by
        have he1 := congrArg (fun M : GL (Fin n) E ↦ (M : Mat n E) r s) (congrArg toGL hconj)
        rw [map_mul, map_mul, map_inv, hW,
          coe_permutationGL_inv_mul_mul_permutationGL_apply] at he1
        simp only [Fin.revPerm_apply] at he1
        have hv0 : (toGL (D⁻¹ * (u₁ : G) * D) : Mat n E) r.rev s.rev = 0 :=
          UpperUnitriangularGroup.isUpperTriangular ⟨_, hu1_conj⟩ (Fin.rev_lt_rev.mpr hrs)
        change (toGL (u₂⁻¹ : U) : Mat n E) r s = ((1 : GL (Fin n) E) : Mat n E) r s
        rw [← he1, hv0]; simp [Fin.ne_of_lt hrs]
    have hu2 : u₂ = 1 :=
      inv_injective (Subtype.ext (hinj (by simpa using congrArg Subtype.val hu2_u)))
    subst hu2; simp only [OneMemClass.coe_one, mul_one] at h
    exact ⟨Subtype.ext (mul_right_cancel (b := D * W) (by simpa using h)), rfl⟩
  have h2 : ∀ u₁ u₂ : U, (u₁ : G) * (W * D) * u₂ ≠ D * W := fun u₁ u₂ h ↦ by
    let i0 : Fin n := ⟨0, by omega⟩
    have hrow (v : UGL n E) (M : Mat n E) (k : Fin n) :
        ((v.1 : Mat n E) * M) i0.rev k = M i0.rev k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i0.rev (fun r _ hr ↦ by
        have hlt : r < i0.rev := lt_of_le_of_ne (by change r.1 ≤ n - 1; have := r.2; omega) hr
        have hv0 : (v.1 : Mat n E) i0.rev r = 0 := UpperUnitriangularGroup.isUpperTriangular v hlt
        rw [hv0, zero_mul])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), UpperUnitriangularGroup.apply_diag v, one_mul]
    have hcol (M : Mat n E) (v : UGL n E) (k : Fin n) :
        (M * (v.1 : Mat n E)) k i0 = M k i0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i0 (fun r _ hr ↦ by
        have hlt : i0 < r := lt_of_le_of_ne (Nat.zero_le r.1) hr.symm
        have hv0 : (v.1 : Mat n E) r i0 = 0 := UpperUnitriangularGroup.isUpperTriangular v hlt
        rw [hv0, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), UpperUnitriangularGroup.apply_diag v, mul_one]
    have he1 := congrArg (fun M : GL (Fin n) E ↦ (M : Mat n E) i0.rev i0) (congrArg toGL h)
    rw [map_mul, map_mul, map_mul, map_mul, hD, hW] at he1
    let WD : GL (Fin n) E := permutationGL Fin.revPerm * diagGL d
    let DW : GL (Fin n) E := diagGL d * permutationGL Fin.revPerm
    change (((toGL u₁ : Mat n E) * (WD : Mat n E)) * (toGL u₂ : Mat n E)) i0.rev i0 =
      (DW : Mat n E) i0.rev i0 at he1
    rw [hcol _ ⟨toGL u₂, hU u₂ u₂.2⟩, hrow ⟨toGL u₁, hU u₁ u₁.2⟩] at he1
    have hlhs : (WD : Mat n E) i0.rev i0 = (d i0 : E) := by
      rw [show (WD : Mat n E) = (permutationGL (k := E) (Fin.revPerm (n := n)) : Mat n E) *
        (diagGL d : Mat n E) from rfl, diagGL_coe, Matrix.mul_diagonal]
      have hp := coe_mul_permutationGL_apply (k := E) 1 (Fin.revPerm (n := n)) i0.rev i0
      simp only [one_mul, Units.val_one, Matrix.one_apply, Fin.revPerm_apply, ↓reduceIte] at hp
      rw [hp, one_mul]
    have hrhs : (DW : Mat n E) i0.rev i0 = (d i0.rev : E) := by
      rw [show (DW : Mat n E) = ((diagGL d * permutationGL Fin.revPerm : GL (Fin n) E) : Mat n E)
        from rfl, coe_mul_permutationGL_apply, diagGL_apply]; simp
    rw [hlhs, hrhs] at he1; exact hd_ne (Units.ext he1)
  have hsum1 : (∑ u₁ : U, ∑ u₂ : U, if (u₁ : G) * (D * W) * u₂ = D * W then
      ((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single (1 : U) (fun u₁ _ hu₁ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
      simp [h1, hu₁]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single (1 : U) (fun u₂ _ hu₂ ↦ by simp [hu₂])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
  have hsum2 : (∑ u₁ : U, ∑ u₂ : U, if (u₁ : G) * (W * D) * u₂ = D * W then
      ((ψ u₁)⁻¹ : ℂ) * ((ψ u₂)⁻¹ : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by simp [h2 u₁ u₂]
  rw [hsum1, hsum2, mul_one, mul_zero] at hce
  have hc0 : (Fintype.card U : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact mul_ne_zero hc0 hc0 hce

private theorem gelfandGraev_gl_f2_aux (n : ℕ) (hn : 2 ≤ n) :
    ∃ ψ : upperUnitriangularGroup (Fin n) (ZMod 2) →* ℂˣ,
      IsGenericGLChar ψ ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (GL (Fin n) (ZMod 2)) V) [π.IsIrreducible],
        Module.finrank ℂ (IntertwiningMap
          (gelfandGraevRep (upperUnitriangularGroup (Fin n) (ZMod 2)) ψ) π) ≤ 1) ∧
      Module.finrank ℂ (IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin n) (ZMod 2)) ψ)
        (Representation.trivial ℂ (GL (Fin n) (ZMod 2)) ℂ)) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨χ, hχ⟩ := exists_ne_one_addChar (ZMod 2)
  obtain ⟨x, hx⟩ : ∃ x : ZMod 2, χ x ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (DFunLike.ext _ _ hall)
  have hgen : IsGenericGLChar (glStandardChar (n := n) χ) := fun i hi ↦ ⟨x, fun h ↦ hx <| by
    have h1 := congrArg Units.val h
    have hij : i < ⟨i.1 + 1, hi⟩ := Nat.lt_succ_self i.1
    change χ (superDiagSum (transvectionUpper hij x)) = 1 at h1
    rw [superDiagSum_transvectionUpper] at h1; simpa using h1⟩
  refine ⟨glStandardChar χ, hgen,
    fun V _ _ π _ ↦ gelfandGraev_multiplicity_one_gl (glStandardChar χ) hgen V π,
    finrank_intertwiningMap_gelfandGraev_trivial_eq_zero _ _ ?_⟩
  obtain ⟨y, hy⟩ := hgen ⟨0, by omega⟩ (by dsimp; omega); exact ⟨_, hy⟩

/-- Concrete ground evaluation for `GL_2(𝔽_2)`: exhibits a generic unipotent character `ψ`,
verifies multiplicity one for all irreducibles, and shows Whittaker dimension `0` on `1_G`. -/
theorem gelfandGraev_gl2_f2 :
    ∃ ψ : upperUnitriangularGroup (Fin 2) (ZMod 2) →* ℂˣ, IsGenericGLChar ψ ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (GL (Fin 2) (ZMod 2)) V) [π.IsIrreducible],
        Module.finrank ℂ (IntertwiningMap
          (gelfandGraevRep (upperUnitriangularGroup (Fin 2) (ZMod 2)) ψ) π) ≤ 1) ∧
      Module.finrank ℂ (IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin 2) (ZMod 2)) ψ)
        (Representation.trivial ℂ (GL (Fin 2) (ZMod 2)) ℂ)) = 0 :=
  gelfandGraev_gl_f2_aux 2 le_rfl

/-- Concrete ground evaluation for `GL_3(𝔽_2)`: exhibits a generic unipotent character `ψ`,
verifies multiplicity one for all irreducibles, and shows Whittaker dimension `0` on `1_G`. -/
theorem gelfandGraev_gl3_f2 :
    ∃ ψ : upperUnitriangularGroup (Fin 3) (ZMod 2) →* ℂˣ, IsGenericGLChar ψ ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (GL (Fin 3) (ZMod 2)) V) [π.IsIrreducible],
        Module.finrank ℂ (IntertwiningMap
          (gelfandGraevRep (upperUnitriangularGroup (Fin 3) (ZMod 2)) ψ) π) ≤ 1) ∧
      Module.finrank ℂ (IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin 3) (ZMod 2)) ψ)
        (Representation.trivial ℂ (GL (Fin 3) (ZMod 2)) ℂ)) = 0 :=
  gelfandGraev_gl_f2_aux 3 (by decide)

private theorem zmod3_one_ne_neg_one : (1 : ZMod 3) ≠ -1 := by decide

/-- Drop-one sharpness for `GL_2(𝔽_3)`: dropping genericity (`ψ = 1`) breaks multiplicity one. -/
theorem not_gelfandGraev_multiplicity_one_gl2_f3_trivial :
    ¬ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GL (Fin 2) (ZMod 3)) V) [π.IsIrreducible],
      Module.finrank ℂ (IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin 2) (ZMod 3)) 1) π) ≤ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let d : Fin 2 → (ZMod 3)ˣ := ![1, -1]
  refine not_gelfandGraev_multiplicity_one_of_diag_ne (by omega : 2 ≤ 2) (MonoidHom.id _)
    Function.injective_id (upperUnitriangularGroup (Fin 2) (ZMod 3)) (fun _ h ↦ h) 1
    (diagGL d) (permutationGL Fin.revPerm) d rfl rfl
    (fun _ hu ↦ diagGL_conj_mem_upperUnitriangular d hu) (fun _ ↦ rfl)
    (fun h ↦ zmod3_one_ne_neg_one (by simpa [d] using congrArg Units.val h))

/-- Drop-one sharpness for `GL_3(𝔽_3)`: even a partially degenerate character nontrivial on the
first simple root and trivial on the second simple root fails multiplicity one. -/
theorem not_gelfandGraev_multiplicity_one_gl3_f3_partial :
    ∃ ψ : upperUnitriangularGroup (Fin 3) (ZMod 3) →* ℂˣ,
      (∃ x : ZMod 3, ψ (transvectionUpper (show (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩ by decide)
        x) ≠ 1) ∧ ¬ IsGenericGLChar ψ ∧
      ¬ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (GL (Fin 3) (ZMod 3)) V) [π.IsIrreducible],
        Module.finrank ℂ (IntertwiningMap
          (gelfandGraevRep (upperUnitriangularGroup (Fin 3) (ZMod 3)) ψ) π) ≤ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨χ, hχ⟩ := exists_ne_one_addChar (ZMod 3)
  obtain ⟨x0, hx0⟩ : ∃ x : ZMod 3, χ x ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (DFunLike.ext _ _ hall)
  let ψ : UGL 3 (ZMod 3) →* ℂˣ := MonoidHom.mk'
    (fun u ↦ addCharToUnits χ ((u.1 : Mat 3 (ZMod 3)) 0 1)) fun u v ↦ by
      rw [← addCharToUnits_add]; congr 1; exact superDiagEntry_mul u v ⟨0, by decide⟩ (by decide)
  have hgen0 : ψ (transvectionUpper (show (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩ by decide) x0)
      ≠ 1 := fun h ↦ hx0 <| by
    have h1 := congrArg Units.val h
    change χ (((transvectionUnit _ x0 : GL (Fin 3) (ZMod 3)) : Mat 3 (ZMod 3)) 0 1) = 1 at h1
    simpa [coe_transvectionUnit_eq_one_add_single] using h1
  have hnotgen : ¬ IsGenericGLChar ψ := fun hgen ↦ by
    obtain ⟨x, hx⟩ := hgen ⟨1, by decide⟩ (by decide); apply hx; apply Units.ext
    change χ (((transvectionUnit _ x : GL (Fin 3) (ZMod 3)) : Mat 3 (ZMod 3)) 0 1) = 1
    simp [coe_transvectionUnit_eq_one_add_single]
  let d : Fin 3 → (ZMod 3)ˣ := ![1, 1, -1]
  refine ⟨ψ, ⟨x0, hgen0⟩, hnotgen,
    not_gelfandGraev_multiplicity_one_of_diag_ne (by omega : 2 ≤ 3) (MonoidHom.id _)
      Function.injective_id (upperUnitriangularGroup (Fin 3) (ZMod 3)) (fun _ h ↦ h) ψ
      (diagGL d) (permutationGL Fin.revPerm) d rfl rfl
      (fun _ hu ↦ diagGL_conj_mem_upperUnitriangular d hu) (fun u ↦ ?_)
      (fun h ↦ zmod3_one_ne_neg_one (by simpa [d] using congrArg Units.val h))⟩
  apply Units.ext
  change χ (((diagGL d * u.1 * (diagGL d)⁻¹ : GL (Fin 3) (ZMod 3)) : Mat 3 (ZMod 3)) 0 1) =
    χ ((u.1 : Mat 3 (ZMod 3)) 0 1)
  rw [diagGL_conj_apply]; simp [d]

end SharpnessAndGround

end PaperLib.RepresentationTheory.GelfandGraev
