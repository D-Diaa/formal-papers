/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.GradedResolution.TotalBetti

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Nonzerodivisor Change of Rings for Ext

This module proves the ungraded change-of-rings isomorphism for `Ext`: if `x₀` is a
nonzerodivisor on a commutative ring `P` and on a `P`-module `M`, and `K` is a `P`-module
annihilated by `x₀`, then `Ext^i_P(M, K) ≅ Ext^i_{P/(x₀)}(M / x₀ M, K)` as `P`-modules (and
`k`-linearly when `P` is a `k`-algebra over a field `k`), specializing to invariance of ungraded
total Betti numbers `dim_k Ext^i_P(P/I, k)` modulo a variable `x₀`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumericalSemigroup.annihilatedQuotientModule`,
  `PaperLib.NumericalSemigroup.annihilatedModuleCat`,
  `PaperLib.NumericalSemigroup.quotientSMulModuleCat`: induced `(P ⧸ Ideal.span {x₀})`-module
  structures for annihilated modules and quotients `M / x₀ M`.
- `PaperLib.NumericalSemigroup.extLinearEquivQuotientOfIsSMulRegular`: `k`-linear change-of-rings
  equivalence `Ext^i_P(M, K) ≃ₗ[k] Ext^i_{P/(x₀)}(Mbar, K)`.
- `PaperLib.NumericalSemigroup.mvPolyModVarEquiv`,
  `PaperLib.NumericalSemigroup.mvPolyQuotientModVar`: canonical quotient isomorphism
  `k[x_v : v ∈ Option R] ⧸ (x_none) ≃ₐ[k] k[x_r : r ∈ R]` and quotient module `(P / I) / x_none`.

## Main results

- `PaperLib.NumericalSemigroup.extEquivQuotientOfIsSMulRegular`: ungraded nonzerodivisor
  change-of-rings isomorphism for `Ext`.
- `PaperLib.NumericalSemigroup.mvPolyTotalBetti_quotient_mod_var`: invariance of total Betti
  numbers `dim_k Ext^i_P(P/I, k) = dim_k Ext^i_{Pbar}((P/I)/x_none(P/I), k)` modulo a
  nonzerodivisor polynomial variable.

## References

- B. Braun, T. Gomes, E. Miller, C. O'Neill, and A. Sobieska, *Minimal free resolutions of
  numerical semigroup algebras via Apéry specialization*, Pacific J. Math. 334 (2025), no. 2,
  211–231, doi:10.2140/pjm.2025.334.211.

## Tags

Ext, change of rings, nonzerodivisor, projective resolution, total Betti numbers
-/

public section

namespace PaperLib.NumericalSemigroup

open CategoryTheory CategoryTheory.Abelian

section ExtNonzerodivisor

universe u uk uR

/-- Given a commutative ring `P`, an ideal `I ≤ P`, and a `P`-module `N` annihilated by `I`,
the induced `(P ⧸ I)`-module structure on `N` with `(Ideal.Quotient.mk I p) • z = p • z`. -/
@[expose, instance_reducible]
noncomputable def annihilatedQuotientModule {P : Type*} [CommRing P] (I : Ideal P)
    (N : Type*) [AddCommGroup N] [Module P N] (hN : ∀ a ∈ I, ∀ z : N, a • z = 0) :
    Module (P ⧸ I) N :=
  let φ : P ⧸ I →+* Module.End ℤ N :=
    Ideal.Quotient.lift I
      { toFun := fun p ↦ (LinearMap.lsmul P N p).restrictScalars ℤ
        map_one' := LinearMap.ext fun z ↦ one_smul P z
        map_mul' := fun p q ↦ LinearMap.ext fun z ↦ mul_smul p q z
        map_zero' := LinearMap.ext fun z ↦ zero_smul P z
        map_add' := fun p q ↦ LinearMap.ext fun z ↦ add_smul p q z }
      fun a ha ↦ LinearMap.ext fun z ↦ hN a ha z
  { smul := fun q z ↦ φ q z
    one_smul := fun z ↦ by change φ 1 z = z; rw [map_one]; rfl
    mul_smul := fun q₁ q₂ z ↦ by change φ (q₁ * q₂) z = φ q₁ (φ q₂ z); rw [map_mul]; rfl
    smul_zero := fun q ↦ map_zero (φ q)
    smul_add := fun q z₁ z₂ ↦ map_add (φ q) z₁ z₂
    add_smul := fun q₁ q₂ z ↦ by change φ (q₁ + q₂) z = φ q₁ z + φ q₂ z; rw [map_add]; rfl
    zero_smul := fun z ↦ by change φ 0 z = 0; rw [map_zero]; rfl }

/-- Evaluation of `annihilatedQuotientModule` scalar multiplication at `Ideal.Quotient.mk I p`. -/
@[simp]
theorem annihilatedQuotientModule_mk_smul {P : Type*} [CommRing P] (I : Ideal P)
    (N : Type*) [AddCommGroup N] [Module P N] (hN : ∀ a ∈ I, ∀ z : N, a • z = 0)
    (p : P) (z : N) :
    @HSMul.hSMul (P ⧸ I) N N (@instHSMul _ _ (annihilatedQuotientModule I N hN).toSMul)
        (Ideal.Quotient.mk I p) z = p • z :=
  rfl

/-- Scalar compatibility `IsScalarTower P (P ⧸ I) N` for `annihilatedQuotientModule`. -/
theorem annihilatedQuotientModule_isScalarTower {P : Type*} [CommRing P] (I : Ideal P)
    (N : Type*) [AddCommGroup N] [Module P N] (hN : ∀ a ∈ I, ∀ z : N, a • z = 0) :
    @IsScalarTower P (P ⧸ I) N _ (annihilatedQuotientModule I N hN).toSMul _ := by
  let _ := annihilatedQuotientModule I N hN
  refine ⟨fun p q z ↦ ?_⟩
  induction q using Quotient.inductionOn with | _ q => ?_
  change (Ideal.Quotient.mk I (p * q)) • z = p • ((Ideal.Quotient.mk I q) • z)
  rw [annihilatedQuotientModule_mk_smul, annihilatedQuotientModule_mk_smul, mul_smul]

/-- A `P`-module `N` annihilated by `x₀ : P` is annihilated by `Ideal.span {x₀}`. -/
theorem forall_mem_span_singleton_smul_eq_zero {P : Type*} [CommRing P] {x₀ : P}
    {N : Type*} [AddCommGroup N] [Module P N] (hN : ∀ z : N, x₀ • z = 0) :
    ∀ a ∈ Ideal.span ({x₀} : Set P), ∀ z : N, a • z = 0 := by
  intro a ha z
  rw [Ideal.mem_span_singleton] at ha
  rcases ha with ⟨r, rfl⟩
  rw [mul_comm, mul_smul, hN z, smul_zero]

/-- A `P`-module `N` viewed as a `(P ⧸ Ideal.span {x₀})`-module when `x₀` annihilates `N`. -/
@[expose]
noncomputable def annihilatedModuleCat {P : Type u} [CommRing P] (x₀ : P)
    (N : Type u) [AddCommGroup N] [Module P N] (hN : ∀ z : N, x₀ • z = 0) :
    ModuleCat.{u} (P ⧸ Ideal.span {x₀}) :=
  let _ := annihilatedQuotientModule (Ideal.span {x₀}) N
    (forall_mem_span_singleton_smul_eq_zero hN)
  ModuleCat.of (P ⧸ Ideal.span {x₀}) N

/-- The quotient `M ⧸ LinearMap.range (LinearMap.lsmul P M x₀)` (`M / x₀ M`) bundled as a
`(P ⧸ Ideal.span {x₀})`-module in `ModuleCat`. -/
@[expose]
noncomputable def quotientSMulModuleCat {P : Type u} [CommRing P] (x₀ : P)
    (M : Type u) [AddCommGroup M] [Module P M] :
    ModuleCat.{u} (P ⧸ Ideal.span {x₀}) :=
  annihilatedModuleCat x₀ (M ⧸ LinearMap.range (LinearMap.lsmul P M x₀)) fun z ↦ by
    induction z using Submodule.Quotient.induction_on with | _ m => ?_
    change Submodule.Quotient.mk (x₀ • m) = 0
    exact (Submodule.Quotient.eq _).mpr (by rw [sub_zero]; exact ⟨m, rfl⟩)

private lemma modQuotient_annihilated {P : Type u} [CommRing P] (x₀ : P)
    (M : Type u) [AddCommGroup M] [Module P M]
    (z : M ⧸ LinearMap.range (LinearMap.lsmul P M x₀)) : x₀ • z = 0 := by
  induction z using Submodule.Quotient.induction_on with | _ m => ?_
  change Submodule.Quotient.mk (x₀ • m) = 0
  exact (Submodule.Quotient.eq _).mpr (by rw [sub_zero]; exact ⟨m, rfl⟩)

private lemma isSMulRegular_of_projective {P : Type u} [CommRing P] {x₀ : P}
    (hx₀P : IsSMulRegular P x₀) (F : ModuleCat.{u} P) [Projective F] :
    IsSMulRegular (F : Type u) x₀ := by
  intro y₁ y₂ heq
  suffices h0 : ∀ y : F, x₀ • y = 0 → y = 0 by
    have hsub : x₀ • (y₁ - y₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact heq
    exact sub_eq_zero.mp (h0 (y₁ - y₂) hsub)
  intro y hy
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective P F)
  have hsy : x₀ • s y = 0 := by rw [← s.map_smul, hy, map_zero]
  have hsz : s y = 0 := by
    ext f
    have h1 := congrArg (fun (g : F →₀ P) ↦ g f) hsy
    rw [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h1
    exact hx₀P (by simpa [smul_eq_mul] using h1)
  have hys := hs y
  rw [hsz, map_zero] at hys
  exact hys.symm

private noncomputable abbrev modQuotientCarrier {P : Type u} [CommRing P] (x₀ : P)
    (N : ModuleCat.{u} P) : Type u :=
  N ⧸ LinearMap.range (LinearMap.lsmul P N x₀)

private noncomputable def modQuotientObj {P : Type u} [CommRing P] (x₀ : P)
    (N : ModuleCat.{u} P) : ModuleCat.{u} (P ⧸ Ideal.span {x₀}) :=
  quotientSMulModuleCat x₀ N

private noncomputable def modQuotientMk {P : Type u} [CommRing P] (x₀ : P)
    (N : ModuleCat.{u} P) : N →ₗ[P] modQuotientCarrier x₀ N :=
  (LinearMap.range (LinearMap.lsmul P N x₀)).mkQ

private noncomputable def modQuotientMkObj {P : Type u} [CommRing P] (x₀ : P)
    (N : ModuleCat.{u} P) (y : N) : modQuotientObj x₀ N :=
  Submodule.Quotient.mk y

private lemma modQuotientObj_mk_add {P : Type u} [CommRing P] (x₀ : P)
    (N : ModuleCat.{u} P) (y₁ y₂ : N) :
    modQuotientMkObj x₀ N (y₁ + y₂) =
      modQuotientMkObj x₀ N y₁ + modQuotientMkObj x₀ N y₂ :=
  rfl

private lemma modQuotientObj_mk_smul {P : Type u} [CommRing P] (x₀ : P)
    (N : ModuleCat.{u} P) (p : P) (y : N) :
    modQuotientMkObj x₀ N (p • y) =
      (Ideal.Quotient.mk (Ideal.span {x₀}) p : P ⧸ Ideal.span {x₀}) •
        modQuotientMkObj x₀ N y :=
  rfl

private noncomputable def modQuotientHom {P : Type u} [CommRing P] {x₀ : P}
    (N : ModuleCat.{u} P) (K : ModuleCat.{u} (P ⧸ Ideal.span {x₀}))
    [Module P K] (hsmul : ∀ (p : P) (z : K), Ideal.Quotient.mk (Ideal.span {x₀}) p • z = p • z)
    (g : modQuotientCarrier x₀ N →ₗ[P] K) : modQuotientObj x₀ N ⟶ K :=
  let _ := annihilatedQuotientModule (Ideal.span {x₀}) (modQuotientCarrier x₀ N)
    (forall_mem_span_singleton_smul_eq_zero (modQuotient_annihilated x₀ N))
  ModuleCat.ofHom (X := modQuotientCarrier x₀ N) (Y := K)
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun q z ↦ by
        induction q using Quotient.inductionOn with | _ p => ?_
        change g (Ideal.Quotient.mk (Ideal.span {x₀}) p • z) =
          Ideal.Quotient.mk (Ideal.span {x₀}) p • g z
        rw [annihilatedQuotientModule_mk_smul, g.map_smul, hsmul] }

private noncomputable def modQuotientMap {P : Type u} [CommRing P] (x₀ : P)
    {N₁ N₂ : ModuleCat.{u} P} (f : N₁ ⟶ N₂) :
    modQuotientObj x₀ N₁ ⟶ modQuotientObj x₀ N₂ :=
  let hle : LinearMap.range (LinearMap.lsmul P N₁ x₀) ≤
      (LinearMap.range (LinearMap.lsmul P N₂ x₀)).comap f.hom := by
    rintro _ ⟨y, rfl⟩
    exact ⟨f.hom y, (f.hom.map_smul x₀ y).symm⟩
  let gP : modQuotientCarrier x₀ N₁ →ₗ[P] modQuotientCarrier x₀ N₂ :=
    Submodule.mapQ _ _ f.hom hle
  let _ : Module P (modQuotientObj x₀ N₂) :=
    (inferInstance : Module P (modQuotientCarrier x₀ N₂))
  modQuotientHom N₁ (modQuotientObj x₀ N₂) (fun _ _ ↦ rfl) gP

private lemma modQuotientMap_apply {P : Type u} [CommRing P] (x₀ : P)
    {N₁ N₂ : ModuleCat.{u} P} (f : N₁ ⟶ N₂) (y : N₁) :
    (modQuotientMap x₀ f).hom (modQuotientMkObj x₀ N₁ y) = modQuotientMkObj x₀ N₂ (f.hom y) :=
  rfl

private lemma modQuotientMap_comp {P : Type u} [CommRing P] (x₀ : P)
    {N₁ N₂ N₃ : ModuleCat.{u} P} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    modQuotientMap x₀ (f ≫ g) = modQuotientMap x₀ f ≫ modQuotientMap x₀ g := by
  apply ModuleCat.hom_ext
  ext z
  induction z using Submodule.Quotient.induction_on with | _ y => ?_
  change (modQuotientMap x₀ (f ≫ g)).hom (modQuotientMkObj x₀ N₁ y) =
    (modQuotientMap x₀ g).hom ((modQuotientMap x₀ f).hom (modQuotientMkObj x₀ N₁ y))
  simp only [modQuotientMap_apply, ModuleCat.hom_comp, LinearMap.comp_apply]

private lemma projective_modQuotientObj {P : Type u} [CommRing P] (x₀ : P)
    (F : ModuleCat.{u} P) [Projective F] : Projective (modQuotientObj x₀ F) := by
  refine ⟨fun {A B} f e _ ↦ ?_⟩
  let ρ : P →+* P ⧸ Ideal.span {x₀} := Ideal.Quotient.mk (Ideal.span {x₀})
  have he_surj : Function.Surjective e.hom := (ModuleCat.epi_iff_surjective e).mp inferInstance
  let A_P : ModuleCat.{u} P := (ModuleCat.restrictScalars ρ).obj A
  let B_P : ModuleCat.{u} P := (ModuleCat.restrictScalars ρ).obj B
  let e_P : A_P ⟶ B_P := (ModuleCat.restrictScalars ρ).map e
  have heP : Epi e_P := (ModuleCat.epi_iff_surjective e_P).mpr fun b ↦ he_surj b
  let qF_P : F ⟶ B_P :=
    ModuleCat.ofHom (X := F) (Y := B_P)
      { toFun := fun y ↦ (f.hom (modQuotientMkObj x₀ F y) : B_P)
        map_add' := fun y₁ y₂ ↦ by
          change (f.hom (modQuotientMkObj x₀ F (y₁ + y₂)) : B) =
            f.hom (modQuotientMkObj x₀ F y₁) + f.hom (modQuotientMkObj x₀ F y₂)
          rw [modQuotientObj_mk_add, f.hom.map_add]
        map_smul' := fun p y ↦ by
          change (f.hom (modQuotientMkObj x₀ F (p • y)) : B) =
            ρ p • f.hom (modQuotientMkObj x₀ F y)
          rw [modQuotientObj_mk_smul, f.hom.map_smul] }
  obtain ⟨g, hg⟩ := Projective.factors qF_P e_P
  have hg_kill : ∀ y : F, g.hom (x₀ • y) = 0 := fun y ↦ by
    rw [g.hom.map_smul]
    change ρ x₀ • (g.hom y : A) = 0
    have h0 : ρ x₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x₀)
    rw [h0, zero_smul]
  have hker : LinearMap.range (LinearMap.lsmul P F x₀) ≤
      LinearMap.ker (g.hom : F →ₗ[P] A_P) := by
    rintro _ ⟨y, rfl⟩
    exact hg_kill y
  let gbar_lin : modQuotientCarrier x₀ F →ₗ[P] A_P := Submodule.liftQ _ g.hom hker
  let gbar : modQuotientObj x₀ F ⟶ A :=
    ModuleCat.ofHom (X := modQuotientObj x₀ F) (Y := A)
      { toFun := fun z ↦ (gbar_lin z : A)
        map_add' := fun z₁ z₂ ↦ by
          induction z₁ using Submodule.Quotient.induction_on with | _ y₁ => ?_
          induction z₂ using Submodule.Quotient.induction_on with | _ y₂ => ?_
          change gbar_lin (modQuotientMk x₀ F (y₁ + y₂)) =
            gbar_lin (modQuotientMk x₀ F y₁) + gbar_lin (modQuotientMk x₀ F y₂)
          change g.hom (y₁ + y₂) = g.hom y₁ + g.hom y₂
          exact g.hom.map_add y₁ y₂
        map_smul' := fun q z ↦ by
          induction q using Quotient.inductionOn with | _ p => ?_
          induction z using Submodule.Quotient.induction_on with | _ y => ?_
          change (gbar_lin (modQuotientMk x₀ F (p • y)) : A) =
            ρ p • (gbar_lin (modQuotientMk x₀ F y) : A)
          change (g.hom (p • y) : A) = ρ p • (g.hom y : A)
          rw [g.hom.map_smul]
          rfl }
  refine ⟨gbar, ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_⟩
  induction z using Submodule.Quotient.induction_on with | _ y => ?_
  have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) y
  change (g ≫ e_P).hom y = qF_P.hom y at hy
  exact hy

private lemma ext_smul_eq_algebraMap_smul (k : Type uk) [Field k]
    {P : Type u} [CommRing P] [Algebra k P] (M K : ModuleCat.{u} P) (i : ℕ)
    (c : k) (z : Ext.{u} M K i) : c • z = (algebraMap k P c) • z := by
  cases i with
  | zero =>
      apply (Ext.linearEquiv₀ (R := P) (X := M) (Y := K)).injective
      rw [LinearEquiv.map_smul (Ext.linearEquiv₀ (R := P))]
      change (Ext.linearEquiv₀ (R := k) (c • z)) = _
      rw [LinearEquiv.map_smul (Ext.linearEquiv₀ (R := k))]
      ext m; rfl
  | succ n =>
      let R := ProjectiveResolution.of M
      obtain ⟨h, hh, rfl⟩ := R.extMk_surjective z (n + 2) rfl
      rw [R.smul_extMk, R.smul_extMk]
      congr 1

private noncomputable def annihilatedExtQuotientLinearEquiv
    {P : Type u} [CommRing P] {x₀ : P} (hx₀P : IsSMulRegular P x₀)
    {M : Type u} [AddCommGroup M] [Module P M] (hx₀M : IsSMulRegular M x₀)
    {Mbar : Type u} [AddCommGroup Mbar]
    [Module (P ⧸ Ideal.span {x₀}) Mbar] [Module P Mbar]
    [IsScalarTower P (P ⧸ Ideal.span {x₀}) Mbar]
    (qM : M →ₗ[P] Mbar) (hqM : Function.Surjective qM)
    (hkerM : LinearMap.ker qM = LinearMap.range (LinearMap.lsmul P M x₀))
    {K : Type u} [AddCommGroup K]
    [Module (P ⧸ Ideal.span {x₀}) K] [Module P K]
    [IsScalarTower P (P ⧸ Ideal.span {x₀}) K] (i : ℕ) :
    { e : Ext.{u} (ModuleCat.of P M) (ModuleCat.of P K) i →ₛₗ[Ideal.Quotient.mk (Ideal.span {x₀})]
        Ext.{u} (ModuleCat.of (P ⧸ Ideal.span {x₀}) Mbar)
          (ModuleCat.of (P ⧸ Ideal.span {x₀}) K) i //
      Function.Bijective e } := by
  let Pbar := P ⧸ Ideal.span {x₀}
  let ρ : P →+* Pbar := Ideal.Quotient.mk (Ideal.span {x₀})
  let M_P : ModuleCat.{u} P := ModuleCat.of P M
  let K_P : ModuleCat.{u} P := ModuleCat.of P K
  let Mbar_C : ModuleCat.{u} Pbar := ModuleCat.of Pbar Mbar
  let K_C : ModuleCat.{u} Pbar := ModuleCat.of Pbar K
  have hsmul_K (p : P) (z : K) : ρ p • z = p • z := by
    change algebraMap P Pbar p • z = p • z; exact algebraMap_smul Pbar p z
  have hsmul_Mbar (p : P) (z : Mbar) : ρ p • z = p • z := by
    change algebraMap P Pbar p • z = p • z; exact algebraMap_smul Pbar p z
  have hx₀K : ∀ z : K, x₀ • z = 0 := fun z ↦ by
    have h0 : ρ x₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x₀)
    rw [← hsmul_K x₀ z, h0, zero_smul]
  let fwdP_P : modQuotientCarrier x₀ M_P →ₗ[P] Mbar :=
    Submodule.liftQ _ qM (le_of_eq hkerM.symm)
  have hbij : Function.Bijective fwdP_P := by
    refine ⟨LinearMap.ker_eq_bot.mp ?_, fun y ↦ ?_⟩
    · rw [Submodule.ker_liftQ, hkerM, Submodule.mkQ_map_self]
    · obtain ⟨m, rfl⟩ := hqM y
      exact ⟨Submodule.Quotient.mk m, rfl⟩
  let _ := annihilatedQuotientModule (Ideal.span {x₀}) (modQuotientCarrier x₀ M_P)
    (forall_mem_span_singleton_smul_eq_zero (modQuotient_annihilated x₀ M_P))
  let fwd_lin : modQuotientCarrier x₀ M_P →ₗ[Pbar] Mbar :=
    { toFun := fwdP_P
      map_add' := fwdP_P.map_add
      map_smul' := fun q z ↦ by
        induction q using Quotient.inductionOn with | _ p => ?_
        induction z using Submodule.Quotient.induction_on with | _ m => ?_
        change qM (p • m) = ρ p • qM m
        rw [qM.map_smul, hsmul_Mbar] }
  let isoM : modQuotientObj x₀ M_P ≅ Mbar_C :=
    LinearEquiv.toModuleIso (LinearEquiv.ofBijective fwd_lin hbij)
  let R : ProjectiveResolution M_P := ProjectiveResolution.of M_P
  have hFn_reg (n : ℕ) : IsSMulRegular (R.complex.X n : Type u) x₀ :=
    isSMulRegular_of_projective hx₀P (R.complex.X n)
  let Q_X (n : ℕ) : ModuleCat.{u} Pbar := modQuotientObj x₀ (R.complex.X n)
  let Q_d (n : ℕ) : Q_X (n + 1) ⟶ Q_X n := modQuotientMap x₀ (R.complex.d (n + 1) n)
  have hQd (n : ℕ) : Q_d (n + 1) ≫ Q_d n = 0 := by
    rw [← modQuotientMap_comp, R.complex.d_comp_d]
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    change (modQuotientMap x₀ 0).hom (modQuotientMkObj x₀ (R.complex.X (n + 2)) y) = 0
    simp only [modQuotientMap_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    rfl
  let Q_C : ChainComplex (ModuleCat.{u} Pbar) ℕ := ChainComplex.of Q_X Q_d hQd
  have hQ_d10 : Q_C.d 1 0 = Q_d 0 := ChainComplex.of_d _ _ 0
  let ε_bar : Q_X 0 ⟶ Mbar_C :=
    modQuotientHom (R.complex.X 0) Mbar_C hsmul_Mbar
      (Submodule.liftQ _ (qM.comp (R.π.f 0).hom) (by
        rintro _ ⟨y, rfl⟩
        change qM ((R.π.f 0).hom (x₀ • y)) = 0
        rw [(R.π.f 0).hom.map_smul]
        exact LinearMap.mem_ker.mp (hkerM.ge ⟨(R.π.f 0).hom y, rfl⟩)))
  have hε_comp : Q_C.d 1 0 ≫ ε_bar = 0 := by
    rw [hQ_d10]
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    change ε_bar.hom ((modQuotientMap x₀ (R.complex.d 1 0)).hom
      (modQuotientMkObj x₀ (R.complex.X 1) y)) = 0
    rw [modQuotientMap_apply]
    have h0 : (R.complex.d 1 0 ≫ R.π.f 0).hom y = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom R.complex_d_comp_π_f_zero) y
    change qM ((R.complex.d 1 0 ≫ R.π.f 0).hom y) = 0
    rw [h0]
    exact map_zero qM
  let π_bar : Q_C ⟶ (ChainComplex.single₀ _).obj Mbar_C :=
    (ChainComplex.toSingle₀Equiv Q_C Mbar_C).symm ⟨ε_bar, hε_comp⟩
  have hπ0 : π_bar.f 0 = ε_bar := by
    dsimp [π_bar]
    exact @ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _ _ _ Q_C Mbar_C ε_bar hε_comp
  have hR_epi0 : Function.Surjective (R.π.f 0).hom :=
    (ModuleCat.epi_iff_surjective (R.π.f 0)).mp inferInstance
  have hR_ex0 : ∀ y : R.complex.X 0, (R.π.f 0).hom y = 0 →
      ∃ u : R.complex.X 1, (R.complex.d 1 0).hom u = y :=
    (ShortComplex.moduleCat_exact_iff _).mp R.exact₀
  have hR_ex (n : ℕ) : ∀ y : R.complex.X (n + 1), (R.complex.d (n + 1) n).hom y = 0 →
      ∃ u : R.complex.X (n + 2), (R.complex.d (n + 2) (n + 1)).hom u = y :=
    (ShortComplex.moduleCat_exact_iff _).mp (R.exact_succ n)
  let Rbar : ProjectiveResolution Mbar_C :=
    { complex := Q_C
      projective := fun n ↦ projective_modQuotientObj x₀ (R.complex.X n)
      π := π_bar
      quasiIso := by
        refine ⟨?_⟩; rintro (_ | n)
        · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
          · refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr fun mbar ↦ ?_⟩
            · rw [ShortComplex.moduleCat_exact_iff]
              intro z hz
              induction z using Submodule.Quotient.induction_on with | _ y => ?_
              change (π_bar.f 0).hom (modQuotientMkObj x₀ (R.complex.X 0) y) = 0 at hz
              rw [hπ0] at hz
              let yM : M := (R.π.f 0).hom y
              have hmem : yM ∈ LinearMap.range (LinearMap.lsmul P M x₀) := by
                rw [← hkerM, LinearMap.mem_ker]; exact hz
              rcases hmem with ⟨m, hm⟩
              have hm' : x₀ • m = yM := hm
              obtain ⟨w, hw⟩ := hR_epi0 m
              let wM : M := (R.π.f 0).hom w
              have hwM : wM = m := hw
              obtain ⟨u, hu⟩ := hR_ex0 (y - x₀ • w) (by
                rw [map_sub, (R.π.f 0).hom.map_smul]
                change yM - x₀ • wM = 0
                rw [hwM, hm', sub_self])
              refine ⟨modQuotientMkObj x₀ (R.complex.X 1) u, ?_⟩
              have hstep : (Q_C.d 1 0).hom (modQuotientMkObj x₀ (R.complex.X 1) u) =
                  modQuotientMkObj x₀ (R.complex.X 0) ((R.complex.d 1 0).hom u) := by
                rw [hQ_d10]; rfl
              change (Q_C.d 1 0).hom (modQuotientMkObj x₀ (R.complex.X 1) u) =
                modQuotientMkObj x₀ (R.complex.X 0) y
              rw [hstep, hu]
              exact (Submodule.Quotient.eq _).mpr
                (by rw [sub_sub_cancel_left, neg_mem_iff]; exact ⟨w, rfl⟩)
            · dsimp; rw [hπ0]
              obtain ⟨m, rfl⟩ := hqM mbar
              obtain ⟨y, hy⟩ := hR_epi0 m
              exact ⟨modQuotientMkObj x₀ (R.complex.X 0) y,
                by change qM ((R.π.f 0).hom y) = _; rw [hy]⟩
          all_goals rfl
        · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
            HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff]
          intro z hz
          induction z using Submodule.Quotient.induction_on with | _ y => ?_
          have hdn : Q_C.d (n + 1) n = modQuotientMap x₀ (R.complex.d (n + 1) n) :=
            ChainComplex.of_d Q_X Q_d n
          have hdz : (Q_C.d (n + 1) n).hom (modQuotientMkObj x₀ (R.complex.X (n + 1)) y) =
              modQuotientMkObj x₀ (R.complex.X n) ((R.complex.d (n + 1) n).hom y) := by
            rw [hdn]; rfl
          have hz' : (Q_C.d (n + 1) n).hom (modQuotientMkObj x₀ (R.complex.X (n + 1)) y) = 0 := hz
          rw [hdz] at hz'
          have hmem : (R.complex.d (n + 1) n).hom y ∈
              LinearMap.range (LinearMap.lsmul P (R.complex.X n) x₀) := by
            rw [← Submodule.ker_mkQ (LinearMap.range (LinearMap.lsmul P (R.complex.X n) x₀))]
            exact hz'
          rcases hmem with ⟨z', hz'⟩
          change x₀ • z' = (R.complex.d (n + 1) n).hom y at hz'
          obtain ⟨w, hw⟩ : ∃ w : R.complex.X (n + 1), (R.complex.d (n + 1) n).hom w = z' := by
            cases n with
            | zero =>
                have hx0_eps : x₀ • (R.π.f 0).hom z' = 0 := by
                  rw [← (R.π.f 0).hom.map_smul, hz']
                  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
                    R.complex_d_comp_π_f_zero) y
                exact hR_ex0 z' (hx₀M (hx0_eps.trans (smul_zero x₀).symm))
            | succ m =>
                have hx0_d : x₀ • (R.complex.d (m + 1) m).hom z' = 0 := by
                  rw [← (R.complex.d (m + 1) m).hom.map_smul, hz']
                  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
                    (R.complex.d_comp_d (m + 2) (m + 1) m)) y
                exact hR_ex m z' (hFn_reg m (hx0_d.trans (smul_zero x₀).symm))
          obtain ⟨u, hu⟩ := hR_ex n (y - x₀ • w) (by
            rw [map_sub, (R.complex.d (n + 1) n).hom.map_smul, hw, hz', sub_self])
          refine ⟨modQuotientMkObj x₀ (R.complex.X (n + 2)) u, ?_⟩
          have hdn1 : Q_C.d (n + 2) (n + 1) = modQuotientMap x₀ (R.complex.d (n + 2) (n + 1)) :=
            ChainComplex.of_d Q_X Q_d (n + 1)
          have hdn1_app : (Q_C.d (n + 2) (n + 1)).hom
              (modQuotientMkObj x₀ (R.complex.X (n + 2)) u) =
              modQuotientMkObj x₀ (R.complex.X (n + 1)) ((R.complex.d (n + 2) (n + 1)).hom u) := by
            rw [hdn1]; rfl
          change (Q_C.d (n + 2) (n + 1)).hom (modQuotientMkObj x₀ (R.complex.X (n + 2)) u) =
            modQuotientMkObj x₀ (R.complex.X (n + 1)) y
          rw [hdn1_app, hu]
          exact (Submodule.Quotient.eq _).mpr
            (by rw [sub_sub_cancel_left, neg_mem_iff]; exact ⟨w, rfl⟩) }
  let liftHom {N : ModuleCat.{u} P} (h : N ⟶ K_P) : modQuotientObj x₀ N ⟶ K_C :=
    modQuotientHom N K_C hsmul_K (Submodule.liftQ _ h.hom (by
      rintro _ ⟨y, rfl⟩
      change h.hom (x₀ • y) = 0
      rw [h.hom.map_smul, hx₀K]))
  let pullHom {N : ModuleCat.{u} P} (hbar : modQuotientObj x₀ N ⟶ K_C) : N ⟶ K_P :=
    ModuleCat.ofHom
      { toFun := fun y ↦ hbar.hom (modQuotientMkObj x₀ N y)
        map_add' := fun y₁ y₂ ↦ by
          rw [modQuotientObj_mk_add, hbar.hom.map_add]
        map_smul' := fun p y ↦ by
          rw [modQuotientObj_mk_smul, hbar.hom.map_smul]
          exact hsmul_K p _ }
  have pull_lift {N : ModuleCat.{u} P} (h : N ⟶ K_P) : pullHom (liftHom h) = h := by
    apply ModuleCat.hom_ext; ext y; rfl
  have lift_pull {N : ModuleCat.{u} P} (hbar : modQuotientObj x₀ N ⟶ K_C) :
      liftHom (pullHom hbar) = hbar := by
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    rfl
  have lift_nat {N₁ N₂ : ModuleCat.{u} P} (f : N₁ ⟶ N₂) (h : N₂ ⟶ K_P) :
      liftHom (f ≫ h) = modQuotientMap x₀ f ≫ liftHom h := by
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    rfl
  have pull_nat {N₁ N₂ : ModuleCat.{u} P} (f : N₁ ⟶ N₂) (hbar : modQuotientObj x₀ N₂ ⟶ K_C) :
      pullHom (modQuotientMap x₀ f ≫ hbar) = f ≫ pullHom hbar := by
    apply ModuleCat.hom_ext; ext y; rfl
  have lift_zero {N : ModuleCat.{u} P} : liftHom (0 : N ⟶ K_P) = 0 := by
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    rfl
  have lift_add {N : ModuleCat.{u} P} (h₁ h₂ : N ⟶ K_P) :
      liftHom (h₁ + h₂) = liftHom h₁ + liftHom h₂ := by
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    rfl
  have lift_smul {N : ModuleCat.{u} P} (p : P) (h : N ⟶ K_P) :
      liftHom (p • h) = ρ p • liftHom h := by
    apply ModuleCat.hom_ext; ext z
    induction z using Submodule.Quotient.induction_on with | _ y => ?_
    exact (hsmul_K p (h.hom y)).symm
  cases i with
  | zero =>
      let e0 : (M_P ⟶ K_P) →ₛₗ[ρ] (Mbar_C ⟶ K_C) :=
        { toFun := fun f ↦ isoM.inv ≫ liftHom f
          map_add' := fun f g ↦ by rw [lift_add, Preadditive.comp_add]
          map_smul' := fun p f ↦ by
            rw [lift_smul, Linear.comp_smul] }
      have he0_bij : Function.Bijective e0 := by
        refine ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ?_⟩
        · have h' := congrArg (fun u ↦ pullHom (isoM.hom ≫ u)) h
          dsimp [e0] at h'
          rw [← Category.assoc, isoM.hom_inv_id, Category.id_comp, pull_lift,
            ← Category.assoc, isoM.hom_inv_id, Category.id_comp, pull_lift] at h'
          exact h'
        · refine ⟨pullHom (isoM.hom ≫ g), ?_⟩
          dsimp [e0]
          rw [lift_pull, ← Category.assoc, isoM.inv_hom_id, Category.id_comp]
      exact ⟨((Ext.linearEquiv₀ (R := Pbar) (X := Mbar_C) (Y := K_C)).symm.toLinearMap).comp
          (e0.comp (Ext.linearEquiv₀ (R := P) (X := M_P) (Y := K_P)).toLinearMap),
        (Ext.linearEquiv₀ (R := Pbar)).symm.bijective.comp
          (he0_bij.comp (Ext.linearEquiv₀ (R := P)).bijective)⟩
  | succ n =>
      have lift_comp_d {m : ℕ} {h : R.complex.X m ⟶ K_P}
          (hh : R.complex.d (m + 1) m ≫ h = 0) :
          Q_C.d (m + 1) m ≫ liftHom h = 0 := by
        have hdm : Q_C.d (m + 1) m = Q_d m := ChainComplex.of_d Q_X Q_d m
        rw [hdm]; change Q_d m ≫ liftHom h = 0; rw [← lift_nat, hh, lift_zero]
      have h_wd (h₁ h₂ : R.complex.X (n + 1) ⟶ K_P)
          (hh₁ : R.complex.d (n + 2) (n + 1) ≫ h₁ = 0)
          (hh₂ : R.complex.d (n + 2) (n + 1) ≫ h₂ = 0)
          (heq : R.extMk h₁ (n + 2) rfl hh₁ = R.extMk h₂ (n + 2) rfl hh₂) :
          Rbar.extMk (liftHom h₁) (n + 2) rfl (lift_comp_d hh₁) =
            Rbar.extMk (liftHom h₂) (n + 2) rfl (lift_comp_d hh₂) := by
        have hneg : R.complex.d (n + 2) (n + 1) ≫ ((-1 : P) • h₂) = 0 := by
          rw [Linear.comp_smul, hh₂, smul_zero]
        have hadd_z : R.complex.d (n + 2) (n + 1) ≫ (h₁ + (-1 : P) • h₂) = 0 := by
          rw [Preadditive.comp_add, hh₁, hneg, add_zero]
        have hsub : R.extMk (h₁ - h₂) (n + 2) rfl (by
            rw [Preadditive.comp_sub, hh₁, hh₂, sub_self]) = 0 := by
          have hzero : R.extMk (h₁ + (-1 : P) • h₂) (n + 2) rfl hadd_z = 0 := by
            rw [← R.add_extMk h₁ ((-1 : P) • h₂) (n + 2) rfl hh₁ hneg,
              ← R.smul_extMk (-1 : P) h₂ (n + 2) rfl hh₂, ← heq, neg_one_smul, add_neg_cancel]
          convert hzero using 2
          rw [sub_eq_add_neg, neg_one_smul]
        obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff (h₁ - h₂) (n + 2) rfl _ n rfl).mp hsub
        have hsub_d : Rbar.complex.d (n + 2) (n + 1) ≫ (liftHom h₁ - liftHom h₂) = 0 := by
          change Q_C.d (n + 2) (n + 1) ≫ (liftHom h₁ - liftHom h₂) = 0
          rw [Preadditive.comp_sub, lift_comp_d hh₁, lift_comp_d hh₂, sub_self]
        have hbar_sub : Rbar.extMk (liftHom h₁ - liftHom h₂) (n + 2) rfl hsub_d = 0 := by
          rw [Rbar.extMk_eq_zero_iff _ (n + 2) rfl _ n rfl]
          refine ⟨liftHom g, ?_⟩
          have hdn : Q_C.d (n + 1) n = Q_d n := ChainComplex.of_d Q_X Q_d n
          change Q_C.d (n + 1) n ≫ liftHom g = liftHom h₁ - liftHom h₂
          rw [hdn]; change modQuotientMap x₀ (R.complex.d (n + 1) n) ≫ liftHom g = _
          rw [← lift_nat, hg, sub_eq_add_neg, lift_add,
            show (-h₂) = (-1 : P) • h₂ by simp, lift_smul, map_neg, map_one, neg_one_smul,
            ← sub_eq_add_neg]
        have h12 := Rbar.add_extMk (liftHom h₁ - liftHom h₂) (liftHom h₂) (n + 2) rfl
          hsub_d (lift_comp_d hh₂)
        rw [hbar_sub, zero_add] at h12
        simpa using h12.symm
      have h_inj (h₁ h₂ : R.complex.X (n + 1) ⟶ K_P)
          (hh₁ : R.complex.d (n + 2) (n + 1) ≫ h₁ = 0)
          (hh₂ : R.complex.d (n + 2) (n + 1) ≫ h₂ = 0)
          (heq : Rbar.extMk (liftHom h₁) (n + 2) rfl (lift_comp_d hh₁) =
            Rbar.extMk (liftHom h₂) (n + 2) rfl (lift_comp_d hh₂)) :
          R.extMk h₁ (n + 2) rfl hh₁ = R.extMk h₂ (n + 2) rfl hh₂ := by
        have hbar_neg : Q_C.d (n + 2) (n + 1) ≫ ((-1 : Pbar) • liftHom h₂) = 0 := by
          rw [Linear.comp_smul, lift_comp_d hh₂, smul_zero]
        have hbar_add_z : Q_C.d (n + 2) (n + 1) ≫ (liftHom h₁ + (-1 : Pbar) • liftHom h₂) = 0 := by
          rw [Preadditive.comp_add, lift_comp_d hh₁, hbar_neg, add_zero]
        have hbar_sub : Rbar.extMk (liftHom (h₁ - h₂)) (n + 2) rfl
            (lift_comp_d (by rw [Preadditive.comp_sub, hh₁, hh₂, sub_self])) = 0 := by
          have hzero : Rbar.extMk (liftHom h₁ + (-1 : Pbar) • liftHom h₂) (n + 2) rfl
              hbar_add_z = 0 := by
            rw [← Rbar.add_extMk (liftHom h₁) ((-1 : Pbar) • liftHom h₂) (n + 2) rfl
                (lift_comp_d hh₁) hbar_neg,
              ← Rbar.smul_extMk (-1 : Pbar) (liftHom h₂) (n + 2) rfl (lift_comp_d hh₂),
              ← heq, neg_one_smul, add_neg_cancel]
          convert hzero using 2
          rw [sub_eq_add_neg, lift_add, show (-h₂) = (-1 : P) • h₂ by simp, lift_smul,
            map_neg, map_one]
        obtain ⟨gbar, hgbar⟩ := (Rbar.extMk_eq_zero_iff (liftHom (h₁ - h₂)) (n + 2) rfl _ n rfl).mp
          hbar_sub
        have hsub : R.extMk (h₁ - h₂) (n + 2) rfl
            (by rw [Preadditive.comp_sub, hh₁, hh₂, sub_self]) = 0 := by
          rw [R.extMk_eq_zero_iff _ (n + 2) rfl _ n rfl]
          refine ⟨pullHom gbar, ?_⟩
          have hdn : Q_C.d (n + 1) n = modQuotientMap x₀ (R.complex.d (n + 1) n) :=
            ChainComplex.of_d Q_X Q_d n
          rw [← pull_nat, ← hdn]
          exact congrArg pullHom hgbar |>.trans (pull_lift (h₁ - h₂))
        have h12 := R.add_extMk (h₁ - h₂) h₂ (n + 2) rfl
          (by rw [Preadditive.comp_sub, hh₁, hh₂, sub_self]) hh₂
        rw [hsub, zero_add] at h12
        simpa using h12.symm
      let toFun : Ext.{u} M_P K_P (n + 1) → Ext.{u} Mbar_C K_C (n + 1) := fun α ↦
        let h := Classical.choose (R.extMk_surjective α (n + 2) rfl)
        let hh := Classical.choose (Classical.choose_spec (R.extMk_surjective α (n + 2) rfl))
        Rbar.extMk (liftHom h) (n + 2) rfl (lift_comp_d hh)
      have h_toFun (h : R.complex.X (n + 1) ⟶ K_P)
          (hh : R.complex.d (n + 2) (n + 1) ≫ h = 0) :
          toFun (R.extMk h (n + 2) rfl hh) =
            Rbar.extMk (liftHom h) (n + 2) rfl (lift_comp_d hh) :=
        h_wd _ h _ hh
          (Classical.choose_spec (Classical.choose_spec
            (R.extMk_surjective (R.extMk h (n + 2) rfl hh) (n + 2) rfl)))
      refine ⟨{ toFun := toFun
                map_add' := fun α₁ α₂ ↦ by
                  obtain ⟨h₁, hh₁, rfl⟩ := R.extMk_surjective α₁ (n + 2) rfl
                  obtain ⟨h₂, hh₂, rfl⟩ := R.extMk_surjective α₂ (n + 2) rfl
                  rw [R.add_extMk, h_toFun, h_toFun, h_toFun, Rbar.add_extMk]
                  simp only [lift_add]
                map_smul' := fun p α ↦ by
                  obtain ⟨h, hh, rfl⟩ := R.extMk_surjective α (n + 2) rfl
                  rw [R.smul_extMk, h_toFun, h_toFun, Rbar.smul_extMk]
                  simp only [lift_smul]; rfl },
        fun α₁ α₂ heq ↦ by
          obtain ⟨h₁, hh₁, rfl⟩ := R.extMk_surjective α₁ (n + 2) rfl
          obtain ⟨h₂, hh₂, rfl⟩ := R.extMk_surjective α₂ (n + 2) rfl
          change toFun (R.extMk h₁ (n + 2) rfl hh₁) = toFun (R.extMk h₂ (n + 2) rfl hh₂) at heq
          rw [h_toFun, h_toFun] at heq
          exact h_inj h₁ h₂ hh₁ hh₂ heq,
        fun β ↦ by
          obtain ⟨hbar, hhbar, rfl⟩ := Rbar.extMk_surjective β (n + 2) rfl
          have hdn1 : Q_C.d (n + 2) (n + 1) = modQuotientMap x₀ (R.complex.d (n + 2) (n + 1)) :=
            ChainComplex.of_d Q_X Q_d (n + 1)
          have hpull_d : R.complex.d (n + 2) (n + 1) ≫ pullHom hbar = 0 := by
            rw [← pull_nat, ← hdn1]
            change pullHom (Rbar.complex.d (n + 2) (n + 1) ≫ hbar) = 0
            rw [hhbar]; apply ModuleCat.hom_ext; ext y; rfl
          refine ⟨R.extMk (pullHom hbar) (n + 2) rfl hpull_d, ?_⟩
          change toFun (R.extMk (pullHom hbar) (n + 2) rfl hpull_d) = _
          rw [h_toFun]; simp only [lift_pull]⟩

/-- Given a commutative ring `P`, a nonzerodivisor `x₀` on `P` and on `M`, a surjective `P`-linear
map `qM : M →ₗ[P] Mbar` with kernel `x₀ M` into a `(P ⧸ Ideal.span {x₀})`-module `Mbar`, and a
`(P ⧸ Ideal.span {x₀})`-module `K`, there is a `P`-linear isomorphism
`Ext^i_P(M, K) ≅ Ext^i_{P/(x₀)}(Mbar, K)` for every `i : ℕ`. -/
theorem extEquivQuotientOfIsSMulRegular
    {P : Type u} [CommRing P] {x₀ : P} (hx₀P : IsSMulRegular P x₀)
    {M : Type u} [AddCommGroup M] [Module P M] (hx₀M : IsSMulRegular M x₀)
    {Mbar : Type u} [AddCommGroup Mbar]
    [Module (P ⧸ Ideal.span {x₀}) Mbar] [Module P Mbar]
    [IsScalarTower P (P ⧸ Ideal.span {x₀}) Mbar]
    (qM : M →ₗ[P] Mbar) (hqM : Function.Surjective qM)
    (hkerM : LinearMap.ker qM = LinearMap.range (LinearMap.lsmul P M x₀))
    {K : Type u} [AddCommGroup K]
    [Module (P ⧸ Ideal.span {x₀}) K] [Module P K]
    [IsScalarTower P (P ⧸ Ideal.span {x₀}) K] (i : ℕ) :
    ∃ e : Ext.{u} (ModuleCat.of P M) (ModuleCat.of P K) i →ₛₗ[Ideal.Quotient.mk (Ideal.span {x₀})]
        Ext.{u} (ModuleCat.of (P ⧸ Ideal.span {x₀}) Mbar)
          (ModuleCat.of (P ⧸ Ideal.span {x₀}) K) i,
      Function.Bijective e :=
  let res := annihilatedExtQuotientLinearEquiv hx₀P hx₀M qM hqM hkerM i
  ⟨res.1, res.2⟩

/-- If `P` in `extEquivQuotientOfIsSMulRegular` is an algebra over a field `k`, the change-of-rings
isomorphism for `Ext` is `k`-linear. -/
noncomputable def extLinearEquivQuotientOfIsSMulRegular
    (k : Type uk) [Field k]
    {P : Type u} [CommRing P] [Algebra k P] {x₀ : P} (hx₀P : IsSMulRegular P x₀)
    {M : Type u} [AddCommGroup M] [Module P M] (hx₀M : IsSMulRegular M x₀)
    {Mbar : Type u} [AddCommGroup Mbar]
    [Module (P ⧸ Ideal.span {x₀}) Mbar] [Module P Mbar]
    [IsScalarTower P (P ⧸ Ideal.span {x₀}) Mbar]
    (qM : M →ₗ[P] Mbar) (hqM : Function.Surjective qM)
    (hkerM : LinearMap.ker qM = LinearMap.range (LinearMap.lsmul P M x₀))
    {K : Type u} [AddCommGroup K]
    [Module (P ⧸ Ideal.span {x₀}) K] [Module P K]
    [IsScalarTower P (P ⧸ Ideal.span {x₀}) K] (i : ℕ) :
    Ext.{u} (ModuleCat.of P M) (ModuleCat.of P K) i ≃ₗ[k]
      Ext.{u} (ModuleCat.of (P ⧸ Ideal.span {x₀}) Mbar)
        (ModuleCat.of (P ⧸ Ideal.span {x₀}) K) i :=
  let _ : Algebra k (P ⧸ Ideal.span {x₀}) := RingHom.toAlgebra
    ((Ideal.Quotient.mk (Ideal.span {x₀})).comp (algebraMap k P))
  let res := annihilatedExtQuotientLinearEquiv hx₀P hx₀M qM hqM hkerM i
  LinearEquiv.ofBijective
    { toFun := res.1
      map_add' := res.1.map_add
      map_smul' := fun c z ↦ by
        dsimp only [RingHom.id_apply]
        rw [ext_smul_eq_algebraMap_smul k _ _ i c z,
          ext_smul_eq_algebraMap_smul k _ _ i c (res.1 z)]
        exact res.1.map_smulₛₗ (algebraMap k P c) z }
    res.2

/-- Canonical `k`-algebra isomorphism `k[x_v : v ∈ Option R] ⧸ (x_none) ≃ₐ[k] k[x_r : r ∈ R]`
sending `x_none ↦ 0` and `x_(some r) ↦ x_r`. -/
@[expose]
noncomputable def mvPolyModVarEquiv (R : Type uR) (k : Type uk) [CommRing k] :
    (MvPolynomial (Option R) k ⧸
        Ideal.span ({MvPolynomial.X (none : Option R)} : Set (MvPolynomial (Option R) k))) ≃ₐ[k]
      MvPolynomial R k :=
  let P := MvPolynomial (Option R) k
  let x₀ : P := MvPolynomial.X (none : Option R)
  let I₀ : Ideal P := Ideal.span {x₀}
  let π : P →ₐ[k] MvPolynomial R k :=
    MvPolynomial.aeval (Option.elim' (0 : MvPolynomial R k) MvPolynomial.X)
  let σ : MvPolynomial R k →ₐ[k] (P ⧸ I₀) :=
    (Ideal.Quotient.mkₐ k I₀).comp (MvPolynomial.rename Option.some)
  have hkill : ∀ a ∈ I₀, π a = 0 := fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul]
    have hx : π x₀ = 0 := MvPolynomial.aeval_X _ (none : Option R)
    rw [hx, zero_mul]
  AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ _ π hkill) σ
    (MvPolynomial.algHom_ext fun r ↦ by
      change π (MvPolynomial.rename Option.some (MvPolynomial.X r)) = MvPolynomial.X r
      rw [MvPolynomial.rename_X]
      exact MvPolynomial.aeval_X _ (some r))
    (AlgHom.ext fun q ↦ by
      induction q using Quotient.inductionOn with | _ p => ?_
      change σ (π p) = Ideal.Quotient.mkₐ k I₀ p
      induction p using MvPolynomial.induction_on with
      | C c =>
          change σ (π (algebraMap k P c)) = Ideal.Quotient.mkₐ k I₀ (algebraMap k P c)
          rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a v ha =>
          rcases v with (_ | r)
          · have h0 : Ideal.Quotient.mkₐ k I₀ x₀ = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x₀)
            rw [map_mul, map_mul, map_mul]
            change σ (π a) * σ (π x₀) = Ideal.Quotient.mkₐ k I₀ a * Ideal.Quotient.mkₐ k I₀ x₀
            have hx : π x₀ = 0 := MvPolynomial.aeval_X _ (none : Option R)
            rw [hx, map_zero, h0, mul_zero, mul_zero]
          · rw [map_mul, map_mul, ha, map_mul]
            congr 1
            change σ (π (MvPolynomial.X (some r))) =
              Ideal.Quotient.mkₐ k I₀ (MvPolynomial.X (some r))
            have hx : π (MvPolynomial.X (some r)) = MvPolynomial.X r :=
              MvPolynomial.aeval_X _ (some r)
            rw [hx]
            change Ideal.Quotient.mkₐ k I₀ (MvPolynomial.rename Option.some (MvPolynomial.X r)) =
              Ideal.Quotient.mkₐ k I₀ (MvPolynomial.X (some r))
            rw [MvPolynomial.rename_X])

/-- For an ideal `I ≤ k[x_v : v ∈ Option R]`, the quotient `(P / I) / x_none(P / I)` viewed as a
`k[x_r : r ∈ R]`-module via `mvPolyModVarEquiv`. -/
@[expose]
noncomputable def mvPolyQuotientModVar {R : Type uR} {k : Type uk} [CommRing k]
    (I : Ideal (MvPolynomial (Option R) k)) :
    ModuleCat.{max uR uk} (MvPolynomial R k) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (mvPolyModVarEquiv R k).symm.toRingEquiv).functor.obj
      (quotientSMulModuleCat (MvPolynomial.X (none : Option R) : MvPolynomial (Option R) k)
        (MvPolynomial (Option R) k ⧸ I))

private lemma mvPolynomial_X_none_isSMulRegular (R : Type uR) (k : Type uk) [CommRing k] :
    IsSMulRegular (MvPolynomial (Option R) k)
      (MvPolynomial.X (none : Option R) : MvPolynomial (Option R) k) := by
  classical
  intro p q heq
  ext m
  have h1 := congrArg
    (fun r : MvPolynomial (Option R) k ↦ r.coeff (m + Finsupp.single (none : Option R) 1)) heq
  dsimp only at h1
  rw [smul_eq_mul, smul_eq_mul, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul'] at h1
  simpa only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, ↓reduceIte,
    add_tsub_cancel_right] using h1

private noncomputable def mvPolyExtQuotientModVarEquiv
    {R : Type uR} {k : Type uk} [Field k] (I : Ideal (MvPolynomial (Option R) k))
    (hx₀ : IsSMulRegular (MvPolynomial (Option R) k ⧸ I)
      (MvPolynomial.X (none : Option R) : MvPolynomial (Option R) k))
    (i : ℕ) :
    Ext.{max uR uk} (TauCeti.mvPolyQuotientModule I)
        (TauCeti.mvPolyResidueModule (Option R) k) i ≃ₗ[k]
      Ext.{max uR uk} (mvPolyQuotientModVar I) (TauCeti.mvPolyResidueModule R k) i :=
  let P := MvPolynomial (Option R) k
  let Pbar := MvPolynomial R k
  let x₀ : P := MvPolynomial.X (none : Option R)
  let Pquo := P ⧸ Ideal.span {x₀}
  let K : Type (max uR uk) := P ⧸ MvPolynomial.idealOfVars (Option R) k
  have hx₀K : ∀ z : K, x₀ • z = 0 := fun z ↦ by
    induction z using Quotient.inductionOn with | _ p => ?_
    change Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k) (x₀ * p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right p _ (Ideal.subset_span ⟨(none : Option R), rfl⟩)
  let _ : Module Pquo K := annihilatedQuotientModule (Ideal.span {x₀}) K
    (forall_mem_span_singleton_smul_eq_zero hx₀K)
  let _ : IsScalarTower P Pquo K := annihilatedQuotientModule_isScalarTower _ _ _
  let Mbar : Type (max uR uk) := (P ⧸ I) ⧸ LinearMap.range (LinearMap.lsmul P (P ⧸ I) x₀)
  let _ : Module Pquo Mbar := annihilatedQuotientModule (Ideal.span {x₀}) Mbar
    (forall_mem_span_singleton_smul_eq_zero (modQuotient_annihilated x₀ (P ⧸ I)))
  let _ : IsScalarTower P Pquo Mbar := annihilatedQuotientModule_isScalarTower _ _ _
  have h1 := extLinearEquivQuotientOfIsSMulRegular k (mvPolynomial_X_none_isSMulRegular R k) hx₀
    ((LinearMap.range (LinearMap.lsmul P (P ⧸ I) x₀)).mkQ : (P ⧸ I) →ₗ[P] Mbar)
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) (K := K) i
  let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (mvPolyModVarEquiv R k).symm.toRingEquiv
  let _ : eqv.functor.Additive := ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive _
  let _ : eqv.functor.Linear k :=
    ⟨fun {X Y} f c ↦ by
      apply ModuleCat.hom_ext; ext x
      change (algebraMap k Pquo c) • (f.hom x) =
        ((mvPolyModVarEquiv R k).symm (algebraMap k Pbar c)) • (f.hom x)
      rw [(mvPolyModVarEquiv R k).symm.commutes c]⟩
  have h2 := TauCeti.extLinearEquivOfEquivalence k eqv
    (ModuleCat.of Pquo Mbar) (annihilatedModuleCat x₀ K hx₀K) i
  let eM : eqv.functor.obj (ModuleCat.of Pquo Mbar) ≅ mvPolyQuotientModVar I :=
    ({ toFun := fun z ↦ (z : eqv.functor.obj (quotientSMulModuleCat x₀ (P ⧸ I)))
       invFun := fun w ↦ (w : eqv.functor.obj (ModuleCat.of Pquo Mbar))
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      eqv.functor.obj (ModuleCat.of Pquo Mbar) ≃ₗ[Pbar] mvPolyQuotientModVar I).toModuleIso
  let algK : K ≃ₐ[k] (Pbar ⧸ MvPolynomial.idealOfVars R k) :=
    (TauCeti.mvPolynomialResidueAlgEquiv (Option R) k).trans
      (TauCeti.mvPolynomialResidueAlgEquiv R k).symm
  let eK : eqv.functor.obj (annihilatedModuleCat x₀ K hx₀K) ≅
      TauCeti.mvPolyResidueModule R k :=
    ({ toFun := fun z ↦ algK z
       invFun := fun w ↦ (algK.symm w : eqv.functor.obj (annihilatedModuleCat x₀ K hx₀K))
       left_inv := fun z ↦ AlgEquiv.symm_apply_apply algK z
       right_inv := fun w ↦ AlgEquiv.apply_symm_apply algK w
       map_add' := fun z₁ z₂ ↦ map_add algK z₁ z₂
       map_smul' := fun r z ↦ by
         obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((mvPolyModVarEquiv R k).symm r)
         have hq : r = mvPolyModVarEquiv R k (Ideal.Quotient.mk (Ideal.span {x₀}) p) := by
           rw [hp, (mvPolyModVarEquiv R k).apply_symm_apply]
         obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z : K)
         let zA : annihilatedModuleCat x₀ K hx₀K := z
         let zK : K := zA
         have hsm_eq : r • z = ((Ideal.Quotient.mk (Ideal.span {x₀}) p : Pquo)) • zA := by
           change ((mvPolyModVarEquiv R k).symm r) • zA = _
           rw [← hp]
         have hz_sm : ((Ideal.Quotient.mk (Ideal.span {x₀}) p : Pquo) • zA : K) = p • zK := rfl
         rw [hsm_eq]
         change algK (((Ideal.Quotient.mk (Ideal.span {x₀}) p : Pquo) • zA : K)) =
           (Ideal.Quotient.mk (MvPolynomial.idealOfVars R k) r) * algK zK
         rw [hz_sm]
         have hyK : Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k) y = zK := hy
         rw [← hyK]
         have hpy : p • (Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k) y) =
             Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k) p *
               Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k) y := rfl
         rw [hpy, map_mul]
         congr 1
         have h_algK_eq : ∀ q : P,
             algK (Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k) q) =
               Ideal.Quotient.mk (MvPolynomial.idealOfVars R k)
                 (mvPolyModVarEquiv R k (Ideal.Quotient.mk (Ideal.span {x₀}) q)) := by
           intro q
           apply (TauCeti.mvPolynomialResidueAlgEquiv R k).injective
           dsimp [algK]
           rw [AlgEquiv.apply_symm_apply]
           induction q using MvPolynomial.induction_on with
           | C c =>
               have h1 : Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k)
                   (MvPolynomial.C c) = algebraMap k K c := rfl
               have h2 : Ideal.Quotient.mk (Ideal.span ({x₀} : Set P)) (MvPolynomial.C c) =
                   algebraMap k Pquo c := rfl
               have h3 : mvPolyModVarEquiv R k (algebraMap k Pquo c) =
                   algebraMap k Pbar c := (mvPolyModVarEquiv R k).commutes c
               have h4 : Ideal.Quotient.mk (MvPolynomial.idealOfVars R k) (algebraMap k Pbar c) =
                   algebraMap k (Pbar ⧸ MvPolynomial.idealOfVars R k) c := rfl
               rw [h1, h2, h3, h4, AlgEquiv.commutes, AlgEquiv.commutes]
           | add a b ha hb => simp only [map_add, ha, hb]
           | mul_X a v _ =>
               have hx_res : Ideal.Quotient.mk (MvPolynomial.idealOfVars (Option R) k)
                   (MvPolynomial.X v) = 0 :=
                 Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, rfl⟩)
               rw [map_mul, map_mul, hx_res, map_zero, mul_zero]
               symm
               rcases v with _ | v'
               · have h0 : Ideal.Quotient.mk (Ideal.span ({x₀} : Set P))
                     (MvPolynomial.X (none : Option R)) = 0 :=
                   Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
                 simp only [map_mul]
                 rw [h0, map_zero, map_zero, map_zero, mul_zero]
               · have hmv : mvPolyModVarEquiv R k (Ideal.Quotient.mk (Ideal.span {x₀})
                     (MvPolynomial.X (some v'))) = MvPolynomial.X v' :=
                   MvPolynomial.aeval_X _ (some v')
                 have hxR : Ideal.Quotient.mk (MvPolynomial.idealOfVars R k)
                     (mvPolyModVarEquiv R k (Ideal.Quotient.mk (Ideal.span {x₀})
                       (MvPolynomial.X (some v')))) = 0 := by
                   rw [hmv, Ideal.Quotient.eq_zero_iff_mem]
                   exact Ideal.subset_span ⟨v', rfl⟩
                 simp only [map_mul]
                 rw [hxR, map_zero, mul_zero]
         rw [h_algK_eq p, ← hq] } :
      eqv.functor.obj (annihilatedModuleCat x₀ K hx₀K) ≃ₗ[Pbar]
        TauCeti.mvPolyResidueModule R k).toModuleIso
  have h3 := TauCeti.extLinearEquivOfIso k eM eK i
  h1.trans (h2.trans h3)

/-- Total Betti numbers modulo a nonzerodivisor polynomial variable (`cor:kunz-cone-betti-mod-var`):
if `x_none` is a nonzerodivisor on `P / I` (`P = k[x_v : v ∈ Option R]`), then
`dim_k Ext^i_P(P/I, k) = dim_k Ext^i_{Pbar}((P/I)/x_none(P/I), k)`. -/
theorem mvPolyTotalBetti_quotient_mod_var
    {R : Type uR} {k : Type uk} [Field k] (I : Ideal (MvPolynomial (Option R) k))
    (hx₀ : IsSMulRegular (MvPolynomial (Option R) k ⧸ I)
      (MvPolynomial.X (none : Option R) : MvPolynomial (Option R) k))
    (i : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) i =
      TauCeti.mvPolyTotalBetti (mvPolyQuotientModVar I) i := by
  rw [TauCeti.mvPolyTotalBetti_def, TauCeti.mvPolyTotalBetti_def]
  exact (mvPolyExtQuotientModVarEquiv I hx₀ i).finrank_eq

end ExtNonzerodivisor

end PaperLib.NumericalSemigroup
