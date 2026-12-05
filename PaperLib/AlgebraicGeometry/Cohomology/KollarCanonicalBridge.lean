/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarCanonicalBundle
public import PaperLib.AlgebraicGeometry.Cohomology.KollarLineSections
public import PaperLib.AlgebraicGeometry.Cohomology.KollarSubmanifold
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle

import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Canonical Bundle Dolbeault Bridge and Effective Cartier Section Factorization

This module bridges the algebraic canonical sheaf `ω_{X/ℂ} = canonicalSheaf ℂ X` and the
analytic canonical form bundle on smooth `ℂ`-schemes `X` of relative dimension `d`, and
identifies effective Cartier divisor inclusions with global-section multiplication
`mulNpowSectionAlgHom` to transfer twisted `(d, q)` Dolbeault injectivity to algebraic cohomology.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace Topology
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold Matrix TauCeti.ComplexManifold
namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Algebraic local bases of `Ω¹_{X/ℂ}` and `ω_{X/ℂ}` on `LocalSmoothChart`s -/
section AlgebraicCanonical

attribute [local instance] LocalSmoothChart.instFintypeι LocalSmoothChart.instFintypeσ
  LocalSmoothChart.instDecEqι LocalSmoothChart.instDecEqσ
  Scheme.Analytification.globalSectionsAlgebra

/-- Applying an alternating `d`-linear map to linear combinations `s ↦ ∑ r, M s r • b r`
multiplies the value on `b` by `M.det`. -/
lemma alternatingMap_map_linearCombination {R N P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {d : ℕ}
    (f : N [⋀^Fin d]→ₗ[R] P) (b : Fin d → N) (M : Matrix (Fin d) (Fin d) R) :
    f (fun s ↦ ∑ r : Fin d, M s r • b r) = M.det • f b := by
  let g : (Fin d → R) [⋀^Fin d]→ₗ[R] P := f.compLinearMap (Fintype.linearCombination R b)
  have hbase : g (Pi.basisFun R (Fin d)) = f b := by
    change f (fun s ↦ Fintype.linearCombination R b (Pi.basisFun R (Fin d) s)) = f b
    congr 1; funext s; simp [Fintype.linearCombination_apply, Pi.basisFun_apply]
  change g (fun s ↦ M s) = _; rw [← hbase]
  have hdet : g = (Pi.basisFun R (Fin d)).det.smulRight (g (Pi.basisFun R (Fin d))) := by
    refine (Pi.basisFun R (Fin d)).ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change g (Pi.basisFun R (Fin d) ∘ σ) =
      (Pi.basisFun R (Fin d)).det (Pi.basisFun R (Fin d) ∘ σ) • g (Pi.basisFun R (Fin d))
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self,
      Units.smul_def, Units.smul_def, zsmul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul R]
  have hval := congrArg (fun h : (Fin d → R) [⋀^Fin d]→ₗ[R] P ↦ h (fun s ↦ M s)) hdet
  change g (fun s ↦ M s) = (Pi.basisFun R (Fin d)).det (fun s ↦ M s) • g (Pi.basisFun R (Fin d))
    at hval
  rwa [show (Pi.basisFun R (Fin d)).det (fun s ↦ M s) = M.det by rw [Pi.basisFun_det_apply]; rfl]
    at hval

/-- The `d`-th exterior power `⋀^d Ω¹_{X/ℂ}` as an object of `X.Modules`. -/
abbrev topDiffSheaf (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf d).obj (X.relativeDifferentials ℂ)

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}

/-- The `r`-th algebraic coordinate function on `L.V` associated with `L : LocalSmoothChart X d`. -/
def localCoord (L : LocalSmoothChart X d) (r : Fin d) : Γ(X, L.V) :=
  L.V.topIso.hom (L.P.val (L.coordEquiv (Sum.inl r)))

/-- The `r`-th algebraic differential `d(localCoord L r)` on `L.V`. -/
def localDiff (L : LocalSmoothChart X d) (r : Fin d) : Γ(X.relativeDifferentials ℂ, L.V) :=
  (X.universalDerivation ℂ).d (localCoord L r)

/-- The sheafified `d`-fold wedge of a `Fin d`-tuple of sections of `Ω¹_{X/ℂ}` over `U`. -/
def wedgeDiffSection (U : X.Opens) (η : Fin d → Γ(X.relativeDifferentials ℂ, U)) :
    Γ(topDiffSheaf X d, U) :=
  (SheafOfModules.exteriorPowerIso d (X.relativeDifferentials ℂ)).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower d).obj
        (X.relativeDifferentials ℂ).val)).app (op U)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf)
          (X.relativeDifferentials ℂ).val (op U)) η))

/-- Restriction of `wedgeDiffSection` to a smaller open commutes with entrywise restriction. -/
theorem wedgeDiffSection_res {U W : X.Opens} (hWU : W ≤ U)
    (η : Fin d → Γ(X.relativeDifferentials ℂ, U)) :
    (topDiffSheaf X d).presheaf.map (homOfLE hWU).op (wedgeDiffSection U η) =
      wedgeDiffSection W
        (fun r ↦ (X.relativeDifferentials ℂ).presheaf.map (homOfLE hWU).op (η r)) := by
  let u := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    ((PresheafOfModulesOfCommRing.exteriorPower d).obj (X.relativeDifferentials ℂ).val)
  let e := (SheafOfModules.exteriorPowerIso d (X.relativeDifferentials ℂ)).inv
  let m := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) (X.relativeDifferentials ℂ).val (op U))
    η
  refine (ConcreteCategory.congr_hom
    (e.val.naturality (homOfLE hWU).op) (u.app (op U) m)).symm.trans
    ((congrArg (e.val.app (op W))
      (ConcreteCategory.congr_hom (u.naturality (homOfLE hWU).op) m).symm).trans ?_)
  change e.val.app (op W) (u.app (op W) (((PresheafOfModulesOfCommRing.exteriorPower d).obj
      (X.relativeDifferentials ℂ).val).map (homOfLE hWU).op m)) = _
  erw [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]; rfl

/-- Multilinear determinant law for `wedgeDiffSection`. -/
theorem wedgeDiffSection_linearCombination (U : X.Opens)
    (b : Fin d → Γ(X.relativeDifferentials ℂ, U))
    (M : Matrix (Fin d) (Fin d) Γ(X, U)) :
    wedgeDiffSection U (fun s ↦ ∑ r : Fin d, M s r • b r) = M.det • wedgeDiffSection U b := by
  let N := PresheafOfModulesOfCommRing.obj (R := X.presheaf) (X.relativeDifferentials ℂ).val (op U)
  let ψ := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower d).obj (X.relativeDifferentials ℂ).val)).app
      (op U)) ≫ (SheafOfModules.exteriorPowerIso d (X.relativeDifferentials ℂ)).inv.val.app (op U)
  exact (congrArg ψ.hom (alternatingMap_map_linearCombination
    (ModuleCat.exteriorPower.mk (M := N)) b M)).trans (LinearMap.map_smul ψ.hom M.det _)

/-- The `Fin d`-basis of `Ω[Γ(L.V, ⊤)⁄ℂ]` formed by the free differentials of `L.P`. -/
def localBasisKaehler (L : LocalSmoothChart X d) :
    Module.Basis (Fin d) Γ((L.V : Scheme.{0}), ⊤) Ω[Γ((L.V : Scheme.{0}), ⊤)⁄ℂ] :=
  L.P.basisKaehlerOfIsCompl (f := fun r : Fin d ↦ L.coordEquiv (Sum.inl r))
    (fun _ _ h ↦ Sum.inl.inj (L.coordEquiv.injective h)) <| by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, Set.bot_eq_empty, Set.top_eq_univ]
    refine ⟨Set.ext fun i ↦ ?_, Set.ext fun i ↦ ?_⟩
    · simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨r, rfl⟩ ⟨j, hj⟩
      rw [← L.coordEquiv_inr j] at hj; exact Sum.inr_ne_inl (L.coordEquiv.injective hj)
    · simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      cases h : L.coordEquiv.symm i with
      | inl r => exact Or.inl ⟨r, by rw [← h, Equiv.apply_symm_apply]⟩
      | inr j => exact Or.inr ⟨j, by rw [← L.coordEquiv_inr j, ← h, Equiv.apply_symm_apply]⟩

@[simp]
theorem localBasisKaehler_apply (L : LocalSmoothChart X d) (r : Fin d) :
    localBasisKaehler L r =
      KaehlerDifferential.D ℂ Γ((L.V : Scheme.{0}), ⊤) (L.P.val (L.coordEquiv (Sum.inl r))) :=
  L.P.basisKaehlerOfIsCompl_apply _ _ r

private instance instIsOverOpenSubscheme (V : X.Opens) : V.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩

private lemma isOver_isoSpec_inv (V : X.Opens) (hV : IsAffineOpen V) :
    let _ : IsAffine (V : Scheme.{0}) := hV
    ((V : Scheme.{0}).isoSpec.inv ≫ V.ι).IsOver (Spec (.of ℂ)) := by
  let _ : IsAffine (V : Scheme.{0}) := hV; refine ⟨?_⟩; rw [Category.assoc]
  change (V : Scheme.{0}).isoSpec.inv ≫ ((V : Scheme.{0}) ↘ Spec (.of ℂ)) = _
  rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl

/-- Any `ℂ`-derivation `δ : Γ(X, U) → ℂ` along a `ℂ`-algebra evaluation `ev : Γ(X, U) →+* ℂ` on
an affine open `U ⊆ X` lifts uniquely to a `Γ(X, U)`-linear map `Γ(Ω¹_{X/ℂ}, U) → ℂ` sending
`d g ↦ δ g`. -/
theorem exists_linearMap_relativeDifferentials_of_derivation
    (U : X.Opens) (hU : IsAffineOpen U) (ev : Γ(X, U) →+* ℂ)
    (hev : ∀ c : ℂ, ev (((X.baseRingToStructurePresheaf ℂ).app (op U)).hom c) = c)
    (δ : Γ(X, U) → ℂ) (hδ_add : ∀ a b, δ (a + b) = δ a + δ b)
    (hδ_mul : ∀ a b, δ (a * b) = ev a * δ b + ev b * δ a)
    (hδ_C : ∀ c : ℂ, δ (((X.baseRingToStructurePresheaf ℂ).app (op U)).hom c) = 0) :
    ∃ Λ : Γ(X.relativeDifferentials ℂ, U) →+ ℂ,
      (∀ (r : Γ(X, U)) (ξ : Γ(X.relativeDifferentials ℂ, U)), Λ (r • ξ) = ev r * Λ ξ) ∧
      (∀ g : Γ(X, U), Λ ((X.universalDerivation ℂ).d g) = δ g) := by
  let _ : Algebra ℂ Γ(X, U) := ((X.baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
  let _ : Module Γ(X, U) ℂ := RingHom.toModule ev
  let _ : IsScalarTower ℂ Γ(X, U) ℂ := IsScalarTower.of_algebraMap_smul fun c z ↦ by
    change ev (((X.baseRingToStructurePresheaf ℂ).app (op U)).hom c) * z = c • z; rw [hev c]; rfl
  let D : Derivation ℂ Γ(X, U) ℂ :=
    { toFun := δ, map_add' := hδ_add, leibniz' := hδ_mul
      map_smul' := fun c a ↦ by
        change δ (((X.baseRingToStructurePresheaf ℂ).app (op U)).hom c * a) = c • δ a
        rw [hδ_mul, hev c, hδ_C c, mul_zero, add_zero]; rfl
      map_one_eq_zero' := by
        rw [← map_one ((X.baseRingToStructurePresheaf ℂ).app (op U)).hom]; exact hδ_C 1 }
  let eSec := relativeDifferentialsSectionsEquiv ℂ X ⟨U, hU⟩
  let L := Derivation.liftKaehlerDifferential D
  refine ⟨(L.comp eSec.symm.toLinearMap).toAddMonoidHom,
    fun r ξ ↦ (L.comp eSec.symm.toLinearMap).map_smul r ξ, fun g ↦ ?_⟩
  change L (eSec.symm ((X.universalDerivation ℂ).d g)) = δ g
  rw [← relativeDifferentialsSectionsEquiv_D ℂ X ⟨U, hU⟩ g, eSec.symm_apply_apply]
  exact Derivation.liftKaehlerDifferential_comp_D D g

private lemma tilde_toOpen_one (A : CommRingCat.{0}) (W' : (Spec A).Opens) :
    tilde.toOpen (.of A A) W' (1 : A) = (1 : Γ(Spec A, W')) :=
  StructureSheaf.const_one (R := A) (A := A) W'

private lemma tilde_map_proj_toOpen (A : CommRingCat.{0}) (d : ℕ) (W' : (Spec A).Opens)
    (r s : Fin d) :
    let f : ModuleCat.of A (Fin d → A) ⟶ ModuleCat.of A A :=
      ModuleCat.ofHom (LinearMap.proj (R := A) (φ := fun _ : Fin d ↦ A) s)
    ((tilde.map f ≫ tildeSelf.hom : tilde (.of A (Fin d → A)) ⟶ 𝟙_ (Spec A).Modules)).app W'
      (tilde.toOpen (.of A (Fin d → A)) W' (Pi.single (M := fun _ : Fin d ↦ A) r (1 : A))) =
      tilde.toOpen (.of A A) W' (Pi.single (M := fun _ : Fin d ↦ A) r (1 : A) s) := by
  dsimp only; let f : ModuleCat.of A (Fin d → A) ⟶ ModuleCat.of A A :=
    ModuleCat.ofHom (LinearMap.proj (R := A) (φ := fun _ : Fin d ↦ A) s)
  rw [show ((tilde.map f ≫ tildeSelf.hom :
      tilde (.of A (Fin d → A)) ⟶ 𝟙_ (Spec A).Modules)).app W' = (tilde.map f).app W' by
    rw [Scheme.Modules.Hom.comp_app]; exact Category.comp_id _]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f W') _

private lemma chartIsoSpec_image_preimage (L : LocalSmoothChart X d) {W : X.Opens} (hW : W ≤ L.V) :
    let _ : IsAffine (L.V : Scheme.{0}) := L.hV
    let f : Spec Γ((L.V : Scheme.{0}), ⊤) ⟶ X := (L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι
    f ''ᵁ (f ⁻¹ᵁ W) = W := by
  dsimp only; let _ : IsAffine (L.V : Scheme.{0}) := L.hV
  let f : Spec Γ((L.V : Scheme.{0}), ⊤) ⟶ X := (L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι
  refine le_antisymm (f.image_preimage_le W) fun x hx ↦ ?_
  let xV : (L.V : Scheme.{0}) := ⟨x, hW hx⟩
  have hf : f ((L.V : Scheme.{0}).isoSpec.hom xV) = x := by
    have hhi : (L.V : Scheme.{0}).isoSpec.inv ((L.V : Scheme.{0}).isoSpec.hom xV) = xV := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg L.V.ι hhi).trans rfl)
  refine ⟨(L.V : Scheme.{0}).isoSpec.hom xV, ?_, hf⟩
  change f ((L.V : Scheme.{0}).isoSpec.hom xV) ∈ W; rwa [hf]

private lemma localCoord_appIso_eq (L : LocalSmoothChart X d) {W : X.Opens} (hW : W ≤ L.V)
    (r : Fin d) :
    let _ : IsAffine (L.V : Scheme.{0}) := L.hV
    let A := Γ((L.V : Scheme.{0}), ⊤)
    let f : Spec A ⟶ X := (L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι
    let W' : (Spec A).Opens := f ⁻¹ᵁ W
    ∀ hImg : f ''ᵁ W' = W,
      (f.appIso W').hom (X.presheaf.map (eqToHom hImg).op
          (X.presheaf.map (homOfLE hW).op (localCoord L r))) =
        ((Spec A).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso A).inv.hom (L.P.val (L.coordEquiv (Sum.inl r)))) := by
  dsimp only; intro hImg; let _ : IsAffine (L.V : Scheme.{0}) := L.hV
  let A := Γ((L.V : Scheme.{0}), ⊤)
  let f : Spec A ⟶ X := (L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι
  let W' : (Spec A).Opens := f ⁻¹ᵁ W
  have hcomm : X.presheaf.map (eqToHom hImg).op ≫ (f.appIso W').hom = f.appLE W W' le_rfl := by
    rw [Scheme.Hom.appIso_hom, Scheme.Hom.app_eq_appLE, ← Category.assoc,
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h1 : (f.appIso W').hom (X.presheaf.map (eqToHom hImg).op
      (X.presheaf.map (homOfLE hW).op (localCoord L r))) =
    f.appLE L.V W' (fun x hx ↦ hW hx) (localCoord L r) :=
    ConcreteCategory.congr_hom (show X.presheaf.map (homOfLE hW).op ≫
      X.presheaf.map (eqToHom hImg).op ≫ (f.appIso W').hom =
      f.appLE L.V W' (fun x hx ↦ hW hx) by rw [hcomm, Scheme.Hom.map_appLE]) (localCoord L r)
  rw [h1, show f.appLE L.V W' (fun x hx ↦ hW hx) (localCoord L r) =
      (Spec A).presheaf.map (homOfLE le_top).op (f.appLE L.V ⊤ (fun x _ ↦ by
        change L.V.ι ((L.V : Scheme.{0}).isoSpec.inv x) ∈ L.V; exact Subtype.prop _)
        (localCoord L r)) by rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]]
  congr 1
  dsimp only [f, localCoord]
  have hcomp2 : ((L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι).appLE L.V ⊤ (fun x _ ↦ by
        change L.V.ι ((L.V : Scheme.{0}).isoSpec.inv x) ∈ L.V; exact Subtype.prop _) =
      L.V.ι.appLE L.V ⊤ (fun x _ ↦ x.2) ≫
        (L.V : Scheme.{0}).isoSpec.inv.appLE ⊤ ⊤ (by simp) :=
    (Scheme.Hom.appLE_comp_appLE (L.V : Scheme.{0}).isoSpec.inv L.V.ι L.V ⊤ ⊤
      (fun x _ ↦ x.2) (by simp)).symm
  rw [hcomp2, ConcreteCategory.comp_apply, ← opens_topIso_inv_eq_appLE]
  have happTop : (L.V : Scheme.{0}).isoSpec.inv.appLE ⊤ ⊤ (by simp) =
      (L.V : Scheme.{0}).isoSpec.inv.appTop := by
    dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; exact Category.comp_id _
  rw [happTop]
  change (L.V : Scheme.{0}).isoSpec.inv.appTop ((L.V.topIso.hom ≫ L.V.topIso.inv) _) = _
  rw [L.V.topIso.hom_inv_id, ConcreteCategory.id_apply]
  have hiso : (L.V : Scheme.{0}).isoSpec.inv.appTop = (Scheme.ΓSpecIso A).inv := by
    have hhom : (L.V : Scheme.{0}).isoSpec.hom.appTop = (Scheme.ΓSpecIso A).hom := by
      simp [Scheme.isoSpec, A]
    calc (L.V : Scheme.{0}).isoSpec.inv.appTop
        = (L.V : Scheme.{0}).isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso A).hom ≫
            (Scheme.ΓSpecIso A).inv := by simp
      _ = ((L.V : Scheme.{0}).isoSpec.inv.appTop ≫
            (L.V : Scheme.{0}).isoSpec.hom.appTop) ≫ (Scheme.ΓSpecIso A).inv := by
          rw [hhom, Category.assoc]
      _ = (Scheme.ΓSpecIso A).inv := by
          rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop,
            Category.id_comp]
  rw [hiso]

/-- On a `LocalSmoothChart X d`, the `d` differentials `localDiff L r` form a `Γ(X, W)`-basis of
`Γ(Ω¹_{X/ℂ}, W)` for every open `W ≤ L.V`. -/
theorem exists_unique_coord_localDiff (L : LocalSmoothChart X d) {W : X.Opens} (hW : W ≤ L.V)
    (ξ : Γ(X.relativeDifferentials ℂ, W)) :
    ∃! c : Fin d → Γ(X, W),
      ξ = ∑ r : Fin d, c r • (X.relativeDifferentials ℂ).presheaf.map (homOfLE hW).op
        (localDiff L r) := by
  let _ : IsAffine (L.V : Scheme.{0}) := L.hV
  let A := Γ((L.V : Scheme.{0}), ⊤)
  let f : Spec A ⟶ X := (L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι
  let _ : f.IsOver (Spec (.of ℂ)) := isOver_isoSpec_inv L.V L.hV
  let _ : IsOpenImmersion f := inferInstance
  let b : Module.Basis (Fin d) A Ω[A⁄ℂ] := localBasisKaehler L
  let eΩ : (X.relativeDifferentials ℂ).restrict f ≅ tilde (.of A (Fin d → A)) :=
    relativeDifferentialsRestrictIso ℂ f ≪≫
      relativeDifferentialsSpecIso ℂ A ≪≫
      (tilde.functor A).mapIso b.equivFun.toModuleIso
  let proj : Fin d → (tilde (.of A (Fin d → A)) ⟶ 𝟙_ (Spec A).Modules) := fun r ↦
    (tilde.functor A).map (ModuleCat.ofHom (LinearMap.proj r)) ≫ tildeSelf.hom
  let incl : Fin d → (𝟙_ (Spec A).Modules ⟶ tilde (.of A (Fin d → A))) := fun r ↦
    tildeSelf.inv ≫
      (tilde.functor A).map (ModuleCat.ofHom (LinearMap.single A (fun _ : Fin d ↦ A) r))
  let W' : (Spec A).Opens := f ⁻¹ᵁ W
  have hImg : f ''ᵁ W' = W := chartIsoSpec_image_preimage L hW
  let ringIso : Γ(X, W) ≅ Γ(Spec A, W') :=
    X.presheaf.mapIso (eqToIso hImg).op ≪≫ f.appIso W'
  let resIso : Γ(X.relativeDifferentials ℂ, W) ≅ Γ((X.relativeDifferentials ℂ).restrict f, W') :=
    (X.relativeDifferentials ℂ).presheaf.mapIso (eqToIso hImg).op ≪≫
      ((X.relativeDifferentials ℂ).restrictAppIso f W').symm
  let secEquiv : Γ(X.relativeDifferentials ℂ, W) ≃ₗ[Γ(X, W)] (Fin d → Γ(X, W)) :=
    { toFun := fun η r ↦ ringIso.inv ((proj r).app W' (eΩ.hom.app W' (resIso.hom η)))
      map_add' := fun x y ↦ by funext r; rw [map_add, map_add, map_add]; erw [map_add]; rfl
      map_smul' := fun s x ↦ by
        funext r
        have hres : resIso.hom (s • x) = ringIso.hom s • resIso.hom x :=
          (congrArg ((X.relativeDifferentials ℂ).restrictAppIso f W').inv
            ((X.relativeDifferentials ℂ).map_smul (eqToHom hImg) s x)).trans
            (Scheme.Modules.smul_restrictAppIso_inv_apply f (X.relativeDifferentials ℂ) W' _ _)
        rw [hres, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
        change ringIso.inv (ringIso.hom s * _) = s * _
        erw [map_mul]
        rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
      invFun := fun v ↦
        resIso.inv (eΩ.inv.app W' (∑ r : Fin d, (incl r).app W' (ringIso.hom (v r))))
      left_inv := fun η ↦ by
        have htot : (∑ r : Fin d, proj r ≫ incl r) = 𝟙 (tilde (.of A (Fin d → A))) := by
          have hmod : (∑ r : Fin d,
              (ModuleCat.ofHom (LinearMap.proj (R := A) (φ := fun _ : Fin d ↦ A) r) :
                ModuleCat.of A (Fin d → A) ⟶ ModuleCat.of A A) ≫
              ModuleCat.ofHom (LinearMap.single A (fun _ : Fin d ↦ A) r)) =
              𝟙 (ModuleCat.of A (Fin d → A)) := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext s; simp [Pi.single_apply]
          have hmap := congrArg (tilde.functor A).map hmod
          rw [Functor.map_sum, CategoryTheory.Functor.map_id] at hmap
          refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hmap
          dsimp only [proj, incl]; erw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
        have hsum : (∑ r : Fin d, (incl r).app W' ((proj r).app W'
            (eΩ.hom.app W' (resIso.hom η)))) = eΩ.hom.app W' (resIso.hom η) := by
          have ht := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app W') htot)
            (eΩ.hom.app W' (resIso.hom η))
          let evW : (tilde (.of A (Fin d → A)) ⟶ tilde (.of A (Fin d → A))) →+
              (Γ(tilde (.of A (Fin d → A)), W') ⟶ Γ(tilde (.of A (Fin d → A)), W')) :=
            AddMonoidHom.mk' (fun φ ↦ φ.app W') fun _ _ ↦ rfl
          have hsumApp : (∑ r : Fin d, proj r ≫ incl r).app W' =
              ∑ r : Fin d, (proj r).app W' ≫ (incl r).app W' :=
            (map_sum evW _ _).trans (Finset.sum_congr rfl fun _ _ ↦ Scheme.Modules.Hom.comp_app _ _)
          rw [hsumApp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at ht
          have happ : ∀ (s : Finset (Fin d)),
              (∑ r ∈ s, (proj r).app W' ≫ (incl r).app W') (eΩ.hom.app W' (resIso.hom η)) =
              ∑ r ∈ s, (incl r).app W' ((proj r).app W' (eΩ.hom.app W' (resIso.hom η))) := fun s ↦
            Finset.induction_on s (by simp) fun a s ha ih ↦ by
              rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
          exact (happ Finset.univ).symm.trans ht
        have hterm : (∑ r : Fin d, (incl r).app W'
            (ringIso.hom (ringIso.inv ((proj r).app W' (eΩ.hom.app W' (resIso.hom η)))))) =
            ∑ r : Fin d, (incl r).app W' ((proj r).app W' (eΩ.hom.app W' (resIso.hom η))) :=
          Finset.sum_congr rfl fun r _ ↦ congrArg ((incl r).app W') <| by
            change (ringIso.inv ≫ ringIso.hom) (_ : Γ(Spec A, W')) = _; rw [Iso.inv_hom_id]; rfl
        dsimp only; rw [hterm, hsum]
        have hi := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app W') eΩ.hom_inv_id)
          (resIso.hom η)
        simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
          ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hi
        rw [hi, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
      right_inv := fun v ↦ by
        funext r; dsimp only
        have hrr : resIso.hom (resIso.inv
            (eΩ.inv.app W' (∑ k : Fin d, (incl k).app W' (ringIso.hom (v k))))) =
            eΩ.inv.app W' (∑ k : Fin d, (incl k).app W' (ringIso.hom (v k))) := by
          change (resIso.inv ≫ resIso.hom) _ = _; rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
        have hi := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app W') eΩ.inv_hom_id)
          (∑ k : Fin d, (incl k).app W' (ringIso.hom (v k)))
        simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
          ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hi
        rw [hrr, hi, map_sum, Finset.sum_eq_single r]
        · have hkr : incl r ≫ proj r = 𝟙 (𝟙_ (Spec A).Modules) := by
            dsimp only [incl, proj]; erw [Category.assoc, ← Functor.map_comp_assoc]
            rw [show (ModuleCat.ofHom (LinearMap.single A (fun _ : Fin d ↦ A) r) :
                ModuleCat.of A A ⟶ ModuleCat.of A (Fin d → A)) ≫
                ModuleCat.ofHom (LinearMap.proj r) = 𝟙 (ModuleCat.of A A) by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; simp,
              CategoryTheory.Functor.map_id]
            exact (congrArg (tildeSelf.inv ≫ ·) (Category.id_comp _)).trans tildeSelf.inv_hom_id
          have h1 := ConcreteCategory.congr_hom
            (congrArg (fun φ ↦ φ.app W') hkr) (ringIso.hom (v r))
          simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h1
          have h1' : (proj r).app W' ((incl r).app W' (ringIso.hom (v r))) = ringIso.hom (v r) := h1
          erw [h1']; rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
        · intro k _ hkr
          have hk0 : incl k ≫ proj r = 0 := by
            dsimp only [incl, proj]; erw [Category.assoc, ← Functor.map_comp_assoc]
            rw [show (ModuleCat.ofHom (LinearMap.single A (fun _ : Fin d ↦ A) k) :
                ModuleCat.of A A ⟶ ModuleCat.of A (Fin d → A)) ≫
                ModuleCat.ofHom (LinearMap.proj r) = 0 by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
              simp [Pi.single_eq_of_ne (Ne.symm hkr)], Functor.map_zero]
            erw [Limits.zero_comp, Limits.comp_zero]
          have h1 := ConcreteCategory.congr_hom
            (congrArg (fun φ ↦ φ.app W') hk0) (ringIso.hom (v k))
          simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h1; exact h1
        · intro hr; exact (hr (Finset.mem_univ r)).elim }
  have hbasis : ∀ r : Fin d,
      secEquiv ((X.relativeDifferentials ℂ).presheaf.map (homOfLE hW).op (localDiff L r)) =
        Pi.single r 1 := fun r ↦ by
    funext s
    have hres_d : (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
        ((X.relativeDifferentials ℂ).presheaf.map (homOfLE hW).op (localDiff L r)) =
      (X.universalDerivation ℂ).d (X.presheaf.map (eqToHom hImg).op
        (X.presheaf.map (homOfLE hW).op (localCoord L r))) :=
      (congrArg ((X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op)
        ((X.universalDerivation ℂ).d_map (homOfLE hW).op (localCoord L r)).symm).trans
        ((X.universalDerivation ℂ).d_map (eqToHom hImg).op _).symm
    change ringIso.inv ((proj s).app W' (eΩ.hom.app W'
      (((X.relativeDifferentials ℂ).restrictAppIso f W').inv
        ((X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
          ((X.relativeDifferentials ℂ).presheaf.map (homOfLE hW).op (localDiff L r)))))) =
      Pi.single (M := fun _ : Fin d ↦ Γ(X, W)) r (1 : Γ(X, W)) s
    rw [hres_d]
    have heΩ_val : eΩ.hom.app W' (((X.relativeDifferentials ℂ).restrictAppIso f W').inv
        ((X.universalDerivation ℂ).d (X.presheaf.map (eqToHom hImg).op
          (X.presheaf.map (homOfLE hW).op (localCoord L r))))) =
      tilde.toOpen (.of A (Fin d → A)) W' (Pi.single (M := fun _ : Fin d ↦ A) r (1 : A)) := by
      change ((tilde.functor A).map b.equivFun.toModuleIso.hom).app W'
        ((relativeDifferentialsSpecIso ℂ A).hom.app W'
          ((relativeDifferentialsRestrictIso ℂ f).hom.app W'
            (((X.relativeDifferentials ℂ).restrictAppIso f W').inv
              ((X.universalDerivation ℂ).d (X.presheaf.map (eqToHom hImg).op
                (X.presheaf.map (homOfLE hW).op (localCoord L r))))))) = _
      erw [relativeDifferentialsRestrictIso_hom_app_d ℂ f W', localCoord_appIso_eq L hW r hImg,
        relativeDifferentialsSpecIso_hom_app_d]
      refine (ConcreteCategory.congr_hom (tilde.toOpen_map_app b.equivFun.toModuleIso.hom W')
        _).trans (congrArg (tilde.toOpen (.of A (Fin d → A)) W') ?_)
      rw [← localBasisKaehler_apply L r]; change b.equivFun (b r) = _
      ext t; simp [Pi.single_apply, eq_comm]
    rw [heΩ_val]
    change ringIso.inv
      (((tilde.map (ModuleCat.ofHom (LinearMap.proj (R := A) (φ := fun _ : Fin d ↦ A) s)) ≫
          tildeSelf.hom : tilde (.of A (Fin d → A)) ⟶ 𝟙_ (Spec A).Modules)).app W'
        (tilde.toOpen (.of A (Fin d → A)) W' (Pi.single (M := fun _ : Fin d ↦ A) r (1 : A)))) = _
    rw [tilde_map_proj_toOpen A d W' r s]
    by_cases hrs : s = r
    · subst hrs; simp only [Pi.single_eq_same]; rw [tilde_toOpen_one A W', map_one]
    · simp only [Pi.single_eq_of_ne hrs, map_zero]; exact map_zero ringIso.inv.hom
  refine ⟨secEquiv ξ, ?_, fun c hc ↦ ?_⟩
  · apply secEquiv.injective; rw [map_sum]; funext s
    simp only [Finset.sum_apply, map_smul, hbasis, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [hc, map_sum]; funext s
    simp only [Finset.sum_apply, map_smul, hbasis, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Isomorphism `(canonicalSheaf ℂ X).obj ≅ topDiffSheaf X d` on a smooth `ℂ`-scheme `X` of
relative dimension `d`. -/
def canonicalSheafObjIsoTopDiff [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    (canonicalSheaf ℂ X).obj ≅ topDiffSheaf X d :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  ((SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoDeterminant ℂ X d)) ≪≫
    eqToIso (by
      change ((FiniteLocallyFreeSheaf.determinant X d).obj
        (fixedRankRelativeDifferentials ℂ X d)).obj = topDiffSheaf X d
      rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj])

/-- The algebraic local generating section of `canonicalSheaf ℂ X` on `L.V`, obtained by
transporting `d(z₀) ∧ ⋯ ∧ d(z_{d-1})` along `canonicalSheafObjIsoTopDiff`. -/
def localCanonicalGen [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    Γ((canonicalSheaf ℂ X).obj, L.V) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  (canonicalSheafObjIsoTopDiff (X := X) (d := d)).inv.app L.V (wedgeDiffSection L.V (localDiff L))

/-- The local canonical generator `localCanonicalGen L` is nowhere vanishing on `L.V`. -/
theorem nonvanishingLocus_localCanonicalGen [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    (canonicalSheaf ℂ X).obj.nonvanishingLocus (localCanonicalGen L) = L.V := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  let td : X.Modules := topDiffSheaf X d
  let eCan : (canonicalSheaf ℂ X).obj ≅ td := canonicalSheafObjIsoTopDiff (X := X) (d := d)
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X td :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso eCan
      (canonicalSheaf ℂ X).property
  rw [localCanonicalGen]
  change (canonicalSheaf ℂ X).obj.nonvanishingLocus
    (eCan.symm.hom.app L.V (wedgeDiffSection L.V (localDiff L))) = L.V
  rw [Scheme.Modules.nonvanishingLocus_hom_app eCan.symm]
  refine le_antisymm (Scheme.Modules.nonvanishingLocus_le _) ?_
  rw [Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 L.V)]
  intro W i
  let _ : IsAffine (L.V : Scheme.{0}) := L.hV
  let A := Γ((L.V : Scheme.{0}), ⊤)
  let f : Spec A ⟶ X := (L.V : Scheme.{0}).isoSpec.inv ≫ L.V.ι
  let _ : f.IsOver (Spec (.of ℂ)) := isOver_isoSpec_inv L.V L.hV
  let _ : IsOpenImmersion f := inferInstance
  let b : Module.Basis (Fin d) A Ω[A⁄ℂ] := localBasisKaehler L
  let eΩ : (X.relativeDifferentials ℂ).restrict f ≅ tilde (.of A Ω[A⁄ℂ]) :=
    relativeDifferentialsRestrictIso ℂ f ≪≫ relativeDifferentialsSpecIso ℂ A
  let etd : td.restrict f ≅ 𝟙_ (Spec A).Modules :=
    (TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).symm.app
        (X.relativeDifferentials ℂ) ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf d).mapIso eΩ ≪≫
      (tildeExteriorPowerIso d (.of A Ω[A⁄ℂ])).symm ≪≫
      (tilde.functor A).mapIso b.exteriorPowerTopEquiv.toModuleIso ≪≫
      tildeSelf
  let W' : (Spec A).Opens := f ⁻¹ᵁ W
  have hImg : f ''ᵁ W' = W := chartIsoSpec_image_preimage L i.le
  let ringIso : Γ(X, W) ≅ Γ(Spec A, W') :=
    X.presheaf.mapIso (eqToIso hImg).op ≪≫ f.appIso W'
  let resTdIso : Γ(td, W) ≅ Γ(td.restrict f, W') :=
    td.presheaf.mapIso (eqToIso hImg).op ≪≫ (td.restrictAppIso f W').symm
  let Φ : Γ(td, W) → Γ(X, W) := fun s ↦ ringIso.inv (etd.hom.app W' (resTdIso.hom s))
  have hΦ_bij : Function.Bijective Φ :=
    ((ConcreteCategory.isIso_iff_bijective _).mp (inferInstance : IsIso ringIso.inv)).comp <|
      ((ConcreteCategory.isIso_iff_bijective _).mp (inferInstance : IsIso (etd.hom.app W'))).comp
        ((ConcreteCategory.isIso_iff_bijective _).mp (inferInstance : IsIso resTdIso.hom))
  have hΦ_smul : ∀ (r : Γ(X, W)) (s : Γ(td, W)), Φ (r • s) = r * Φ s := fun r s ↦ by
    dsimp only [Φ]
    have hres : resTdIso.hom (r • s) = ringIso.hom r • resTdIso.hom s :=
      (congrArg (td.restrictAppIso f W').inv (td.map_smul (eqToHom hImg) r s)).trans
        (Scheme.Modules.smul_restrictAppIso_inv_apply f td W' _ _)
    rw [hres, Scheme.Modules.Hom.app_smul]; change ringIso.inv (ringIso.hom r * _) = _
    erw [map_mul]; rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  have hΦ_gen : Φ (td.presheaf.map (i ≫ 𝟙 L.V).op (wedgeDiffSection L.V (localDiff L))) = 1 := by
    rw [Category.comp_id]
    have hres : td.presheaf.map (eqToHom hImg).op
        (td.presheaf.map i.op (wedgeDiffSection L.V (localDiff L))) =
      wedgeDiffSection (f ''ᵁ W')
        (fun r ↦ (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
          ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r))) := by
      rw [Subsingleton.elim i (homOfLE i.le), Subsingleton.elim (eqToHom hImg) (homOfLE hImg.le)]
      change (topDiffSheaf X d).presheaf.map (homOfLE hImg.le).op
        ((topDiffSheaf X d).presheaf.map (homOfLE i.le).op (wedgeDiffSection L.V (localDiff L))) = _
      rw [wedgeDiffSection_res i.le, wedgeDiffSection_res hImg.le]
    have hcoord : ∀ r : Fin d, (f.appIso W').hom (X.presheaf.map (eqToHom hImg).op
        (X.presheaf.map i.op (localCoord L r))) =
      ((Spec A).presheaf.map (homOfLE le_top).op).hom
        ((Scheme.ΓSpecIso A).inv.hom (L.P.val (L.coordEquiv (Sum.inl r)))) := fun r ↦ by
      rw [Subsingleton.elim i (homOfLE i.le)]; exact localCoord_appIso_eq L i.le r hImg
    let mSec : Fin d → PresheafOfModulesOfCommRing.obj (R := (Spec A).presheaf)
        ((X.relativeDifferentials ℂ).restrict f).val (op W') :=
      fun r ↦ ((X.relativeDifferentials ℂ).restrictAppIso f W').inv
        ((X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
          ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r)))
    let uSec :=
      (SheafOfModules.exteriorPowerIso d ((X.relativeDifferentials ℂ).restrict f)).inv.val.app
        (op W') (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (Spec A).ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower d).obj
          ((X.relativeDifferentials ℂ).restrict f).val)).app (op W')
        (ModuleCat.exteriorPower.mk (R := Γ(Spec A, W')) mSec))
    have het_val : (etd.hom.app W'
        (resTdIso.hom (td.presheaf.map i.op (wedgeDiffSection L.V (localDiff L)))) :
          Γ(Spec A, W')) = (1 : Γ(Spec A, W')) := by
      have hres' : resTdIso.hom (td.presheaf.map i.op (wedgeDiffSection L.V (localDiff L))) =
          (td.restrictAppIso f W').inv (wedgeDiffSection (f ''ᵁ W')
            (fun r ↦ (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
              ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r)))) :=
        congrArg (td.restrictAppIso f W').inv hres
      rw [hres']
      have heΩ_d : ∀ r : Fin d,
          eΩ.hom.app W' (mSec r) = tilde.toOpen (.of A Ω[A⁄ℂ]) W' (b r) := fun r ↦ by
        have hdm : (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
            ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r)) =
          (X.universalDerivation ℂ).d (X.presheaf.map (eqToHom hImg).op
            (X.presheaf.map i.op (localCoord L r))) :=
          (congrArg ((X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op)
            ((X.universalDerivation ℂ).d_map i.op (localCoord L r)).symm).trans
            ((X.universalDerivation ℂ).d_map (eqToHom hImg).op _).symm
        dsimp only [mSec, eΩ]; rw [hdm]
        simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        erw [relativeDifferentialsRestrictIso_hom_app_d ℂ f W', hcoord r,
          relativeDifferentialsSpecIso_hom_app_d, localBasisKaehler_apply]
      have hStep1 : ((TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).inv.app
          (X.relativeDifferentials ℂ)).val.app (op W')
            ((td.restrictAppIso f W').inv (wedgeDiffSection (f ''ᵁ W')
              (fun r ↦ (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
                ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r))))) = uSec := by
        have hcmp : ((TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).hom.app
            (X.relativeDifferentials ℂ)).val.app (op W') uSec =
            (td.restrictAppIso f W').inv (wedgeDiffSection (f ''ᵁ W')
              (fun r ↦ (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
                ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r)))) := by
          rw [TauCeti.AlgebraicGeometry.restrictExteriorPowerIso_hom_app]
          exact _root_.SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
            (Scheme.Modules.restrictRingCatSheafHom f) d (X.relativeDifferentials ℂ) (op W') mSec
        exact (congrArg (((TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).inv.app
          (X.relativeDifferentials ℂ)).val.app (op W')) hcmp.symm).trans <|
          ConcreteCategory.congr_hom (congrArg (fun φ :
            ((SheafOfModules.exteriorPower (Spec A).sheaf d).obj
                ((X.relativeDifferentials ℂ).restrict f) ⟶
              (SheafOfModules.exteriorPower (Spec A).sheaf d).obj
                ((X.relativeDifferentials ℂ).restrict f)) ↦ φ.val.app (op W'))
            ((TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).hom_inv_id_app
              (X.relativeDifferentials ℂ))) uSec
      have hStep3 : (tildeExteriorPowerIso d (.of A Ω[A⁄ℂ])).inv.app W'
          (((SheafOfModules.exteriorPower (Spec A).sheaf d).map eΩ.hom).val.app (op W')
            (((TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).inv.app
              (X.relativeDifferentials ℂ)).val.app (op W')
              ((td.restrictAppIso f W').inv (wedgeDiffSection (f ''ᵁ W')
                (fun r ↦ (X.relativeDifferentials ℂ).presheaf.map (eqToHom hImg).op
                  ((X.relativeDifferentials ℂ).presheaf.map i.op (localDiff L r))))))) =
          tilde.toOpen (.of A (⋀[A]^d Ω[A⁄ℂ])) W'
            (ModuleCat.exteriorPower.mk (M := .of A Ω[A⁄ℂ]) b) := by
        rw [hStep1]
        refine (congrArg ((tildeExteriorPowerIso d (.of A Ω[A⁄ℂ])).inv.app W')
          (SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec A).sheaf) d
            eΩ.hom (op W') mSec)).trans ?_
        rw [show (fun r ↦ (eΩ.hom.val.app (op W')) (mSec r)) =
            (fun r ↦ tilde.toOpen (.of A Ω[A⁄ℂ]) W' (b r)) from funext heΩ_d]
        exact tildeExteriorPowerIso_inv_toOpen_mk d (.of A Ω[A⁄ℂ]) W' b
      have hdet : b.exteriorPowerTopEquiv.toModuleIso.hom
          (ModuleCat.exteriorPower.mk (M := .of A Ω[A⁄ℂ]) b) = (1 : A) := by
        change b.exteriorPowerTopEquiv (exteriorPower.ιMulti A d b) = 1
        rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_self]
      change (tilde.map b.exteriorPowerTopEquiv.toModuleIso.hom).app W'
        ((tildeExteriorPowerIso d (.of A Ω[A⁄ℂ])).inv.app W'
          (((SheafOfModules.exteriorPower (Spec A).sheaf d).map eΩ.hom).val.app (op W')
            (((TauCeti.AlgebraicGeometry.restrictExteriorPowerIso f d).inv.app
              (X.relativeDifferentials ℂ)).val.app (op W') _))) = (1 : Γ(Spec A, W'))
      rw [hStep3]
      exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app
        b.exteriorPowerTopEquiv.toModuleIso.hom W') _).trans
        ((congrArg (tilde.toOpen (.of A A) W') hdet).trans (tilde_toOpen_one A W'))
    dsimp only [Φ]; rw [het_val]; exact map_one ringIso.inv.hom
  have hcomp : Φ ∘ (fun r : Γ(X, W) ↦ r • td.presheaf.map (i ≫ 𝟙 L.V).op
      (wedgeDiffSection L.V (localDiff L))) = _root_.id := funext fun r ↦ by
    dsimp only [Function.comp_apply, _root_.id_eq]; rw [hΦ_smul, hΦ_gen, mul_one]
  exact Function.Bijective.of_comp_iff' hΦ_bij _ |>.mp (hcomp ▸ Function.bijective_id)
end AlgebraicCanonical

/-! ### Section 2: Effective Cartier Divisor Domination Factorization -/
section EffectiveCartierDomination

variable {X : Scheme.{0}}
private lemma idealSheaf_sheafι_comm (I : X.IdealSheafData) :
    let ι : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
    (ι ▷ I.sheaf) ≫ (λ_ I.sheaf).hom = (I.sheaf ◁ ι) ≫ (ρ_ I.sheaf).hom := by
  intro ι
  have _ : Mono ι := inferInstanceAs (Mono I.sheafι)
  rw [← cancel_mono ι]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.leftUnitor_naturality,
    ← MonoidalCategory.rightUnitor_naturality,
    ← MonoidalCategory.tensorHom_def'_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.unitors_equal]

/-- Up to the canonical dual-evaluation isomorphism `I^∨ ⊗ I ≅ 𝒪_X`, the effective Cartier
inclusion `(I^∨ ⊗ I) —(I^∨ ◁ I.sheafι)→ (I^∨ ⊗ 𝒪_X) —(ρ)→ I^∨` equals
`ev_I ≫ (𝒪_X —(s_D)→ I^∨)`, where `s_D = hI.canonicalSection`. -/
theorem divisorDual_whiskerLeft_sheafι_eq_ev_comp_canonicalSection
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    let N : X.Modules := hI.divisorLineBundle.obj
    let ev : N ⊗ I.sheaf ⟶ 𝟙_ X.Modules :=
      (β_ N I.sheaf).hom ≫ (I.sheaf ◁ eqToHom hI.divisorLineBundle_obj_eq_ihom) ≫
        (ihom.ev I.sheaf).app (𝟙_ X.Modules)
    (N ◁ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules)) ≫ (ρ_ N).hom =
      ev ≫ (N.unitHomEquivTop.symm hI.canonicalSection : 𝟙_ X.Modules ⟶ N) := by
  intro N ev
  let M : X.Modules := I.sheaf
  let D : X.Modules := (ihom M).obj (𝟙_ X.Modules)
  let ι : M ⟶ 𝟙_ X.Modules := I.sheafι
  have hN : N = D := hI.divisorLineBundle_obj_eq_ihom
  rw [show (N.unitHomEquivTop.symm hI.canonicalSection : 𝟙_ X.Modules ⟶ N) =
      curry ((ρ_ M).hom ≫ ι) ≫ eqToHom hN.symm from
    hI.unitHomEquivTop_symm_canonicalSection]
  suffices hD : (D ◁ ι) ≫ (ρ_ D).hom =
      ((β_ D M).hom ≫ (ihom.ev M).app (𝟙_ X.Modules)) ≫ curry ((ρ_ M).hom ≫ ι) by
    have hstep : ∀ {P : X.Modules} (hP : P = D),
        (P ◁ ι) ≫ (ρ_ P).hom =
          ((β_ P M).hom ≫ (M ◁ eqToHom hP) ≫ (ihom.ev M).app (𝟙_ X.Modules)) ≫
            curry ((ρ_ M).hom ≫ ι) ≫ eqToHom hP.symm := by
      intro P hP; subst hP; simpa using hD
    exact hstep hN
  apply ((ihom.adjunction M).homEquiv (D ⊗ M) (𝟙_ X.Modules)).symm.injective
  simp only [Adjunction.homEquiv_counit]
  let evM : M ⊗ D ⟶ 𝟙_ X.Modules := (ihom.ev M).app (𝟙_ X.Modules)
  have huc : (M ◁ curry ((ρ_ M).hom ≫ ι)) ≫ evM = (ρ_ M).hom ≫ ι :=
    uncurry_curry ((ρ_ M).hom ≫ ι)
  change (M ◁ ((D ◁ ι) ≫ (ρ_ D).hom)) ≫ evM =
    (M ◁ (((β_ D M).hom ≫ evM) ≫ curry ((ρ_ M).hom ≫ ι))) ≫ evM
  rw [MonoidalCategory.whiskerLeft_comp M ((β_ D M).hom ≫ evM), Category.assoc, huc]
  have hLHS : (M ◁ ((D ◁ ι) ≫ (ρ_ D).hom)) ≫ evM =
      (α_ M D M).inv ≫ (evM ⊗ₘ ι) ≫ (ρ_ (𝟙_ X.Modules)).hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      show M ◁ (ρ_ D).hom = (α_ M D (𝟙_ X.Modules)).inv ≫ (ρ_ (M ⊗ D)).hom by
        rw [MonoidalCategory.rightUnitor_tensor_hom, Iso.inv_hom_id_assoc],
      Category.assoc, MonoidalCategory.associator_inv_naturality_right_assoc,
      ← MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.tensorHom_def'_assoc]
  have hRHS : (M ◁ ((β_ D M).hom ≫ evM)) ≫ (ρ_ M).hom ≫ ι =
      (M ◁ (β_ D M).hom) ≫ (ι ⊗ₘ evM) ≫ (ρ_ (𝟙_ X.Modules)).hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.tensorHom_def'_assoc]
  rw [hLHS, hRHS]
  have hmid1 : (α_ M M D).inv ≫ (((M ◁ ι) ≫ (ρ_ M).hom) ▷ D) ≫ evM =
      (M ◁ (β_ M D).hom) ≫ (α_ M D M).inv ≫ (evM ⊗ₘ ι) ≫ (ρ_ (𝟙_ X.Modules)).hom := by
    rw [MonoidalCategory.comp_whiskerRight]
    have hru : (M ◁ (β_ (𝟙_ X.Modules) D).hom) ≫ (α_ M D (𝟙_ X.Modules)).inv ≫ (ρ_ (M ⊗ D)).hom =
        (α_ M (𝟙_ X.Modules) D).inv ≫ ((ρ_ M).hom ▷ D) := by
      rw [MonoidalCategory.rightUnitor_tensor_hom, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp, CategoryTheory.braiding_rightUnitor,
        ← MonoidalCategory.triangle_assoc_comp_right]
    have h1 : (α_ M M D).inv ≫ ((M ◁ ι) ▷ D) ≫ ((ρ_ M).hom ▷ D) =
        (M ◁ (β_ M D).hom) ≫ (α_ M D M).inv ≫ ((M ⊗ D) ◁ ι) ≫ (ρ_ (M ⊗ D)).hom := by
      rw [← MonoidalCategory.associator_inv_naturality_middle_assoc, ← hru,
        ← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_left ι D,
        MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.associator_inv_naturality_right_assoc]
    rw [show (α_ M M D).inv ≫ (((M ◁ ι) ▷ D) ≫ ((ρ_ M).hom ▷ D)) ≫ evM =
        ((α_ M M D).inv ≫ ((M ◁ ι) ▷ D) ≫ ((ρ_ M).hom ▷ D)) ≫ evM by simp only [Category.assoc],
      h1, Category.assoc, Category.assoc, Category.assoc,
      ← MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.tensorHom_def'_assoc]
  have hmid2 : (α_ M M D).inv ≫ (((ι ▷ M) ≫ (λ_ M).hom) ▷ D) ≫ evM =
      (ι ⊗ₘ evM) ≫ (λ_ (𝟙_ X.Modules)).hom := by
    rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc,
      ← MonoidalCategory.associator_inv_naturality_left_assoc, Category.assoc,
      ← MonoidalCategory.leftUnitor_tensor_hom,
      ← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.tensorHom_def_assoc]
  have hmid := congrArg (fun f : M ⊗ M ⟶ M ↦ (α_ M M D).inv ≫ (f ▷ D) ≫ evM)
    (idealSheaf_sheafι_comm I)
  rw [hmid2, hmid1, MonoidalCategory.unitors_equal] at hmid
  have hEq := congrArg ((M ◁ (β_ D M).hom) ≫ ·) hmid
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hEq
  exact hEq.symm
end EffectiveCartierDomination

/-! ### Section 3: Canonical-Bundle Dolbeault Bridge on `X.Analytification ℂ` -/
section CanonicalBundleBridge

attribute [local instance] LocalSmoothChart.instFintypeι LocalSmoothChart.instFintypeσ
  LocalSmoothChart.instDecEqι LocalSmoothChart.instDecEqσ
  Scheme.Analytification.globalSectionsAlgebra
private lemma exists_localSmoothChart_at {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    ∃ L : LocalSmoothChart X d, p ∈ L.chart.source := by
  obtain ⟨_, _, V, hV, hpV, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d) (f := X ↘ Spec (.of ℂ)) p.toScheme
  obtain ⟨ι, σ, _, _, P, hdim⟩ :=
    (isStandardSmoothOfRelativeDimension_globalSections_open hpV e hstd).out
  obtain ⟨q₀, hq₀⟩ : p ∈ Set.range (V.ι.analytificationMap (K := ℂ)) := by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, Scheme.Opens.opensRange_ι]; exact hpV
  obtain ⟨L, -, hp₀⟩ := exists_localSmoothChart_of_submersivePresentation V hV P hdim q₀
  exact ⟨L, hq₀ ▸ hp₀⟩

/-- A `LocalSmoothChart X d` chosen around each analytic point `p : X.Analytification ℂ`. -/
def localSmoothChartAt (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    LocalSmoothChart X d := (exists_localSmoothChart_at p).choose

/-- Every point `p` lies in the chart source of `localSmoothChartAt X d p`. -/
theorem mem_localSmoothChartAt_source (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    p ∈ (localSmoothChartAt X d p).chart.source := (exists_localSmoothChart_at p).choose_spec
section ChartBridge

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}

/-- The analytic open preimage `ι⁻¹(L.V) ⊆ X.Analytification ℂ` of a `LocalSmoothChart X d`. -/
abbrev chartAnalyticOpen [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) : Opens (X.Analytification ℂ) :=
  (Opens.map (smoothAnalytificationComparison X d).base).obj L.V

/-- Every chart source `L.chart.source` lies inside `chartAnalyticOpen L`. -/
theorem chart_source_subset_chartAnalyticOpen [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) :
    L.chart.source ⊆ (chartAnalyticOpen L : Set (X.Analytification ℂ)) := fun p hp ↦ by
  obtain ⟨q, rfl⟩ := L.source_subset_range hp
  change (L.V.ι.analytificationMap q).toScheme ∈ L.V
  rw [Scheme.Analytification.toScheme_analytificationMap]; exact Subtype.prop _

/-- Algebraic transition matrix `M` expressing `localDiff L₂` in terms of `localDiff L₁` on
`L₁.V ⊓ L₂.V`. -/
def transitionMatrix (L₁ L₂ : LocalSmoothChart X d) : Matrix (Fin d) (Fin d) Γ(X, L₁.V ⊓ L₂.V) :=
  fun s ↦ (exists_unique_coord_localDiff L₁ (inf_le_left : L₁.V ⊓ L₂.V ≤ L₁.V)
    ((X.relativeDifferentials ℂ).presheaf.map (homOfLE inf_le_right).op (localDiff L₂ s))).choose

private lemma transitionMatrix_spec (L₁ L₂ : LocalSmoothChart X d) (s : Fin d) :
    (X.relativeDifferentials ℂ).presheaf.map (homOfLE (inf_le_right : L₁.V ⊓ L₂.V ≤ L₂.V)).op
        (localDiff L₂ s) =
      ∑ r : Fin d, transitionMatrix L₁ L₂ s r •
        (X.relativeDifferentials ℂ).presheaf.map (homOfLE (inf_le_left : L₁.V ⊓ L₂.V ≤ L₁.V)).op
          (localDiff L₁ r) :=
  (exists_unique_coord_localDiff L₁ (inf_le_left : L₁.V ⊓ L₂.V ≤ L₁.V)
    ((X.relativeDifferentials ℂ).presheaf.map (homOfLE inf_le_right).op
      (localDiff L₂ s))).choose_spec.1

private lemma localCanonicalGen_transition [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L₁ L₂ : LocalSmoothChart X d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    (canonicalSheaf ℂ X).obj.presheaf.map (homOfLE (inf_le_right : L₁.V ⊓ L₂.V ≤ L₂.V)).op
        (localCanonicalGen L₂) =
      (transitionMatrix L₁ L₂).det •
        (canonicalSheaf ℂ X).obj.presheaf.map (homOfLE (inf_le_left : L₁.V ⊓ L₂.V ≤ L₁.V)).op
          (localCanonicalGen L₁) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  let eCan := canonicalSheafObjIsoTopDiff (X := X) (d := d)
  let hL : L₁.V ⊓ L₂.V ≤ L₁.V := inf_le_left
  let hR : L₁.V ⊓ L₂.V ≤ L₂.V := inf_le_right
  have hw : (topDiffSheaf X d).presheaf.map (homOfLE hR).op (wedgeDiffSection L₂.V (localDiff L₂)) =
      (transitionMatrix L₁ L₂).det •
        (topDiffSheaf X d).presheaf.map (homOfLE hL).op (wedgeDiffSection L₁.V (localDiff L₁)) := by
    rw [wedgeDiffSection_res hR, wedgeDiffSection_res hL, show
      (fun s : Fin d ↦ (X.relativeDifferentials ℂ).presheaf.map (homOfLE hR).op (localDiff L₂ s)) =
      (fun s : Fin d ↦ ∑ r : Fin d, transitionMatrix L₁ L₂ s r •
        (X.relativeDifferentials ℂ).presheaf.map (homOfLE hL).op (localDiff L₁ r)) from
      funext (transitionMatrix_spec L₁ L₂)]
    exact wedgeDiffSection_linearCombination (L₁.V ⊓ L₂.V) _ (transitionMatrix L₁ L₂)
  dsimp only [localCanonicalGen]
  have hnatR := ConcreteCategory.congr_hom (eCan.inv.val.naturality (homOfLE hR).op)
    (wedgeDiffSection L₂.V (localDiff L₂))
  have hnatL := ConcreteCategory.congr_hom (eCan.inv.val.naturality (homOfLE hL).op)
    (wedgeDiffSection L₁.V (localDiff L₁))
  change ((canonicalSheaf ℂ X).obj.presheaf.map (homOfLE hR).op) (eCan.inv.app L₂.V _) =
    (transitionMatrix L₁ L₂).det • ((canonicalSheaf ℂ X).obj.presheaf.map (homOfLE hL).op)
      (eCan.inv.app L₁.V _)
  refine hnatR.symm.trans ?_
  change eCan.inv.app (L₁.V ⊓ L₂.V) ((topDiffSheaf X d).presheaf.map (homOfLE hR).op _) = _
  rw [hw, Scheme.Modules.Hom.app_smul]; exact congrArg ((transitionMatrix L₁ L₂).det • ·) hnatL

private def stdConstTopForm (d : ℕ) :
    (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeForms (F := ℂ) d 0 :=
  let constSmooth : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ (d + 0) :=
    SmoothForm.const (stdTopHolAlt d)
  ⟨constSmooth, ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).mem_typeForms d 0 _).mpr <|
    SmoothForm.isOfType_iff_forall.mpr ⟨by omega, fun x ↦ by
      rw [toEndomorphism_ofComplexManifold,
        show (constSmooth.1 x : (Fin d → ℂ) [⋀^Fin (d + 0)]→L[ℝ] ℂ) = stdTopHolAlt d by
          ext v; exact SmoothForm.const_apply (stdTopHolAlt d) x v]
      exact stdTopHolAlt_isOfType d⟩⟩

private lemma delBar_stdConstTopForm (d : ℕ) :
    (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar (stdConstTopForm d).1 = 0 := by
  have hT := ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).mem_typeForms d 0 _).mp
    (stdConstTopForm d).2
  have hd0 : mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (d + 0) (stdConstTopForm d).1 = 0 :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero (SmoothForm.const (stdTopHolAlt d))).mp
      (SmoothForm.isClosed_const (stdTopHolAlt d))
  rw [hT.delBar_eq, hd0, map_zero]

/-- The holomorphic coordinate map `U_L → ℂᵈ` on `U_L = ι⁻¹(L.V)` formed by pulling back the `d`
algebraic coordinates `localCoord L r` along `smoothAnalytificationComparison X d`. -/
@[expose] def localCoordMap [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) : chartAnalyticOpen L → (Fin d → ℂ) :=
  fun y r ↦ ((smoothAnalytificationComparison X d).c.app (op L.V) (localCoord L r)).1 y

/-- Pointwise evaluation of `localCoordMap L`. -/
@[simp]
theorem localCoordMap_apply [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) (y : chartAnalyticOpen L) (r : Fin d) :
    localCoordMap L y r =
      ((smoothAnalytificationComparison X d).c.app (op L.V) (localCoord L r)).1 y := rfl

private lemma contMDiff_localCoordMap [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (localCoordMap L) :=
  contMDiff_pi_module_iff.mpr fun r ↦
    ((smoothAnalytificationComparison X d).c.app (op L.V) (localCoord L r)).2

private lemma contMDiff_localCoordMap_real [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (localCoordMap L) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_localCoordMap L).restrictScalars ℝ

/-- The holomorphic `(d, 0)`-form `dz₀ ∧ ⋯ ∧ dz_{d-1}` pulled back to `ι⁻¹(L.V)` along
`localCoordMap L`. -/
def localTopForm [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (L : LocalSmoothChart X d) :
    (ofComplexManifold (Fin d → ℂ) (chartAnalyticOpen L)).typeForms (F := ℂ) d 0 :=
  ⟨SmoothForm.mpullback (localCoordMap L) (contMDiff_localCoordMap_real L) (stdConstTopForm d).1,
    ((ofComplexManifold (Fin d → ℂ) (chartAnalyticOpen L)).mem_typeForms d 0 _).mpr <|
      (((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).mem_typeForms d 0 _).mp
        (stdConstTopForm d).2).mpullback (contMDiff_localCoordMap_real L)
        (isPseudoholomorphic_ofComplexManifold_iff.mpr
          ((contMDiff_localCoordMap L).mdifferentiable (by simp)))⟩

/-- The local `(d, 0)`-form `localTopForm L` is `∂̄`-closed. -/
theorem delBar_localTopForm [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) :
    (ofComplexManifold (Fin d → ℂ) (chartAnalyticOpen L)).delBarType d 0 (localTopForm L) = 0 := by
  apply Subtype.ext; rw [coe_delBarType]
  change (ofComplexManifold (Fin d → ℂ) (chartAnalyticOpen L)).delBar
    (SmoothForm.mpullback (localCoordMap L) (contMDiff_localCoordMap_real L)
      (stdConstTopForm d).1) = 0
  rw [← (ofComplexManifold (Fin d → ℂ) (chartAnalyticOpen L)).mpullback_delBar
    (contMDiff_localCoordMap_real L)
    (isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((contMDiff_localCoordMap L).mdifferentiable (by simp)))
    (stdConstTopForm d).1, delBar_stdConstTopForm d, map_zero]

private lemma localTopForm_apply [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) (y : chartAnalyticOpen L)
    (v : Fin (d + 0) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
    ((localTopForm L).1.1 y) v =
      stdTopHolAlt d (fun k ↦
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L) y (v k)) := by
  refine (congrFun (congrArg DFunLike.coe
    (congrFun (SmoothForm.coe_mpullback (localCoordMap L) (contMDiff_localCoordMap_real L)
      (stdConstTopForm d).1) y)) v).trans ?_
  rw [TauCeti.mpullback_apply]
  exact (SmoothForm.const_apply (stdTopHolAlt d) (localCoordMap L y) _).trans
    (congrArg (stdTopHolAlt d) (funext fun k ↦ NormedSpace.fromTangentSpace_apply _ _))

private lemma evalSection_baseRingToStructurePresheaf (W : X.Opens) (p : X.Analytification ℂ)
    (hp : ⊤ ≤ p.hom ⁻¹ᵁ W) (c : ℂ) :
    p.evalSection W hp ((X.baseRingToStructurePresheaf ℂ).app (op W) c) = c := by
  rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]
  have hpT : ⊤ ≤ p.hom ⁻¹ᵁ (⊤ : X.Opens) :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr trivial
  change p.evalSection W hp (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op _) = c
  rw [Scheme.Analytification.evalSection_res (V := W) (U := ⊤) le_top p hp hpT,
    Scheme.Analytification.evalSection_top, Scheme.Analytification.evalTop_appTop_over]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id c

private lemma mfderiv_comp_opensInclusion {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] {U V : Opens M} (hUV : U ≤ V)
    (g : V → ℂ) (x : U) (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) x) :
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (g ∘ Opens.inclusion hUV) x v =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) g (Opens.inclusion hUV x) v := by
  classical
  let g' : M → ℂ := fun p ↦ if hp : p ∈ V then g ⟨p, hp⟩ else 0
  have hU : g ∘ Opens.inclusion hUV = g' ∘ (Subtype.val : U → M) :=
    funext fun y ↦ by simp [g', hUV y.2]
  have hV : g = g' ∘ (Subtype.val : V → M) := funext fun y ↦ by simp [g', y.2]
  rw [hU, TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := U) (f := g') v, hV,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := V) (f := g') v]

private lemma mfderiv_localCoordMap_eq_mulVec [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L₁ L₂ : LocalSmoothChart X d) {x : X.Analytification ℂ} (hx₁ : x ∈ chartAnalyticOpen L₁)
    (hx₂ : x ∈ chartAnalyticOpen L₂) (v : Fin d → ℂ) (s : Fin d) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L₂) ⟨x, hx₂⟩ v s =
      ∑ r : Fin d,
        ((smoothAnalytificationComparison X d).c.app (op (L₁.V ⊓ L₂.V))
          (transitionMatrix L₁ L₂ s r)).1 ⟨x, hx₁, hx₂⟩ *
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L₁) ⟨x, hx₁⟩ v r := by
  let ι := smoothAnalytificationComparison X d
  obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hWU_set⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (⟨hx₁, hx₂⟩ : x.toScheme ∈ L₁.V ⊓ L₂.V)
      (L₁.V ⊓ L₂.V).isOpen
  have hWU : W ≤ L₁.V ⊓ L₂.V := hWU_set
  let UW : Opens (X.Analytification ℂ) := (Opens.map ι.base).obj W
  let xw : UW := ⟨x, hxW⟩
  let ev : Γ(X, W) →+* ℂ :=
    x.evalSection W (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hxW)
  let δ : Γ(X, W) → ℂ := fun g ↦ mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (ι.c.app (op W) g).1 xw v
  have hmd : ∀ g : Γ(X, W), MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (ι.c.app (op W) g).1 xw :=
    fun g ↦ ContMDiff.mdifferentiableAt (ι.c.app (op W) g).2 (by simp)
  have hadd : ∀ a b : Γ(X, W), δ (a + b) = δ a + δ b := fun a b ↦ by
    have hfun : (ι.c.app (op W) (a + b)).1 = (ι.c.app (op W) a).1 + (ι.c.app (op W) b).1 :=
      funext fun y ↦ map_add (y.1.evalSection W _) a b
    dsimp only [δ]; rw [hfun, mfderiv_add (hmd a) (hmd b)]; rfl
  have hmul : ∀ a b : Γ(X, W), δ (a * b) = ev a * δ b + ev b * δ a := fun a b ↦ by
    have hfun : (ι.c.app (op W) (a * b)).1 = (ι.c.app (op W) a).1 * (ι.c.app (op W) b).1 :=
      funext fun y ↦ map_mul (y.1.evalSection W _) a b
    dsimp only [δ]; rw [hfun, ((hmd a).hasMFDerivAt.mul (hmd b).hasMFDerivAt).mfderiv]; rfl
  have hconst : ∀ c : ℂ, δ ((X.baseRingToStructurePresheaf ℂ).app (op W) c) = 0 := fun c ↦ by
    have hfun : (ι.c.app (op W) ((X.baseRingToStructurePresheaf ℂ).app (op W) c)).1 =
        fun _ ↦ c := funext fun y ↦ evalSection_baseRingToStructurePresheaf W y.1
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) c
    dsimp only [δ]; rw [hfun, mfderiv_const]; rfl
  obtain ⟨Λ, hΛ_smul, hΛ_d⟩ := exists_linearMap_relativeDifferentials_of_derivation W hW_aff ev
    (evalSection_baseRingToStructurePresheaf W x _) δ hadd hmul hconst
  have hcoord_der : ∀ (L : LocalSmoothChart X d) (hWL : W ≤ L.V) (hxL : x ∈ chartAnalyticOpen L)
      (k : Fin d),
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L) ⟨x, hxL⟩ v k =
        Λ ((X.relativeDifferentials ℂ).presheaf.map (homOfLE hWL).op (localDiff L k)) := by
    intro L hWL hxL k
    rw [show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L) ⟨x, hxL⟩ v =
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (localCoordMap L) ⟨x, hxL⟩ v from
      DFunLike.congr_fun (((contMDiff_localCoordMap L).mdifferentiableAt
        (by simp)).mfderiv_restrictScalars ℝ) v]
    have hproj := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k).hasMFDerivAt
      (x := localCoordMap L ⟨x, hxL⟩)).comp ⟨x, hxL⟩
        ((contMDiff_localCoordMap L).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hk : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (localCoordMap L) ⟨x, hxL⟩ v k =
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (ι.c.app (op L.V) (localCoord L k)).1 ⟨x, hxL⟩ v :=
      (congrArg (fun φ : TangentSpace 𝓘(ℂ, Fin d → ℂ) (⟨x, hxL⟩ : chartAnalyticOpen L) →L[ℂ] ℂ ↦
        φ v) hproj).symm
    have hUW : UW ≤ chartAnalyticOpen L := fun _ hy ↦ hWL hy
    have hres_fun : (ι.c.app (op W) (X.presheaf.map (homOfLE hWL).op (localCoord L k))).1 =
        (ι.c.app (op L.V) (localCoord L k)).1 ∘ Opens.inclusion hUW :=
      funext fun y ↦ Scheme.Analytification.evalSection_res hWL y.1
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2)
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (hWL y.2)) (localCoord L k)
    rw [hk, show (X.relativeDifferentials ℂ).presheaf.map (homOfLE hWL).op (localDiff L k) =
        (X.universalDerivation ℂ).d (X.presheaf.map (homOfLE hWL).op (localCoord L k)) from
      ((X.universalDerivation ℂ).d_map (homOfLE hWL).op (localCoord L k)).symm, hΛ_d]
    change mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (ι.c.app (op L.V) (localCoord L k)).1
        (Opens.inclusion hUW xw) v =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (ι.c.app (op W)
        (X.presheaf.map (homOfLE hWL).op (localCoord L k))).1 xw v
    rw [hres_fun]
    exact (mfderiv_comp_opensInclusion (U := UW) (V := chartAnalyticOpen L) hUW
      (ι.c.app (op L.V) (localCoord L k)).1 xw v).symm
  have hrelW := congrArg ((X.relativeDifferentials ℂ).presheaf.map (homOfLE hWU).op)
    (transitionMatrix_spec L₁ L₂ s)
  rw [map_sum] at hrelW
  have hrelW' : (X.relativeDifferentials ℂ).presheaf.map
        (homOfLE (hWU.trans inf_le_right)).op (localDiff L₂ s) =
      ∑ r : Fin d, X.presheaf.map (homOfLE hWU).op (transitionMatrix L₁ L₂ s r) •
        (X.relativeDifferentials ℂ).presheaf.map
          (homOfLE (hWU.trans inf_le_left)).op (localDiff L₁ r) := by
    rw [← show (X.relativeDifferentials ℂ).presheaf.map (homOfLE hWU).op
        ((X.relativeDifferentials ℂ).presheaf.map (homOfLE inf_le_right).op (localDiff L₂ s)) =
        (X.relativeDifferentials ℂ).presheaf.map
          (homOfLE (hWU.trans inf_le_right)).op (localDiff L₂ s) by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl, hrelW]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(X.relativeDifferentials ℂ).map_smul (homOfLE hWU),
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  rw [hcoord_der L₂ (hWU.trans inf_le_right) hx₂ s, hrelW', map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hΛ_smul, ← hcoord_der L₁ (hWU.trans inf_le_left) hx₁ r]
  congr 1; exact Scheme.Analytification.evalSection_res hWU x
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hxW)
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr ⟨hx₁, hx₂⟩)
    (transitionMatrix L₁ L₂ s r)

private lemma localTopForm_eq_det_smul [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L₁ L₂ : LocalSmoothChart X d) {x : X.Analytification ℂ} (hx₁ : x ∈ chartAnalyticOpen L₁)
    (hx₂ : x ∈ chartAnalyticOpen L₂) :
    ((localTopForm L₂).1.1 ⟨x, hx₂⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) =
      ((smoothAnalytificationComparison X d).c.app (op (L₁.V ⊓ L₂.V))
        (transitionMatrix L₁ L₂).det).1 ⟨x, hx₁, hx₂⟩ •
        ((localTopForm L₁).1.1 ⟨x, hx₁⟩ : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) := by
  ext v
  let w : Fin d → (Fin d → ℂ) := v
  change ((localTopForm L₂).1.1 ⟨x, hx₂⟩) w =
    ((smoothAnalytificationComparison X d).c.app (op (L₁.V ⊓ L₂.V))
      (transitionMatrix L₁ L₂).det).1 ⟨x, hx₁, hx₂⟩ * ((localTopForm L₁).1.1 ⟨x, hx₁⟩) w
  rw [localTopForm_apply L₂ ⟨x, hx₂⟩ w, localTopForm_apply L₁ ⟨x, hx₁⟩ w]
  let A : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of (fun k ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L₁) ⟨x, hx₁⟩ (w k))
  let evU : Γ(X, L₁.V ⊓ L₂.V) →+* ℂ :=
    x.evalSection (L₁.V ⊓ L₂.V)
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr ⟨hx₁, hx₂⟩)
  let B : Matrix (Fin d) (Fin d) ℂ := evU.mapMatrix (transitionMatrix L₁ L₂)
  have h1 := stdTopHolAlt_apply d
    (fun k ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L₂) ⟨x, hx₂⟩ (w k) :
      Fin d → ℂ))
  have h2 := stdTopHolAlt_apply d
    (fun k ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L₁) ⟨x, hx₁⟩ (w k) :
      Fin d → ℂ))
  have hmat : Matrix.of (fun k ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (localCoordMap L₂) ⟨x, hx₂⟩ (w k) : Fin d → ℂ)) = A * Bᵀ := by
    ext k s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, B,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L₂) ⟨x, hx₂⟩ (w k) s = _
    rw [mfderiv_localCoordMap_eq_mulVec L₁ L₂ hx₁ hx₂ (w k) s]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  refine h1.trans (Eq.trans ?_ (congrArg (_ * ·) h2.symm))
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  congr 1; exact (RingHom.map_det evU (transitionMatrix L₁ L₂)).symm

private lemma localCoordMap_eq_chart [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) {p : X.Analytification ℂ} (hp : p ∈ L.chart.source) :
    localCoordMap L ⟨p, chart_source_subset_chartAnalyticOpen L hp⟩ = L.chart p := by
  obtain ⟨q, rfl⟩ := L.source_subset_range hp
  funext r; rw [localCoordMap_apply, L.chart_toFun_eq q hp]
  have happ : L.V.ι.app L.V (L.V.topIso.hom (L.P.val (L.coordEquiv (Sum.inl r)))) =
      (L.V : Scheme.{0}).presheaf.map (homOfLE le_top).op
        (L.P.val (L.coordEquiv (Sum.inl r))) :=
    ConcreteCategory.congr_hom (show L.V.topIso.hom ≫ L.V.ι.app L.V =
      (L.V : Scheme.{0}).presheaf.map (homOfLE le_top).op by
      rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.appLE_map (f := L.V.ι) (U := L.V) (V := ⊤)
        (V' := L.V.ι ⁻¹ᵁ L.V) (fun x _ ↦ x.2) (homOfLE le_top).op, ← Category.assoc,
        ← opens_topIso_inv_eq_appLE, Iso.hom_inv_id, Category.id_comp]) _
  have hq_mem : ⊤ ≤ q.hom ⁻¹ᵁ (L.V.ι ⁻¹ᵁ L.V) :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (Subtype.prop _)
  have hq_top : ⊤ ≤ q.hom ⁻¹ᵁ (⊤ : (L.V : Scheme.{0}).Opens) :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr trivial
  change q.evalSection (L.V.ι ⁻¹ᵁ L.V) hq_mem (L.V.ι.app L.V (localCoord L r)) = _
  dsimp only [localCoord]
  rw [happ, Scheme.Analytification.evalSection_res (V := L.V.ι ⁻¹ᵁ L.V) (U := ⊤) le_top q
    hq_mem hq_top, Scheme.Analytification.evalSection_top]

private lemma localTopForm_ne_zero_of_mem_source [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) {p : X.Analytification ℂ} (hp : p ∈ L.chart.source) :
    (localTopForm L).1.1 ⟨p, chart_source_subset_chartAnalyticOpen L hp⟩ ≠ 0 := by
  intro h0
  let y : chartAnalyticOpen L := ⟨p, chart_source_subset_chartAnalyticOpen L hp⟩
  have hmem := mem_maximalAtlas_localSmoothChart L
  have hchart_m : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) L.chart p := by
    have hC := ((contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt
      (L.chart.open_source.mem_nhds hp)).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
    exact ((show ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ L.chart p by
      simpa only [modelWithCornersSelf_restrictScalars] using
        hC.restrictScalars ℝ)).mdifferentiableAt (by simp)
  have hsymm_m : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) L.chart.symm (L.chart p) := by
    have hC := ((contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt
      (L.chart.open_target.mem_nhds (L.chart.map_source hp))).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
    exact ((show ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ L.chart.symm (L.chart p) by
      simpa only [modelWithCornersSelf_restrictScalars] using
        hC.restrictScalars ℝ)).mdifferentiableAt (by simp)
  have hev_eq : localCoordMap L =ᶠ[𝓝 y] (L.chart ∘ (Subtype.val : chartAnalyticOpen L → _)) := by
    filter_upwards [(L.chart.open_source.preimage continuous_subtype_val).mem_nhds hp] with z hz
    exact localCoordMap_eq_chart L hz
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (localCoordMap L) y) := fun w ↦ by
    let u : TangentSpace 𝓘(ℝ, Fin d → ℂ) y :=
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) L.chart.symm (L.chart p) w
    refine ⟨u, ?_⟩
    rw [hev_eq.mfderiv_eq]
    change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (L.chart ∘ (Subtype.val : chartAnalyticOpen L → _)) y u = w
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := chartAnalyticOpen L) (f := L.chart) u]
    have hcomp : (L.chart ∘ L.chart.symm) =ᶠ[𝓝 (L.chart p)] _root_.id := by
      filter_upwards [L.chart.open_target.mem_nhds (L.chart.map_source hp)] with z hz
      exact L.chart.right_inv hz
    have hleft : L.chart.symm (L.chart p) = p := L.chart.left_inv hp
    have h1 := mfderiv_comp (g := (L.chart : X.Analytification ℂ → Fin d → ℂ))
      (f := L.chart.symm) (L.chart p) (hleft.symm ▸ hchart_m) hsymm_m
    rw [hleft] at h1
    have hder : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) L.chart p).comp
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) L.chart.symm (L.chart p)) =
        ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      rw [← h1, hcomp.mfderiv_eq, mfderiv_id]; ext z; rfl
    exact congrFun (congrArg DFunLike.coe hder) w
  have hstd0 : stdTopHolAlt d = 0 := by
    ext v; choose u hu using fun r : Fin d ↦ hsurj (v r)
    have hv := congrFun (congrArg DFunLike.coe h0) u
    rw [localTopForm_apply L y u] at hv
    exact (congrArg (stdTopHolAlt d) (funext hu)).symm.trans hv
  exact stdTopHolAlt_ne_zero d hstd0

/-- The local `(d, 0)`-form `localTopForm L` is nowhere vanishing on `chartAnalyticOpen L`. -/
theorem localTopForm_ne_zero [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (L : LocalSmoothChart X d) (y : chartAnalyticOpen L) : (localTopForm L).1.1 y ≠ 0 := by
  intro h0
  let L₀ := localSmoothChartAt X d y.1
  have hy₀ : y.1 ∈ L₀.chart.source := mem_localSmoothChartAt_source X d y.1
  have hrel := localTopForm_eq_det_smul L L₀ y.2 (chart_source_subset_chartAnalyticOpen L₀ hy₀)
  rw [h0, smul_zero] at hrel; exact localTopForm_ne_zero_of_mem_source L₀ hy₀ hrel

end ChartBridge

/-- The canonical form trivialization on `X.Analytification ℂ` indexed by Zariski affine opens
`L.V` of `LocalSmoothChart X d` charts, whose local `(d, 0)`-forms are `dz₀ ∧ ⋯ ∧ dz_{d-1}` in the
algebraic smooth coordinates. -/
@[expose] def smoothAnalytificationCanonicalTrivialization (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] :
    CanonicalFormTrivialization d (X.Analytification ℂ) where
  ι := X.Analytification ℂ
  cover p := chartAnalyticOpen (localSmoothChartAt X d p)
  iSup_cover := le_antisymm le_top fun p _ ↦ Opens.mem_iSup.mpr
    ⟨p, chart_source_subset_chartAnalyticOpen _ (mem_localSmoothChartAt_source X d p)⟩
  form p := localTopForm (localSmoothChartAt X d p)
  delBar_form p := delBar_localTopForm (localSmoothChartAt X d p)
  form_ne_zero p := localTopForm_ne_zero (localSmoothChartAt X d p)

/-- The index type of `smoothAnalytificationCanonicalTrivialization X d` is
`X.Analytification ℂ`. -/
@[simp] theorem smoothAnalytificationCanonicalTrivialization_ι (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] :
    (smoothAnalytificationCanonicalTrivialization X d).ι = X.Analytification ℂ := rfl

/-- The `p`-th cover open of `smoothAnalytificationCanonicalTrivialization X d` is the preimage
of `(localSmoothChartAt X d p).V`. -/
@[simp] theorem smoothAnalytificationCanonicalTrivialization_cover (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (p : X.Analytification ℂ) :
    (smoothAnalytificationCanonicalTrivialization X d).cover p =
      (Opens.map (smoothAnalytificationComparison X d).base).obj
        (localSmoothChartAt X d p).V := rfl

/-- **Canonical-bundle compatibility bridge**: the algebraic canonical sheaf `ω_{X/ℂ}` is
canonically compatible along `smoothAnalytificationComparison X d` with the holomorphic canonical
line bundle `(smoothAnalytificationCanonicalTrivialization X d).canonicalLineBundle`. -/
def compatibleTrivializationCanonical (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    CompatibleTrivialization (smoothAnalytificationComparison X d) (canonicalSheaf ℂ X).obj
      (smoothAnalytificationCanonicalTrivialization X d).canonicalLineBundle :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  CompatibleTrivialization.ofNowhereVanishing (ι := smoothAnalytificationComparison X d)
    (ℱ := (canonicalSheaf ℂ X).obj)
    (H := (smoothAnalytificationCanonicalTrivialization X d).canonicalLineBundle)
    (fun p ↦ (localSmoothChartAt X d p).V) (fun _ ↦ rfl)
    (fun p ↦ localCanonicalGen (localSmoothChartAt X d p))
    (fun p ↦ nonvanishingLocus_localCanonicalGen (localSmoothChartAt X d p))
    (fun p q ↦ (transitionMatrix (localSmoothChartAt X d p) (localSmoothChartAt X d q)).det)
    (fun p q ↦ localCanonicalGen_transition (localSmoothChartAt X d p) (localSmoothChartAt X d q))
    (fun p q x hp hq ↦ by
      let T := smoothAnalytificationCanonicalTrivialization X d
      let g := ((smoothAnalytificationComparison X d).c.app
        (op ((localSmoothChartAt X d p).V ⊓ (localSmoothChartAt X d q).V))
        (transitionMatrix (localSmoothChartAt X d p) (localSmoothChartAt X d q)).det).1 ⟨x, hp, hq⟩
      have h1 := T.form_eq_cocycle_smul p q hp hq
      have h2 :=
        localTopForm_eq_det_smul (localSmoothChartAt X d p) (localSmoothChartAt X d q) hp hq
      by_contra hne; apply T.form_ne_zero p ⟨x, hp⟩; ext v
      have hv1 : ((T.form q).1.1 ⟨x, hq⟩) v = T.cocycle p q x * ((T.form p).1.1 ⟨x, hp⟩) v :=
        congrFun (congrArg DFunLike.coe h1) v
      have hv2 : ((T.form q).1.1 ⟨x, hq⟩) v = g * ((T.form p).1.1 ⟨x, hp⟩) v :=
        congrFun (congrArg DFunLike.coe h2) v
      have h0 : (T.canonicalLineBundle.cocycle p q x - g) * ((T.form p).1.1 ⟨x, hp⟩) v = 0 := by
        change (T.cocycle p q x - g) * _ = 0; linear_combination hv2 - hv1
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))

end CanonicalBundleBridge

/-! ### Section 4: Effective Cartier Divisor Identification with `mulNpowSectionAlgHom` -/

section EffectiveCartierMulNpow

variable {X : Scheme.{0}}

private lemma effectiveCartierTensorComplex_f_eq (I : X.IdealSheafData) (F : X.Modules) :
    (I.effectiveCartierTensorComplex F).f =
      eqToHom (I.effectiveCartierTensorComplex_X₁ F) ≫
        (F ◁ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules)) ≫ (ρ_ F).hom ≫
        eqToHom (I.effectiveCartierTensorComplex_X₂ F).symm := by
  have haux : ∀ (T S : ShortComplex X.Modules) (h : T = S),
      T.f = eqToHom (congrArg ShortComplex.X₁ h) ≫ S.f ≫
        eqToHom (congrArg ShortComplex.X₂ h).symm := by rintro T _ rfl; simp
  exact (haux _ _ (I.effectiveCartierTensorComplex_def F)).trans (by simp [Category.assoc]; rfl)

private lemma isIso_divisorDual_ev {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    IsIso ((β_ hI.divisorLineBundle.obj I.sheaf).hom ≫
      (I.sheaf ◁ eqToHom hI.divisorLineBundle_obj_eq_ihom) ≫
      (ihom.ev I.sheaf).app (𝟙_ X.Modules)) := by
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) I.sheaf :=
    hI.toInvertibleSheaf_obj ▸ hI.toInvertibleSheaf.property
  let M : _root_.SheafOfModules X.ringCatSheaf := I.sheaf
  have _ : IsIso ((ihom.ev M).app (_root_.SheafOfModules.unit X.ringCatSheaf)) :=
    _root_.SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := X.sheaf) M
  have _ : IsIso ((ihom.ev I.sheaf).app (𝟙_ X.Modules)) := ‹_›
  infer_instance

private lemma mulNpowSectionAlgHom_eq (L : InvertibleSheaf X) (m : ℕ)
    (s : Γ((L.npow m).obj, ⊤)) :
    mulNpowSectionAlgHom L m s =
      (λ_ L.obj).inv ≫
        (((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj) ⊗ₘ 𝟙 L.obj) ≫
        (InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv := by
  refine _root_.SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  let x' : Γ(L.obj, W) := x
  change (mulNpowSectionAlgHom L m s).app W x' = _
  rw [mulNpowSectionAlgHom_app, InvertibleSheaf.tmulSection_def]
  let F := Scheme.Modules.sectionsFunctor W
  have h1 : (λ_ (F.obj L.obj)).hom ≫ F.map (λ_ L.obj).inv =
      (Functor.LaxMonoidal.ε F ▷ F.obj L.obj) ≫ Functor.LaxMonoidal.μ F (𝟙_ X.Modules) L.obj := by
    rw [Functor.LaxMonoidal.left_unitality, Category.assoc, Category.assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  have hinv : F.map (λ_ L.obj).inv x' = Functor.LaxMonoidal.μ F (𝟙_ X.Modules) L.obj
      (Functor.LaxMonoidal.ε F (1 : Γ(X, W)) ⊗ₜ[Γ(X, W)] x') :=
    (congrArg (F.map (λ_ L.obj).inv) (one_smul (Γ(X, W)) x').symm).trans
      (ConcreteCategory.congr_hom h1 ((1 : Γ(X, W)) ⊗ₜ[Γ(X, W)] x'))
  symm
  change (InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv.app W
    (F.map (((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj) ⊗ₘ 𝟙 L.obj)
      (F.map (λ_ L.obj).inv x')) = _
  rw [hinv]
  refine congrArg ((InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv.app W) <|
    (ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F
      ((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj) (𝟙 L.obj))
      _).symm.trans <| congrArg (Functor.LaxMonoidal.μ F (L.npow m).obj L.obj) ?_
  have hε : Functor.LaxMonoidal.ε F (1 : Γ(X, W)) = (1 : Γ(X, W)) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; rfl
  have hs : F.map ((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj)
      (1 : Γ(X, W)) = (L.npow m).obj.presheaf.map W.leTop.op s :=
    (Scheme.Modules.unitHomEquivTop_symm_val_app (L.npow m).obj s W 1).trans
      (one_smul (X.ringCatSheaf.obj.obj (op W)) _)
  change F.map ((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj)
      (Functor.LaxMonoidal.ε F (1 : Γ(X, W))) ⊗ₜ F.map (𝟙 L.obj) x' = _
  rw [F.map_id, hε]; exact congrArg (· ⊗ₜ[Γ(X, W)] x') hs

/-- **Effective Cartier divisor to global-section multiplication**: if `D` is an effective Cartier
divisor on `X` with `[𝒪_X(-D)] = [L]⁻¹ ^ m` in `Pic(X)`, then there exist a regular global section
`s ∈ Γ(L^{⊗ m}, ⊤)` and `𝒪_X`-module isomorphisms identifying the effective Cartier inclusion
`(D.effectiveCartierTensorComplex (K ⊗ (L ⊗ 𝒪_X(D)))).f` with
`𝟙 K ⊗ₘ mulNpowSectionAlgHom L m s : K ⊗ L ⟶ K ⊗ L^{⊗ (m + 1)}`. -/
theorem exists_iso_effectiveCartierTensorComplex_mulNpowSectionAlgHom
    (K : X.Modules) (L : InvertibleSheaf X)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ)
    (hEq : LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m) :
    ∃ (s : Γ((L.npow m).obj, ⊤)) (_ : (L.npow m).IsRegularSection s)
      (e₁ : (D.effectiveCartierTensorComplex
        (K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).X₁ ≅ K ⊗ L.obj)
      (e₂ : (D.effectiveCartierTensorComplex
        (K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).X₂ ≅ K ⊗ (L.npow (m + 1)).obj),
      e₁.inv ≫ (D.effectiveCartierTensorComplex
          (K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f ≫ e₂.hom =
        𝟙 K ⊗ₘ mulNpowSectionAlgHom L m s := by
  let N : InvertibleSheaf X := hD.divisorLineBundle
  have hPic : LineBundleClass.mk N = LineBundleClass.mk (L.npow m) := by
    rw [hD.mk_divisorLineBundle, hEq, inv_pow, inv_inv, InvertibleSheaf.mk_npow]
  obtain ⟨eN⟩ := LineBundleClass.mk_eq_mk_iff.mp hPic
  let s : Γ((L.npow m).obj, ⊤) := eN.hom.app ⊤ hD.canonicalSection
  have hs_unit : (L.npow m).obj.unitHomEquivTop.symm s =
      N.obj.unitHomEquivTop.symm hD.canonicalSection ≫ eN.hom := by
    apply (L.npow m).obj.unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
  have hs_reg : (L.npow m).IsRegularSection s := by
    rw [InvertibleSheaf.isRegularSection_iff_mono_unitHomEquivTop_symm, hs_unit]
    have h1 : Mono (N.obj.unitHomEquivTop.symm hD.canonicalSection) :=
      (InvertibleSheaf.isRegularSection_iff_mono_unitHomEquivTop_symm N hD.canonicalSection).mp
        hD.isRegularSection_canonicalSection
    refine ⟨fun g₁ g₂ h ↦ h1.right_cancellation g₁ g₂ <|
      _root_.SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ ↦
        ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_⟩
    have hx := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.val.app (op W)) h) x
    have hi : ∀ y, eN.inv.val.app (op W) (eN.hom.val.app (op W) y) = y := fun y ↦
      ConcreteCategory.congr_hom (congrArg (fun f ↦ f.val.app (op W)) eN.hom_inv_id) y
    exact (hi _).symm.trans ((congrArg (eN.inv.val.app (op W)) hx).trans (hi _))
  let ev : N.obj ⊗ D.sheaf ⟶ 𝟙_ X.Modules := (β_ N.obj D.sheaf).hom ≫
    (D.sheaf ◁ eqToHom hD.divisorLineBundle_obj_eq_ihom) ≫ (ihom.ev D.sheaf).app (𝟙_ X.Modules)
  have _ : IsIso ev := isIso_divisorDual_ev hD
  let evIso : N.obj ⊗ D.sheaf ≅ 𝟙_ X.Modules := asIso ev
  let LN : X.Modules := (L.tensorProduct N).obj; let ιD : D.sheaf ⟶ 𝟙_ X.Modules := D.sheafι
  let eL₁ : LN ⊗ D.sheaf ≅ L.obj := whiskerRightIso (InvertibleSheaf.tensorProductObjIso L N)
    D.sheaf ≪≫ α_ L.obj N.obj D.sheaf ≪≫ whiskerLeftIso L.obj evIso ≪≫ ρ_ L.obj
  let eL₂ : LN ≅ (L.npow (m + 1)).obj := InvertibleSheaf.tensorProductObjIso L N ≪≫
    β_ L.obj N.obj ≪≫ whiskerRightIso eN L.obj ≪≫
      (InvertibleSheaf.tensorProductObjIso (L.npow m) L).symm
  have hL_comm : (LN ◁ ιD) ≫ (ρ_ LN).hom ≫ eL₂.hom = eL₁.hom ≫ mulNpowSectionAlgHom L m s := by
    let φ : 𝟙_ X.Modules ⟶ N.obj := N.obj.unitHomEquivTop.symm hD.canonicalSection
    let ψ : 𝟙_ X.Modules ⟶ (L.npow m).obj := (L.npow m).obj.unitHomEquivTop.symm s
    have hψ : ψ = φ ≫ eN.hom := hs_unit
    have hev_eq : (N.obj ◁ ιD) ≫ (ρ_ N.obj).hom = ev ≫ φ :=
      divisorDual_whiskerLeft_sheafι_eq_ev_comp_canonicalSection hD
    have hcore : (L.obj ◁ ((N.obj ◁ ιD) ≫ (ρ_ N.obj).hom)) ≫
        (β_ L.obj N.obj).hom ≫ (eN.hom ▷ L.obj) =
      (L.obj ◁ ev) ≫ (ρ_ L.obj).hom ≫ (λ_ L.obj).inv ≫ (ψ ⊗ₘ 𝟙 L.obj) := by
      rw [hev_eq, MonoidalCategory.whiskerLeft_comp_assoc,
        BraidedCategory.braiding_naturality_right_assoc, CategoryTheory.braiding_tensorUnit_right,
        ← MonoidalCategory.comp_whiskerRight, ← hψ, MonoidalCategory.tensorHom_id, Category.assoc]
    have hLHS : (LN ◁ ιD) ≫ (ρ_ LN).hom ≫ (InvertibleSheaf.tensorProductObjIso L N).hom =
        ((InvertibleSheaf.tensorProductObjIso L N).hom ▷ D.sheaf) ≫ (α_ L.obj N.obj D.sheaf).hom ≫
          (L.obj ◁ ((N.obj ◁ ιD) ≫ (ρ_ N.obj).hom)) := by
      rw [← MonoidalCategory.rightUnitor_naturality, MonoidalCategory.whisker_exchange_assoc,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.rightUnitor_tensor_hom,
        MonoidalCategory.associator_naturality_right_assoc]
    have hstep : (LN ◁ ιD) ≫ (ρ_ LN).hom ≫ (InvertibleSheaf.tensorProductObjIso L N).hom ≫
        (β_ L.obj N.obj).hom ≫ (eN.hom ▷ L.obj) =
        ((InvertibleSheaf.tensorProductObjIso L N).hom ▷ D.sheaf) ≫ (α_ L.obj N.obj D.sheaf).hom ≫
          (L.obj ◁ ev) ≫ (ρ_ L.obj).hom ≫ (λ_ L.obj).inv ≫ (ψ ⊗ₘ 𝟙 L.obj) := by
      rw [← Category.assoc (ρ_ LN).hom (InvertibleSheaf.tensorProductObjIso L N).hom,
        ← Category.assoc (LN ◁ ιD) ((ρ_ LN).hom ≫ _), hLHS]
      simp only [Category.assoc]
      rw [← Category.assoc (L.obj ◁ _) (β_ L.obj N.obj).hom, Category.assoc (L.obj ◁ _), hcore]
    rw [mulNpowSectionAlgHom_eq L m s]
    have hfin := congrArg (· ≫ (InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv) hstep
    simp only [Category.assoc] at hfin
    exact hfin
  have hF_eq : K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj = K ⊗ LN := by
    dsimp only [LN, N]; rw [hD.divisorLineBundle_def]
  let F : X.Modules := K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj
  let eF : F ≅ K ⊗ LN := eqToIso hF_eq
  let e₁ : (D.effectiveCartierTensorComplex F).X₁ ≅ K ⊗ L.obj :=
    eqToIso (D.effectiveCartierTensorComplex_X₁ F) ≪≫ whiskerRightIso eF D.sheaf ≪≫
      α_ K LN D.sheaf ≪≫ whiskerLeftIso K eL₁
  let e₂ : (D.effectiveCartierTensorComplex F).X₂ ≅ K ⊗ (L.npow (m + 1)).obj :=
    eqToIso (D.effectiveCartierTensorComplex_X₂ F) ≪≫ eF ≪≫ whiskerLeftIso K eL₂
  refine ⟨s, hs_reg, e₁, e₂, ?_⟩
  have hsq : (D.effectiveCartierTensorComplex F).f ≫ e₂.hom =
      e₁.hom ≫ (𝟙 K ⊗ₘ mulNpowSectionAlgHom L m s) := by
    rw [effectiveCartierTensorComplex_f_eq]
    dsimp only [e₁, e₂, eF, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hmid : (F ◁ ιD) ≫ (ρ_ F).hom ≫ eqToHom hF_eq ≫ (K ◁ eL₂.hom) =
        (eqToHom hF_eq ▷ D.sheaf) ≫ (α_ K LN D.sheaf).hom ≫ (K ◁ eL₁.hom) ≫
          (𝟙 K ⊗ₘ mulNpowSectionAlgHom L m s) := by
      have hex : (F ◁ ιD) ≫ (eqToHom hF_eq ▷ 𝟙_ X.Modules) =
          (eqToHom hF_eq ▷ D.sheaf) ≫ ((K ⊗ LN) ◁ ιD) :=
        MonoidalCategory.whisker_exchange (eqToHom hF_eq) ιD
      rw [← MonoidalCategory.rightUnitor_naturality_assoc, ← Category.assoc (F ◁ ιD), hex,
        Category.assoc, MonoidalCategory.rightUnitor_tensor_hom, Category.assoc,
        MonoidalCategory.associator_naturality_right_assoc]
      refine congrArg ((eqToHom hF_eq ▷ D.sheaf) ≫ (α_ K LN D.sheaf).hom ≫ ·) ?_
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hL_comm,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.id_tensorHom]
    exact congrArg (eqToHom (D.effectiveCartierTensorComplex_X₁ F) ≫ ·) hmid
  rw [hsq, Iso.inv_hom_id_assoc]

/-- Cohomology injectivity transfer: if `𝟙 K ⊗ₘ mulNpowSectionAlgHom L m s` is injective on
`H^q(X, -)` for every regular global section `s ∈ Γ(L^{⊗ m}, ⊤)`, then the effective Cartier
inclusion `(D.effectiveCartierTensorComplex (K ⊗ (L ⊗ 𝒪_X(D)))).f` is injective on `H^q(X, -)`
for every effective Cartier divisor `D` with `[𝒪_X(-D)] = [L]⁻¹ ^ m`. -/
theorem injective_cohomologyMap_effectiveCartierTensorComplex_of_mulNpowSectionAlgHom
    (K : X.Modules) (L : InvertibleSheaf X)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier) (m q : ℕ)
    (hEq : LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m)
    (hInj : ∀ (s : Γ((L.npow m).obj, ⊤)), (L.npow m).IsRegularSection s →
      Function.Injective (Scheme.Modules.cohomologyMap (𝟙 K ⊗ₘ mulNpowSectionAlgHom L m s) q)) :
    Function.Injective ((Scheme.Modules.cohomologyFunctor X q).map
      (D.effectiveCartierTensorComplex
        (K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f) := by
  obtain ⟨s, hs, e₁, e₂, hcomm⟩ :=
    exists_iso_effectiveCartierTensorComplex_mulNpowSectionAlgHom K L D hD m hEq
  let H := Scheme.Modules.cohomologyFunctor X q
  let f := (D.effectiveCartierTensorComplex
    (K ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f
  have hcomp : Function.Injective (H.map e₁.inv ≫ H.map f ≫ H.map e₂.hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm, Scheme.Modules.cohomologyFunctor_map]
    exact hInj s hs
  intro a b hab
  obtain ⟨a', rfl⟩ := (ConcreteCategory.bijective_of_isIso (H.map e₁.inv)).2 a
  obtain ⟨b', rfl⟩ := (ConcreteCategory.bijective_of_isIso (H.map e₁.inv)).2 b
  rw [hcomp (show (H.map e₁.inv ≫ H.map f ≫ H.map e₂.hom) a' =
    (H.map e₁.inv ≫ H.map f ≫ H.map e₂.hom) b' by
    simp only [ConcreteCategory.comp_apply]; exact congrArg (H.map e₂.hom) hab)]

private lemma additive_sheafGamma (M : Type) [TopologicalSpace M] :
    (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive :=
  Functor.additive_of_iso
    (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)
      isTerminalTop ≪≫
    sheafSectionsNatIsoEvaluation (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).symm

/-- **Dolbeault-to-algebraic canonical-twist injectivity**: on a compact Hausdorff smooth `ℂ`-scheme
`X` of relative dimension `d`, assuming GAGA bijectivity on `ω_{X/ℂ} ⊗ L` in degree `q`,
injectivity of multiplication by `sAn` on twisted `(d, q)` Dolbeault cohomology
`H^{d,q}(X^an, L^an) → H^{d,q}(X^an, (L^an)^{⊗(m+1)})` implies injectivity of
`𝟙 ω_{X/ℂ} ⊗ₘ mulNpowSectionAlgHom L m s` on `H^q(X, ω_{X/ℂ} ⊗ L)`
into `H^q(X, ω_{X/ℂ} ⊗ L^{⊗(m+1)})`. -/
theorem injective_cohomologyMap_canonical_mulNpowSectionAlgHom_of_dolbeault
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [CompactSpace (X.Analytification ℂ)]
    [T2Space (X.Analytification ℂ)] (L : InvertibleSheaf X) (m q : ℕ) (s : Γ((L.npow m).obj, ⊤)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    Function.Bijective (gagaComparison (smoothAnalytificationComparison X d)
      ((canonicalSheaf ℂ X).obj ⊗ L.obj) q) →
    Function.Injective ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
      (dolbeaultBundleComplexMap (HolomorphicLineBundleHom.mulNpowSectionHom
        (analytifyLineBundle (smoothAnalytificationComparison X d) L) m
        (analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s)) d)) →
    Function.Injective (Scheme.Modules.cohomologyMap
      (𝟙 (canonicalSheaf ℂ X).obj ⊗ₘ mulNpowSectionAlgHom L m s) q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  let _ := additive_sheafGamma (X.Analytification ℂ)
  intro hGaga hDolb
  let ι := smoothAnalytificationComparison X d
  let T := smoothAnalytificationCanonicalTrivialization X d
  let cK := compatibleTrivializationCanonical X d
  let cL := compatibleTrivialization ι L
  let cLm1 := compatibleTrivializationNpow ι L (m + 1)
  let φAn := HolomorphicLineBundleHom.mulNpowSectionHom (analytifyLineBundle ι L) m
    (analytifyGlobalSectionNpow ι L m s)
  have hDolb0 : Function.Injective (dolbeaultBundleCohomologyMap
      (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φAn) 0 q) := by
    have hnat := T.dolbeaultCohomologyIso_naturality φAn q
    intro a b hab
    exact (ConcreteCategory.bijective_of_isIso (T.dolbeaultCohomologyIso _ q).hom).1 <| hDolb <|
      (ConcreteCategory.congr_hom hnat a).symm.trans
        ((congrArg (T.dolbeaultCohomologyIso _ q).hom hab).trans
          (ConcreteCategory.congr_hom hnat b))
  exact CompatibleTrivialization.injective_cohomologyMap_of_dolbeault (cK.tensor cL)
    (cK.tensor cLm1) (𝟙 (canonicalSheaf ℂ X).obj ⊗ₘ mulNpowSectionAlgHom L m s)
    (HolomorphicLineBundleHom.tensorIdLeft T.canonicalLineBundle φAn)
    (matchesHom_tensorIdLeft ι cK cL cLm1 (mulNpowSectionAlgHom L m s) φAn
      (matchesHom_mulNpowSectionAlgHom ι L m s))
    q ((cK.tensor cL).bijective_cohomologyToDolbeault_of_gaga q hGaga).1 hDolb0

/-- **Dolbeault-to-effective-Cartier injectivity**: combines the canonical-bundle bridge and
effective Cartier divisor factorization to transfer `(d, q)` Dolbeault multiplication injectivity
directly to `H^q(X, (D.effectiveCartierTensorComplex (ω_{X/ℂ} ⊗ (L ⊗ 𝒪_X(D)))).f)`. -/
theorem injective_cohomologyMap_canonical_effectiveCartier_of_dolbeault
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [CompactSpace (X.Analytification ℂ)]
    [T2Space (X.Analytification ℂ)] (L : InvertibleSheaf X) (D : X.IdealSheafData)
    (hD : D.IsEffectiveCartier) (m q : ℕ)
    (hEq : LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    Function.Bijective (gagaComparison (smoothAnalytificationComparison X d)
      ((canonicalSheaf ℂ X).obj ⊗ L.obj) q) →
    (∀ (s : Γ((L.npow m).obj, ⊤)), (L.npow m).IsRegularSection s →
      Function.Injective ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
        (dolbeaultBundleComplexMap (HolomorphicLineBundleHom.mulNpowSectionHom
          (analytifyLineBundle (smoothAnalytificationComparison X d) L) m
          (analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s)) d))) →
    Function.Injective ((Scheme.Modules.cohomologyFunctor X q).map
      (D.effectiveCartierTensorComplex
        ((canonicalSheaf ℂ X).obj ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  intro hGaga hDolb
  exact injective_cohomologyMap_effectiveCartierTensorComplex_of_mulNpowSectionAlgHom
    (canonicalSheaf ℂ X).obj L D hD m q hEq fun s hs ↦
      injective_cohomologyMap_canonical_mulNpowSectionAlgHom_of_dolbeault X d L m q s hGaga
        (hDolb s hs)

end EffectiveCartierMulNpow
end AlgebraicGeometry.Kollar
end
