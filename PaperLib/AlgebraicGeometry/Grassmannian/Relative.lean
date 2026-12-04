/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic

import PaperLib.AlgebraicGeometry.Grassmannian.AffineChart
import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.ExtremeRank
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Relative Grassmannians of Quasi-Coherent Modules

Let `X` be a scheme, let `M` be a quasi-coherent `𝒪_X`-module, and let `k : ℕ`. Over every affine
open `U` of `X`, the Grassmannian scheme `Module.Grassmannian.scheme Γ(X, U) Γ(M, U) k` lies over
`Spec Γ(X, U) ≅ U`. For an inclusion `i : U ⟶ V` of affine opens `U ⊆ V` in
`X.AffineZariskiSite`, quasi-coherence identifies `Γ(M, U)` with the base change
`Γ(X, U) ⊗[Γ(X, V)] Γ(M, V)`, so `Module.Grassmannian.scheme` over `U` is the Cartesian base
change of `Module.Grassmannian.scheme` over `V`. Gluing these charts via
`AlgebraicGeometry.Scheme.Cover.RelativeGluingData` produces the **relative Grassmannian**
`M.grassmannian k ⟶ X` (`Gr_X(k, M)`).

All results are proved under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictionBaseChangeEquiv`,
  `AlgebraicGeometry.Scheme.Modules.restrictionGrassmannianHom`,
  `AlgebraicGeometry.Scheme.Modules.relativeGrassmannianFunctor`,
  `AlgebraicGeometry.Scheme.Modules.relativeGrassmannianToSpec`: gluing diagram of affine
  Grassmannian charts over `X.AffineZariskiSite`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianGluingData`,
  `AlgebraicGeometry.Scheme.Modules.grassmannian`,
  `AlgebraicGeometry.Scheme.Modules.grassmannianToBase`,
  `AlgebraicGeometry.Scheme.Modules.grassmannianCover`: glued relative Grassmannian scheme over
  `X`, its structure morphism, and its Cartesian affine-base open cover.
* `AlgebraicGeometry.Scheme.Modules.grassmannianIsoOfIsAffine`,
  `AlgebraicGeometry.Scheme.Modules.grassmannianSpecIso`,
  `AlgebraicGeometry.Scheme.Modules.grassmannianFiberIso`: canonical comparisons over affine
  schemes, affine spectra `Spec R`, and residue-field points `Spec (X.residueField x)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.equifibered_relativeGrassmannianToSpec`,
  `AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianCover`: Cartesian naturality of the
  gluing diagram and pullback identification of the affine-base chart cover.
* `AlgebraicGeometry.Scheme.Modules.grassmannianToBase_iff_forall_isAffineOpen`: Zariski-local
  descent at the target for morphism properties of `M.grassmannianToBase k`.
* `AlgebraicGeometry.Scheme.Modules.isIso_grassmannianToBase_zero`,
  `AlgebraicGeometry.Scheme.Modules.isEmpty_grassmannian_of_iSup_eq_top`,
  `AlgebraicGeometry.Scheme.Modules.isEmpty_grassmannian_of_affineOpenCover`,
  `AlgebraicGeometry.Scheme.Modules.isEmpty_grassmannian_of_forall_span_fin_lt`: rank-zero
  collapse and rank-bound emptiness criteria.
* `AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianFiber_of_mem`,
  `AlgebraicGeometry.Scheme.Modules.nonempty_grassmannianFiber_iff_le_finrank`: residue-field
  fiber pullback square and finite-type nonemptiness characterization.

## References

* A. Grothendieck, *Éléments de géométrie algébrique : I. Le langage des schémas*,
  Publ. Math. IHÉS **4** (1960), 5–228 (`doi:10.1007/bf02684778`).
* A. Grothendieck, *Éléments de géométrie algébrique : II. Étude globale élémentaire de quelques
  classes de morphismes*, Publ. Math. IHÉS **8** (1961), 5–222 (`doi:10.1007/bf02699291`).
* B. Fantechi, L. Göttsche, L. Illusie, S. Kleiman, N. Nitsure, and A. Vistoli,
  *Fundamental Algebraic Geometry: Grothendieck's FGA Explained*, AMS Mathematical Surveys and
  Monographs **123**, 2006 (`doi:10.1090/surv/123`).
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Vieweg+Teubner, 2010
  (`doi:10.1007/978-3-8348-9722-0`).
* R. Hartshorne, *Algebraic Geometry*, Springer, 1977 (`doi:10.1007/978-1-4757-3849-0`).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

open Scheme.AffineZariskiSite

universe u

noncomputable section

section Gluing

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (k : ℕ)

private lemma transitionIsBaseChange {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
      (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
    let : Module Γ(X, V.toOpens) Γ(M, U.toOpens) :=
      Module.compHom _ (algebraMap Γ(X, V.toOpens) Γ(X, U.toOpens))
    have : IsScalarTower Γ(X, V.toOpens) Γ(X, U.toOpens) Γ(M, U.toOpens) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange Γ(X, U.toOpens)
      (M.sectionsRestrictionLinearMap (toOpens_mono (leOfHom i)) (fun _ ↦ rfl)) := by
  let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  let : Module Γ(X, V.toOpens) Γ(M, U.toOpens) :=
    Module.compHom _ (algebraMap Γ(X, V.toOpens) Γ(X, U.toOpens))
  have : IsScalarTower Γ(X, V.toOpens) Γ(X, U.toOpens) Γ(M, U.toOpens) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  exact M.isBaseChange_sectionsRestrictionLinearMap V.2 U.2 (toOpens_mono (leOfHom i))
    (fun _ ↦ rfl)

/-- For an arrow `i : U ⟶ V` in `X.AffineZariskiSite`, quasi-coherence identifies
`Γ(X, U) ⊗[Γ(X, V)] Γ(M, V)` with `Γ(M, U)` as `Γ(X, U)`-modules. -/
def restrictionBaseChangeEquiv {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
      (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
    Γ(X, U.toOpens) ⊗[Γ(X, V.toOpens)] Γ(M, V.toOpens) ≃ₗ[Γ(X, U.toOpens)] Γ(M, U.toOpens) :=
  let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  let : Module Γ(X, V.toOpens) Γ(M, U.toOpens) :=
    Module.compHom _ (algebraMap Γ(X, V.toOpens) Γ(X, U.toOpens))
  have : IsScalarTower Γ(X, V.toOpens) Γ(X, U.toOpens) Γ(M, U.toOpens) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  (transitionIsBaseChange M i).equiv

/-- `restrictionBaseChangeEquiv` maps `a ⊗ₜ m` to `a • m|_U`. -/
theorem restrictionBaseChangeEquiv_tmul {U V : X.AffineZariskiSite} (i : U ⟶ V)
    (a : Γ(X, U.toOpens)) (m : Γ(M, V.toOpens)) :
    let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
      (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
    M.restrictionBaseChangeEquiv i (a ⊗ₜ[Γ(X, V.toOpens)] m) =
      a • M.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op m := by
  let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  let : Module Γ(X, V.toOpens) Γ(M, U.toOpens) :=
    Module.compHom _ (algebraMap Γ(X, V.toOpens) Γ(X, U.toOpens))
  have : IsScalarTower Γ(X, V.toOpens) Γ(X, U.toOpens) Γ(M, U.toOpens) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  exact ((transitionIsBaseChange M i).equiv_tmul a m).trans <| by
    rw [M.sectionsRestrictionLinearMap_apply]

/-- Restriction morphism of Grassmannian schemes along `i : U ⟶ V` in `X.AffineZariskiSite`. -/
@[expose]
def restrictionGrassmannianHom {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    Module.Grassmannian.scheme Γ(X, U.toOpens) Γ(M, U.toOpens) k ⟶
      Module.Grassmannian.scheme Γ(X, V.toOpens) Γ(M, V.toOpens) k :=
  let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  Module.Grassmannian.schemeCongrHom k (M.restrictionBaseChangeEquiv i).symm ≫
    Module.Grassmannian.baseChangeProj Γ(X, V.toOpens) Γ(X, U.toOpens) Γ(M, V.toOpens) k

private abbrev baseChangeLeftModule {R S N : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] : Module S (S ⊗[R] N) :=
  inferInstance

private lemma restrictionGrassmannianHom_id_aux
    {R : Type u} [CommRing R] {N : Type u} [AddCommGroup N] [Module R N]
    (alg : Algebra R R) (hAlg : alg = Algebra.id R)
    (e : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _
      (@TensorProduct R _ R N _ _ alg.toModule _) N _ _
      (@baseChangeLeftModule R R N _ _ alg _ _) _)
    (he : ∀ (r : R) (n : N),
      e (@TensorProduct.tmul R _ R N _ _ alg.toModule _ r n) = r • n) :
    let : Algebra R R := alg
    let : Module R (@TensorProduct R _ R N _ _ alg.toModule _) :=
      @baseChangeLeftModule R R N _ _ alg _ _
    Module.Grassmannian.schemeCongrHom k e.symm ≫
        Module.Grassmannian.baseChangeProj R R N k =
      𝟙 (Module.Grassmannian.scheme R N k) := by
  subst hAlg
  refine Module.Grassmannian.scheme_hom_ext fun x ↦ ?_
  let A := Module.Grassmannian.ChartAlgebra R x
  let x0 : Module.Grassmannian A (A ⊗[R] N) k :=
    (Module.Grassmannian.chartHomEquiv R x A (AlgHom.id R A)).1
  let : Module R (@TensorProduct R _ R N _ _ (Algebra.id R).toModule _) :=
    @baseChangeLeftModule R R N _ _ (Algebra.id R) _ _
  have h1 := Module.Grassmannian.toSchemeHom_schemeCongrHom (A := A) e.symm x0
  have h2 := Module.Grassmannian.toSchemeHom_baseChangeProj
    (R := R) (S := R) (M := N) (k := k) (B := A)
    (Module.Grassmannian.mapLinearEquiv e.symm x0)
  rw [Category.comp_id, ← Module.Grassmannian.toSchemeHom_chartHomEquiv_id x,
    ← Category.assoc]
  change (Module.Grassmannian.toSchemeHom x0 ≫ _) ≫ _ = Module.Grassmannian.toSchemeHom x0
  rw [h1, h2]
  refine congrArg Module.Grassmannian.toSchemeHom (Module.Grassmannian.ext ?_)
  rw [Module.Grassmannian.toSubmodule_baseChangePointEquiv,
    Module.Grassmannian.toSubmodule_mapLinearEquiv, ← Submodule.map_comp]
  set L1 := (e.symm.baseChange R A N
    (@TensorProduct R _ R N _ _ (Algebra.id R).toModule _)).toLinearMap
  set L2 := (AlgebraTensorModule.cancelBaseChange R R A A N).toLinearMap
  have hcomp : L2 ∘ₗ L1 = LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
    | tmul a m =>
      set y := e.symm m
      have hy : m = e y := (e.apply_symm_apply m).symm
      rw [hy]
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, TensorProduct.tmul_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
      | tmul r n =>
        have hL1 : L1 (a ⊗ₜ[R] e (@TensorProduct.tmul R _ R N _ _
            (Algebra.id R).toModule _ r n)) =
            a ⊗ₜ[R] (@TensorProduct.tmul R _ R N _ _ (Algebra.id R).toModule _ r n) := by
          simp only [L1, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
            LinearEquiv.symm_apply_apply]
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [hL1, he r n]
        change (r • a) ⊗ₜ[R] n = a ⊗ₜ[R] (r • n)
        rw [← TensorProduct.smul_tmul]
  rw [hcomp, Submodule.map_id]

/-- `restrictionGrassmannianHom` on the identity arrow is the identity morphism. -/
@[simp]
theorem restrictionGrassmannianHom_id (U : X.AffineZariskiSite) :
    M.restrictionGrassmannianHom k (𝟙 U) =
      𝟙 (Module.Grassmannian.scheme Γ(X, U.toOpens) Γ(M, U.toOpens) k) := by
  let alg : Algebra Γ(X, U.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom (𝟙 U)))).op).hom.toAlgebra
  have hAlg : alg = Algebra.id Γ(X, U.toOpens) := Algebra.algebra_ext alg _ fun r ↦ by
    change (X.presheaf.map (homOfLE (toOpens_mono (leOfHom (𝟙 U)))).op).hom r = r
    rw [show homOfLE (toOpens_mono (leOfHom (𝟙 U))) = 𝟙 U.toOpens from rfl, op_id,
      X.presheaf.map_id]
    rfl
  refine restrictionGrassmannianHom_id_aux k alg hAlg (M.restrictionBaseChangeEquiv (𝟙 U))
    fun r n ↦ ?_
  refine (restrictionBaseChangeEquiv_tmul M (𝟙 U) r n).trans ?_
  congr 1
  rw [show homOfLE (toOpens_mono (leOfHom (𝟙 U))) = 𝟙 U.toOpens from rfl, op_id,
    M.presheaf.map_id]
  rfl

private lemma restrictionGrassmannianHom_comp_aux
    {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    {N₁ N₂ N₃ : Type u} [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
    [Module R₁ N₁] [Module R₂ N₂] [Module R₃ N₃]
    (e₁₂ : (R₂ ⊗[R₁] N₁) ≃ₗ[R₂] N₂) (e₂₃ : (R₃ ⊗[R₂] N₂) ≃ₗ[R₃] N₃)
    (e₁₃ : (R₃ ⊗[R₁] N₁) ≃ₗ[R₃] N₃)
    (hcomp : ∀ n : N₁, e₁₃ (1 ⊗ₜ[R₁] n) = e₂₃ (1 ⊗ₜ[R₂] e₁₂ (1 ⊗ₜ[R₁] n))) :
    Module.Grassmannian.schemeCongrHom k e₁₃.symm ≫ Module.Grassmannian.baseChangeProj R₁ R₃ N₁ k =
      (Module.Grassmannian.schemeCongrHom k e₂₃.symm ≫
          Module.Grassmannian.baseChangeProj R₂ R₃ N₂ k) ≫
        (Module.Grassmannian.schemeCongrHom k e₁₂.symm ≫
          Module.Grassmannian.baseChangeProj R₁ R₂ N₁ k) := by
  refine Module.Grassmannian.scheme_hom_ext fun x ↦ ?_
  let A := Module.Grassmannian.ChartAlgebra R₃ x
  let alg₂A : Algebra R₂ A := Algebra.compHom A (algebraMap R₂ R₃)
  let alg₁A : Algebra R₁ A := Algebra.compHom A (algebraMap R₁ R₃)
  have : IsScalarTower R₂ R₃ A := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R₁ R₃ A := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R₁ R₂ A := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R₃ A (algebraMap R₁ R₃ r) =
      algebraMap R₃ A (algebraMap R₂ R₃ (algebraMap R₁ R₂ r))
    rw [IsScalarTower.algebraMap_apply R₁ R₂ R₃]
  set N0 := (Module.Grassmannian.chartHomEquiv R₃ x A (AlgHom.id R₃ A)).1
  have hN0 : Module.Grassmannian.chartι R₃ x = Module.Grassmannian.toSchemeHom N0 :=
    (Module.Grassmannian.toSchemeHom_chartHomEquiv_id x).symm
  rw [hN0, ← Category.assoc N0.toSchemeHom,
    Module.Grassmannian.toSchemeHom_schemeCongrHom,
    Module.Grassmannian.toSchemeHom_baseChangeProj,
    ← Category.assoc N0.toSchemeHom, ← Category.assoc N0.toSchemeHom,
    Module.Grassmannian.toSchemeHom_schemeCongrHom,
    Module.Grassmannian.toSchemeHom_baseChangeProj,
    ← Category.assoc,
    Module.Grassmannian.toSchemeHom_schemeCongrHom,
    Module.Grassmannian.toSchemeHom_baseChangeProj]
  refine congrArg Module.Grassmannian.toSchemeHom (Module.Grassmannian.ext ?_)
  simp only [Module.Grassmannian.toSubmodule_baseChangePointEquiv,
    Module.Grassmannian.toSubmodule_mapLinearEquiv, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
  | tmul a n₃ =>
    obtain ⟨t, rfl⟩ := e₁₃.surjective n₃
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, tmul_add] at ht₁ ht₂ ⊢; rw [ht₁, ht₂]
    | tmul r₃ n₁ =>
      have ht : r₃ ⊗ₜ[R₁] n₁ = r₃ • (1 ⊗ₜ[R₁] n₁) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [ht, e₁₃.map_smul, ← TensorProduct.smul_tmul]
      generalize r₃ • a = b
      have hL : e₁₃.symm (e₁₃ (1 ⊗ₜ[R₁] n₁)) = 1 ⊗ₜ[R₁] n₁ := e₁₃.symm_apply_apply _
      have hR23 : e₂₃.symm (e₂₃ (1 ⊗ₜ[R₂] e₁₂ (1 ⊗ₜ[R₁] n₁))) = 1 ⊗ₜ[R₂] e₁₂ (1 ⊗ₜ[R₁] n₁) :=
        e₂₃.symm_apply_apply _
      have hR12 : e₁₂.symm (e₁₂ (1 ⊗ₜ[R₁] n₁)) = 1 ⊗ₜ[R₁] n₁ := e₁₂.symm_apply_apply _
      calc (AlgebraTensorModule.cancelBaseChange R₁ R₃ A A N₁).toLinearMap
            ((e₁₃.symm.baseChange R₃ A N₃ (R₃ ⊗[R₁] N₁)).toLinearMap
              (b ⊗ₜ[R₃] e₁₃ (1 ⊗ₜ[R₁] n₁)))
          = b ⊗ₜ[R₁] n₁ := by
            simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul, hL,
              AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
        _ = (AlgebraTensorModule.cancelBaseChange R₁ R₂ A A N₁).toLinearMap
              ((e₁₂.symm.baseChange R₂ A N₂ (R₂ ⊗[R₁] N₁)).toLinearMap
                ((AlgebraTensorModule.cancelBaseChange R₂ R₃ A A N₂).toLinearMap
                  ((e₂₃.symm.baseChange R₃ A N₃ (R₃ ⊗[R₂] N₂)).toLinearMap
                    (b ⊗ₜ[R₃] e₂₃ (1 ⊗ₜ[R₂] e₁₂ (1 ⊗ₜ[R₁] n₁)))))) := by
            simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
              AlgebraTensorModule.cancelBaseChange_tmul, hR23, hR12, one_smul]
        _ = _ := by rw [← hcomp n₁]; rfl

/-- `restrictionGrassmannianHom` respects composition of inclusions in `X.AffineZariskiSite`. -/
theorem restrictionGrassmannianHom_comp {U V W : X.AffineZariskiSite} (i : U ⟶ V)
    (j : V ⟶ W) :
    M.restrictionGrassmannianHom k (i ≫ j) =
      M.restrictionGrassmannianHom k i ≫ M.restrictionGrassmannianHom k j := by
  let algUW : Algebra Γ(X, W.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom (i ≫ j)))).op).hom.toAlgebra
  let algUV : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  let algVW : Algebra Γ(X, W.toOpens) Γ(X, V.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom j))).op).hom.toAlgebra
  have hTower : IsScalarTower Γ(X, W.toOpens) Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (X.presheaf.map (homOfLE (toOpens_mono (leOfHom (i ≫ j)))).op).hom r =
        (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom
          ((X.presheaf.map (homOfLE (toOpens_mono (leOfHom j))).op).hom r)
      rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp, homOfLE_comp]
  refine restrictionGrassmannianHom_comp_aux k
    (M.restrictionBaseChangeEquiv j) (M.restrictionBaseChangeEquiv i)
    (M.restrictionBaseChangeEquiv (i ≫ j)) fun m ↦ ?_
  rw [restrictionBaseChangeEquiv_tmul, restrictionBaseChangeEquiv_tmul,
    restrictionBaseChangeEquiv_tmul, one_smul, one_smul, one_smul]
  change M.presheaf.map (homOfLE (toOpens_mono (leOfHom (i ≫ j)))).op m =
    M.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op
      (M.presheaf.map (homOfLE (toOpens_mono (leOfHom j))).op m)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- Restriction morphisms of Grassmannian schemes commute with the projections to `Spec Γ(X, -)`.
-/
@[reassoc (attr := simp)]
theorem restrictionGrassmannianHom_toSpec {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    M.restrictionGrassmannianHom k i ≫
        Module.Grassmannian.toSpec Γ(X, V.toOpens) Γ(M, V.toOpens) k =
      Module.Grassmannian.toSpec Γ(X, U.toOpens) Γ(M, U.toOpens) k ≫
        Spec.map (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op) := by
  let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  dsimp [restrictionGrassmannianHom]
  rw [Category.assoc, Module.Grassmannian.baseChangeProj_toSpec,
    Module.Grassmannian.schemeCongrHom_toSpec_assoc]
  rfl

/-- The functor sending each affine open `U` of `X` to the Grassmannian scheme
`Module.Grassmannian.scheme Γ(X, U) Γ(M, U) k`, with restriction morphisms over inclusions of
affine opens in `X.AffineZariskiSite` induced by quasi-coherence base change. -/
@[expose]
def relativeGrassmannianFunctor : X.AffineZariskiSite ⥤ Scheme.{u} where
  obj U := Module.Grassmannian.scheme Γ(X, U.toOpens) Γ(M, U.toOpens) k
  map i := M.restrictionGrassmannianHom k i
  map_id U := restrictionGrassmannianHom_id M k U
  map_comp i j := restrictionGrassmannianHom_comp M k i j

/-- Object value of `relativeGrassmannianFunctor`. -/
@[simp]
theorem relativeGrassmannianFunctor_obj (U : X.AffineZariskiSite) :
    (M.relativeGrassmannianFunctor k).obj U =
      Module.Grassmannian.scheme Γ(X, U.toOpens) Γ(M, U.toOpens) k :=
  (rfl)

/-- Morphism value of `relativeGrassmannianFunctor`. -/
@[simp]
theorem relativeGrassmannianFunctor_map {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (M.relativeGrassmannianFunctor k).map i = M.restrictionGrassmannianHom k i :=
  (rfl)

/-- The structure projections `Module.Grassmannian.scheme Γ(X, U) Γ(M, U) k ⟶ Spec Γ(X, U)`,
natural in `U : X.AffineZariskiSite`. -/
@[expose]
def relativeGrassmannianToSpec :
    M.relativeGrassmannianFunctor k ⟶
      toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec where
  app U := Module.Grassmannian.toSpec Γ(X, U.toOpens) Γ(M, U.toOpens) k
  naturality {_ _} i := M.restrictionGrassmannianHom_toSpec k i

/-- Component of `relativeGrassmannianToSpec` at `U`. -/
@[simp]
theorem relativeGrassmannianToSpec_app (U : X.AffineZariskiSite) :
    (M.relativeGrassmannianToSpec k).app U =
      Module.Grassmannian.toSpec Γ(X, U.toOpens) Γ(M, U.toOpens) k :=
  (rfl)

/-- Every naturality square of `relativeGrassmannianToSpec` is Cartesian. -/
theorem equifibered_relativeGrassmannianToSpec :
    (M.relativeGrassmannianToSpec k).Equifibered := by
  intro U V i
  let : Algebra Γ(X, V.toOpens) Γ(X, U.toOpens) :=
    (X.presheaf.map (homOfLE (toOpens_mono (leOfHom i))).op).hom.toAlgebra
  have hpb := Module.Grassmannian.isPullback_baseChangeProj
    Γ(X, V.toOpens) Γ(X, U.toOpens) Γ(M, V.toOpens) k
  exact hpb.of_iso (Module.Grassmannian.schemeCongr k (M.restrictionBaseChangeEquiv i).symm).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by dsimp [relativeGrassmannianFunctor, restrictionGrassmannianHom]
        rw [Category.comp_id, Module.Grassmannian.schemeCongr_inv, LinearEquiv.symm_symm,
          ← Category.assoc, ← Module.Grassmannian.schemeCongrHom_trans,
          LinearEquiv.self_trans_symm, Module.Grassmannian.schemeCongrHom_refl, Category.id_comp])
    (by dsimp [relativeGrassmannianToSpec, toOpensFunctor]
        rw [Category.comp_id, Module.Grassmannian.schemeCongr_inv, LinearEquiv.symm_symm]
        exact (Module.Grassmannian.schemeCongrHom_toSpec (M.restrictionBaseChangeEquiv i)).symm)
    (by dsimp [relativeGrassmannianToSpec, toOpensFunctor]; exact (Category.id_comp _).symm)
    (by dsimp [toOpensFunctor]
        simp only [Category.comp_id, Category.id_comp]
        rfl)

/-- The relative gluing datum for the relative Grassmannian of `M` of rank `k` over
`directedCover X`. -/
@[expose]
def grassmannianGluingData : (directedCover X).RelativeGluingData where
  functor := M.relativeGrassmannianFunctor k
  natTrans := M.relativeGrassmannianToSpec k ≫ (restrictIsoSpec X).inv
  equifibered :=
    (M.equifibered_relativeGrassmannianToSpec k).comp
      (NatTrans.Equifibered.of_isIso (restrictIsoSpec X).inv)

/-- Underlying functor of `grassmannianGluingData`. -/
@[simp]
theorem grassmannianGluingData_functor :
    (M.grassmannianGluingData k).functor = M.relativeGrassmannianFunctor k :=
  (rfl)

/-- Underlying natural transformation of `grassmannianGluingData`. -/
@[simp]
theorem grassmannianGluingData_natTrans :
    (M.grassmannianGluingData k).natTrans =
      M.relativeGrassmannianToSpec k ≫ (restrictIsoSpec X).inv :=
  (rfl)

instance isLocallyDirected_grassmannianGluingData :
    ((M.grassmannianGluingData k).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- The **relative Grassmannian** `Gr_X(k, M)` of a quasi-coherent `𝒪_X`-module `M`, glued from
the affine Grassmannians `Module.Grassmannian.scheme Γ(X, U) Γ(M, U) k` over the affine opens `U`
of `X`. -/
@[expose]
def grassmannian : Scheme.{u} :=
  (M.grassmannianGluingData k).glued

/-- Definitional formula for `grassmannian` as the glued scheme of `grassmannianGluingData`. -/
theorem grassmannian_def : M.grassmannian k = (M.grassmannianGluingData k).glued := (rfl)

/-- The structure morphism `Gr_X(k, M) ⟶ X` of the relative Grassmannian. -/
@[expose]
def grassmannianToBase : M.grassmannian k ⟶ X :=
  (M.grassmannianGluingData k).toBase

/-- Definitional formula for `grassmannianToBase` as the base morphism of `grassmannianGluingData`.
-/
theorem grassmannianToBase_def : M.grassmannianToBase k = (M.grassmannianGluingData k).toBase :=
  (rfl)

/-- The open cover of `M.grassmannian k` by `Module.Grassmannian.scheme Γ(X, U) Γ(M, U) k` over
`U : X.AffineZariskiSite`. -/
@[expose]
def grassmannianCover : (M.grassmannian k).OpenCover :=
  (M.grassmannianGluingData k).cover

/-- Definitional formula for `grassmannianCover` as the cover of `grassmannianGluingData`. -/
theorem grassmannianCover_def : M.grassmannianCover k = (M.grassmannianGluingData k).cover := (rfl)

instance isOpenImmersion_grassmannianCover_f (U : X.AffineZariskiSite) :
    IsOpenImmersion ((M.grassmannianCover k).f U) :=
  (M.grassmannianCover k).map_prop U

/-- The chart of `M.grassmannian k` over an affine open `U` is
`Module.Grassmannian.scheme Γ(X, U.toOpens) Γ(M, U.toOpens) k`. -/
@[simp]
theorem grassmannianCover_X (U : X.AffineZariskiSite) :
    (M.grassmannianCover k).X U =
      Module.Grassmannian.scheme Γ(X, U.toOpens) Γ(M, U.toOpens) k :=
  (rfl)

/-- Over an affine open `U`, `M.grassmannianToBase k` restricts to
`Module.Grassmannian.toSpec Γ(X, U.toOpens) Γ(M, U.toOpens) k ≫ U.2.fromSpec`. -/
@[reassoc (attr := simp)]
theorem grassmannianCover_f_grassmannianToBase (U : X.AffineZariskiSite) :
    (M.grassmannianCover k).f U ≫ M.grassmannianToBase k =
      Module.Grassmannian.toSpec Γ(X, U.toOpens) Γ(M, U.toOpens) k ≫ U.2.fromSpec :=
  ((M.grassmannianGluingData k).ι_toBase U).trans (Category.assoc _ _ _)

/-- The preimage of an affine open `U` under `M.grassmannianToBase k` is the image of the chart
over `U`. -/
@[simp]
theorem grassmannianToBase_preimage (U : X.AffineZariskiSite) :
    M.grassmannianToBase k ⁻¹ᵁ U.toOpens = ((M.grassmannianCover k).f U).opensRange := by
  have h := (M.grassmannianGluingData k).toBase_preimage_eq_opensRange_ι U
  simp only [Scheme.Opens.opensRange_ι] at h
  exact h

/-- Over an affine open `U` of `X`, the chart `Module.Grassmannian.scheme Γ(X, U) Γ(M, U) k` is
the base change of `M.grassmannianToBase k` along `U.toOpens.ι`. -/
theorem isPullback_grassmannianCover (U : X.AffineZariskiSite) :
    IsPullback (Module.Grassmannian.toSpec Γ(X, U.toOpens) Γ(M, U.toOpens) k ≫ U.2.isoSpec.inv)
      ((M.grassmannianCover k).f U) U.toOpens.ι (M.grassmannianToBase k) :=
  (M.grassmannianGluingData k).isPullback_natTrans_ι_toBase U

end Gluing

section Affine

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (k : ℕ)

/-- Over an affine base, the chart of `M.grassmannian k` over `⊤` is an isomorphism. -/
instance isIso_grassmannianCover_f_top [IsAffine X] :
    IsIso ((M.grassmannianCover k).f ⟨⊤, isAffineOpen_top X⟩) := by
  have : IsIso (Scheme.Opens.ι (⊤ : X.Opens)) :=
    inferInstanceAs (IsIso X.topIso.hom)
  exact (M.isPullback_grassmannianCover k ⟨⊤, isAffineOpen_top X⟩).isIso_snd_of_isIso

/-- Over an affine scheme `X`, the relative Grassmannian `M.grassmannian k` is canonically
isomorphic to `Module.Grassmannian.scheme Γ(X, ⊤) Γ(M, ⊤) k`. -/
@[expose]
def grassmannianIsoOfIsAffine [IsAffine X] :
    M.grassmannian k ≅ Module.Grassmannian.scheme Γ(X, ⊤) Γ(M, ⊤) k :=
  (asIso ((M.grassmannianCover k).f ⟨⊤, isAffineOpen_top X⟩)).symm

/-- The inverse of `grassmannianIsoOfIsAffine` is the chart open immersion over `⊤`. -/
@[simp]
theorem grassmannianIsoOfIsAffine_inv [IsAffine X] :
    (M.grassmannianIsoOfIsAffine k).inv = (M.grassmannianCover k).f ⟨⊤, isAffineOpen_top X⟩ :=
  (rfl)

/-- The inverse affine comparison respects the structure morphisms to `X`. -/
@[reassoc]
theorem grassmannianIsoOfIsAffine_inv_grassmannianToBase [IsAffine X] :
    (M.grassmannianIsoOfIsAffine k).inv ≫ M.grassmannianToBase k =
      Module.Grassmannian.toSpec Γ(X, ⊤) Γ(M, ⊤) k ≫ X.isoSpec.inv :=
  (M.grassmannianCover_f_grassmannianToBase k ⟨⊤, isAffineOpen_top X⟩).trans
    (congrArg (Module.Grassmannian.toSpec Γ(X, ⊤) Γ(M, ⊤) k ≫ ·)
      (IsAffineOpen.fromSpec_top (X := X)))

/-- Over an affine scheme `X`, `grassmannianIsoOfIsAffine` intertwines `M.grassmannianToBase k`
with `Module.Grassmannian.toSpec Γ(X, ⊤) Γ(M, ⊤) k ≫ X.isoSpec.inv`. -/
@[reassoc (attr := simp)]
theorem grassmannianIsoOfIsAffine_hom_toBase [IsAffine X] :
    (M.grassmannianIsoOfIsAffine k).hom ≫
        (Module.Grassmannian.toSpec Γ(X, ⊤) Γ(M, ⊤) k ≫ X.isoSpec.inv) =
      M.grassmannianToBase k :=
  ((M.grassmannianIsoOfIsAffine k).inv_comp_eq.mp
    (M.grassmannianIsoOfIsAffine_inv_grassmannianToBase k)).symm

private def specTopBaseChangeEquiv {R : CommRingCat.{u}} (N : (Spec R).Modules) :
    (Γ(Spec R, ⊤) ⊗[R] Γ(N, ⊤)) ≃ₗ[Γ(Spec R, ⊤)] Γ(N, ⊤) :=
  let hmap : algebraMap R Γ(Spec R, ⊤) = (Scheme.ΓSpecIso R).inv.hom := by
    rw [IsAffineOpen.algebraMap_Spec_obj]
    simp only [homOfLE_refl, op_id]
    rw [(Spec R).presheaf.map_id, Category.comp_id]
  let : IsLocalization (⊥ : Submonoid R) Γ(Spec R, ⊤) :=
    IsLocalization.of_le_isUnit_of_bijective
      (by simp only [Algebra.algebraMapSubmonoid, Submonoid.map_bot, bot_le])
      (hmap ▸ ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  let : IsLocalizedModule (⊥ : Submonoid R) (LinearMap.id : Γ(N, ⊤) →ₗ[R] Γ(N, ⊤)) :=
    isLocalizedModule_id (S := (⊥ : Submonoid R)) (M := Γ(N, ⊤)) Γ(Spec R, ⊤)
  (IsLocalizedModule.isBaseChange (⊥ : Submonoid R) Γ(Spec R, ⊤)
    (LinearMap.id : Γ(N, ⊤) →ₗ[R] Γ(N, ⊤))).equiv

omit k in
private lemma specMap_algebraMap_specTop {R : CommRingCat.{u}} :
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(Spec R, ⊤))) = (Spec R).isoSpec.inv := by
  rw [Scheme.isoSpec_Spec_inv]
  congr 1

private lemma isIso_baseChangeProj_specTop {R : CommRingCat.{u}} (N : (Spec R).Modules) :
    IsIso (Module.Grassmannian.baseChangeProj R Γ(Spec R, ⊤) Γ(N, ⊤) k) := by
  have hpb := Module.Grassmannian.isPullback_baseChangeProj R Γ(Spec R, ⊤) Γ(N, ⊤) k
  rw [specMap_algebraMap_specTop] at hpb
  exact hpb.isIso_fst_of_isIso

end Affine

section SpecAffine

variable {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent] (k : ℕ)

/-- Over an affine spectrum `Spec R`, the relative Grassmannian `N.grassmannian k` is canonically
isomorphic to `Module.Grassmannian.scheme R Γ(N, ⊤) k` over `Spec R`. -/
def grassmannianSpecIso :
    N.grassmannian k ≅ Module.Grassmannian.scheme R Γ(N, ⊤) k :=
  have : IsIso (Module.Grassmannian.baseChangeProj R Γ(Spec R, ⊤) Γ(N, ⊤) k) :=
    isIso_baseChangeProj_specTop k N
  N.grassmannianIsoOfIsAffine k ≪≫
    Module.Grassmannian.schemeCongr k (specTopBaseChangeEquiv N).symm ≪≫
    asIso (Module.Grassmannian.baseChangeProj R Γ(Spec R, ⊤) Γ(N, ⊤) k)

/-- Over `Spec R`, `grassmannianSpecIso` commutes with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem grassmannianSpecIso_hom_toSpec :
    (N.grassmannianSpecIso k).hom ≫ Module.Grassmannian.toSpec R Γ(N, ⊤) k =
      N.grassmannianToBase k := by
  have : IsIso (Module.Grassmannian.baseChangeProj R Γ(Spec R, ⊤) Γ(N, ⊤) k) :=
    isIso_baseChangeProj_specTop k N
  dsimp [grassmannianSpecIso]
  rw [Category.assoc, Category.assoc, Module.Grassmannian.baseChangeProj_toSpec,
    Module.Grassmannian.schemeCongr_hom, Module.Grassmannian.schemeCongrHom_toSpec_assoc,
    specMap_algebraMap_specTop, N.grassmannianIsoOfIsAffine_hom_toBase]

/-- Over `Spec R`, `(N.grassmannianSpecIso k).inv` commutes with `N.grassmannianToBase k`. -/
@[reassoc (attr := simp)]
theorem grassmannianSpecIso_inv_toBase :
    (N.grassmannianSpecIso k).inv ≫ N.grassmannianToBase k =
      Module.Grassmannian.toSpec R Γ(N, ⊤) k :=
  (N.grassmannianSpecIso k).inv_comp_eq.mpr (N.grassmannianSpecIso_hom_toSpec k).symm

end SpecAffine

section LocalAndExtreme

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (k : ℕ)

/-- A property of morphisms that is Zariski-local at the target holds for `M.grassmannianToBase k`
if and only if it holds for `Module.Grassmannian.toSpec Γ(X, U) Γ(M, U) k` over every affine open
`U` of `X`. -/
theorem grassmannianToBase_iff_forall_isAffineOpen (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] :
    P (M.grassmannianToBase k) ↔
      ∀ U : X.Opens, IsAffineOpen U → P (Module.Grassmannian.toSpec Γ(X, U) Γ(M, U) k) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X),
    Subtype.forall]
  refine forall₂_congr fun U hU ↦ ?_
  have h := M.isPullback_grassmannianCover k ⟨U, hU⟩
  have h' := isPullback_morphismRestrict (M.grassmannianToBase k) U
  rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
    h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso]

/-- In rank `k = 0`, the structure morphism `M.grassmannianToBase 0 : M.grassmannian 0 ⟶ X` is an
isomorphism for every scheme `X` and quasi-coherent `𝒪_X`-module `M`. -/
instance isIso_grassmannianToBase_zero : IsIso (M.grassmannianToBase 0) :=
  (M.grassmannianToBase_iff_forall_isAffineOpen 0 (MorphismProperty.isomorphisms Scheme)).mpr
    fun U _ ↦ Module.Grassmannian.isIso_toSpec_zero Γ(X, U) Γ(M, U)

variable {M k}

/-- If `X` is covered by affine opens `U i` on each of which `Γ(M, U i)` is spanned over
`Γ(X, U i)` by fewer than `k` elements, then `M.grassmannian k` is empty. -/
theorem isEmpty_grassmannian_of_iSup_eq_top {ι : Type*} (U : ι → X.AffineZariskiSite)
    (hcov : ⨆ i, (U i).toOpens = ⊤)
    (hspan : ∀ i, ∃ (n : ℕ) (_ : n < k) (m : Fin n → Γ(M, (U i).toOpens)),
      Submodule.span Γ(X, (U i).toOpens) (Set.range m) = ⊤) :
    IsEmpty (M.grassmannian k) := by
  refine ⟨fun z ↦ ?_⟩
  have hz : M.grassmannianToBase k z ∈ (⊤ : X.Opens) := trivial
  rw [← hcov, TopologicalSpace.Opens.mem_iSup] at hz
  obtain ⟨i, hi⟩ := hz
  have hz' : z ∈ ((M.grassmannianCover k).f (U i)).opensRange := by
    rw [← M.grassmannianToBase_preimage k (U i)]
    exact hi
  obtain ⟨y, _⟩ := hz'
  obtain ⟨n, hn, m, hm⟩ := hspan i
  exact (Module.Grassmannian.isEmpty_scheme_of_span_fin_lt m hm hn).false y

/-- If `X` is covered by an affine open cover `(𝒰 : X.OpenCover)` such that on each chart
`(𝒰.f i).opensRange` the module `Γ(M, (𝒰.f i).opensRange)` is spanned over
`Γ(X, (𝒰.f i).opensRange)` by fewer than `k` elements, then `M.grassmannian k` is empty. -/
theorem isEmpty_grassmannian_of_affineOpenCover (𝒰 : X.OpenCover) [∀ i, IsAffine (𝒰.X i)]
    (hspan : ∀ i, ∃ (n : ℕ) (_ : n < k) (m : Fin n → Γ(M, (𝒰.f i).opensRange)),
      Submodule.span Γ(X, (𝒰.f i).opensRange) (Set.range m) = ⊤) :
    IsEmpty (M.grassmannian k) :=
  isEmpty_grassmannian_of_iSup_eq_top
    (fun i ↦ ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange (𝒰.f i)⟩)
    𝒰.iSup_opensRange hspan

/-- If on every affine open `U` of `X`, `Γ(M, U)` is spanned over `Γ(X, U)` by fewer than `k`
elements, then `M.grassmannian k` is empty. -/
theorem isEmpty_grassmannian_of_forall_span_fin_lt
    (hspan : ∀ U : X.Opens, IsAffineOpen U → ∃ (n : ℕ) (_ : n < k) (m : Fin n → Γ(M, U)),
      Submodule.span Γ(X, U) (Set.range m) = ⊤) :
    IsEmpty (M.grassmannian k) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨U, y, _⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective _ z
  obtain ⟨n, hn, m, hm⟩ := hspan U.toOpens U.2
  exact (Module.Grassmannian.isEmpty_scheme_of_span_fin_lt m hm hn).false y

end LocalAndExtreme

section Fiber

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (k : ℕ)

private lemma specMap_evaluation_comp_fromSpec {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hxU : x ∈ U) :
    Spec.map (X.evaluation U x hxU) ≫ hU.fromSpec = X.fromSpecResidueField x := by
  rw [← X.germ_residue x hxU, Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk,
    hU.fromSpecStalk_eq_fromSpecStalk hxU]
  rfl

private def residueFieldBaseChangeEquiv {U : X.Opens} (hU : IsAffineOpen U) (y : U) :
    let : Algebra Γ(X, U) (X.residueField y) := (X.evaluation U y y.2).hom.toAlgebra
    (X.residueField y ⊗[Γ(X, U)] Γ(M, U)) ≃ₗ[X.residueField y]
      Γ((pullback (X.fromSpecResidueField y)).obj M, ⊤) :=
  let ι := X.fromSpecResidueField y
  let hpre : ι ⁻¹ᵁ U = ⊤ := Scheme.fromSpecResidueField_preimage_eq_top (y : X) y.2
  let : IsAffineOpen (ι ⁻¹ᵁ U) := hpre ▸ isAffineOpen_top _
  let : IsIso (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤) := homOfLE_isIso_of_eq _ hpre
  let : Algebra Γ(X, U) (X.residueField y) := (X.evaluation U y y.2).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(Spec (X.residueField y), ι ⁻¹ᵁ U) := (ι.app U).hom.toAlgebra
  let : Module Γ(X, U) Γ((pullback ι).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(X, U) (X.residueField y))
  have : IsScalarTower Γ(X, U) (X.residueField y) Γ((pullback ι).obj M, ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  -- Step 1: Identify `X.residueField y` with `Γ(Spec (X.residueField y), ι ⁻¹ᵁ U)` over `Γ(X, U)`.
  let eL : X.residueField y ≃ₗ[Γ(X, U)] Γ(Spec (X.residueField y), ι ⁻¹ᵁ U) :=
    LinearEquiv.ofBijective
      { toFun := (X.residueFieldSectionsIso (y : X) y.2).inv
        map_add' := map_add _
        map_smul' r c := by
          have h := (Iso.eq_comp_inv _).2
            (Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom (y : X) y.2)
          rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, map_mul]
          exact congrArg (· * _) (ConcreteCategory.congr_hom h r).symm }
      (ConcreteCategory.bijective_of_isIso (X.residueFieldSectionsIso (y : X) y.2).inv)
  -- Step 2: Lift pullback of global sections to a `κ(y)`-linear map from the base change.
  let f : Γ(M, U) →ₗ[Γ(X, U)] Γ((pullback ι).obj M, ⊤) :=
    { toFun := Scheme.Hom.pullbackSectionsLE ι M U ⊤ hpre.ge
      map_add' := map_add _
      map_smul' r m := by
        have hr : (ι.appLE U ⊤ hpre.ge).hom r =
            (Scheme.ΓSpecIso (X.residueField y)).inv (X.evaluation U y y.2 r) := by
          rw [Scheme.fromSpecResidueField_appLE (y : X) y.2, CommRingCat.comp_apply]
        rw [RingHom.id_apply, map_smulₛₗ, hr]
        have h1 : (Spec (X.residueField y)).presheaf.map
              (⊤ : (Spec (X.residueField y)).Opens).leTop.op
              ((Scheme.ΓSpecIso (X.residueField y)).inv (X.evaluation U y y.2 r)) =
            (Scheme.ΓSpecIso (X.residueField y)).inv (X.evaluation U y y.2 r) :=
          TopCat.Presheaf.map_apply_eq_self _ _ _
        rw [← h1, ← Scheme.Modules.smul_Spec_def]
        rfl }
  -- Step 3: Compare with `ι.pullbackSectionsEquiv` over `ι ⁻¹ᵁ U = ⊤` to conclude bijectivity.
  let eP : (Γ(Spec (X.residueField y), ι ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U)) ≃ₗ[Γ(Spec (X.residueField y),
      ι ⁻¹ᵁ U)] Γ((pullback ι).obj M, ι ⁻¹ᵁ U) :=
    ι.pullbackSectionsEquiv M hU ‹IsAffineOpen (ι ⁻¹ᵁ U)›
  have hbij : Function.Bijective (f.liftBaseChange (X.residueField y)) := by
    have hρ : Function.Bijective
        (((pullback ι).obj M).presheaf.map (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤).op) :=
      ConcreteCategory.bijective_of_isIso _
    refine (hρ.of_comp_iff' _).1 ?_
    have hcomp : (((pullback ι).obj M).presheaf.map (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤).op ∘
        ⇑(f.liftBaseChange (X.residueField y))) =
        ⇑eP ∘ ⇑(eL.rTensor Γ(M, U)) := by
      ext t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb =>
        simp only [Function.comp_apply, map_add] at ha hb ⊢
        rw [ha, hb]
      | tmul c m =>
        have h1 : ((pullback ι).obj M).presheaf.map (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤).op (f m) =
            ι.pullbackSections M U m := by
          rw [LinearMap.coe_mk, AddHom.coe_mk, Scheme.Hom.pullbackSectionsLE_apply,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp, TopCat.Presheaf.map_apply_eq_self]
        have h2 : eP (1 ⊗ₜ m) = ι.pullbackSections M U m :=
          ι.pullbackSectionsEquiv_one_tmul M hU ‹IsAffineOpen (ι ⁻¹ᵁ U)› m
        have heL : eL c = (Spec (X.residueField y)).presheaf.map (homOfLE le_top).op
            ((Scheme.ΓSpecIso (X.residueField y)).inv c) := by
          rw [LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Scheme.residueFieldSectionsIso_inv, CommRingCat.comp_apply]
        calc (((pullback ι).obj M).presheaf.map (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤).op ∘
              ⇑(f.liftBaseChange (X.residueField y))) (c ⊗ₜ m)
            = ((pullback ι).obj M).presheaf.map (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤).op (c • f m) := by
              rw [Function.comp_apply, LinearMap.liftBaseChange_tmul]
          _ = c • ((pullback ι).obj M).presheaf.map (homOfLE le_top : ι ⁻¹ᵁ U ⟶ ⊤).op (f m) :=
              Scheme.Modules.map_smul_Spec _ c _
          _ = c • ι.pullbackSections M U m := by rw [h1]
          _ = eL c • ι.pullbackSections M U m := by rw [heL]; rfl
          _ = eP (eL c • (1 ⊗ₜ m)) := by rw [← h2, eP.map_smul]
          _ = (⇑eP ∘ ⇑(eL.rTensor Γ(M, U))) (c ⊗ₜ m) := by
              rw [Function.comp_apply, LinearEquiv.rTensor_tmul,
                TensorProduct.tmul_eq_smul_one_tmul (eL c)]
    rw [hcomp]
    exact eP.bijective.comp (eL.rTensor Γ(M, U)).bijective
  LinearEquiv.ofBijective (f.liftBaseChange (X.residueField y)) hbij

/-- Over an affine open `U ∋ x`, the fiber `Module.Grassmannian.scheme (X.residueField x) ... k`
fits into a Cartesian pullback square with `M.grassmannianToBase k` and
`X.fromSpecResidueField x`. -/
theorem isPullback_grassmannianFiber_of_mem {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hxU : x ∈ U) :
    ∃ f : Module.Grassmannian.scheme (X.residueField x)
        Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k ⟶ M.grassmannian k,
      IsPullback f
        (Module.Grassmannian.toSpec (X.residueField x)
          Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k)
        (M.grassmannianToBase k) (X.fromSpecResidueField x) := by
  let : Algebra Γ(X, U) (X.residueField x) := (X.evaluation U x hxU).hom.toAlgebra
  -- Step 1: Identify the affine base-change pullback along `Γ(X, U) → κ(x)`.
  have hpb1 := Module.Grassmannian.isPullback_baseChangeProj
    Γ(X, U) (X.residueField x) Γ(M, U) k
  have hpb1' : IsPullback
      (Module.Grassmannian.schemeCongrHom k (residueFieldBaseChangeEquiv M hU ⟨x, hxU⟩).symm ≫
        Module.Grassmannian.baseChangeProj Γ(X, U) (X.residueField x) Γ(M, U) k)
      (Module.Grassmannian.toSpec (X.residueField x)
        Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k)
      (Module.Grassmannian.toSpec Γ(X, U) Γ(M, U) k ≫ hU.isoSpec.inv)
      (Spec.map (X.evaluation U x hxU) ≫ hU.isoSpec.inv) := by
    refine hpb1.of_iso
      (Module.Grassmannian.schemeCongr k (residueFieldBaseChangeEquiv M hU ⟨x, hxU⟩))
      (Iso.refl _) (Iso.refl _) hU.isoSpec.symm ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id, Module.Grassmannian.schemeCongr_hom, ← Category.assoc,
        ← Module.Grassmannian.schemeCongrHom_trans, LinearEquiv.self_trans_symm,
        Module.Grassmannian.schemeCongrHom_refl, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, Module.Grassmannian.schemeCongr_hom,
        Module.Grassmannian.schemeCongrHom_toSpec]
    · simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
    · simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]; rfl
  -- Step 2: Paste horizontally with the Cartesian chart pullback over `U ↪ X`.
  have hpb2 := M.isPullback_grassmannianCover k ⟨U, hU⟩
  have hpb := hpb1'.paste_horiz hpb2.flip
  have hbot : (Spec.map (X.evaluation U x hxU) ≫ hU.isoSpec.inv) ≫ U.ι =
      X.fromSpecResidueField x := by
    rw [Category.assoc, IsAffineOpen.isoSpec_inv_ι]
    exact specMap_evaluation_comp_fromSpec hU hxU
  rw [hbot] at hpb
  exact ⟨_, hpb⟩

/-- For every point `x : X`, the scheme fiber of `M.grassmannianToBase k` over `x` is isomorphic
over `Spec (X.residueField x)` to
`Module.Grassmannian.scheme (X.residueField x) Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k`.
-/
def grassmannianFiberIso (x : X) :
    Limits.pullback (M.grassmannianToBase k) (X.fromSpecResidueField x) ≅
      Module.Grassmannian.scheme (X.residueField x)
        Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k :=
  let hU := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  (M.isPullback_grassmannianFiber_of_mem k hU.choose_spec.1
    hU.choose_spec.2.1).choose_spec.isoPullback.symm

/-- `grassmannianFiberIso` commutes with the projections to `Spec (X.residueField x)`. -/
@[reassoc (attr := simp)]
theorem grassmannianFiberIso_hom_toSpec (x : X) :
    (M.grassmannianFiberIso k x).hom ≫
        Module.Grassmannian.toSpec (X.residueField x)
          Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k =
      Limits.pullback.snd (M.grassmannianToBase k) (X.fromSpecResidueField x) :=
  IsPullback.isoPullback_inv_snd _

/-- `(M.grassmannianFiberIso k x).inv` commutes with the projections to `Spec (X.residueField x)`.
-/
@[reassoc (attr := simp)]
theorem grassmannianFiberIso_inv_snd (x : X) :
    (M.grassmannianFiberIso k x).inv ≫
        Limits.pullback.snd (M.grassmannianToBase k) (X.fromSpecResidueField x) =
      Module.Grassmannian.toSpec (X.residueField x)
        Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k :=
  (M.grassmannianFiberIso k x).inv_comp_eq.mpr (M.grassmannianFiberIso_hom_toSpec k x).symm

/-- For a quasi-coherent module `M` of finite type on `X` and a point `x : X`, the fiber of
`M.grassmannianToBase k` over `x` is nonempty if and only if
`k ≤ Module.finrank (X.residueField x) Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤)`. -/
theorem nonempty_grassmannianFiber_iff_le_finrank [M.IsFiniteType] (x : X) :
    Nonempty (Limits.pullback (M.grassmannianToBase k) (X.fromSpecResidueField x) : Scheme.{u}) ↔
      k ≤ Module.finrank (X.residueField x)
        Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) := by
  have hfin : Module.Finite (X.residueField x)
      Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) :=
    Scheme.Modules.finite_moduleSpecΓ ((pullback (X.fromSpecResidueField x)).obj M)
  let b := Module.finBasis (X.residueField x)
    Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤)
  constructor
  · rintro ⟨z⟩
    by_contra! hlt
    exact (Module.Grassmannian.isEmpty_scheme_of_basis_lt b hlt).false
      ((M.grassmannianFiberIso k x).hom z)
  · intro hk
    have : IsIntegral (Module.Grassmannian.scheme (X.residueField x)
        Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k) :=
      Module.Grassmannian.isIntegral_scheme_of_basis b hk
    obtain ⟨w⟩ := (inferInstance : Nonempty (Module.Grassmannian.scheme (X.residueField x)
      Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) k))
    exact ⟨(M.grassmannianFiberIso k x).inv w⟩

end Fiber

end

end AlgebraicGeometry.Scheme.Modules
