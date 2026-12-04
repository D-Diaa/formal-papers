/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Flat.Basic
public import PaperLib.NumberTheory.GaloisDeformation.InertiaTrivExt1f
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.PresentationDefectBound
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.GaloisDeformation.SquareZero
public import PaperLib.NumberTheory.GaloisDeformation.UnipotLocalCompn

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimally Ramified and Fixed-Inertial-Type Local Framed Lifting Rings

At a finite place $v \nmid \ell$ of a number field, Taylor--Wiles--Thorne patching requires
minimally ramified local framed lifting rings $R_v^{\square,\min}$ (unramified, Steinberg/Iwahori,
and fixed tame inertial types $\tau$) to be formally smooth over $\mathcal{O}$ of relative
dimension $n^2$, with tangent spaces matching local unramified cohomology $H^1_{\mathrm{ur}}$
so every $v \in T_{\min}$ contributes zero net defect to the patching dimension balance.

## Main declarations

* **Unramified framed liftings**: `unramifiedFramedSubfunctor`, `unramifiedCocycleSubmodule`,
  `unramifiedFramedTangentEquiv`, `finrank_tangentSpace_unramifiedFramedSubfunctor`,
  `unramifiedFrobLiftEquiv`, `sqZero_lift_unramifiedRep`, `unramifiedCyclicCocycleEquiv`,
  `finrank_tangentSpace_unramifiedFramed_cyclic`, `finrank_unramifiedCyclicH1_eq_h0`,
  `polarizedUnramifiedFramedSubfunctor`, `mem_comap_polarizedUnramifiedFramedTangent_iff`.
* **Minimal tame cohomology & Steinberg rings**: `minimalTameCocycleSubmodule`,
  `finrank_minimalTameCocycleSubmodule`, `finrank_tameCocycleSubmodule`,
  `minimalTameCocycleSubmodule_eq_top_iff`, `steinbergFrobSubmodule`, `steinbergQToeplitzMat`,
  `finrank_steinberg_orbit_add_frob`, `SteinbergFrobRing`, `steinbergFrobRingAlgEquiv`,
  `steinbergFrobRing_flat_reduced_domain`, `finrank_minimalTameCocycle_steinbergAdjoint`.
* **Fixed tame inertial types**: `IsSeparatedInertialType`, `tameLeviSubalgebra`,
  `mem_tameLeviSubalgebra_iff_comm_diagonal`, `finrank_tameOrbit_add_levi`,
  `TameInertialFramedPair`, `IsTameInertialFramedPair`,
  `isTwistedLift_of_isTameInertialFramedPair`, `sqZero_lift_tameInertialFramedPair`.
* **Local-to-global patching balance**: `TFramedGlobalTangent`, `finrank_tFramedGlobalTangent`,
  `localFramedKrullDim`, `patchedDiamondKrullDim`, `localFramedKrullDim_split_crystalline_minimal`,
  `thorne_patching_dim_balance`, `nonMinimal_excess_breaks_patching_balance`.

## References

* L. Clozel, M. Harris, and R. Taylor, Publ. Math. IHÉS 108 (2008), 1–181, §2.4.
* R. Taylor, Publ. Math. IHÉS 108 (2008), 183–239, §3.
* J. Thorne, J. Inst. Math. Jussieu 11 (2012), 855–920, §§3–4.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation DualNumber TrivSqZeroExt
open Matrix (GeneralLinearGroup)
open GaloisDeformation PaperLib.GaloisDeformation
open NumberTheory.GaloisDeformation.UnipotLocalCompn
open NumberTheory.GaloisDeformation.InertiaTrivExt1f
open NumberTheory.GaloisDeformation.PresentationDefectBound
open scoped Matrix BigOperators PaperLib.GaloisDeformation
open scoped NumberTheory.GaloisDeformation.UnipotLocalCompn
open scoped NumberTheory.GaloisDeformation.InertiaTrivExt1f
open scoped NumberTheory.GaloisDeformation.PresentationDefectBound

universe uG uK uV uW

namespace PaperLib.GaloisDeformation.ThornePatching

/-! ### 1. Unramified Framed Lifting Subfunctors, Smoothness, and $H^1_{\mathrm{ur}}$ Match -/

section UnramifiedFramed

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

/-- Unramified framed lifting subfunctor cutting out framed liftings trivial on $I \le G$. -/
@[expose] def unramifiedFramedSubfunctor (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (_hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    Subfunctor (framedDeformationFunctor (Λ := Λ) ρ₀) where
  obj A := { ρ : FramedLift ρ₀ A | ∀ γ ∈ I, ρ.hom γ = 1 }
  map {A B} f ρ hρ γ hγ := by
    let ρA : FramedLift ρ₀ A := ρ
    have hρA : ∀ g ∈ I, ρA.hom g = 1 := hρ
    change (FramedLift.map f ρA).hom γ = 1
    rw [FramedLift.map_hom_apply, hρA γ hγ, map_one]

/-- `unramifiedFramedSubfunctor` is a strong deformation condition on
`framedDeformationFunctor ρ₀`, inheriting `(H_0)`–`(H_4)` and pullback preservation. -/
instance instIsStrongDeformationConditionUnramifiedFramedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    IsStrongDeformationCondition (unramifiedFramedSubfunctor (Λ := Λ) ρ₀ I hI) where
  nonempty_residue := ⟨residueFramedLift ρ₀, fun γ hγ ↦ by
    rw [residueFramedLift_hom_apply]; exact hI γ hγ⟩
  mem_pullback_of_surjective {A' A'' A} f g hg ρ h1 h2 γ hγ := by
    let ρP : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) := ρ
    apply (glPullbackMulEquiv n f g hg).injective
    rw [map_one]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have e1 : (FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) ρP).hom γ = 1 := h1 γ hγ
      rw [FramedLift.map_hom_apply] at e1
      exact (glPullbackMulEquiv_apply_fst f g hg (ρP.hom γ)).trans e1
    · have e2 : (FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) ρP).hom γ = 1 := h2 γ hγ
      rw [FramedLift.map_hom_apply] at e2
      exact (glPullbackMulEquiv_apply_snd f g hg (ρP.hom γ)).trans e2

/-- The $k$-submodule $Z^1_{\mathrm{ur}}(G, \mathrm{Ad}(\rho_0)) = \ker(\mathrm{res}_I)$ of
unramified adjoint $1$-cocycles vanishing on $I \le G$. -/
@[expose] def unramifiedCocycleSubmodule (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G) :
    Submodule k (NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :=
  LinearMap.ker (restrictAdjointCocycleLinearMap ρ₀ I.subtype)

/-- A $1$-cocycle lies in `unramifiedCocycleSubmodule ρ₀ I` iff it vanishes on `I`. -/
theorem mem_unramifiedCocycleSubmodule_iff (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G)
    {z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)} :
    z ∈ unramifiedCocycleSubmodule ρ₀ I ↔ ∀ γ ∈ I, z.1 γ = 0 := by
  rw [unramifiedCocycleSubmodule, LinearMap.mem_ker]
  refine ⟨fun hz γ hγ ↦ AdjointModule.ext ?_, fun h ↦ Subtype.ext <| funext fun γ ↦ ?_⟩
  · have h0 := congrArg (fun c : NumberTheory.oneCocycleSubmodule k I _ ↦
      (c.1 ⟨γ, hγ⟩).toMatrix) hz
    simpa only [toMatrix_restrictAdjointCocycleLinearMap_apply, Submonoid.coe_subtype,
      Submodule.coe_zero, Pi.zero_apply, AdjointModule.toMatrix_zero] using h0
  · apply AdjointModule.ext
    rw [toMatrix_restrictAdjointCocycleLinearMap_apply, Submonoid.coe_subtype, h γ.1 γ.2]; rfl

/-- Under `framedTangentCohomologyLinearEquiv`, the tangent space of `unramifiedFramedSubfunctor`
pulls back precisely to `unramifiedCocycleSubmodule ρ₀ I`. -/
theorem comap_deformationTangentSubmodule_unramifiedFramedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    (deformationTangentSubmodule (unramifiedFramedSubfunctor (Λ := Λ) ρ₀ I hI)).comap
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      unramifiedCocycleSubmodule ρ₀ I := by
  ext z
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_deformationTangentSubmodule_iff,
    mem_unramifiedCocycleSubmodule_iff]
  change (∀ γ ∈ I,
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom γ = 1) ↔ _
  refine forall₂_congr fun γ hγ ↦ ?_
  have hhom : ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom γ :
      GeneralLinearGroup n k[ε]) = GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix := by
    rw [framedTangentCohomologyLinearEquiv_apply_hom,
      GeneralLinearGroup.infinitesimalLiftOfCocycle_apply, hI γ hγ, map_one, mul_one]
  have heq : (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom γ = 1 ↔
      GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix = (1 : GeneralLinearGroup n k[ε]) :=
    Iff.of_eq (congrArg (· = (1 : GeneralLinearGroup n k[ε])) hhom)
  rw [heq, ← GeneralLinearGroup.oneAddEps_zero, GeneralLinearGroup.oneAddEps_injective.eq_iff,
    ← AdjointModule.toMatrix_zero (ρ₀ := ρ₀), AdjointModule.ext_iff]

private noncomputable def subfunctorComapEquiv {F : ArtinLocalAlg Λ k ⥤ Type _}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    (D : Subfunctor F) [IsDeformationCondition D] {W : Type*} [AddCommGroup W] [Module k W]
    (e : W ≃ₗ[k] TangentSpace F) {L : Submodule k W}
    (h : (deformationTangentSubmodule D).comap e.toLinearMap = L) :
    TangentSpace D.toFunctor ≃ₗ[k] L :=
  (subfunctorTangentLinearEquiv D).trans
    { toFun := fun v ↦ ⟨e.symm v.1, (SetLike.ext_iff.mp h _).mp <| by
        rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        exact v.2⟩
      invFun := fun z ↦ ⟨e z.1, (SetLike.ext_iff.mp h z.1).mpr z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
      right_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1) }

/-- Canonical $k$-linear isomorphism identifying the intrinsic tangent space of
`unramifiedFramedSubfunctor` with `unramifiedCocycleSubmodule ρ₀ I`. -/
noncomputable def unramifiedFramedTangentEquiv (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    TangentSpace (unramifiedFramedSubfunctor (Λ := Λ) ρ₀ I hI).toFunctor ≃ₗ[k]
      unramifiedCocycleSubmodule ρ₀ I :=
  subfunctorComapEquiv (unramifiedFramedSubfunctor (Λ := Λ) ρ₀ I hI)
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀)
    (comap_deformationTangentSubmodule_unramifiedFramedSubfunctor (Λ := Λ) ρ₀ I hI)

private def adjMatrixEquiv (ρ₀ : G →* GeneralLinearGroup n k) :
    AdjointModule ρ₀ ≃ₗ[k] Matrix n n k :=
  { toFun := AdjointModule.toMatrix, invFun := AdjointModule.ofMatrix,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Exact framed-to-unframed unramified tangent dimension balance:
$\dim_k Z^1_{\mathrm{ur}} + \dim_k H^0 = |n|^2 + \dim_k H^1_{\mathrm{ur}}$. -/
theorem finrank_unramifiedCocycleSubmodule_add_h0 (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1)
    [FiniteDimensional k (unramifiedCocycleSubmodule ρ₀ I)] :
    Module.finrank k (unramifiedCocycleSubmodule ρ₀ I) +
        Module.finrank k (NumberTheory.fixedPointsSubmodule k G (AdjointModule ρ₀)) =
      Fintype.card n ^ 2 +
        Module.finrank k (LinearMap.ker (restrictAdjointH1LinearMap ρ₀ I.subtype)) := by
  have : FiniteDimensional k (AdjointModule ρ₀) :=
    Module.Finite.equiv (adjMatrixEquiv ρ₀).symm
  have hadj : Module.finrank k (AdjointModule ρ₀) = Fintype.card n ^ 2 := by
    rw [(adjMatrixEquiv ρ₀).finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  let d0 : AdjointModule ρ₀ →ₗ[k] unramifiedCocycleSubmodule ρ₀ I :=
    (NumberTheory.coboundaryToOneCocycleLinearMap k G (AdjointModule ρ₀)).codRestrict _ fun X ↦
      (mem_unramifiedCocycleSubmodule_iff ρ₀ I).mpr fun γ hγ ↦ by
        rw [NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply]; apply AdjointModule.ext
        rw [AdjointModule.toMatrix_sub, AdjointModule.smul_toMatrix, hI γ hγ, inv_one,
          Units.val_one, Matrix.one_mul, Matrix.mul_one, sub_self, AdjointModule.toMatrix_zero]
  let proj : unramifiedCocycleSubmodule ρ₀ I →ₗ[k]
      LinearMap.ker (restrictAdjointH1LinearMap ρ₀ I.subtype) :=
    { toFun := fun z ↦ ⟨NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z.1,
        (firstCohomologyLinearMk_mem_ker_restrictAdjointH1LinearMap_iff ρ₀ I hI).mpr
          ((mem_unramifiedCocycleSubmodule_iff ρ₀ I).mp z.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hker0 : LinearMap.ker d0 = NumberTheory.fixedPointsSubmodule k G (AdjointModule ρ₀) := by
    ext X; rw [LinearMap.mem_ker,
      ← NumberTheory.ker_coboundaryToOneCocycleLinearMap k G (AdjointModule ρ₀),
      LinearMap.mem_ker, Subtype.ext_iff]; rfl
  have hker1 : LinearMap.ker proj = LinearMap.range d0 := by
    ext z; rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, LinearMap.mem_range]
    change NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z.1 = 0 ↔ _
    rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
      NumberTheory.mem_oneCoboundarySubmodule_iff]
    refine ⟨fun ⟨X, hX⟩ ↦ ⟨X, Subtype.ext (Subtype.ext ?_)⟩,
      fun ⟨X, hX⟩ ↦ ⟨X, ?_⟩⟩
    · change (NumberTheory.coboundaryToOneCocycleLinearMap k G _ X : G → _) = z.1.1
      rw [NumberTheory.coe_coboundaryToOneCocycleLinearMap_apply]; exact hX
    · have h := congrArg (fun u : unramifiedCocycleSubmodule ρ₀ I ↦ (u.1.1 : G → _)) hX
      change (NumberTheory.coboundaryToOneCocycleLinearMap k G _ X : G → _) = z.1.1 at h
      rwa [NumberTheory.coe_coboundaryToOneCocycleLinearMap_apply] at h
  have hsurj : Function.Surjective proj := fun ⟨ξ, hξ⟩ ↦ by
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
      (R := k) (G := G) (M := AdjointModule ρ₀) ξ
    have hz := (firstCohomologyLinearMk_mem_ker_restrictAdjointH1LinearMap_iff ρ₀ I hI).mp hξ
    exact ⟨⟨z, (mem_unramifiedCocycleSubmodule_iff ρ₀ I).mpr hz⟩, rfl⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d0
  have hrn2 := LinearMap.finrank_range_add_finrank_ker proj
  rw [hker0, hadj] at hrn1; rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker1] at hrn2; omega

/-- Intrinsic tangent-space balance between `unramifiedFramedSubfunctor` and
`SelmerCondition.unramifiedSubfunctor`. -/
theorem finrank_tangentSpace_unramifiedFramedSubfunctor (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1)
    [FiniteDimensional k (unramifiedCocycleSubmodule ρ₀ I)] :
    Module.finrank k (TangentSpace (unramifiedFramedSubfunctor (Λ := Λ) ρ₀ I hI).toFunctor) +
        Module.finrank k (NumberTheory.fixedPointsSubmodule k G (AdjointModule ρ₀)) =
      Fintype.card n ^ 2 +
        Module.finrank k (TangentSpace (unramifiedSubfunctor (Λ := Λ) ρ₀ I hI).toFunctor) := by
  let hdef := subfunctorComapEquiv (unramifiedSubfunctor (Λ := Λ) ρ₀ I hI)
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀)
    (comap_deformationTangentSubmodule_unramifiedSubfunctor (Λ := Λ) ρ₀ I hI)
  rw [(unramifiedFramedTangentEquiv (Λ := Λ) ρ₀ I hI).finrank_eq, hdef.finrank_eq]
  exact finrank_unramifiedCocycleSubmodule_add_h0 ρ₀ I hI

end UnramifiedFramed

section CyclicUnramified

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {n : Type*} [DecidableEq n] [Fintype n]

/-- Group homomorphism `Multiplicative ℤ →* H` generated by `g : H`. -/
@[expose] def frobHomOfElem {H : Type*} [Group H] (g : H) : Multiplicative ℤ →* H where
  toFun m := g ^ (Multiplicative.toAdd m)
  map_one' := zpow_zero g
  map_mul' a b := zpow_add g (Multiplicative.toAdd a) (Multiplicative.toAdd b)

/-- Evaluating `frobHomOfElem g` at `Multiplicative.ofAdd 1` yields `g`. -/
@[simp] theorem frobHomOfElem_ofAdd_one {H : Type*} [Group H] (g : H) :
    frobHomOfElem g (Multiplicative.ofAdd (1 : ℤ)) = g := zpow_one g

/-- Any homomorphism `φ : Multiplicative ℤ →* H` is determined by its value at `ofAdd 1`. -/
theorem eq_frobHomOfElem {H : Type*} [Group H] (φ : Multiplicative ℤ →* H) :
    φ = frobHomOfElem (φ (Multiplicative.ofAdd (1 : ℤ))) :=
  MonoidHom.ext fun m ↦ by
    have hm : m = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd m) := by
      change m = Multiplicative.ofAdd (Multiplicative.toAdd m • (1 : ℤ)); simp
    conv_lhs => rw [hm]
    rw [map_zpow]; rfl

/-- Given a base lift `Φ₀ : GL_n(A)` of `ρ₀(Frob)`, cyclic unramified framed liftings to `A`
biject with `n × n` matrices over `maximalIdeal A` ($R_v^{\square,\mathrm{ur}} \cong
\Lambda[\![X_{ij}]\!]$). -/
noncomputable def unramifiedFrobLiftEquiv
    (ρ₀ : Multiplicative ℤ →* GeneralLinearGroup n k) (A : ArtinLocalAlg Λ k)
    (Φ₀ : GeneralLinearGroup n A.obj.left)
    (hΦ₀ : GeneralLinearGroup.map A.augmentation.toRingHom Φ₀ =
      ρ₀ (Multiplicative.ofAdd (1 : ℤ))) :
    FramedLift ρ₀ A ≃ (n × n → maximalIdeal A.obj.left) where
  toFun ρ p :=
    ⟨(ρ.hom (Multiplicative.ofAdd (1 : ℤ)) * Φ₀⁻¹).val p.1 p.2 -
      (1 : Matrix n n A.obj.left) p.1 p.2,
      (mem_kerAugmentationGL_iff.mp (by
        rw [mem_kerAugmentationGL_iff_map, map_mul, map_inv, ρ.augmentation_map, hΦ₀,
          mul_inv_cancel])) p.1 p.2⟩
  invFun X :=
    let u := oneAddMaximal A (fun i j ↦ (X (i, j)).1) fun i j ↦ (X (i, j)).2
    { hom := frobHomOfElem (u.1 * Φ₀)
      augmentation_map m := by
        have hcomp : (GeneralLinearGroup.map A.augmentation.toRingHom).comp
            (frobHomOfElem (u.1 * Φ₀)) = ρ₀ := by
          rw [eq_frobHomOfElem ((GeneralLinearGroup.map A.augmentation.toRingHom).comp _),
            eq_frobHomOfElem ρ₀, MonoidHom.comp_apply, frobHomOfElem_ofAdd_one, map_mul,
            mem_kerAugmentationGL_iff_map.mp u.2, one_mul, hΦ₀]
        exact DFunLike.congr_fun hcomp m }
  left_inv ρ := by
    refine FramedLift.ext ?_
    rw [eq_frobHomOfElem ρ.hom]; change frobHomOfElem _ = frobHomOfElem _; congr 1; apply Units.ext
    let g := ρ.hom (Multiplicative.ofAdd (1 : ℤ)) * Φ₀⁻¹
    let M : Matrix n n A.obj.left := fun i j ↦ g.val i j - (1 : Matrix n n A.obj.left) i j
    have hM : ∀ i j, M i j ∈ maximalIdeal A.obj.left := fun i j ↦
      (mem_kerAugmentationGL_iff.mp (by
        rw [mem_kerAugmentationGL_iff_map, map_mul, map_inv, ρ.augmentation_map, hΦ₀,
          mul_inv_cancel])) i j
    change ((oneAddMaximal A M hM).1 * Φ₀).val = (ρ.hom (Multiplicative.ofAdd (1 : ℤ))).val
    rw [Units.val_mul, val_coe_oneAddMaximal, show (1 : Matrix n n A.obj.left) + M = g.val from
      Matrix.ext fun i j ↦ by rw [Matrix.add_apply]; exact add_sub_cancel _ _]
    simp only [g, Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  right_inv X := funext fun ⟨i, j⟩ ↦ Subtype.ext <| by
    let M : Matrix n n A.obj.left := fun a b ↦ (X (a, b)).1
    let u := oneAddMaximal A M fun a b ↦ (X (a, b)).2
    change (frobHomOfElem (u.1 * Φ₀) (Multiplicative.ofAdd (1 : ℤ)) * Φ₀⁻¹).val i j -
      (1 : Matrix n n A.obj.left) i j = (X (i, j)).1
    rw [frobHomOfElem_ofAdd_one, mul_inv_cancel_right]
    change (u : GeneralLinearGroup n A.obj.left) i j - (1 : Matrix n n A.obj.left) i j = _
    rw [oneAddMaximal_apply]; exact add_sub_cancel_left _ _

/-- Formal smoothness of cyclic unramified representations along every square-zero extension. -/
theorem sqZero_lift_unramifiedRep {A' A : Type*} [CommRing A'] [CommRing A]
    {π : A' →+* A} (hπ : IsSquareZeroExtension π)
    (ρ : Multiplicative ℤ →* GeneralLinearGroup n A) :
    ∃ ρ' : Multiplicative ℤ →* GeneralLinearGroup n A',
      (GeneralLinearGroup.map π).comp ρ' = ρ := by
  obtain ⟨Φ', hΦ'⟩ :=
    gl_map_surjective_of_isSquareZeroExtension hπ (ρ (Multiplicative.ofAdd (1 : ℤ)))
  refine ⟨frobHomOfElem Φ', ?_⟩
  rw [eq_frobHomOfElem ((GeneralLinearGroup.map π).comp (frobHomOfElem Φ')),
    eq_frobHomOfElem ρ, MonoidHom.comp_apply, frobHomOfElem_ofAdd_one, hΦ']

private def cyclicDualLiftOfMatrix (ρ₀ : Multiplicative ℤ →* GeneralLinearGroup n k)
    (X : Matrix n n k) : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers k k) where
  hom := frobHomOfElem (GeneralLinearGroup.oneAddEps X *
    GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k : k →+* k[ε])
      (ρ₀ (Multiplicative.ofAdd (1 : ℤ))))
  augmentation_map m := by
    let u : GeneralLinearGroup n k[ε] := GeneralLinearGroup.oneAddEps X *
      GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k : k →+* k[ε])
        (ρ₀ (Multiplicative.ofAdd (1 : ℤ)))
    have haug : ((ArtinLocalAlg.dualNumbers k k).augmentation.toRingHom : k[ε] →+* k) =
        (TrivSqZeroExt.fstHom k k k).toRingHom :=
      congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_dualNumbers (Λ := k) (k := k))
    have hcomp :
        (GeneralLinearGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k)).comp
          (frobHomOfElem u) = ρ₀ := by
      rw [eq_frobHomOfElem ((GeneralLinearGroup.map _).comp _), eq_frobHomOfElem ρ₀,
        MonoidHom.comp_apply, frobHomOfElem_ofAdd_one]
      simp only [u, map_mul, GeneralLinearGroup.map_fstHom_oneAddEps, one_mul,
        GeneralLinearGroup.map_fstHom_map_inlHom]
    change GeneralLinearGroup.map (ArtinLocalAlg.dualNumbers k k).augmentation.toRingHom
      (frobHomOfElem u m) = ρ₀ m
    rw [haug]; exact DFunLike.congr_fun hcomp m

/-- Canonical $k$-linear isomorphism $Z^1(\mathbb{Z}, \mathrm{Ad}(\rho_0)) \simeq_k M_n(k)$
evaluating a cyclic Frobenius $1$-cocycle at $\mathrm{Frob}_v$. -/
noncomputable def unramifiedCyclicCocycleEquiv
    (ρ₀ : Multiplicative ℤ →* GeneralLinearGroup n k) :
    NumberTheory.oneCocycleSubmodule k (Multiplicative ℤ) (AdjointModule ρ₀) ≃ₗ[k]
      Matrix n n k where
  toFun z := (z.1 (Multiplicative.ofAdd (1 : ℤ))).toMatrix
  invFun X :=
    (framedTangentCohomologyLinearEquiv (Λ := k) ρ₀).symm ⟨cyclicDualLiftOfMatrix ρ₀ X⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    apply (framedTangentCohomologyLinearEquiv (Λ := k) ρ₀).injective
    rw [LinearEquiv.apply_symm_apply]; apply TangentSpace.ext; apply FramedLift.ext
    rw [eq_frobHomOfElem ((framedTangentCohomologyLinearEquiv (Λ := k) ρ₀ z).val.hom)]
    change frobHomOfElem _ = frobHomOfElem _; congr 1
    rw [framedTangentCohomologyLinearEquiv_apply_hom,
      GeneralLinearGroup.infinitesimalLiftOfCocycle_apply]
  right_inv X := by
    let u : GeneralLinearGroup n k[ε] := GeneralLinearGroup.oneAddEps X *
      GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k : k →+* k[ε])
        (ρ₀ (Multiplicative.ofAdd (1 : ℤ)))
    refine (toMatrix_framedTangentCohomologyLinearEquiv_symm_apply (Λ := k) ρ₀
      ⟨cyclicDualLiftOfMatrix ρ₀ X⟩ (Multiplicative.ofAdd (1 : ℤ))).trans ?_
    change GeneralLinearGroup.adjointCocycleOfLift ρ₀ (frobHomOfElem u)
      (Multiplicative.ofAdd (1 : ℤ)) = X
    rw [GeneralLinearGroup.adjointCocycleOfLift_apply, frobHomOfElem_ofAdd_one]
    change ((u * (GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k : k →+* k[ε])
      (ρ₀ (Multiplicative.ofAdd (1 : ℤ))))⁻¹ : GeneralLinearGroup n k[ε]).val.map
      TrivSqZeroExt.snd) = X
    simp only [u, mul_inv_cancel_right]; exact GeneralLinearGroup.snd_map_val_oneAddEps X

/-- Exact relative dimension $n^2$ of the unramified framed lifting functor for cyclic Frobenius. -/
theorem finrank_tangentSpace_unramifiedFramed_cyclic
    (ρ₀ : Multiplicative ℤ →* GeneralLinearGroup n k) :
    Module.finrank k (TangentSpace (framedDeformationFunctor (Λ := Λ) ρ₀)) =
      Fintype.card n ^ 2 := by
  rw [← (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).finrank_eq,
    (unramifiedCyclicCocycleEquiv ρ₀).finrank_eq, Module.finrank_matrix,
    Module.finrank_self, mul_one, sq]

/-- Herbrand equality $\dim_k H^1(\mathbb{Z}, \mathrm{Ad}(\rho_0)) = \dim_k H^0(\mathbb{Z},
\mathrm{Ad}(\rho_0))$ for every unramified cyclic representation $\rho_0$. -/
theorem finrank_unramifiedCyclicH1_eq_h0 (ρ₀ : Multiplicative ℤ →* GeneralLinearGroup n k) :
    Module.finrank k (NumberTheory.FirstCohomology (Multiplicative ℤ) (AdjointModule ρ₀)) =
      Module.finrank k
        (NumberTheory.fixedPointsSubmodule k (Multiplicative ℤ) (AdjointModule ρ₀)) := by
  have : FiniteDimensional k
      (NumberTheory.oneCocycleSubmodule k (Multiplicative ℤ) (AdjointModule ρ₀)) :=
    Module.Finite.equiv (unramifiedCyclicCocycleEquiv ρ₀).symm
  have : FiniteDimensional k (AdjointModule ρ₀) :=
    Module.Finite.equiv (adjMatrixEquiv ρ₀).symm
  have hrn1 := LinearMap.finrank_range_add_finrank_ker
    (NumberTheory.coboundaryToOneCocycleLinearMap k (Multiplicative ℤ) (AdjointModule ρ₀))
  have hrn2 := LinearMap.finrank_range_add_finrank_ker
    (NumberTheory.firstCohomologyLinearMk k (Multiplicative ℤ) (AdjointModule ρ₀))
  rw [NumberTheory.ker_coboundaryToOneCocycleLinearMap, (adjMatrixEquiv ρ₀).finrank_eq] at hrn1
  rw [LinearMap.range_eq_top.mpr NumberTheory.firstCohomologyLinearMk_surjective, finrank_top,
    NumberTheory.ker_firstCohomologyLinearMk,
    ← NumberTheory.range_coboundaryToOneCocycleLinearMap,
    (unramifiedCyclicCocycleEquiv ρ₀).finrank_eq] at hrn2
  omega

end CyclicUnramified

section PolarizedUnramified

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]

/-- Polarized unramified framed lifting subfunctor of `polarizedFramedFunctor r₀ χ` cutting out
polarized framed liftings trivial on $I \le \Gamma$. -/
@[expose] def polarizedUnramifiedFramedSubfunctor (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    (I : Submonoid Γ) (_hI : ∀ γ ∈ I, r₀ γ = 1) :
    Subfunctor (polarizedFramedFunctor (Λ := Λ) r₀ χ) where
  obj A := { r : PolarizedFramedLift r₀ χ A | ∀ γ ∈ I, r.hom γ = 1 }
  map {A B} f r hr γ hγ := by
    let rA : PolarizedFramedLift r₀ χ A := r
    have hrA : ∀ g ∈ I, rA.hom g = 1 := hr
    change (PolarizedFramedLift.map f rA).hom γ = 1
    rw [PolarizedFramedLift.map_hom_apply, hrA γ hγ, map_one]

/-- `polarizedUnramifiedFramedSubfunctor` is a strong deformation condition whenever `χ` lifts
`CHTGroup.multiplier ∘ r₀`. -/
instance instIsStrongDeformationConditionPolarizedUnramifiedFramedSubfunctor
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (I : Submonoid Γ) (hI : ∀ γ ∈ I, r₀ γ = 1) :
    IsStrongDeformationCondition (polarizedUnramifiedFramedSubfunctor (Λ := Λ) r₀ χ I hI) where
  nonempty_residue := ⟨residuePolarizedFramedLift r₀ χ, fun γ hγ ↦ hI γ hγ⟩
  mem_pullback_of_surjective {A' A'' A} f g hg r h1 h2 γ hγ := by
    let rP : PolarizedFramedLift r₀ χ (ArtinLocalAlg.pullback f g hg) := r
    apply (chtPullbackMulEquiv n f g hg).injective
    rw [map_one]; exact Subtype.ext (Prod.ext (h1 γ hγ) (h2 γ hγ))

/-- Under `polarizedFramedTangentEquiv`, the tangent space of
`polarizedUnramifiedFramedSubfunctor` pulls back to polarized $1$-cocycles vanishing on $I$. -/
theorem mem_comap_polarizedUnramifiedFramedTangent_iff (r₀ : Γ →* CHTGroup n k)
    (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (I : Submonoid Γ) (hI : ∀ γ ∈ I, r₀ γ = 1)
    (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :
    z ∈ (deformationTangentSubmodule
        (polarizedUnramifiedFramedSubfunctor (Λ := Λ) r₀ χ I hI)).comap
        (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ).toLinearMap ↔
      ∀ γ ∈ I, z.1 γ = 0 := by
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_deformationTangentSubmodule_iff]
  change (∀ γ ∈ I, (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z).val.hom γ = 1) ↔ _
  refine forall₂_congr fun γ hγ ↦ ?_
  have hhom : (((polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z).val :
      PolarizedFramedLift r₀ χ (ArtinLocalAlg.dualNumbers Λ k)).hom γ : CHTGroup n k[ε]) =
      CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) := by
    rw [polarizedFramedTangentEquiv_apply_hom, hI γ hγ, map_one, mul_one]
  have heq : (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z).val.hom γ = 1 ↔
      CHTGroup.ofGL (R := k[ε]) (GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix) =
        (1 : CHTGroup n k[ε]) :=
    Iff.of_eq (congrArg (· = (1 : CHTGroup n k[ε])) hhom)
  rw [heq]
  refine ⟨fun h1 ↦ ?_, fun hz ↦ ?_⟩
  · have hm : GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix = 1 := congrArg CHTGroup.mat h1
    rw [← GeneralLinearGroup.oneAddEps_zero, GeneralLinearGroup.oneAddEps_injective.eq_iff] at hm
    exact PolarizedAdjointModule.ext hm
  · rw [show (z.1 γ).toMatrix = 0 by rw [hz]; rfl, GeneralLinearGroup.oneAddEps_zero, map_one]

end PolarizedUnramified

/-! ### 2. Minimal Tame Cohomology Tangent Dimension $n^2$ and Arbitrary-Rank-$n$ Steinberg Rings -/

section MinimalTameCohomology

variable {K : Type uK} [Field K] {V : Type uV} [AddCommGroup V] [Module K V]

/-- Minimal framed tangent submodule $Z^1_{\min}(E_v, V) := \ker(\mathrm{res}_I \circ q) \le
Z^1(E_v, V)$ on a tame Frobenius--inertia module $M$. -/
@[expose] def minimalTameCocycleSubmodule (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) : Submodule K (tameCocycleSubmodule M) :=
  LinearMap.ker ((inertiaRestrictionMap M hTame).comp (tameCohomologyH1Mk M hTame))

/-- A tame $1$-cocycle lies in `minimalTameCocycleSubmodule` iff its class in $H^1(E_v, V)$ lies
in the image of unramified inflation $H^1_f(E_v, V)$. -/
theorem mem_minimalTameCocycleSubmodule_iff (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) (z : tameCocycleSubmodule M) :
    z ∈ minimalTameCocycleSubmodule M hTame ↔
      tameCohomologyH1Mk M hTame z ∈ LinearMap.range (unramifiedInflationMap M hTame hqv) := by
  rw [minimalTameCocycleSubmodule, LinearMap.mem_ker, LinearMap.comp_apply,
    mem_range_unramifiedInflation_iff M hTame hqv]

/-- Surjective $K$-linear parameterization `V × V^{I_v} → Z¹_min(E_v, V)` sending
`(x, u) ↦ d⁰(x) + (u, 0)`. -/
def minimalTameParamMap (M : InertiaFrobModule K V) (hTame : IsTameInertiaFrob M) :
    (V × inertiaFixedSubmodule M) →ₗ[K] minimalTameCocycleSubmodule M hTame where
  toFun p :=
    ⟨⟨tameCoboundaryMap M p.1 + ⟨p.2.1, 0⟩, by
      rw [mem_tameCocycleSubmodule_iff]
      change inertiaFrobShift M M.qv ((tameCoboundaryMap M p.1).wInertia + 0) =
        M.qv • M.inertiaOp ((tameCoboundaryMap M p.1).uFrob + p.2.1)
      rw [add_zero, map_add, (mem_inertiaFixedSubmodule_iff M _).mp p.2.2, add_zero]
      exact isTameCocycle_tameCoboundary M hTame p.1⟩, by
      rw [minimalTameCocycleSubmodule, LinearMap.mem_ker, LinearMap.comp_apply]
      apply Subtype.ext; rw [coe_inertiaRestrictionMap_mk, Submodule.coe_zero]
      change inertiaCoinvariantsMk M ((tameCoboundaryMap M p.1).wInertia + 0) = 0
      rw [add_zero, tameCoboundaryMap_wInertia, inertiaCoinvariantsMk_eq_zero_iff]
      exact ⟨p.1, rfl⟩⟩
  map_add' p q := Subtype.ext <| Subtype.ext <| TameInertiaCocycle.ext
    (by
      change (tameCoboundaryMap M (p.1 + q.1)).uFrob + (p.2.1 + q.2.1) =
        ((tameCoboundaryMap M p.1).uFrob + p.2.1) + ((tameCoboundaryMap M q.1).uFrob + q.2.1)
      rw [map_add, tameCocycle_add_uFrob]; abel)
    (by
      change (tameCoboundaryMap M (p.1 + q.1)).wInertia + 0 =
        ((tameCoboundaryMap M p.1).wInertia + 0) + ((tameCoboundaryMap M q.1).wInertia + 0)
      rw [map_add, tameCocycle_add_wInertia, add_zero, add_zero, add_zero])
  map_smul' r p := Subtype.ext <| Subtype.ext <| TameInertiaCocycle.ext
    (by
      change (tameCoboundaryMap M (r • p.1)).uFrob + r • p.2.1 =
        r • ((tameCoboundaryMap M p.1).uFrob + p.2.1)
      rw [map_smul, tameCocycle_smul_uFrob, smul_add])
    (by
      change (tameCoboundaryMap M (r • p.1)).wInertia + 0 =
        r • ((tameCoboundaryMap M p.1).wInertia + 0)
      rw [map_smul, tameCocycle_smul_wInertia, add_zero, add_zero])

/-- **Universal minimal framed tangent dimension**: for every finite-dimensional tame
Frobenius--inertia module `M` over `K` with `IsUnit M.qv`,
$\dim_K Z^1_{\min}(E_v, V) = \dim_K V$. -/
theorem finrank_minimalTameCocycleSubmodule [FiniteDimensional K V]
    (M : InertiaFrobModule K V) (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Module.finrank K (minimalTameCocycleSubmodule M hTame) = Module.finrank K V := by
  have hsurj : Function.Surjective (minimalTameParamMap M hTame) := fun ⟨z, hz⟩ ↦ by
    rcases (mem_minimalTameCocycleSubmodule_iff M hTame hqv z).mp hz with ⟨ξ, hξ⟩
    obtain ⟨u, rfl⟩ := blochKatoH1fMk_surjective M hTame hqv ξ
    rw [unramifiedInflationMap_mk] at hξ
    have hu : (⟨u.1, 0⟩ : TameInertiaCocycle V) ∈ tameCocycleSubmodule M := by
      rw [mem_tameCocycleSubmodule_iff]
      change inertiaFrobShift M M.qv 0 = M.qv • M.inertiaOp u.1
      rw [map_zero, u.2, smul_zero]
    obtain ⟨x, hx⟩ := (tameCohomologyH1Mk_eq_zero_iff M hTame _).mp
      (by rw [map_sub, hξ, sub_self] : tameCohomologyH1Mk M hTame (z - ⟨⟨u.1, 0⟩, hu⟩) = 0)
    refine ⟨(x, u), Subtype.ext <| Subtype.ext <| TameInertiaCocycle.ext ?_ ?_⟩
    · have hu' : (tameCoboundaryMap M x).uFrob = z.1.uFrob - u.1 :=
        congrArg TameInertiaCocycle.uFrob hx
      change (tameCoboundaryMap M x).uFrob + u.1 = z.1.uFrob; rw [hu', sub_add_cancel]
    · have hw' : (tameCoboundaryMap M x).wInertia = z.1.wInertia - 0 :=
        congrArg TameInertiaCocycle.wInertia hx
      change (tameCoboundaryMap M x).wInertia + 0 = z.1.wInertia; rw [hw', sub_zero, add_zero]
  let hker : LinearMap.ker (minimalTameParamMap M hTame) ≃ₗ[K] inertiaFixedSubmodule M :=
    { toFun := fun p ↦ ⟨p.1.1, by
        have h0 : (tameCoboundaryMap M p.1.1).wInertia + 0 = 0 :=
          congrArg (fun z : minimalTameCocycleSubmodule M hTame ↦ z.1.1.wInertia)
            (LinearMap.mem_ker.mp p.2)
        rwa [tameCoboundaryMap_wInertia, add_zero] at h0⟩
      invFun := fun x ↦ ⟨(x.1, -inertiaFixedFrobSubOne M hTame hqv x),
        LinearMap.mem_ker.mpr <| Subtype.ext <| Subtype.ext <| TameInertiaCocycle.ext
          (by
            change (tameCoboundaryMap M x.1).uFrob + (-inertiaFixedFrobSubOne M hTame hqv x).1 = 0
            rw [tameCoboundaryMap_uFrob, Submodule.coe_neg, coe_inertiaFixedFrobSubOne_apply,
              add_neg_cancel])
          (by change (tameCoboundaryMap M x.1).wInertia + 0 = 0
              rw [tameCoboundaryMap_wInertia, x.2, add_zero])⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
      left_inv := fun p ↦ Subtype.ext <| Prod.ext rfl <| Subtype.ext <| by
        have h0 : (tameCoboundaryMap M p.1.1).uFrob + p.1.2.1 = 0 :=
          congrArg (fun z : minimalTameCocycleSubmodule M hTame ↦ z.1.1.uFrob)
            (LinearMap.mem_ker.mp p.2)
        rw [tameCoboundaryMap_uFrob] at h0
        change -(inertiaFixedFrobSubOne M hTame hqv ⟨p.1.1, _⟩).1 = p.1.2.1
        rw [coe_inertiaFixedFrobSubOne_apply]; exact neg_eq_of_add_eq_zero_right h0 }
  have hrn := LinearMap.finrank_range_add_finrank_ker (minimalTameParamMap M hTame)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker.finrank_eq, Module.finrank_prod] at hrn
  omega

/-- Unrestricted tame $1$-cocycle excess formula:
$\dim_K Z^1(E_v, V) = \dim_K V + \dim_K H^0(E_v, V^*(1))$. -/
theorem finrank_tameCocycleSubmodule [FiniteDimensional K V]
    (M : InertiaFrobModule K V) (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Module.finrank K (tameCocycleSubmodule M) =
      Module.finrank K V + Module.finrank K (tateDualH0Submodule M hTame) := by
  let d0 : V →ₗ[K] tameCocycleSubmodule M :=
    (tameCoboundaryMap M).codRestrict (tameCocycleSubmodule M) fun x ↦
      (mem_tameCocycleSubmodule_iff M _).mpr (isTameCocycle_tameCoboundary M hTame x)
  have hker_d0 : LinearMap.ker d0 = localH0Submodule M := by
    ext x; rw [LinearMap.mem_ker, ← ker_tameCoboundaryMap_eq_localH0 M,
      LinearMap.mem_ker, Subtype.ext_iff]; rfl
  have hrng_d0 : LinearMap.range d0 = tameCoboundaryInZ1 M hTame := by
    ext z; rw [LinearMap.mem_range, mem_tameCoboundaryInZ1_iff]
    exact exists_congr fun _ ↦ Subtype.ext_iff
  have hrn := LinearMap.finrank_range_add_finrank_ker d0
  rw [hrng_d0, hker_d0] at hrn
  have hquot := Submodule.finrank_quotient_add_finrank (tameCoboundaryInZ1 M hTame)
  change Module.finrank K (tameCohomologyH1 M hTame) +
      Module.finrank K (tameCoboundaryInZ1 M hTame) =
    Module.finrank K (tameCocycleSubmodule M) at hquot
  have hep := finrank_tameCohomologyH1_euler_poincare M hTame hqv; omega

/-- Sharpness characterization: $Z^1_{\min}(E_v, V) = Z^1(E_v, V)$ iff $H^0(E_v, V^*(1)) = 0$. -/
theorem minimalTameCocycleSubmodule_eq_top_iff [FiniteDimensional K V]
    (M : InertiaFrobModule K V) (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    minimalTameCocycleSubmodule M hTame = ⊤ ↔ tateDualH0Submodule M hTame = ⊥ := by
  rw [← ramifiedTarget_eq_bot_iff_tateDualH0_bot M hTame]
  refine ⟨fun htop ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_,
    fun hbot ↦ Submodule.eq_top_iff'.mpr fun z ↦ Subtype.ext
      ((Submodule.eq_bot_iff _).mp hbot _ (inertiaRestrictionMap M hTame _).2)⟩
  obtain ⟨η, hη⟩ := inertiaRestrictionMap_surjective M hTame hqv ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := tameCohomologyH1Mk_surjective M hTame η
  have h0 : inertiaRestrictionMap M hTame (tameCohomologyH1Mk M hTame z) = 0 :=
    LinearMap.mem_ker.mp (show z ∈ minimalTameCocycleSubmodule M hTame from htop.symm ▸ trivial)
  rw [h0] at hη; exact (congrArg Subtype.val hη).symm

end MinimalTameCohomology

section MatrixConjHelpers

private theorem isUnit_of_isSquareZeroExtension {A' A : Type*} [CommRing A'] [CommRing A]
    {π : A' →+* A} (hπ : IsSquareZeroExtension π) {a : A'} (ha : IsUnit (π a)) :
    IsUnit a := by
  obtain ⟨u, hu⟩ := ha; obtain ⟨b, hb⟩ := hπ.surjective (↑u⁻¹ : A)
  let e : A' := a * b - 1
  have he : e ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
  have hmul : a * (b * (1 - e)) = 1 := by
    calc a * (b * (1 - e)) = (1 + e) * (1 - e) := by rw [← mul_assoc]; congr 1; ring
      _ = 1 - e * e := by ring
      _ = 1 := by rw [hπ.mul_eq_zero he he, sub_zero]
  exact Units.isUnit ⟨a, b * (1 - e), hmul, (mul_comm _ _).trans hmul⟩

private theorem conj_mul_conj {n : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    (g.val * X * g⁻¹.val) * (g.val * Y * g⁻¹.val) = g.val * (X * Y) * g⁻¹.val := by
  simp only [Matrix.mul_assoc]; congr 2
  rw [← Matrix.mul_assoc g⁻¹.val g.val, Units.inv_mul, Matrix.one_mul]

private theorem conj_pow {n : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    (g.val * X * g⁻¹.val) ^ q = g.val * X ^ q * g⁻¹.val := by
  induction q with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ih, conj_mul_conj]

private theorem map_conj_gl {n : ℕ} {A' A : Type*} [CommRing A'] [CommRing A]
    (π : A' →+* A) (g' : GeneralLinearGroup (Fin n) A') (gA : GeneralLinearGroup (Fin n) A)
    (hg' : GeneralLinearGroup.map π g' = gA) {X' : Matrix (Fin n) (Fin n) A'}
    {XA : Matrix (Fin n) (Fin n) A} (hX : X'.map π = XA) :
    (g'.val * X' * g'⁻¹.val).map π = gA.val * XA * gA⁻¹.val := by
  have h1 : g'.val.map π = gA.val := congrArg Units.val hg'
  have h2 : g'⁻¹.val.map π = gA⁻¹.val :=
    congrArg Units.val ((map_inv (GeneralLinearGroup.map π) g').symm.trans (congrArg Inv.inv hg'))
  change π.mapMatrix (g'.val * X' * g'⁻¹.val) = _; rw [map_mul, map_mul]
  change g'.val.map π * X'.map π * g'⁻¹.val.map π = _; rw [h1, hX, h2]

private theorem superdiagMat_entry {n : ℕ} {R : Type*} [Semiring R] (i j : Fin n) :
    superdiagMat n R n i j = if i.1 + 1 = j.1 ∧ j.1 < n then 1 else 0 := by
  rw [← pow_one (superdiagMat n R n), superdiagMat_pow_apply n le_rfl i j]

private theorem mul_superdiagMat_apply {n : ℕ} {R : Type*} [Semiring R]
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (X * superdiagMat n R n) i j = if hj : 0 < j.1 then X i ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]; split_ifs with hj
  · let t₀ : Fin n := ⟨j.1 - 1, by omega⟩
    rw [Finset.sum_eq_single t₀]
    · have hp : t₀.1 + 1 = j.1 ∧ j.1 < n := ⟨by dsimp [t₀]; omega, j.2⟩
      simp only [superdiagMat_entry, hp, and_self, ↓reduceIte, mul_one]; rfl
    · intro t _ ht
      have hn : ¬(t.1 + 1 = j.1 ∧ j.1 < n) := fun h ↦ ht (Fin.ext (by dsimp [t₀]; omega))
      simp only [superdiagMat_entry, hn, ↓reduceIte, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ t₀) h
  · exact Finset.sum_eq_zero fun t _ ↦ by
      have hn : ¬(t.1 + 1 = j.1 ∧ j.1 < n) := fun h ↦ by omega
      simp only [superdiagMat_entry, hn, ↓reduceIte, mul_zero]

private theorem superdiagMat_mul_apply {n : ℕ} {R : Type*} [Semiring R]
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (superdiagMat n R n * X) i j = if hi : i.1 + 1 < n then X ⟨i.1 + 1, hi⟩ j else 0 := by
  rw [Matrix.mul_apply]; split_ifs with hi
  · let t₀ : Fin n := ⟨i.1 + 1, hi⟩
    rw [Finset.sum_eq_single t₀]
    · have hp : i.1 + 1 = t₀.1 ∧ t₀.1 < n := ⟨rfl, hi⟩
      simp only [superdiagMat_entry, hp, and_self, ↓reduceIte, one_mul]
    · intro t _ ht
      have hn : ¬(i.1 + 1 = t.1 ∧ t.1 < n) := fun h ↦ ht (Fin.ext h.1.symm)
      simp only [superdiagMat_entry, hn, ↓reduceIte, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ t₀) h
  · exact Finset.sum_eq_zero fun t _ ↦ by
      have hn : ¬(i.1 + 1 = t.1 ∧ t.1 < n) := fun h ↦ by omega
      simp only [superdiagMat_entry, hn, ↓reduceIte, zero_mul]

end MatrixConjHelpers

section ArbitraryRankSteinberg

/-- Principal nilpotent centralizer subalgebra $\mathfrak{z}(N_n) = \{ X \in M_n(R) \mid
X N_n = N_n X \}$ of arbitrary rank $n \in \mathbb{N}$ around `UnipotLocalCompn.superdiagMat`. -/
@[expose] def principalCentralizer (n : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := { X | X * superdiagMat n R n = superdiagMat n R n * X }
  mul_mem' {X Y} hX hY := by
    change (X * Y) * _ = _ * (X * Y)
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
  one_mem' := by change 1 * _ = _ * 1; rw [Matrix.one_mul, Matrix.mul_one]
  add_mem' hX hY := by change (_ + _) * _ = _ * (_ + _); rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
  zero_mem' := by change 0 * _ = _ * 0; rw [Matrix.zero_mul, Matrix.mul_zero]
  algebraMap_mem' r := by
    change algebraMap R (Matrix (Fin n) (Fin n) R) r * _ = _ * _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]

/-- The Steinberg Frobenius submodule $\mathcal{F}_{n,q}(R) = \{ \Phi \in M_n(R) \mid
\Phi N_n = q N_n \Phi \}$ of arbitrary rank $n \in \mathbb{N}$. -/
@[expose] def steinbergFrobSubmodule (n : ℕ) {R : Type*} [CommRing R] (q : R) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := { Φ | Φ * superdiagMat n R n = q • (superdiagMat n R n * Φ) }
  add_mem' {Φ Ψ} hΦ hΨ := by
    change (Φ + Ψ) * _ = q • (_ * (Φ + Ψ)); rw [Matrix.add_mul, Matrix.mul_add, smul_add, hΦ, hΨ]
  zero_mem' := by change 0 * _ = q • (_ * 0); rw [Matrix.zero_mul, Matrix.mul_zero, smul_zero]
  smul_mem' r {Φ} hΦ := by
    change (r • Φ) * _ = q • (_ * (r • Φ)); rw [Matrix.smul_mul, hΦ, Matrix.mul_smul, smul_comm]

/-- Arbitrary-rank-$n$ $q$-twisted upper-triangular Toeplitz Steinberg Frobenius matrix with
$(i, j)$-entry $q^{n - 1 - j} v(j - i)$ for $i \le j$. -/
@[expose] def steinbergQToeplitzMat (n : ℕ) {R : Type*} [CommRing R] (q : R) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if h : i.1 ≤ j.1 then q ^ (n - 1 - j.1) * v ⟨j.1 - i.1, by omega⟩ else 0

/-- Entry evaluation of `steinbergQToeplitzMat`. -/
@[simp] theorem steinbergQToeplitzMat_apply (n : ℕ) {R : Type*} [CommRing R] (q : R)
    (v : Fin n → R) (i j : Fin n) :
    steinbergQToeplitzMat n q v i j =
      if h : i.1 ≤ j.1 then q ^ (n - 1 - j.1) * v ⟨j.1 - i.1, by omega⟩ else 0 := rfl

/-- Every `steinbergQToeplitzMat n q v` satisfies $\Phi N_n = q N_n \Phi$ unconditionally. -/
theorem steinbergQToeplitzMat_mem (n : ℕ) {R : Type*} [CommRing R] (q : R) (v : Fin n → R) :
    steinbergQToeplitzMat n q v ∈ steinbergFrobSubmodule n q := by
  ext i j
  rw [mul_superdiagMat_apply, Matrix.smul_apply, superdiagMat_mul_apply, smul_eq_mul]
  split_ifs with hj hi
  · simp only [steinbergQToeplitzMat_apply]
    split_ifs with h1 h2
    · rw [show n - 1 - (j.1 - 1) = (n - 1 - j.1) + 1 by omega, pow_succ', mul_assoc,
        show (⟨j.1 - 1 - i.1, by omega⟩ : Fin n) = ⟨j.1 - (i.1 + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
    · omega
    · omega
    · rw [mul_zero]
  · have hn : ¬i.1 ≤ j.1 - 1 := by omega
    simp only [steinbergQToeplitzMat_apply, hn, ↓reduceDIte, mul_zero]
  · have hn : ¬i.1 + 1 ≤ j.1 := by omega
    simp only [steinbergQToeplitzMat_apply, hn, ↓reduceDIte, mul_zero]
  · rw [mul_zero]

/-- Arbitrary-rank-$n$ characterization of `steinbergFrobSubmodule n q`: $\Phi N_n = q N_n \Phi$
iff $\Phi$ is the $q$-twisted upper Toeplitz matrix determined by its last column. -/
theorem mem_steinbergFrobSubmodule_iff_eq_qToeplitz {n : ℕ} {R : Type*} [CommRing R]
    (q : R) (Φ : Matrix (Fin n) (Fin n) R) :
    Φ ∈ steinbergFrobSubmodule n q ↔
      Φ = steinbergQToeplitzMat n q
        (fun k : Fin n ↦
          Φ ⟨n - 1 - k.1, by have := k.2; omega⟩ ⟨n - 1, by have := k.2; omega⟩) := by
  refine ⟨fun hΦ ↦ ?_, fun h ↦ h ▸ steinbergQToeplitzMat_mem n q _⟩
  let v : Fin n → R := fun k ↦
    Φ ⟨n - 1 - k.1, by have := k.2; omega⟩ ⟨n - 1, by have := k.2; omega⟩
  have hstep : ∀ (i j : Fin n) (hj : j.1 + 1 < n),
      Φ i j = if hi : i.1 + 1 < n then q * Φ ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ else 0 := by
    intro i j hj
    have hent := congrFun (congrFun hΦ i) ⟨j.1 + 1, hj⟩
    rw [mul_superdiagMat_apply, Matrix.smul_apply, superdiagMat_mul_apply, smul_eq_mul] at hent
    simp only [Nat.succ_pos j.1, ↓reduceDIte] at hent
    have hprev :
        (⟨(⟨j.1 + 1, hj⟩ : Fin n).1 - 1, by dsimp; omega⟩ : Fin n) = j := Fin.ext rfl
    rw [hprev] at hent
    split_ifs at hent ⊢ with hi
    · exact hent
    · rwa [mul_zero] at hent
  have hrec : ∀ d : ℕ, ∀ i j : Fin n, n - 1 - j.1 = d →
      Φ i j = steinbergQToeplitzMat n q v i j := by
    intro d; induction d with
    | zero =>
      intro i j hd; have hi_lt := i.2; have hj_lt := j.2; have hij : i.1 ≤ j.1 := by omega
      simp only [steinbergQToeplitzMat_apply, hij, ↓reduceDIte, hd, pow_zero, one_mul, v]
      rw [show (⟨n - 1 - (j.1 - i.1), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega),
        show (⟨n - 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)]
    | succ d ih =>
      intro i j hd; have hi_lt := i.2; have hj_lt := j.2; have hj : j.1 + 1 < n := by omega
      rw [hstep i j hj]; split_ifs with hi
      · rw [ih ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ (by dsimp; omega)]
        simp only [steinbergQToeplitzMat_apply]
        split_ifs with h1 h2
        · rw [show (⟨j.1 + 1 - (i.1 + 1), by omega⟩ : Fin n) = ⟨j.1 - i.1, by omega⟩ from
              Fin.ext (by dsimp; omega),
            show n - 1 - j.1 = (n - 1 - (j.1 + 1)) + 1 by omega, pow_succ', mul_assoc]
        · omega
        · omega
        · rw [mul_zero]
      · have hn : ¬i.1 ≤ j.1 := by omega
        simp only [steinbergQToeplitzMat_apply, hn, ↓reduceDIte]
  exact Matrix.ext fun i j ↦ hrec (n - 1 - j.1) i j rfl

/-- Explicit $R$-linear isomorphism $R^n \simeq_R \mathcal{F}_{n, q}(R)$ for arbitrary rank $n$. -/
def steinbergFrobEquiv (n : ℕ) {R : Type*} [CommRing R] (q : R) :
    (Fin n → R) ≃ₗ[R] steinbergFrobSubmodule n q where
  toFun v := ⟨steinbergQToeplitzMat n q v, steinbergQToeplitzMat_mem n q v⟩
  invFun Φ k := Φ.1 ⟨n - 1 - k.1, by have := k.2; omega⟩ ⟨n - 1, by have := k.2; omega⟩
  map_add' u v := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Submodule.coe_add, Matrix.add_apply, steinbergQToeplitzMat_apply, Pi.add_apply]
    split_ifs <;> [rw [mul_add]; rw [add_zero]]
  map_smul' r v := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      steinbergQToeplitzMat_apply, Pi.smul_apply]
    split_ifs <;> [ring; rw [mul_zero]]
  left_inv v := funext fun k ↦ by
    have hk_lt := k.2; have hk : n - 1 - k.1 ≤ n - 1 := by omega
    simp only [steinbergQToeplitzMat_apply, hk, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
    congr 1; exact Fin.ext (by dsimp; omega)
  right_inv Φ := Subtype.ext ((mem_steinbergFrobSubmodule_iff_eq_qToeplitz q Φ.1).mp Φ.2).symm

/-- Explicit $R$-linear isomorphism $R^n \simeq_R \mathfrak{z}(N_n)$ for arbitrary rank $n$. -/
def principalCentralizerEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (Fin n → R) ≃ₗ[R] principalCentralizer n R :=
  (steinbergFrobEquiv n (1 : R)).trans
    { toFun := fun Φ ↦ ⟨Φ.1, by
        have h := Φ.2; change _ = (1 : R) • _ at h; rwa [one_smul] at h⟩
      invFun := fun X ↦ ⟨X.1, by change _ = (1 : R) • _; rw [one_smul]; exact X.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Over any field $K$ and arbitrary rank $n$, $\dim_K \mathfrak{z}(N_n) = n$,
$\dim_K \mathcal{F}_{n, q}(K) = n$, and nilpotent orbit plus Frobenius fiber dimension is $n^2$. -/
theorem finrank_steinberg_orbit_add_frob (n : ℕ) (K : Type*) [Field K] (q : K) :
    Module.finrank K (principalCentralizer n K) = n ∧
      Module.finrank K (steinbergFrobSubmodule n q) = n ∧
      Module.finrank K (Matrix (Fin n) (Fin n) K ⧸ (principalCentralizer n K).toSubmodule) +
        Module.finrank K (steinbergFrobSubmodule n q) = n ^ 2 := by
  have hz : Module.finrank K (principalCentralizer n K) = n := by
    rw [← (principalCentralizerEquiv n K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hf : Module.finrank K (steinbergFrobSubmodule n q) = n := by
    rw [← (steinbergFrobEquiv n q).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hq := Submodule.finrank_quotient_add_finrank (principalCentralizer n K).toSubmodule
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hq
  have hzSub : Module.finrank K (principalCentralizer n K).toSubmodule = n := hz
  exact ⟨hz, hf, by omega⟩

/-- Generic $n \times n$ matrix of polynomial indeterminates over `R`. -/
@[expose] noncomputable def genericMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Defining ideal of the arbitrary-rank-$n$ adapted Steinberg Frobenius fiber. -/
@[expose] noncomputable def steinbergFrobIdeal (n : ℕ) {R : Type*} [CommRing R] (q : R) :
    Ideal (MvPolynomial (Fin n × Fin n) R) :=
  Ideal.span (Set.range fun p : Fin n × Fin n ↦
    (genericMatrix n R * superdiagMat n (MvPolynomial (Fin n × Fin n) R) n -
      (MvPolynomial.C q : MvPolynomial (Fin n × Fin n) R) •
        (superdiagMat n (MvPolynomial (Fin n × Fin n) R) n * genericMatrix n R)) p.1 p.2)

/-- Universal coordinate ring of the arbitrary-rank-$n$ adapted Steinberg Frobenius fiber. -/
abbrev SteinbergFrobRing (n : ℕ) {R : Type*} [CommRing R] (q : R) : Type _ :=
  MvPolynomial (Fin n × Fin n) R ⧸ steinbergFrobIdeal n q

/-- **Arbitrary-rank-$n$ Steinberg polynomial smoothness**: canonical $R$-algebra isomorphism
`SteinbergFrobRing n q ≃ₐ[R] MvPolynomial (Fin n) R`. -/
noncomputable def steinbergFrobRingAlgEquiv (n : ℕ) {R : Type*} [CommRing R] (q : R) :
    SteinbergFrobRing n q ≃ₐ[R] MvPolynomial (Fin n) R := by
  let P := MvPolynomial (Fin n × Fin n) R
  let Q := steinbergQToeplitzMat n (MvPolynomial.C q : MvPolynomial (Fin n) R)
    (fun k ↦ MvPolynomial.X k)
  let ev : P →ₐ[R] MvPolynomial (Fin n) R := MvPolynomial.aeval fun p ↦ Q p.1 p.2
  have hev_kills : ∀ f ∈ steinbergFrobIdeal n q, ev f = 0 := by
    refine fun f hf ↦ (Ideal.span_le (I := RingHom.ker ev.toRingHom)).mpr ?_ hf
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]; change ev _ = 0
    have hM := congrFun (congrFun (steinbergQToeplitzMat_mem n
      (MvPolynomial.C q : MvPolynomial (Fin n) R) (fun k ↦ MvPolynomial.X k)) i) j
    rw [mul_superdiagMat_apply, Matrix.smul_apply, superdiagMat_mul_apply, smul_eq_mul] at hM
    simp only [Matrix.sub_apply, mul_superdiagMat_apply, Matrix.smul_apply,
      superdiagMat_mul_apply, smul_eq_mul, map_sub]
    have hL : ev (if hj : 0 < j.1 then genericMatrix n R i ⟨j.1 - 1, by omega⟩ else 0) =
        if hj : 0 < j.1 then Q i ⟨j.1 - 1, by omega⟩ else 0 := by
      split_ifs <;> [exact MvPolynomial.aeval_X _ _; exact map_zero ev]
    have hR : ev ((MvPolynomial.C q : P) *
          if hi : i.1 + 1 < n then genericMatrix n R ⟨i.1 + 1, hi⟩ j else 0) =
        MvPolynomial.C q * if hi : i.1 + 1 < n then Q ⟨i.1 + 1, hi⟩ j else 0 := by
      rw [map_mul, MvPolynomial.aeval_C]; congr 1
      split_ifs <;> [exact MvPolynomial.aeval_X _ _; exact map_zero ev]
    rw [hL, hR, hM, sub_self]
  let fwd := Ideal.Quotient.liftₐ (steinbergFrobIdeal n q) ev hev_kills
  let mkQ := Ideal.Quotient.mkₐ R (steinbergFrobIdeal n q)
  have hlift : ∀ p : P, fwd (mkQ p) = ev p := fun _ ↦ rfl
  let bwd : MvPolynomial (Fin n) R →ₐ[R] SteinbergFrobRing n q :=
    MvPolynomial.aeval fun k ↦ mkQ (MvPolynomial.X
      (⟨n - 1 - k.1, by have := k.2; omega⟩, ⟨n - 1, by have := k.2; omega⟩))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply MvPolynomial.algHom_ext; intro k
    have hk_lt := k.2; have hk : n - 1 - k.1 ≤ n - 1 := by omega
    have hidx : (⟨(n - 1) - (n - 1 - k.1), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, hlift, MvPolynomial.aeval_X]
    simp only [Q, steinbergQToeplitzMat_apply, hk, ↓reduceDIte, Nat.sub_self, pow_zero,
      one_mul, hidx]
  · apply Ideal.Quotient.algHom_ext R; apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
    let S := SteinbergFrobRing n q
    let U : Matrix (Fin n) (Fin n) S := (genericMatrix n R).map mkQ
    have hU : U ∈ steinbergFrobSubmodule n (algebraMap R S q) := by
      ext a b; rw [← sub_eq_zero]
      have h0 : mkQ ((genericMatrix n R * superdiagMat n P n -
          (MvPolynomial.C q : P) • (superdiagMat n P n * genericMatrix n R)) a b) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(a, b), rfl⟩)
      rw [Matrix.sub_apply, map_sub, mul_superdiagMat_apply, Matrix.smul_apply,
        superdiagMat_mul_apply, smul_eq_mul, map_mul] at h0
      rw [mul_superdiagMat_apply, Matrix.smul_apply, superdiagMat_mul_apply, smul_eq_mul]
      have hL : mkQ (if hj : 0 < b.1 then genericMatrix n R a ⟨b.1 - 1, by omega⟩ else 0) =
          if hj : 0 < b.1 then U a ⟨b.1 - 1, by omega⟩ else 0 := by split_ifs <;> simp [U]
      have hR : mkQ (if hi : a.1 + 1 < n then genericMatrix n R ⟨a.1 + 1, hi⟩ b else 0) =
          if hi : a.1 + 1 < n then U ⟨a.1 + 1, hi⟩ b else 0 := by split_ifs <;> simp [U]
      rw [← hL, ← mkQ.commutes q, ← hR]; exact h0
    have hent := congrFun (congrFun ((mem_steinbergFrobSubmodule_iff_eq_qToeplitz
      (algebraMap R S q) U).mp hU) i) j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, hlift,
      MvPolynomial.aeval_X]
    simp only [Q, steinbergQToeplitzMat_apply]
    split_ifs with hij
    · simp only [map_mul, map_pow, bwd, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      simpa only [U, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        steinbergQToeplitzMat_apply, hij, ↓reduceDIte] using hent.symm
    · rw [map_zero]
      simpa only [U, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        steinbergQToeplitzMat_apply, hij, ↓reduceDIte] using hent.symm

/-- Flatness, reducedness, and integrality of `SteinbergFrobRing n q` for arbitrary rank `n`. -/
theorem steinbergFrobRing_flat_reduced_domain (n : ℕ) {R : Type*} [CommRing R] (q : R) :
    Module.Flat R (SteinbergFrobRing n q) ∧
      (IsReduced R → IsReduced (SteinbergFrobRing n q)) ∧
      (IsDomain R → IsDomain (SteinbergFrobRing n q)) :=
  let e := steinbergFrobRingAlgEquiv n q
  ⟨Module.Flat.of_linearEquiv e.toLinearEquiv,
    fun _ ↦ ⟨fun x hx ↦ e.injective <| (map_zero e).symm ▸
      IsReduced.eq_zero (e x) (hx.map e.toRingHom)⟩,
    fun _ ↦ e.injective.isDomain e.toRingHom⟩

/-- Adjoint `InertiaFrobModule` attached to an arbitrary-rank-$n$ Steinberg Frobenius matrix
`Φ : GL_n(K)` with `Φ N_n = q N_n Φ`: `frob X = Φ X Φ⁻¹`, `inertiaOp X = [N_n, X]`. -/
@[expose] def steinbergAdjointModule (n : ℕ) {K : Type uK} [Field K] (q : K)
    (Φ : GeneralLinearGroup (Fin n) K) : InertiaFrobModule K (Matrix (Fin n) (Fin n) K) where
  qv := q
  frob :=
    { toFun := fun X ↦ Φ.val * X * Φ⁻¹.val
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  inertiaOp :=
    { toFun := fun X ↦ superdiagMat n K n * X - X * superdiagMat n K n
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] }

/-- `steinbergAdjointModule n q Φ` satisfies `IsTameInertiaFrob` whenever `Φ N_n = q N_n Φ`. -/
theorem isTameInertiaFrob_steinbergAdjointModule {n : ℕ} {K : Type uK} [Field K] (q : K)
    (Φ : GeneralLinearGroup (Fin n) K)
    (hΦ : Φ.val * superdiagMat n K n = q • (superdiagMat n K n * Φ.val)) :
    IsTameInertiaFrob (steinbergAdjointModule n q Φ) := fun X ↦ by
  have hconj : Φ.val * superdiagMat n K n * Φ⁻¹.val = q • superdiagMat n K n := by
    rw [hΦ, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  change Φ.val * (superdiagMat n K n * X - X * superdiagMat n K n) * Φ⁻¹.val =
    q • (superdiagMat n K n * (Φ.val * X * Φ⁻¹.val) -
      (Φ.val * X * Φ⁻¹.val) * superdiagMat n K n)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← conj_mul_conj Φ (superdiagMat n K n) X,
    ← conj_mul_conj Φ X (superdiagMat n K n), hconj, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- For every rank-$n$ Steinberg representation (`IsUnit q`), minimal framed tangent dim is $n^2$,
$\dim_K V^{I_v} = n$, and $\dim_K H^1_f = \dim_K H^0$. -/
theorem finrank_minimalTameCocycle_steinbergAdjoint {n : ℕ} {K : Type uK} [Field K] {q : K}
    (hq : IsUnit q) (Φ : GeneralLinearGroup (Fin n) K)
    (hΦ : Φ.val * superdiagMat n K n = q • (superdiagMat n K n * Φ.val)) :
    let M := steinbergAdjointModule n q Φ
    let hT := isTameInertiaFrob_steinbergAdjointModule q Φ hΦ
    let hqM : IsUnit M.qv := hq
    Module.finrank K (minimalTameCocycleSubmodule M hT) = n ^ 2 ∧
      Module.finrank K (inertiaFixedSubmodule M) = n ∧
      Module.finrank K (blochKatoH1f M hT hqM) = Module.finrank K (localH0Submodule M) := by
  intro M hT hqM
  have hfix : inertiaFixedSubmodule M = (principalCentralizer n K).toSubmodule := by
    ext X; rw [mem_inertiaFixedSubmodule_iff]
    change superdiagMat n K n * X - X * superdiagMat n K n = 0 ↔
      X * superdiagMat n K n = superdiagMat n K n * X
    rw [sub_eq_zero, eq_comm]
  refine ⟨?_, ?_, finrank_blochKatoH1f_eq_localH0 M hT hqM⟩
  · rw [finrank_minimalTameCocycleSubmodule M hT hqM, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]
  · rw [hfix]; exact (finrank_steinberg_orbit_add_frob n K q).1

end ArbitraryRankSteinberg

/-! ### 3. Fixed Tame Inertial Types $R_v^{\square, \tau}$ at $v \nmid \ell$ (Arbitrary Rank $n$) -/

section FixedTameInertialType

/-- A tame inertial eigenvalue tuple `χ : Fin n → R` is *separated* if distinct entries differ by
a unit in `R`. -/
@[expose] def IsSeparatedInertialType {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) :
    Prop :=
  ∀ i j : Fin n, χ i = χ j ∨ IsUnit (χ i - χ j)

/-- Over any field, every eigenvalue tuple `χ : Fin n → K` is separated. -/
theorem isSeparatedInertialType_field {n : ℕ} {K : Type*} [Field K] (χ : Fin n → K) :
    IsSeparatedInertialType χ := fun i j ↦
  (em (χ i = χ j)).imp id fun h ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)

/-- Block-diagonal Levi centralizer subalgebra $\mathfrak{l}_\chi \le M_n(R)$ supported on pairs
`(i, j)` with `χ i = χ j`. -/
@[expose] def tameLeviSubalgebra {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) :
    Subalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := { X | ∀ i j : Fin n, χ i ≠ χ j → X i j = 0 }
  mul_mem' {X Y} hX hY i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h : χ i = χ l
    · rw [hY l j (h ▸ hij), mul_zero]
    · rw [hX i l h, zero_mul]
  one_mem' i j hij := Matrix.one_apply_ne fun h ↦ hij (congrArg χ h)
  add_mem' {X Y} hX hY i j hij := by rw [Matrix.add_apply, hX i j hij, hY i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' r i j hij := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_ne fun h ↦ hij (congrArg χ h), smul_zero]

/-- Under `IsSeparatedInertialType χ`, `tameLeviSubalgebra χ` equals the exact centralizer of
`Matrix.diagonal χ`. -/
theorem mem_tameLeviSubalgebra_iff_comm_diagonal {n : ℕ} {R : Type*} [CommRing R]
    {χ : Fin n → R} (hsep : IsSeparatedInertialType χ) {X : Matrix (Fin n) (Fin n) R} :
    X ∈ tameLeviSubalgebra χ ↔ X * Matrix.diagonal χ = Matrix.diagonal χ * X := by
  refine ⟨fun hX ↦ Matrix.ext fun i j ↦ ?_, fun hcomm i j hij ↦ ?_⟩
  · rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : χ i = χ j
    · rw [h, mul_comm]
    · rw [hX i j h, zero_mul, mul_zero]
  · have hent := congrFun (congrFun hcomm i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have hdiff : (χ i - χ j) * X i j = 0 := by
      rw [sub_mul, mul_comm (X i j) (χ j)] at *; exact sub_eq_zero.mpr hent.symm
    rcases hsep i j with heq | hu
    · exact absurd heq hij
    · exact hu.mul_right_eq_zero.mp hdiff

/-- **Block-multiplicity-independent $n^2$ identity for fixed tame inertial types**: over any field
$K$ and any $\chi : \mathrm{Fin}\,n \to K$, $\dim_K(M_n(K)/\mathfrak{l}_\chi) +
\dim_K \mathfrak{l}_\chi = n^2$ and $\dim_K \mathfrak{l}_\chi = |\{(i,j) \mid \chi_i = \chi_j\}|$.
-/
theorem finrank_tameOrbit_add_levi {n : ℕ} {K : Type*} [Field K] (χ : Fin n → K) :
    Module.finrank K (Matrix (Fin n) (Fin n) K ⧸ (tameLeviSubalgebra χ).toSubmodule) +
        Module.finrank K (tameLeviSubalgebra χ) = n ^ 2 ∧
      Module.finrank K (tameLeviSubalgebra χ) =
        Nat.card { p : Fin n × Fin n // χ p.1 = χ p.2 } := by
  classical
  have hq := Submodule.finrank_quotient_add_finrank (tameLeviSubalgebra χ).toSubmodule
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hq
  let e : tameLeviSubalgebra χ ≃ₗ[K] ({ p : Fin n × Fin n // χ p.1 = χ p.2 } → K) :=
    { toFun := fun X p ↦ X.1 p.1.1 p.1.2
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ if h : χ i = χ j then f ⟨(i, j), h⟩ else 0,
        fun i j hij ↦ by simp only [Matrix.of_apply, hij, ↓reduceDIte]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun X ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        simp only [Matrix.of_apply]
        split_ifs with h
        · rfl
        · exact (X.2 i j h).symm
      right_inv := fun f ↦ funext fun ⟨⟨i, j⟩, h⟩ ↦ by
        simp only [Matrix.of_apply, h, ↓reduceDIte] }
  exact ⟨hq, by rw [e.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]⟩

/-- Permutation matrix `P_σ ∈ M_n(R)` with `(i, j)`-entry `1` iff `σ i = j`. -/
@[expose] def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Type*) [Zero R] [One R] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

private theorem permMat_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (R : Type*) [Semiring R] :
    permMat σ R * permMat τ R = permMat (σ.trans τ) R := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp only [permMat, Matrix.of_apply, ↓reduceIte, one_mul, Equiv.trans_apply]; rfl
  · intro t _ ht; simp only [permMat, Matrix.of_apply, ht.symm, ↓reduceIte, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ (σ i)))

private theorem permMat_refl {n : ℕ} (R : Type*) [Zero R] [One R] :
    permMat (Equiv.refl (Fin n)) R = 1 := by
  ext i j; simp only [permMat, Matrix.of_apply, Equiv.refl_apply, Matrix.one_apply]; rfl

/-- Invertible permutation matrix in `GL_n(R)` attached to `σ : Equiv.Perm (Fin n)`. -/
def permGL {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Type*) [CommRing R] :
    GeneralLinearGroup (Fin n) R where
  val := permMat σ R
  inv := permMat σ.symm R
  val_inv := by rw [permMat_mul, Equiv.self_trans_symm]; exact permMat_refl R
  inv_val := by rw [permMat_mul, Equiv.symm_trans_self]; exact permMat_refl R

private theorem permMat_mul_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n)) {R : Type*} [CommRing R]
    (χ : Fin n → R) :
    permMat σ R * Matrix.diagonal χ = Matrix.diagonal (χ ∘ σ) * permMat σ R := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, permMat, Matrix.of_apply, Function.comp_apply]
  split_ifs with h
  · rw [h, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

/-- Pure-data framed fixed-tame-inertial-type tuple `(Φ, Σ, g, q_v)` of rank `n` over `R`. -/
@[ext] structure TameInertialFramedPair (n : ℕ) (R : Type*) where
  /-- Arithmetic Frobenius matrix `Φ ∈ M_n(R)`. -/
  frob : Matrix (Fin n) (Fin n) R
  /-- Tame inertia generator matrix `Σ ∈ M_n(R)`. -/
  inert : Matrix (Fin n) (Fin n) R
  /-- Framing matrix `g ∈ M_n(R)` conjugating `diag(χ)` to `Σ`. -/
  frame : Matrix (Fin n) (Fin n) R
  /-- Residue field cardinality `q_v = N(v)`. -/
  normExp : ℕ

/-- Pushforward of a `TameInertialFramedPair` along `f : R →+* S`. -/
@[expose] def mapTameInertialFramedPair {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (P : TameInertialFramedPair n R) : TameInertialFramedPair n S :=
  ⟨P.frob.map f, P.inert.map f, P.frame.map f, P.normExp⟩

/-- Predicate characterizing valid arbitrary-rank-$n$ fixed tame inertial type framed pairs with
Frobenius permutation `σ` ($\chi_i^{q_v} = \chi_{\sigma(i)}$). -/
@[expose] def IsTameInertialFramedPair {n : ℕ} {R : Type*} [CommRing R]
    (χ : Fin n → R) (σ : Equiv.Perm (Fin n)) (P : TameInertialFramedPair n R) : Prop :=
  IsUnit P.frame.det ∧ IsUnit P.frob.det ∧
    P.inert * P.frame = P.frame * Matrix.diagonal χ ∧
    P.frob * P.inert = P.inert ^ P.normExp * P.frob ∧
    (∀ i : Fin n, χ i ^ P.normExp = χ (σ i)) ∧
    (∀ i : Fin n, IsUnit (χ i))

/-- Bridge to `UnipotLocalCompn.IsTwistedLift`: every valid fixed-inertial-type framed pair
satisfies `IsTwistedLift χ ⟨P.frob, P.inert, P.normExp⟩`. -/
theorem isTwistedLift_of_isTameInertialFramedPair {n : ℕ} {R : Type*} [CommRing R]
    {χ : Fin n → R} {σ : Equiv.Perm (Fin n)} {P : TameInertialFramedPair n R}
    (hP : IsTameInertialFramedPair χ σ P) :
    IsTwistedLift χ ⟨P.frob, P.inert, P.normExp⟩ := by
  let g := GeneralLinearGroup.mk'' P.frame hP.1
  have hg : g.val = P.frame := GeneralLinearGroup.val_mk'' P.frame hP.1
  have hinert : P.inert = g.val * Matrix.diagonal χ * g⁻¹.val := by
    calc P.inert = (P.inert * g.val) * g⁻¹.val := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = g.val * Matrix.diagonal χ * g⁻¹.val := by rw [hg, hP.2.2.1]
  have hdiag_char : (Matrix.diagonal χ).charpoly = tamePoly χ := by
    have hut : (Matrix.diagonal χ).IsUpperTriangular := fun i j hij ↦
      Matrix.diagonal_apply_ne χ (ne_of_gt (show j < i from hij))
    simpa only [Matrix.diagonal_apply_eq] using charpoly_of_isUpperTriangular _ hut
  have hchar : P.inert.charpoly = tamePoly χ := by
    rw [hinert, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      hdiag_char]
  have hdet : IsUnit P.inert.det := by
    rw [hinert, Matrix.det_mul, Matrix.det_mul, mul_comm (g.val.det * _), ← mul_assoc,
      ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul, Matrix.det_diagonal]
    exact Finset.prod_induction χ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      fun i _ ↦ hP.2.2.2.2.2 i
  exact ⟨⟨hP.2.1, hdet, hP.2.2.2.1⟩, hchar, tameEval_eq_zero_of_charpoly_eq hchar⟩

/-- **Arbitrary-rank-$n$ fixed tame inertial type formal smoothness**: every valid fixed-inertial
framed pair over `A` lifts across any square-zero extension `π : A' →+* A` when block partitions
match. -/
theorem sqZero_lift_tameInertialFramedPair {n : ℕ} {A' A : Type*} [CommRing A'] [CommRing A]
    {π : A' →+* A} (hπ : IsSquareZeroExtension π) {χ' : Fin n → A'}
    {σ : Equiv.Perm (Fin n)} {q : ℕ} (hunit' : ∀ i : Fin n, IsUnit (χ' i))
    (hperm' : ∀ i : Fin n, χ' i ^ q = χ' (σ i))
    (hblock : ∀ i j : Fin n, π (χ' i) = π (χ' j) → χ' i = χ' j)
    (hsep : IsSeparatedInertialType (fun i ↦ π (χ' i)))
    {P : TameInertialFramedPair n A} (hq : P.normExp = q)
    (hP : IsTameInertialFramedPair (fun i ↦ π (χ' i)) σ P) :
    ∃ P' : TameInertialFramedPair n A',
      IsTameInertialFramedPair χ' σ P' ∧ P'.normExp = q ∧
        mapTameInertialFramedPair π P' = P := by
  classical
  let χA : Fin n → A := fun i ↦ π (χ' i)
  let gA := GeneralLinearGroup.mk'' P.frame hP.1
  have hgA : gA.val = P.frame := GeneralLinearGroup.val_mk'' P.frame hP.1
  obtain ⟨g', hg'⟩ := gl_map_surjective_of_isSquareZeroExtension hπ gA
  have hinert : P.inert = gA.val * Matrix.diagonal χA * gA⁻¹.val := by
    rw [← Matrix.mul_one P.inert, ← Units.mul_inv gA, ← Matrix.mul_assoc, hgA, hP.2.2.1]
  let Φstd := gA⁻¹.val * P.frob * gA.val
  have hΦstd_tame : Φstd * Matrix.diagonal χA = Matrix.diagonal χA ^ q * Φstd := by
    have hconj := congrArg (fun X ↦ gA⁻¹.val * X * gA.val) (hq ▸ hP.2.2.2.1)
    rw [hinert, conj_pow] at hconj
    simpa only [Φstd, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc gA⁻¹.val gA.val, Matrix.one_mul] using hconj
  let LA := permMat σ.symm A * Φstd
  have hLA_mem : LA ∈ tameLeviSubalgebra χA := by
    rw [mem_tameLeviSubalgebra_iff_comm_diagonal hsep]
    have hdiag_powA : Matrix.diagonal χA ^ q = Matrix.diagonal (χA ∘ σ) := by
      rw [Matrix.diagonal_pow]
      exact congrArg Matrix.diagonal (funext fun i ↦ hq ▸ hP.2.2.2.2.1 i)
    have hperm_inv : permMat σ.symm A * Matrix.diagonal (χA ∘ σ) =
        Matrix.diagonal χA * permMat σ.symm A := by
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using
        permMat_mul_diagonal σ.symm (χA ∘ σ)
    calc LA * Matrix.diagonal χA = permMat σ.symm A * (Φstd * Matrix.diagonal χA) :=
          Matrix.mul_assoc _ _ _
      _ = (permMat σ.symm A * Matrix.diagonal (χA ∘ σ)) * Φstd := by
          rw [hΦstd_tame, hdiag_powA, Matrix.mul_assoc]
      _ = Matrix.diagonal χA * LA := by rw [hperm_inv, Matrix.mul_assoc]
  let L' : Matrix (Fin n) (Fin n) A' :=
    Matrix.of fun i j ↦ if χ' i = χ' j then (hπ.surjective (LA i j)).choose else 0
  have hL'_mem : L' ∈ tameLeviSubalgebra χ' := fun i j hij ↦ by
    simp only [L', Matrix.of_apply, hij, ↓reduceIte]
  have hL'_map : L'.map π = LA := Matrix.ext fun i j ↦ by
    simp only [L', Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · exact (hπ.surjective (LA i j)).choose_spec
    · rw [map_zero]; exact (hLA_mem i j fun heq ↦ h (hblock i j heq)).symm
  let Φstd' := permMat σ A' * L'
  let Φ' := g'.val * Φstd' * g'⁻¹.val
  let S' := g'.val * Matrix.diagonal χ' * g'⁻¹.val
  have hΦstd'_map : Φstd'.map π = Φstd := by
    have hpm : (permMat σ A').map π = permMat σ A := Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, permMat, Matrix.of_apply]; split_ifs <;> simp
    change π.mapMatrix (permMat σ A' * L') = Φstd; rw [map_mul]
    change (permMat σ A').map π * L'.map π = Φstd
    rw [hpm, hL'_map, ← Matrix.mul_assoc, permMat_mul, Equiv.self_trans_symm,
      permMat_refl, Matrix.one_mul]
  have hΦ'_map : Φ'.map π = P.frob := by
    rw [map_conj_gl π g' gA hg' hΦstd'_map]
    simp only [Φstd, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc gA.val gA⁻¹.val, Units.mul_inv, Matrix.one_mul]
  have hS'_map : S'.map π = P.inert := by
    have hdm : (Matrix.diagonal χ').map π = Matrix.diagonal χA := Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, Matrix.diagonal_apply, χA]; split_ifs <;> simp
    rw [map_conj_gl π g' gA hg' hdm, hinert]
  have hL'_comm : L' * Matrix.diagonal χ' = Matrix.diagonal χ' * L' := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : χ' i = χ' j
    · rw [h, mul_comm]
    · rw [hL'_mem i j h, zero_mul, mul_zero]
  have hΦstd'_tame : Φstd' * Matrix.diagonal χ' = Matrix.diagonal χ' ^ q * Φstd' := by
    rw [Matrix.diagonal_pow, show χ' ^ q = χ' ∘ σ from funext hperm', Matrix.mul_assoc,
      hL'_comm, ← Matrix.mul_assoc, permMat_mul_diagonal, Matrix.mul_assoc]
  refine ⟨⟨Φ', S', g'.val, q⟩,
    ⟨(Matrix.isUnit_iff_isUnit_det g'.val).mp g'.isUnit,
      isUnit_of_isSquareZeroExtension hπ (by
        rw [RingHom.map_det]; change IsUnit (Φ'.map π).det; rw [hΦ'_map]; exact hP.2.1),
      by change (g'.val * _ * g'⁻¹.val) * g'.val = _; rw [Matrix.mul_assoc, Units.inv_mul,
        Matrix.mul_one],
      by change Φ' * S' = S' ^ q * Φ'; rw [conj_pow, conj_mul_conj, conj_mul_conj, hΦstd'_tame],
      hperm', hunit'⟩,
    rfl, TameInertialFramedPair.ext hΦ'_map hS'_map ((congrArg Units.val hg').trans hgA) hq.symm⟩

end FixedTameInertialType

/-! ### 4. Local-to-Global Dimension Balance in Taylor--Wiles--Thorne Patching -/

section PatchingDimensionBalance

/-- Concrete $k$-vector space of scalar-quotiented $T$-framed global tangent vectors
`Sel × ((T → M_n(k)) ⧸ k·I_n)`. -/
abbrev TFramedGlobalTangent {V : Type uV} (Sel : Type uK) (T : Finset V) (n : ℕ)
    (k : Type uK) [CommRing k] : Type _ :=
  Sel × ((T → Matrix (Fin n) (Fin n) k) ⧸ scalarDiagSubmod T n k)

/-- Exact $k$-dimension $\dim_k \mathrm{Sel} + (|T| n^2 - 1)$ of `TFramedGlobalTangent`. -/
theorem finrank_tFramedGlobalTangent {V : Type uV} {k : Type uK} [Field k] {Sel : Type uK}
    [AddCommGroup Sel] [Module k Sel] [FiniteDimensional k Sel] {T : Finset V} (hT : T.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (TFramedGlobalTangent Sel T n k) =
      Module.finrank k Sel + (T.card * n ^ 2 - 1) := by
  rw [Module.finrank_prod, (finrank_tFramingQuotient (k := k) hT hn).2]

/-- Krull dimension $1 + \sum_{v \in T} \dim_{\mathcal{O}} R_v^{\square, \mathcal{D}_v}$ of the
completed tensor product $R^{\mathrm{loc}}$ over a DVR $\mathcal{O}$. -/
@[expose] def localFramedKrullDim {V : Type uV} (T : Finset V) (relDim : V → ℕ) : ℤ :=
  1 + ∑ v ∈ T, (relDim v : ℤ)

/-- Krull dimension $1 + (|T| n^2 - \delta_{\mathrm{fr}}) + q \cdot d_{\mathrm{tw}}$ of the
patched diamond/framing power-series ring $S_\infty$. -/
@[expose] def patchedDiamondKrullDim {V : Type uV} (T : Finset V) (n frameQuot q dTw : ℕ) : ℤ :=
  1 + ((T.card * n ^ 2 : ℤ) - (frameQuot : ℤ)) + (q * dTw : ℤ)

/-- Splitting $T = T_\ell \sqcup T_{\min}$ where every $v \in T_{\min}$ has relative dimension
$n^2$ and $T_\ell$ has crystalline relative dimension $|T_\ell| n^2 + [F:\mathbb{Q}] \binom{n}{2}$
recovers `locCrystallineKrullDim`. -/
theorem localFramedKrullDim_split_crystalline_minimal (F : Type uW) [Field F] [NumberField F]
    {V : Type uV} [DecidableEq V] {T_ell T_min : Finset V} (hdisj : Disjoint T_ell T_min)
    (n : ℕ) {relDim : V → ℕ}
    (hEll : ∑ v ∈ T_ell, (relDim v : ℤ) =
      (T_ell.card * n ^ 2 : ℤ) + (Module.finrank ℚ F * Nat.choose n 2 : ℤ))
    (hMin : ∀ v ∈ T_min, relDim v = n ^ 2) :
    localFramedKrullDim (T_ell ∪ T_min) relDim =
      locCrystallineKrullDim F (T_ell ∪ T_min) n := by
  have hsumMin : ∑ v ∈ T_min, (relDim v : ℤ) = (T_min.card * n ^ 2 : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hMin v hv], Finset.sum_const, nsmul_eq_mul]
    push_cast; rfl
  change 1 + ∑ v ∈ T_ell ∪ T_min, (relDim v : ℤ) =
    1 + ((T_ell ∪ T_min).card * n ^ 2 : ℤ) + (Module.finrank ℚ F * Nat.choose n 2 : ℤ)
  rw [Finset.sum_union hdisj, hEll, hsumMin, Finset.card_union_of_disjoint hdisj]
  push_cast; ring

/-- Inserting a single minimally ramified place $v_0 \notin T$ ($\dim_{\mathcal{O}}
R_{v_0}^{\square,\min} = n^2$) preserves `localFramedKrullDim - patchedDiamondKrullDim`. -/
theorem localFramedKrullDim_insert_minimal {V : Type uV} [DecidableEq V]
    (T : Finset V) {v₀ : V} (hv₀ : v₀ ∉ T) (n frameQuot q dTw : ℕ) {relDim : V → ℕ}
    (hmin : relDim v₀ = n ^ 2) :
    localFramedKrullDim (insert v₀ T) relDim -
        patchedDiamondKrullDim (insert v₀ T) n frameQuot q dTw =
      localFramedKrullDim T relDim - patchedDiamondKrullDim T n frameQuot q dTw := by
  simp only [localFramedKrullDim, patchedDiamondKrullDim, Finset.sum_insert hv₀,
    Finset.card_insert_of_notMem hv₀, hmin]; push_cast; ring

section PatchingComplex

variable (F : Type uW) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {k : Type uK} [Field k] {V : Type uV} [DecidableEq V] {T_ell T_min Q : Finset V}
  {H0Glob H1Glob H2Glob H0Dual H1Dual : Type uK} [AddCommGroup H0Glob] [Module k H0Glob]
  [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
  [AddCommGroup H2Glob] [Module k H2Glob] [FiniteDimensional k H2Glob]
  [AddCommGroup H0Dual] [Module k H0Dual] [FiniteDimensional k H0Dual]
  [AddCommGroup H1Dual] [Module k H1Dual] [FiniteDimensional k H1Dual]
  {H0Loc H1Loc H2Loc H1DualLoc : V → Type uK}
  [∀ v, AddCommGroup (H0Loc v)] [∀ v, Module k (H0Loc v)]
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
  [∀ v, AddCommGroup (H2Loc v)] [∀ v, Module k (H2Loc v)] [∀ v, FiniteDimensional k (H2Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)] {n : ℕ}
  {C : GlobalSelmerComplex k V ((T_ell ∪ T_min) ∪ Q) H0Glob H1Glob H2Glob H0Dual H1Dual
    H0Loc H1Loc H2Loc H1DualLoc (NumberField.InfinitePlace F)
    (fun _ ↦ ↥(skewAdjointSubmod n k))}
  {relDim : V → ℕ}

private theorem oddArchSum_int (h2 : (2 : k) ≠ 0) (m : ℕ) :
    ∑ _w : NumberField.InfinitePlace F, (Module.finrank k ↥(skewAdjointSubmod m k) : ℤ) =
      (Module.finrank ℚ F * Nat.choose m 2 : ℤ) := by
  rw [← Nat.cast_sum]; exact_mod_cast oddArchTotalFinrank_eq F h2 m

variable (h2 : (2 : k) ≠ 0) (hdisjT : Disjoint T_ell T_min)
  (hdisjQ : Disjoint (T_ell ∪ T_min) Q) (hPT : IsPoitouTateExact C)
  (hH0 : Module.finrank k H0Glob = 0) (hH0D : Module.finrank k H0Dual = 0)
  (hCrisEll : ∑ v ∈ T_ell, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) = (Module.finrank ℚ F * Nat.choose n 2 : ℤ))
  (hEllDim : ∑ v ∈ T_ell, (relDim v : ℤ) =
    (T_ell.card * n ^ 2 : ℤ) + (Module.finrank ℚ F * Nat.choose n 2 : ℤ))

include h2 hdisjT hdisjQ hPT hH0 hH0D hCrisEll hEllDim in
/-- **Local-to-global dimension balance in Taylor--Wiles--Thorne patching**: under Poitou--Tate
exactness on $S = (T_\ell \sqcup T_{\min}) \sqcup Q$, minimal places $v \in T_{\min}$ with
$\dim L_v = \dim H^0_v$ and relative dim $n^2$ contribute zero net defect to both the global
Selmer difference and the local-to-patched Krull dimension match. -/
theorem thorne_patching_dim_balance {dTw frameQuot : ℕ}
    (hMinLoc : ∀ v ∈ T_min, Module.finrank k (C.locCond v) = Module.finrank k (H0Loc v))
    (hTwLoc : ∀ v ∈ Q,
      (Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ) = (dTw : ℤ))
    (hMinDim : ∀ v ∈ T_min, relDim v = n ^ 2) :
    let T := T_ell ∪ T_min
    (Module.finrank k (globalSelmerSubmod C) : ℤ) -
        (Module.finrank k (dualSelmerSubmod C) : ℤ) = (Q.card * dTw : ℤ) ∧
      (Module.finrank k (globalSelmerSubmod C × (T → Matrix (Fin n) (Fin n) k)) : ℤ) -
          (Module.finrank k (dualSelmerSubmod C) : ℤ) =
        (T.card * n ^ 2 : ℤ) + (Q.card * dTw : ℤ) ∧
      localFramedKrullDim T relDim + ((Q.card * dTw : ℤ) - (frameQuot : ℤ) -
          (Module.finrank ℚ F * Nat.choose n 2 : ℤ)) =
        patchedDiamondKrullDim T n frameQuot Q.card dTw := by
  intro T
  have hGW := greenberg_wiles_duality hPT
  have hsumMin : ∑ v ∈ T_min, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [hMinLoc v hv, sub_self]
  have hsumQ : ∑ v ∈ Q, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) = (Q.card * dTw : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ hTwLoc v hv, Finset.sum_const, nsmul_eq_mul]
  have hSel : (Module.finrank k (globalSelmerSubmod C) : ℤ) -
      (Module.finrank k (dualSelmerSubmod C) : ℤ) = (Q.card * dTw : ℤ) := by
    rw [hH0, hH0D, oddArchSum_int F h2 n, Finset.sum_union hdisjQ, Finset.sum_union hdisjT,
      hCrisEll, hsumMin, hsumQ] at hGW; linarith
  refine ⟨hSel, ?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    push_cast; linarith
  · rw [localFramedKrullDim_split_crystalline_minimal F hdisjT n hEllDim hMinDim]
    change (1 + (T.card * n ^ 2 : ℤ) + (Module.finrank ℚ F * Nat.choose n 2 : ℤ)) +
        ((Q.card * dTw : ℤ) - (frameQuot : ℤ) - (Module.finrank ℚ F * Nat.choose n 2 : ℤ)) =
      1 + ((T.card * n ^ 2 : ℤ) - (frameQuot : ℤ)) + (Q.card * dTw : ℤ)
    ring

include h2 hdisjT hdisjQ hPT hH0 hH0D hCrisEll hEllDim in
/-- **Sharpness under non-minimal local excess**: relaxing a single place $v_0 \in T_{\min}$ to
strict excess $\dim_k L_{v_0} > \dim_k H^0_{v_0}$ and $\dim_{\mathcal{O}} R_{v_0}^\square > n^2$
strictly breaks the Taylor--Wiles--Thorne patching balance. -/
theorem nonMinimal_excess_breaks_patching_balance {dTw frameQuot : ℕ}
    (hMinGe : ∀ v ∈ T_min, Module.finrank k (H0Loc v) ≤ Module.finrank k (C.locCond v))
    {v₀ : V} (hv₀ : v₀ ∈ T_min)
    (hv₀_gt : Module.finrank k (H0Loc v₀) < Module.finrank k (C.locCond v₀))
    (hTwLoc : ∀ v ∈ Q,
      (Module.finrank k (C.locCond v) : ℤ) - (Module.finrank k (H0Loc v) : ℤ) = (dTw : ℤ))
    (hMinDimGe : ∀ v ∈ T_min, n ^ 2 ≤ relDim v) (hv₀_dim : n ^ 2 < relDim v₀) :
    let T := T_ell ∪ T_min
    (Q.card * dTw : ℤ) <
        (Module.finrank k (globalSelmerSubmod C) : ℤ) -
          (Module.finrank k (dualSelmerSubmod C) : ℤ) ∧
      patchedDiamondKrullDim T n frameQuot Q.card dTw <
        localFramedKrullDim T relDim + ((Q.card * dTw : ℤ) - (frameQuot : ℤ) -
          (Module.finrank ℚ F * Nat.choose n 2 : ℤ)) := by
  intro T
  have hGW := greenberg_wiles_duality hPT
  have hsumQ : ∑ v ∈ Q, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) = (Q.card * dTw : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ hTwLoc v hv, Finset.sum_const, nsmul_eq_mul]
  have hsumMin_pos : 0 < ∑ v ∈ T_min, ((Module.finrank k (C.locCond v) : ℤ) -
      (Module.finrank k (H0Loc v) : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ hv₀]
    have hrest : 0 ≤ ∑ v ∈ T_min.erase v₀, ((Module.finrank k (C.locCond v) : ℤ) -
        (Module.finrank k (H0Loc v) : ℤ)) :=
      Finset.sum_nonneg fun v hv ↦ by have hle := hMinGe v (Finset.mem_of_mem_erase hv); omega
    omega
  have hdimMin_gt : (T_min.card * n ^ 2 : ℤ) < ∑ v ∈ T_min, (relDim v : ℤ) := by
    have hconst : (T_min.card * n ^ 2 : ℤ) = ∑ _v ∈ T_min, (n ^ 2 : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_lt_sum (fun v hv ↦ Nat.cast_le.mpr (hMinDimGe v hv))
      ⟨v₀, hv₀, Nat.cast_lt.mpr hv₀_dim⟩
  refine ⟨?_, ?_⟩
  · rw [hH0, hH0D, oddArchSum_int F h2 n, Finset.sum_union hdisjQ, Finset.sum_union hdisjT,
      hCrisEll, hsumQ] at hGW; linarith
  · simp only [localFramedKrullDim, patchedDiamondKrullDim, T, Finset.sum_union hdisjT,
      Finset.card_union_of_disjoint hdisjT, hEllDim]; push_cast; linarith

end PatchingComplex

end PatchingDimensionBalance

/-! ### 5. Concrete Ground Realizations and Sharpness Checks -/

section GroundRealizations

example : Module.finrank ℚ (principalCentralizer 4 ℚ) = 4 ∧
    Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ ⧸ (principalCentralizer 4 ℚ).toSubmodule) +
      Module.finrank ℚ (steinbergFrobSubmodule 4 (7 : ℚ)) = 16 :=
  ⟨(finrank_steinberg_orbit_add_frob 4 ℚ 7).1, (finrank_steinberg_orbit_add_frob 4 ℚ 7).2.2⟩

example : let χ : Fin 4 → ZMod 5 := ![1, 1, 2, 2]
    IsSeparatedInertialType χ ∧
      Module.finrank (ZMod 5) (Matrix (Fin 4) (Fin 4) (ZMod 5) ⧸ (tameLeviSubalgebra χ).toSubmodule)
        + Module.finrank (ZMod 5) (tameLeviSubalgebra χ) = 16 :=
  ⟨isSeparatedInertialType_field _, (finrank_tameOrbit_add_levi _).1⟩

example :
    let M : InertiaFrobModule (ZMod 5) (ZMod 5) := ⟨2, (2 : ZMod 5) • LinearMap.id, 0⟩
    let hT := isTameInertiaFrob_of_inertiaOp_eq_zero M rfl
    Module.finrank (ZMod 5) (minimalTameCocycleSubmodule M hT) = 1 ∧
      Module.finrank (ZMod 5) (tameCocycleSubmodule M) = 2 ∧
      minimalTameCocycleSubmodule M hT ≠ ⊤ := by
  intro M hT
  have hq : IsUnit M.qv := isUnit_iff_ne_zero.mpr (by decide : (2 : ZMod 5) ≠ 0)
  have hshift : inertiaFrobShift M M.qv = 0 :=
    LinearMap.ext fun x ↦ sub_self ((2 : ZMod 5) * x)
  have hdual : Module.finrank (ZMod 5) (tateDualH0Submodule M hT) = 1 := by
    rw [← finrank_ramifiedTarget_eq_tateDualH0 M hT,
      show ramifiedTargetSubmodule M hT = ⊤ from Submodule.eq_top_iff'.mpr fun q ↦ by
        obtain ⟨v, rfl⟩ := inertiaCoinvariantsMk_surjective M q
        exact (mk_mem_ramifiedTarget_iff M hT v).mpr ⟨0, by rw [hshift]; rfl⟩, finrank_top]
    have hq0 := Submodule.finrank_quotient_add_finrank (LinearMap.range M.inertiaOp)
    have hb : Module.finrank (ZMod 5) (LinearMap.range M.inertiaOp) = 0 := by
      rw [LinearMap.range_eq_bot.mpr rfl, finrank_bot]
    rw [hb, add_zero, Module.finrank_self] at hq0; exact hq0
  refine ⟨by rw [finrank_minimalTameCocycleSubmodule M hT hq, Module.finrank_self],
    by rw [finrank_tameCocycleSubmodule M hT hq, hdual, Module.finrank_self], fun hEq ↦ ?_⟩
  rw [(minimalTameCocycleSubmodule_eq_top_iff M hT hq).mp hEq, finrank_bot] at hdual; omega

example : localFramedKrullDim ({0, 1, 2} : Finset ℕ) (fun v ↦ if v = 0 then 12 else 9) +
      ((5 * 1 : ℤ) - 1 - 3) = patchedDiamondKrullDim ({0, 1, 2} : Finset ℕ) 3 1 5 1 := by decide

end GroundRealizations

end PaperLib.GaloisDeformation.ThornePatching
