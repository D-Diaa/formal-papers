/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.AlgebraicTopology.DGLocalSystem.Transport

import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso

/-!
# Functoriality and Quasi-Isomorphism Invariance of Finite Twisted Cochain Complexes

Develops `R`-linear functoriality, filtration/associated-graded compatibility, quasi-isomorphism
invariance, and lifting-function independence for finite twisted cochain complexes over an
internally `ℤ`-graded differential graded `R`-algebra `(A, dA)`:

- `PaperLib.HomologicalAlgebra.shiftedModuleComplexMap` and
  `PaperLib.TwistingCocycle.twistedCochainComplexMap` assemble into the `R`-linear functor
  `PaperLib.TwistingCocycle.twistedCochainComplexFunctor`, preserving `twistedIndexSubobject` and
  intertwining the index-filtration projections and associated-graded splitting maps.
- Identifying `m.toRowFinite.coefficientCochainComplex hM` with `m.twistedCochainComplex dM hM`
  naturally via `PaperLib.TwistingCocycle.toRowFiniteCochainComplexIso` and
  `PaperLib.TwistingCocycle.toRowFiniteCochainComplexIso_hom_naturality` yields
  `PaperLib.TwistingCocycle.quasiIso_twistedCochainComplexMap` and
  `PaperLib.TwistingCocycle.twistedHomologyIsoOfQuasiIso`.
- Applying twisted quasi-isomorphism invariance to `liftingLocalSystemRoof` gives the canonical
  lifting-function comparison isomorphism `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso`,
  characterized via `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso_eq` and satisfying
  reflexivity, symmetry, and transitivity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.HomologicalAlgebra.shiftedModuleComplexMap`: induced cochain map on shifted underlying
  complexes `shiftedModuleComplex hM p`.
* `PaperLib.TwistingCocycle.twistedCochainComplexMap`: induced cochain map on finite twisted
  cochain complexes `m.twistedCochainComplex dM hM`.
* `PaperLib.TwistingCocycle.twistedCochainComplexFunctor`: `R`-linear functor
  `DGRightModuleCat hA ⥤ CochainComplex (ModuleCat R) ℤ` assigning `m.twistedCochainComplex`.
* `PaperLib.TwistingCocycle.twistedIndexCochainComplexHom`: restriction of
  `twistedCochainComplexMap` to each index-filtration stage `F_p`.
* `PaperLib.TwistingCocycle.toRowFiniteCochainComplexIso`: canonical cochain isomorphism
  `m.toRowFinite.coefficientCochainComplex hM ≅ m.twistedCochainComplex dM hM`.
* `PaperLib.TwistingCocycle.twistedHomologyIsoOfQuasiIso` and
  `PaperLib.TwistingCocycle.twistedFunctorHomologyIso`: homology isomorphisms induced by DG right
  module quasi-isomorphisms.
* `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso`: canonical comparison isomorphism on
  twisted fibration homology between any two transitive Moore lifting functions.

## Main results

* `PaperLib.TwistingCocycle.instAdditiveTwistedCochainComplexFunctor`,
  `PaperLib.TwistingCocycle.instLinearTwistedCochainComplexFunctor`: additivity and `R`-linearity
  of `twistedCochainComplexFunctor`.
* `PaperLib.TwistingCocycle.twistedIndexCochainComplexHom_proj`,
  `PaperLib.TwistingCocycle.indexGradedPieceEval_comp_shiftedModuleComplexMap`,
  `PaperLib.TwistingCocycle.indexGradedPieceSingle_comp_twistedCochainComplexMap`,
  `PaperLib.TwistingCocycle.twistedIndexSubobject_le_pullback`,
  `PaperLib.TwistingCocycle.exists_twistedIndexSubobject_le`: compatibility with the index
  filtration and associated-graded splitting.
* `PaperLib.TwistingCocycle.toRowFiniteCochainComplexIso_hom_naturality`,
  `PaperLib.TwistingCocycle.quasiIso_twistedCochainComplexMap`: naturality of the row-finite
  comparison isomorphism and quasi-isomorphism invariance of finite twisted cochain complexes.
* `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso_eq`,
  `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso_self`,
  `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso_symm`,
  `PaperLib.HomologicalAlgebra.liftingTwistedHomologyIso_trans`: transport factorization and
  groupoid laws for lifting-function comparison isomorphisms.

## References

* A. I. Bondal and M. M. Kapranov, *Enhanced Triangulated Categories*, Mathematics of the
  USSR-Sbornik 70 (1991), no. 1, 93--107, doi:10.1070/sm1991v070n01abeh001253.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, ISBN 0-521-43500-5, doi:10.1017/cbo9781139644136.
* J. McCleary, *A User's Guide to Spectral Sequences* (2000), 2nd ed., Cambridge Studies in
  Advanced Mathematics 58, Cambridge University Press, ISBN 0-521-56759-9,
  doi:10.1017/cbo9780511626289.

## Tags

homological algebra, twisted complex, twisting cocycle, differential graded module,
quasi-isomorphism, local system, Moore lifting function
-/

public noncomputable section

namespace PaperLib.HomologicalAlgebra

open CategoryTheory ContinuousMap MulOpposite TauCeti

section ShiftedModuleComplexMap

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M N Q : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup Q] [Module R Q] [Module Aᵐᵒᵖ Q] [IsScalarTower R Aᵐᵒᵖ Q]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {𝒬 : ℤ → Submodule R Q} [DirectSum.Decomposition 𝒬]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒬]
  {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dQ : Q →ₗ[R] Q}

private def shiftedModuleComplexMapX (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN)
    (φ : DGRightModuleHom hM hN) (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n →ₗ[R]
      (shiftedModuleComplex.{uR, uA, uM, uP} hN p).X n :=
  (shiftedModuleComplexXEquiv hN p n).symm.toLinearMap ∘ₗ
    ((φ.toLinearMap.restrictScalars R ∘ₗ (ℳ (n + p)).subtype).codRestrict (𝒩 (n + p))
      fun x ↦ GradedFunLike.map_mem φ x.2) ∘ₗ (shiftedModuleComplexXEquiv hM p n).toLinearMap

private theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMapX (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (p n : ℤ)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n
        (shiftedModuleComplexMapX.{uR, uA, uM, uP} hM hN φ p n α) : N) =
      φ (shiftedModuleComplexXEquiv hM p n α) := by
  simp only [shiftedModuleComplexMapX, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Cochain map on shifted underlying complexes `shiftedModuleComplex hM p` induced by `φ`. -/
def shiftedModuleComplexMap (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN)
    (φ : DGRightModuleHom hM hN) (p : ℤ) :
    shiftedModuleComplex.{uR, uA, uM, uP} hM p ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hN p where
  f n := ModuleCat.ofHom (shiftedModuleComplexMapX.{uR, uA, uM, uP} hM hN φ p n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (shiftedModuleComplexXEquiv hN p (i + 1)).injective (Subtype.ext ?_))
    change (shiftedModuleComplexXEquiv hN p (i + 1)
        (((shiftedModuleComplex.{uR, uA, uM, uP} hN p).d i (i + 1)).hom
          (shiftedModuleComplexMapX.{uR, uA, uM, uP} hM hN φ p i α)) : N) =
      shiftedModuleComplexXEquiv hN p (i + 1)
        (shiftedModuleComplexMapX.{uR, uA, uM, uP} hM hN φ p (i + 1)
          (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d i (i + 1)).hom α))
    rw [shiftedModuleComplexXEquiv_d, shiftedModuleComplexXEquiv_shiftedModuleComplexMapX,
      shiftedModuleComplexXEquiv_shiftedModuleComplexMapX, shiftedModuleComplexXEquiv_d,
      DGRightModuleHom.map_d]

/-- Under `shiftedModuleComplexXEquiv`, `shiftedModuleComplexMap hM hN φ p` acts degreewise by
`φ`. -/
@[simp, grind =] theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f
    (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n
        (((shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p).f n).hom α) : N) =
      φ (shiftedModuleComplexXEquiv hM p n α) :=
  shiftedModuleComplexXEquiv_shiftedModuleComplexMapX hM hN φ p n α

/-- The identity DG right module morphism induces the identity on `shiftedModuleComplex hM p`. -/
@[simp] theorem shiftedModuleComplexMap_id (hM : IsDGRightModule hA ℳ dM) (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hM (DGRightModuleHom.id hM) p =
      𝟙 (shiftedModuleComplex.{uR, uA, uM, uP} hM p) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun α ↦
    (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext <| by
      rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f, DGRightModuleHom.id_apply]; rfl))

/-- `shiftedModuleComplexMap` preserves composition of morphisms of DG right modules. -/
theorem shiftedModuleComplexMap_comp (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN)
    (hQ : IsDGRightModule hA 𝒬 dQ) (φ : DGRightModuleHom hM hN) (ψ : DGRightModuleHom hN hQ)
    (p : ℤ) : shiftedModuleComplexMap.{uR, uA, uM, uP} hM hQ (ψ.comp φ) p =
      shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p ≫
        shiftedModuleComplexMap.{uR, uA, uM, uP} hN hQ ψ p :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun α ↦
    (shiftedModuleComplexXEquiv hQ p n).injective (Subtype.ext <| by
      change (shiftedModuleComplexXEquiv hQ p n
          (((shiftedModuleComplexMap.{uR, uA, uM, uP} hM hQ (ψ.comp φ) p).f n).hom α) : Q) =
        shiftedModuleComplexXEquiv hQ p n
          (((shiftedModuleComplexMap.{uR, uA, uM, uP} hN hQ ψ p).f n).hom
            (((shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p).f n).hom α))
      simp))

end ShiftedModuleComplexMap

end PaperLib.HomologicalAlgebra

namespace PaperLib.TwistingCocycle

open CategoryTheory ContinuousMap MulOpposite PaperLib.HomologicalAlgebra TauCeti

section Functoriality

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M N Q : Type uM} {P : Type uP} [CommRing R] [Ring A]
  [Algebra R A] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] [AddCommGroup Q]
  [Module R Q] [Module Aᵐᵒᵖ Q] [IsScalarTower R Aᵐᵒᵖ Q] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {𝒬 : ℤ → Submodule R Q} [DirectSum.Decomposition 𝒬]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒬]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
  {dQ : Q →ₗ[R] Q} [Fintype P] (m : TauCeti.TwistingCocycle 𝒜 dA P ind)

private def piMapLinear (P : Type uP) (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) : (P → M) →ₗ[R] (P → N) :=
  { toFun := fun g x ↦ φ (g x), map_add' := fun g₁ g₂ ↦ funext fun x ↦ map_add φ (g₁ x) (g₂ x),
    map_smul' := fun r g ↦ funext fun x ↦ φ.toLinearMap.map_smul_of_tower r (g x) }

private theorem twistedDifferential_comp (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (g : P → M) (y : P) :
    twistedDifferential m.m 𝒩 dN (fun x ↦ φ (g x)) y = φ (twistedDifferential m.m ℳ dM g y) := by
  have hkoszul : ∀ x : M, (InternalGrading.ofDecomposition 𝒩).koszulTwist 1 (φ x) =
      φ ((InternalGrading.ofDecomposition ℳ).koszulTwist 1 x) := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous q α =>
      rw [koszulTwist_one_eq_negOnePow_smul (R := R) (GradedFunLike.map_mem φ α.2),
        koszulTwist_one_eq_negOnePow_smul (R := R) α.2, Units.smul_def, Units.smul_def, map_zsmul]
    | add α β hα hβ => simp only [map_add, hα, hβ]
  rw [twistedDifferential_apply, twistedDifferential_apply, map_add, DGRightModuleHom.map_d,
    map_sum]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hkoszul]

private def mkTwistedMap {C₁ C₂ : CochainComplex (ModuleCat.{max uP uM} R) ℤ}
    {S₁ : ℤ → Submodule R (P → M)} {S₂ : ℤ → Submodule R (P → N)}
    (e₁ : ∀ n, C₁.X n ≃ₗ[R] S₁ n) (e₂ : ∀ n, C₂.X n ≃ₗ[R] S₂ n)
    (hd₁ : ∀ i g, (e₁ (i + 1) ((C₁.d i (i + 1)).hom g) : P → M) =
      twistedDifferential m.m ℳ dM (e₁ i g))
    (hd₂ : ∀ i g, (e₂ (i + 1) ((C₂.d i (i + 1)).hom g) : P → N) =
      twistedDifferential m.m 𝒩 dN (e₂ i g))
    (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN)
    (hmem : ∀ {n g}, g ∈ S₁ n → piMapLinear P hM hN φ g ∈ S₂ n) : C₁ ⟶ C₂ where
  f n := ModuleCat.ofHom <| (e₂ n).symm.toLinearMap ∘ₗ
    (piMapLinear P hM hN φ).restrict (fun _ hg ↦ hmem hg) ∘ₗ (e₁ n).toLinearMap
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ (e₂ (i + 1)).injective (Subtype.ext ?_))
    funext y; simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.restrict_apply, hd₁, hd₂,
      piMapLinear]
    exact twistedDifferential_comp m hM hN φ _ y

/-- Cochain map between finite twisted cochain complexes induced by `φ : DGRightModuleHom hM hN`. -/
def twistedCochainComplexMap (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN)
    (φ : DGRightModuleHom hM hN) :
    m.twistedCochainComplex dM hM ⟶ m.twistedCochainComplex dN hN :=
  mkTwistedMap m (twistedCochainComplexXEquiv m.mem_graded m.twisting hM)
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN)
    (fun i g ↦ funext fun y ↦ by simp [twistedCochainComplexXEquiv_d])
    (fun i g ↦ funext fun y ↦ by simp [twistedCochainComplexXEquiv_d]) hM hN φ fun hg ↦ by
      rw [mem_twistedTotalGrading_iff] at hg ⊢; exact fun x ↦ GradedFunLike.map_mem φ (hg x)

/-- Under `twistedCochainComplexXEquiv`, `twistedCochainComplexMap` acts coordinatewise by `φ`. -/
@[simp, grind =] theorem twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply
    (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN)
    (n : ℤ) (g : (m.twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n
      (((twistedCochainComplexMap m hM hN φ).f n).hom g) : P → N) =
      fun x ↦ φ ((twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g : P → M) x) := by
  funext x; simp [twistedCochainComplexMap, mkTwistedMap, piMapLinear]

/-- The identity DG right module morphism induces the identity on `m.twistedCochainComplex`. -/
@[simp] theorem twistedCochainComplexMap_id (hM : IsDGRightModule hA ℳ dM) :
    twistedCochainComplexMap m hM hM (DGRightModuleHom.id hM) = 𝟙 (m.twistedCochainComplex dM hM) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).injective (Subtype.ext (by simp)))

/-- `twistedCochainComplexMap` preserves composition of morphisms of DG right modules. -/
theorem twistedCochainComplexMap_comp (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (hQ : IsDGRightModule hA 𝒬 dQ)
    (φ : DGRightModuleHom hM hN) (ψ : DGRightModuleHom hN hQ) :
    twistedCochainComplexMap m hM hQ (ψ.comp φ) =
      twistedCochainComplexMap m hM hN φ ≫ twistedCochainComplexMap m hN hQ ψ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hQ n).injective (Subtype.ext (by simp)))

/-- The zero morphism of DG right modules induces the zero twisted cochain map. -/
@[simp] theorem twistedCochainComplexMap_zero (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) : twistedCochainComplexMap m hM hN 0 = 0 :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n).injective (Subtype.ext <| by
      funext x; simp))

/-- `twistedCochainComplexMap` is additive in morphisms of DG right modules. -/
@[simp] theorem twistedCochainComplexMap_add (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ ψ : DGRightModuleHom hM hN) :
    twistedCochainComplexMap m hM hN (φ + ψ) =
      twistedCochainComplexMap m hM hN φ + twistedCochainComplexMap m hM hN ψ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n).injective (Subtype.ext <| by
      funext x; simp))

/-- `twistedCochainComplexMap` is `R`-linear in morphisms of DG right modules. -/
@[simp] theorem twistedCochainComplexMap_smul (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (r : R) (φ : DGRightModuleHom hM hN) :
    twistedCochainComplexMap m hM hN (r • φ) = r • twistedCochainComplexMap m hM hN φ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n).injective (Subtype.ext <| by
      funext x; simp))

/-- Functor `DGRightModuleCat hA ⥤ CochainComplex (ModuleCat R) ℤ` of `m.twistedCochainComplex`. -/
@[expose] def twistedCochainComplexFunctor :
    DGRightModuleCat.{uR, uA, uM} hA ⥤ CochainComplex (ModuleCat.{max uP uM} R) ℤ :=
  { obj := fun M ↦ m.twistedCochainComplex M.differential M.isDGRightModule,
    map := fun φ ↦ twistedCochainComplexMap m _ _ φ,
    map_id := fun M ↦ twistedCochainComplexMap_id m M.isDGRightModule,
    map_comp := fun φ ψ ↦ twistedCochainComplexMap_comp m _ _ _ φ ψ }

/-- On objects, `twistedCochainComplexFunctor` sends `M` to `m.twistedCochainComplex`. -/
@[simp] theorem twistedCochainComplexFunctor_obj (M : DGRightModuleCat.{uR, uA, uM} hA) :
    (twistedCochainComplexFunctor m).obj M =
      m.twistedCochainComplex M.differential M.isDGRightModule := rfl

/-- On morphisms, `twistedCochainComplexFunctor` sends `φ` to `twistedCochainComplexMap m`. -/
@[simp] theorem twistedCochainComplexFunctor_map {M N : DGRightModuleCat.{uR, uA, uM} hA}
    (φ : M ⟶ N) : (twistedCochainComplexFunctor m).map φ =
      twistedCochainComplexMap m M.isDGRightModule N.isDGRightModule φ := rfl

/-- `twistedCochainComplexFunctor` is an additive functor. -/
instance instAdditiveTwistedCochainComplexFunctor :
    (twistedCochainComplexFunctor m (hA := hA)).Additive where
  map_add := twistedCochainComplexMap_add m _ _ _ _

/-- `twistedCochainComplexFunctor` is an `R`-linear functor. -/
instance instLinearTwistedCochainComplexFunctor :
    (twistedCochainComplexFunctor m (hA := hA)).Linear R where
  map_smul φ r := twistedCochainComplexMap_smul m _ _ r φ

/-- Restriction of `twistedCochainComplexMap` to the `p`-th index-filtration subcomplexes. -/
def twistedIndexCochainComplexHom (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN)
    (φ : DGRightModuleHom hM hN) (p : ℤ) :
    m.twistedIndexCochainComplex hM p ⟶ m.twistedIndexCochainComplex hN p :=
  mkTwistedMap m (m.twistedIndexCochainComplexXEquiv hM p) (m.twistedIndexCochainComplexXEquiv hN p)
    (fun i g ↦ funext fun y ↦ by simp [TauCeti.TwistingCocycle.twistedIndexCochainComplexXEquiv_d])
    (fun i g ↦ funext fun y ↦ by simp [TauCeti.TwistingCocycle.twistedIndexCochainComplexXEquiv_d])
    hM hN φ fun {n g} hg ↦ by
      rw [mem_twistedIndexGrading_iff] at hg ⊢
      exact ⟨fun x hx ↦ by change φ (g x) = 0; rw [hg.1 x hx, map_zero],
        fun x ↦ GradedFunLike.map_mem φ (hg.2 x)⟩

/-- Under `twistedIndexCochainComplexXEquiv`, `twistedIndexCochainComplexHom` acts coordinatewise
by `φ`. -/
@[simp, grind =] theorem twistedIndexCochainComplexHom_apply (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (p n : ℤ)
    (g : (m.twistedIndexCochainComplex hM p).X n) : (m.twistedIndexCochainComplexXEquiv hN p n
      (((twistedIndexCochainComplexHom m hM hN φ p).f n).hom g) : P → N) =
      fun x ↦ φ ((m.twistedIndexCochainComplexXEquiv hM p n g : P → M) x) := by
  funext x; simp [twistedIndexCochainComplexHom, mkTwistedMap, piMapLinear]

/-- `twistedIndexCochainComplexHom` commutes with the inclusion `twistedIndexCochainComplexι` of
the `p`-th filtration stage into the ambient twisted cochain complex. -/
@[reassoc (attr := simp)] theorem twistedIndexCochainComplexHom_ι (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (p : ℤ) :
    twistedIndexCochainComplexHom m hM hN φ p ≫ m.twistedIndexCochainComplexι hN p =
      m.twistedIndexCochainComplexι hM p ≫ twistedCochainComplexMap m hM hN φ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n).injective (Subtype.ext (by simp)))

/-- On the index filtration stage `F_p`, `twistedIndexCochainComplexHom` intertwines the cokernel
projection `F_p ⟶ F_p / F_{p-1}` onto the zero-cocycle associated graded piece with
`twistedCochainComplexMap` on generators of index `p`. -/
@[reassoc (attr := simp)] theorem twistedIndexCochainComplexHom_proj (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (p : ℤ) :
    twistedIndexCochainComplexHom m hM hN φ p ≫ m.twistedIndexCochainComplexProj dN hN p =
      m.twistedIndexCochainComplexProj dM hM p ≫
        twistedCochainComplexMap
          (0 : TauCeti.TwistingCocycle 𝒜 dA {x : P // ind x = p} fun x ↦ ind x) hM hN φ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    (twistedCochainComplexXEquiv (TauCeti.TwistingCocycle.mem_graded 0)
      (TauCeti.TwistingCocycle.twisting 0) hN n).injective (Subtype.ext (by ext; simp)))

/-- On the associated graded piece `indexGradedPieceComplex`, `twistedCochainComplexMap` commutes
with evaluation at each generator `x` of index `p` via `shiftedModuleComplexMap`. -/
@[reassoc (attr := simp)] theorem indexGradedPieceEval_comp_shiftedModuleComplexMap
    (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN)
    {p : ℤ} (x : {x : P // ind x = p}) :
    twistedCochainComplexMap
        (0 : TauCeti.TwistingCocycle 𝒜 dA {x : P // ind x = p} fun x ↦ ind x) hM hN φ
        ≫ indexGradedPieceEval hN ind x =
      indexGradedPieceEval hM ind x ≫ shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦
    (shiftedModuleComplexXEquiv hN p n).injective (Subtype.ext ?_))
  change (shiftedModuleComplexXEquiv hN p n
      (((indexGradedPieceEval hN ind x).f n).hom
        (((twistedCochainComplexMap
          (0 : TauCeti.TwistingCocycle 𝒜 dA {x : P // ind x = p} fun x ↦ ind x)
          hM hN φ).f n).hom f)) : N) =
    shiftedModuleComplexXEquiv hN p n
      (((shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p).f n).hom
        (((indexGradedPieceEval hM ind x).f n).hom f))
  rw [shiftedModuleComplexXEquiv_indexGradedPieceEval_f,
    shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f,
    shiftedModuleComplexXEquiv_indexGradedPieceEval_f]
  exact congrFun (twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply
    (0 : TauCeti.TwistingCocycle 𝒜 dA {x : P // ind x = p} fun x ↦ ind x) hM hN φ n f) x

/-- On the associated graded piece `indexGradedPieceComplex`, `twistedCochainComplexMap` commutes
with insertion of each summand `x` of index `p` via `shiftedModuleComplexMap`. -/
@[reassoc (attr := simp)] theorem indexGradedPieceSingle_comp_twistedCochainComplexMap
    [DecidableEq P] (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN)
    (φ : DGRightModuleHom hM hN) {p : ℤ} (x : {x : P // ind x = p}) :
    indexGradedPieceSingle hM ind x ≫
        twistedCochainComplexMap
          (0 : TauCeti.TwistingCocycle 𝒜 dA {x : P // ind x = p} fun x ↦ ind x) hM hN φ =
      shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p ≫ indexGradedPieceSingle hN ind x := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun α ↦
    (indexGradedPieceComplexXEquiv hN ind p n).injective (Subtype.ext ?_))
  change (indexGradedPieceComplexXEquiv hN ind p n
      (((twistedCochainComplexMap
        (0 : TauCeti.TwistingCocycle 𝒜 dA {x : P // ind x = p} fun x ↦ ind x)
        hM hN φ).f n).hom (((indexGradedPieceSingle hM ind x).f n).hom α)) :
        {x : P // ind x = p} → N) =
    indexGradedPieceComplexXEquiv hN ind p n
      (((indexGradedPieceSingle hN ind x).f n).hom
        (((shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN φ p).f n).hom α))
  funext y
  rw [twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    indexGradedPieceComplexXEquiv_indexGradedPieceSingle_f,
    indexGradedPieceComplexXEquiv_indexGradedPieceSingle_f,
    shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f]
  by_cases hy : y = x <;> simp [hy]

/-- `twistedCochainComplexMap` preserves `twistedIndexSubobject` under subobject pullback. -/
theorem twistedIndexSubobject_le_pullback (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (p : ℤ) :
    m.twistedIndexSubobject hM p ≤
      (Subobject.pullback (twistedCochainComplexMap m hM hN φ)).obj
        (m.twistedIndexSubobject hN p) := by
  rw [m.twistedIndexSubobject_eq_mk, m.twistedIndexSubobject_eq_mk]
  exact Subobject.le_pullback_of_comm (twistedCochainComplexMap m hM hN φ)
    ((Subobject.underlyingIso (m.twistedIndexCochainComplexι hM p)).hom ≫
      twistedIndexCochainComplexHom m hM hN φ p ≫
      (Subobject.underlyingIso (m.twistedIndexCochainComplexι hN p)).inv) (by simp)

/-- `twistedCochainComplexMap` preserves `twistedIndexSubobject` under `Subobject.exists`. -/
theorem exists_twistedIndexSubobject_le (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) (p : ℤ) :
    (Subobject.exists (twistedCochainComplexMap m hM hN φ)).obj (m.twistedIndexSubobject hM p) ≤
      m.twistedIndexSubobject hN p :=
  ((Subobject.existsPullbackAdj (twistedCochainComplexMap m hM hN φ)).gc _ _).2
    (twistedIndexSubobject_le_pullback m hM hN φ p)

private def toRowFiniteCochainComplexXEquiv (hM : IsDGRightModule hA ℳ dM) (n : ℤ) :
    (m.toRowFinite.coefficientCochainComplex hM).X n ≃ₗ[R] (m.twistedCochainComplex dM hM).X n :=
  (eqToIso (m.toRowFinite.coefficientCochainComplex_X hM n)).toLinearEquiv.trans <|
    ((Finsupp.linearEquivFunOnFinite R M P).ofSubmodules _ _ <| by
      ext g; constructor
      · rintro ⟨f, hf, rfl⟩
        exact (mem_rowFiniteTotalGrading_iff_twistedTotalGrading ℳ ind n f).mp hf
      · exact fun hg ↦ ⟨(Finsupp.linearEquivFunOnFinite R M P).symm g,
          (mem_rowFiniteTotalGrading_iff_twistedTotalGrading ℳ ind n _).mpr (by simpa using hg),
          (Finsupp.linearEquivFunOnFinite R M P).apply_symm_apply g⟩).trans
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).symm

/-- Isomorphism identifying `m.toRowFinite.coefficientCochainComplex hM` with
`m.twistedCochainComplex dM hM`. -/
def toRowFiniteCochainComplexIso (hM : IsDGRightModule hA ℳ dM) :
    m.toRowFinite.coefficientCochainComplex hM ≅ m.twistedCochainComplex dM hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (toRowFiniteCochainComplexXEquiv m hM n).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun g ↦
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM (i + 1)).injective
          (Subtype.ext ?_))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_coe, toRowFiniteCochainComplexXEquiv,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.ofSubmodules_apply,
        twistedCochainComplexXEquiv_d]
      rw [m.toRowFinite.coefficientCochainComplex_d hM i]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
      rw [show ∀ (z : rowFiniteTotalGrading ℳ ind (i + 1)),
          (eqToIso (m.toRowFinite.coefficientCochainComplex_X hM (i + 1))).toLinearEquiv
            ((eqToHom (m.toRowFinite.coefficientCochainComplex_X hM (i + 1)).symm).hom z) = z from
        fun z ↦ (eqToIso (m.toRowFinite.coefficientCochainComplex_X hM (i + 1))).inv_hom_id_apply z]
      simp only [LinearMap.restrict_apply]
      rw [m.toRowFinite.linearEquivFunOnFinite_coefficientDifferential hM,
        show (fun x y ↦ m.toRowFinite.m x y) = m.m from
          funext fun x ↦ funext fun y ↦ m.toRowFinite_m x y]; rfl

/-- Under `twistedCochainComplexXEquiv`, `(toRowFiniteCochainComplexIso m hM).hom` sends a
row-finite cochain `g` to its underlying function `P → M`. -/
@[simp] theorem twistedCochainComplexXEquiv_toRowFiniteCochainComplexIso_hom_f_apply
    (hM : IsDGRightModule hA ℳ dM) (n : ℤ)
    (g : (m.toRowFinite.coefficientCochainComplex hM).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (((toRowFiniteCochainComplexIso m hM).hom.f n).hom g) : P → M) =
      fun x ↦ ((eqToIso (m.toRowFinite.coefficientCochainComplex_X hM n)).toLinearEquiv g :
        P →₀ M) x := by
  funext x
  simp [toRowFiniteCochainComplexIso, toRowFiniteCochainComplexXEquiv]

/-- The row-finite comparison isomorphism `toRowFiniteCochainComplexIso` is natural in morphisms of
DG right modules. -/
@[reassoc (attr := simp)] theorem toRowFiniteCochainComplexIso_hom_naturality
    (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (φ : DGRightModuleHom hM hN) :
    m.toRowFinite.coefficientCochainComplexMap hM hN φ ≫
        (toRowFiniteCochainComplexIso m hN).hom =
      (toRowFiniteCochainComplexIso m hM).hom ≫ twistedCochainComplexMap m hM hN φ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n).injective (Subtype.ext ?_))
  let g₀ : rowFiniteTotalGrading ℳ ind n :=
    (eqToIso (m.toRowFinite.coefficientCochainComplex_X hM n)).toLinearEquiv g
  have h1 := m.toRowFinite.coefficientCochainComplexMap_f_apply hM hN φ n g₀
  have hg₀ : eqToHom (m.toRowFinite.coefficientCochainComplex_X hM n).symm g₀ = g :=
    (eqToIso (m.toRowFinite.coefficientCochainComplex_X hM n)).hom_inv_id_apply g
  rw [hg₀] at h1; funext x
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    twistedCochainComplexXEquiv_toRowFiniteCochainComplexIso_hom_f_apply]
  exact congrArg (fun f : P →₀ N ↦ f x) h1

/-- Quasi-isomorphisms of DG right modules induce quasi-isomorphisms of finite twisted complexes. -/
theorem quasiIso_twistedCochainComplexMap (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) {φ : DGRightModuleHom hM hN} (hφ : φ.IsQuasiIso) :
    QuasiIso (twistedCochainComplexMap m hM hN φ) := by
  obtain ⟨p₀, hp₀⟩ := Finite.exists_ge ind
  have hwf : WellFounded fun y x ↦ y ∈ (m.toRowFinite.m x).support :=
    m.toRowFinite.wellFounded_mem_support
      (fun x y hxy ↦ (m.toRowFinite_m x y).trans (m.one_sided x y hxy)) hp₀
  have : QuasiIso (m.toRowFinite.coefficientCochainComplexMap hM hN φ) :=
    m.toRowFinite.quasiIso_coefficientCochainComplexMap hM hN hwf hφ
  rw [show twistedCochainComplexMap m hM hN φ = (toRowFiniteCochainComplexIso m hM).inv ≫
      m.toRowFinite.coefficientCochainComplexMap hM hN φ ≫
        (toRowFiniteCochainComplexIso m hN).hom by
      rw [toRowFiniteCochainComplexIso_hom_naturality, Iso.inv_hom_id_assoc]]
  infer_instance

/-- Homology isomorphism on finite twisted complexes induced by a DG quasi-isomorphism `φ`. -/
@[expose] def twistedHomologyIsoOfQuasiIso (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) {φ : DGRightModuleHom hM hN} (hφ : φ.IsQuasiIso) (q : ℤ) :
    (m.twistedCochainComplex dM hM).homology q ≅ (m.twistedCochainComplex dN hN).homology q :=
  have := quasiIso_twistedCochainComplexMap m hM hN hφ
  isoOfQuasiIsoAt (twistedCochainComplexMap m hM hN φ) q

/-- The forward morphism of `twistedHomologyIsoOfQuasiIso` is `HomologicalComplex.homologyMap`. -/
@[simp] theorem twistedHomologyIsoOfQuasiIso_hom (hM : IsDGRightModule hA ℳ dM)
    (hN : IsDGRightModule hA 𝒩 dN) {φ : DGRightModuleHom hM hN} (hφ : φ.IsQuasiIso) (q : ℤ) :
    (twistedHomologyIsoOfQuasiIso m hM hN hφ q).hom =
      HomologicalComplex.homologyMap (twistedCochainComplexMap m hM hN φ) q := rfl

/-- Bundled-object homology isomorphism induced by a quasi-isomorphism `φ : M₁ ⟶ M₂`. -/
@[expose] def twistedFunctorHomologyIso {M₁ M₂ : DGRightModuleCat.{uR, uA, uM} hA} {φ : M₁ ⟶ M₂}
    (hφ : DGRightModuleCat.IsQuasiIso φ) (q : ℤ) :
    ((twistedCochainComplexFunctor m).obj M₁).homology q ≅
      ((twistedCochainComplexFunctor m).obj M₂).homology q :=
  twistedHomologyIsoOfQuasiIso m M₁.isDGRightModule M₂.isDGRightModule hφ q

end Functoriality

end PaperLib.TwistingCocycle

namespace PaperLib.HomologicalAlgebra

open CategoryTheory ContinuousMap MulOpposite TauCeti

section LiftingIndependence

universe u uP

variable {E B R : Type u} [TopologicalSpace E] [TopologicalSpace B] [CommRing R] {p : C(E, B)}
  {P : Type uP} [Fintype P] {ind : P → ℤ}

/-- Canonical isomorphism on twisted homology comparing any two transitive Moore lifting functions
`Φ₀, Φ₁` of `p : C(E, B)` via `liftingLocalSystemRoof hΦ₀ hΦ₁ b`. -/
def liftingTwistedHomologyIso {b : B} (m : LoopTwistingCocycle B b R P ind)
    {Φ₀ Φ₁ : MooreLiftingFunction p} (hΦ₀ : Φ₀.IsTransitive) (hΦ₁ : Φ₁.IsTransitive) (q : ℤ) :
    ((PaperLib.TwistingCocycle.twistedCochainComplexFunctor m
        (hA := loopChain_isDGAlgebra B b R)).obj
      (liftingLocalSystem (R := R) hΦ₀ b)).homology q ≅
      ((PaperLib.TwistingCocycle.twistedCochainComplexFunctor m
          (hA := loopChain_isDGAlgebra B b R)).obj
        (liftingLocalSystem (R := R) hΦ₁ b)).homology q :=
  let rf := liftingLocalSystemRoof (R := R) hΦ₀ hΦ₁ b
  (PaperLib.TwistingCocycle.twistedFunctorHomologyIso m (hA := loopChain_isDGAlgebra B b R)
    ((DGRightModuleCat.quasiIsos_iff rf.s).1 rf.hs) q).symm ≪≫
    PaperLib.TwistingCocycle.twistedFunctorHomologyIso m (hA := loopChain_isDGAlgebra B b R)
      (isQuasiIso_liftingLocalSystemRoof_f hΦ₀ hΦ₁ b) q

/-- `liftingTwistedHomologyIso` factors through the transport quasi-isomorphisms from the
fibration local system `fibrationLocalSystem R p b`. -/
theorem liftingTwistedHomologyIso_eq {b : B} (m : LoopTwistingCocycle B b R P ind)
    {Φ₀ Φ₁ : MooreLiftingFunction p} (hΦ₀ : Φ₀.IsTransitive) (hΦ₁ : Φ₁.IsTransitive) (q : ℤ) :
    liftingTwistedHomologyIso m hΦ₀ hΦ₁ q =
      (PaperLib.TwistingCocycle.twistedFunctorHomologyIso m (hA := loopChain_isDGAlgebra B b R)
        (isQuasiIso_transportLocalSystemHom (R := R) hΦ₀ b) q).symm ≪≫
        PaperLib.TwistingCocycle.twistedFunctorHomologyIso m (hA := loopChain_isDGAlgebra B b R)
          (isQuasiIso_transportLocalSystemHom (R := R) hΦ₁ b) q := by
  let F := PaperLib.TwistingCocycle.twistedCochainComplexFunctor.{u, u, u, uP} m
    (hA := loopChain_isDGAlgebra B b R)
  let rf := liftingLocalSystemRoof (R := R) hΦ₀ hΦ₁ b
  let eApex : (F.obj rf.X').homology q ≅ (F.obj (fibrationLocalSystem R p b)).homology q :=
    (F ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{max uP u} R) (ComplexShape.up ℤ) q).mapIso
      (eqToIso (liftingLocalSystemRoof_X' (R := R) hΦ₀ hΦ₁ b))
  have hleg : ∀ {M : DGLocalSystem B b R} {g : rf.X' ⟶ M} (hg : DGRightModuleCat.IsQuasiIso g)
      {g₀ : fibrationLocalSystem R p b ⟶ M} (hg₀ : DGRightModuleCat.IsQuasiIso g₀),
      g = eqToHom (liftingLocalSystemRoof_X' (R := R) hΦ₀ hΦ₁ b) ≫ g₀ →
      PaperLib.TwistingCocycle.twistedFunctorHomologyIso m
          (hA := loopChain_isDGAlgebra B b R) hg q =
        eApex ≪≫
          PaperLib.TwistingCocycle.twistedFunctorHomologyIso m
            (hA := loopChain_isDGAlgebra B b R) hg₀ q := by
    intro M g hg g₀ hg₀ heq; ext : 1
    change HomologicalComplex.homologyMap (F.map g) q =
      eApex.hom ≫ HomologicalComplex.homologyMap (F.map g₀) q
    rw [heq, F.map_comp, HomologicalComplex.homologyMap_comp]; rfl
  rw [liftingTwistedHomologyIso,
    hleg ((DGRightModuleCat.quasiIsos_iff _).1 rf.hs)
      (isQuasiIso_transportLocalSystemHom (R := R) hΦ₀ b) (liftingLocalSystemRoof_s _ _ _),
    hleg (isQuasiIso_liftingLocalSystemRoof_f (R := R) hΦ₀ hΦ₁ b)
      (isQuasiIso_transportLocalSystemHom (R := R) hΦ₁ b) (liftingLocalSystemRoof_f _ _ _),
    Iso.trans_symm, Iso.trans_assoc, ← Iso.trans_assoc eApex.symm, Iso.symm_self_id, Iso.refl_trans]

/-- Comparing a transitive Moore lifting function with itself gives `Iso.refl`. -/
@[simp] theorem liftingTwistedHomologyIso_self {b : B} (m : LoopTwistingCocycle B b R P ind)
    {Φ₀ : MooreLiftingFunction p} (hΦ₀ : Φ₀.IsTransitive) (q : ℤ) :
    liftingTwistedHomologyIso m hΦ₀ hΦ₀ q = Iso.refl _ := by
  rw [liftingTwistedHomologyIso_eq, Iso.symm_self_id]

/-- Inverting `liftingTwistedHomologyIso m hΦ₀ hΦ₁ q` swaps the two lifting functions. -/
@[simp] theorem liftingTwistedHomologyIso_symm {b : B} (m : LoopTwistingCocycle B b R P ind)
    {Φ₀ Φ₁ : MooreLiftingFunction p} (hΦ₀ : Φ₀.IsTransitive) (hΦ₁ : Φ₁.IsTransitive) (q : ℤ) :
    (liftingTwistedHomologyIso m hΦ₀ hΦ₁ q).symm = liftingTwistedHomologyIso m hΦ₁ hΦ₀ q := by
  rw [liftingTwistedHomologyIso_eq, liftingTwistedHomologyIso_eq, Iso.trans_symm, Iso.symm_symm_eq]

/-- `liftingTwistedHomologyIso` is transitive across three transitive Moore lifting functions. -/
theorem liftingTwistedHomologyIso_trans {b : B} (m : LoopTwistingCocycle B b R P ind)
    {Φ₀ Φ₁ Φ₂ : MooreLiftingFunction p} (hΦ₀ : Φ₀.IsTransitive) (hΦ₁ : Φ₁.IsTransitive)
    (hΦ₂ : Φ₂.IsTransitive) (q : ℤ) :
    liftingTwistedHomologyIso m hΦ₀ hΦ₁ q ≪≫ liftingTwistedHomologyIso m hΦ₁ hΦ₂ q =
      liftingTwistedHomologyIso m hΦ₀ hΦ₂ q := by
  rw [liftingTwistedHomologyIso_eq, liftingTwistedHomologyIso_eq, liftingTwistedHomologyIso_eq,
    Iso.trans_assoc, Iso.self_symm_id_assoc]

end LiftingIndependence

end PaperLib.HomologicalAlgebra

end
