/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearMap.BaseChange
public import PaperLib.LinearAlgebra.BilinearMap.Multilinear
public import PaperLib.RingTheory.PolynomialLaw.Basic
public import TauCeti.RingTheory.PolynomialLaw.Bilinear
public import TauCeti.RingTheory.PolynomialLaw.Power

import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.LinearAlgebra.End.ScalarExtension
import TauCeti.RingTheory.PolynomialLaw.Coeff

/-!
# Bilinear Composition, Bihomogeneous Laws, and Polarization of Quadratic Laws

Pointwise evaluation of `B.baseChange₂ S` defines the `R`-trilinear bilinear composition
`PaperLib.LinearMap.compPolynomialLaw₂ B f₁ f₂ : Q →ₚₗ[R] P`, which adds homogeneous degrees and
factors as `B.toPolynomialLaw₂.comp (f₁.prod f₂)`. On `M₁ × M₂`, we define `(d₁, d₂)`-bihomogeneous
polynomial laws (`PaperLib.PolynomialLaw.IsBihomogeneousOfDegree`), the submodule
`PaperLib.PolynomialLaw.bihomogeneousSubmodule` inside `PolynomialLaw.homogeneousSubmodule`, and
the classification equivalence `PaperLib.PolynomialLaw.bihomogeneousOneOneEquiv` identifying
`(1, 1)`-bihomogeneous laws with `R`-bilinear maps.

Over a commutative ring `[CommRing R]`, we define the cross-term polarization law
`PaperLib.PolynomialLaw.polarize f`, prove that for `hf : f.IsHomogeneousOfDegree 2` it is
`(1, 1)`-bihomogeneous with symmetric ground bilinear map
`PaperLib.PolynomialLaw.IsHomogeneousOfDegree.polarBilin hf`, establish universal Taylor and
diagonal identities, construct `PaperLib.PolynomialLaw.quadraticSymmBilinEquiv` when
`[Invertible (2 : R)]`, and exhibit characteristic-`2` non-faithfulness on `ZMod 2`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.compPolynomialLaw₂`, `PaperLib.LinearMap.compPolynomialLaw₂_def`,
  `PaperLib.LinearMap.toPolynomialLaw₂LinearMap`:
  bilinear composition of polynomial laws along an `R`-bilinear map and the `R`-linear embedding
  `B ↦ B.toPolynomialLaw₂`.
* `PaperLib.PolynomialLaw.IsBihomogeneousOfDegree`,
  `PaperLib.PolynomialLaw.bihomogeneousSubmodule`,
  `PaperLib.PolynomialLaw.IsBihomogeneousOfDegree.toBilinMap`,
  `PaperLib.PolynomialLaw.bihomogeneousOneOneEquiv`: `(d₁, d₂)`-bihomogeneous polynomial laws on
  `M₁ × M₂` and the canonical `R`-linear isomorphism between `R`-bilinear maps and
  `(1, 1)`-bihomogeneous laws.
* `PaperLib.PolynomialLaw.polarize`,
  `PaperLib.PolynomialLaw.IsHomogeneousOfDegree.polarBilin`,
  `PaperLib.PolynomialLaw.quadraticSymmBilinEquiv`: polarization of quadratic polynomial laws and
  the correspondence with symmetric bilinear maps when `2` is invertible.

## Main results

* `PaperLib.LinearMap.compPolynomialLaw₂_eq_toPolynomialLaw₂_comp_prod`,
  `PaperLib.PolynomialLaw.IsHomogeneousOfDegree.compPolynomialLaw₂`,
  `PaperLib.LinearMap.toPolynomialLaw₂_zero`,
  `PaperLib.LinearMap.toPolynomialLaw₂_injective`: factorization, degree additivity, linearity,
  and injectivity of `B ↦ B.toPolynomialLaw₂`.
* `PaperLib.PolynomialLaw.bihomogeneousSubmodule_le_homogeneousSubmodule`,
  `PaperLib.LinearMap.isBihomogeneousOfDegree_toPolynomialLaw₂`,
  `PaperLib.PolynomialLaw.isBihomogeneousOfDegree_one_one_iff`: inclusion into total degree
  `d₁ + d₂` and classification of `(1, 1)`-bihomogeneous laws.
* `PaperLib.PolynomialLaw.IsHomogeneousOfDegree.isBihomogeneousOfDegree_polarize`,
  `PaperLib.PolynomialLaw.IsHomogeneousOfDegree.toFun_add_eq_add_baseChange_polarBilin`,
  `PaperLib.PolynomialLaw.IsHomogeneousOfDegree.baseChange_polarBilin_self`,
  `PaperLib.PolynomialLaw.IsHomogeneousOfDegree.eq_invOf_two_smul_compPolynomialLaw₂`,
  `PaperLib.PolynomialLaw.polarize_power_two_zmod_two`: universal polarization identities,
  reconstruction away from characteristic `2`, and vanishing of polarization on `ZMod 2`.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules*][Roby-1963] (1963), Annales
  scientifiques de l'École Normale Supérieure 80(3), 213--348, Chapitre I, doi:10.24033/asens.1124.
* [N. Bourbaki, *Algèbre. Chapitre IX*][bourbaki2007] (2007), Springer, ISBN 978-3-540-35338-6.

## Tags

polynomial law, bilinear map, bihomogeneous, polarization, quadratic form
-/

public section

noncomputable section

universe u

open TensorProduct
open LinearMap (BilinMap)
open scoped Polynomial

namespace PaperLib

section ProdRightHelpers

variable {R : Type u} [CommSemiring R] {M₁ M₂ : Type*}
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

private theorem rTensor_prodRight_symm {S S' : Type*} [CommSemiring S] [Algebra R S]
    [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S') (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    φ.toLinearMap.rTensor (M₁ × M₂) ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) =
      (TensorProduct.prodRight R S' S' M₁ M₂).symm
        (φ.toLinearMap.rTensor M₁ x₁, φ.toLinearMap.rTensor M₂ x₂) := by
  have h (z : S ⊗[R] (M₁ × M₂)) :
      TensorProduct.prodRight R S' S' M₁ M₂ (φ.toLinearMap.rTensor (M₁ × M₂) z) =
        (φ.toLinearMap.rTensor M₁ (TensorProduct.prodRight R S S M₁ M₂ z).1,
          φ.toLinearMap.rTensor M₂ (TensorProduct.prodRight R S S M₁ M₂ z).2) :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp) fun _ _ _ _ ↦ by simp_all
  exact (TensorProduct.prodRight R S' S' M₁ M₂).injective
    (by rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

private theorem prodRight_eq_baseChange_fst_snd {S : Type*} [CommSemiring S] [Algebra R S]
    (z : S ⊗[R] (M₁ × M₂)) : TensorProduct.prodRight R S S M₁ M₂ z =
      ((LinearMap.fst R M₁ M₂).baseChange S z, (LinearMap.snd R M₁ M₂).baseChange S z) :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp) fun _ _ _ _ ↦ by simp_all

private theorem baseChange_fst_prodRight_symm {S : Type*} [CommSemiring S] [Algebra R S]
    (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    (LinearMap.fst R M₁ M₂).baseChange S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) =
      x₁ :=
  (Prod.mk.inj ((prodRight_eq_baseChange_fst_snd _).symm.trans
    (LinearEquiv.apply_symm_apply _ (x₁, x₂)))).1

private theorem baseChange_snd_prodRight_symm {S : Type*} [CommSemiring S] [Algebra R S]
    (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    (LinearMap.snd R M₁ M₂).baseChange S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) =
      x₂ :=
  (Prod.mk.inj ((prodRight_eq_baseChange_fst_snd _).symm.trans
    (LinearEquiv.apply_symm_apply _ (x₁, x₂)))).2

private theorem prodRight_symm_tmul {S : Type*} [CommSemiring S] [Algebra R S]
    (s : S) (m₁ : M₁) (m₂ : M₂) :
    (TensorProduct.prodRight R S S M₁ M₂).symm (s ⊗ₜ[R] m₁, s ⊗ₜ[R] m₂) = s ⊗ₜ[R] (m₁, m₂) :=
  (TensorProduct.prodRight R S S M₁ M₂).injective (by simp)

private theorem baseChange_prodComm_prodRight_symm {S : Type*} [CommSemiring S] [Algebra R S]
    (x₂ : S ⊗[R] M₂) (x₁ : S ⊗[R] M₁) :
    (LinearEquiv.prodComm R M₂ M₁).toLinearMap.baseChange S
        ((TensorProduct.prodRight R S S M₂ M₁).symm (x₂, x₁)) =
      (TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂) := by
  apply (TensorProduct.prodRight R S S M₁ M₂).injective
  have h₁ : LinearMap.fst R M₁ M₂ ∘ₗ (LinearEquiv.prodComm R M₂ M₁).toLinearMap =
      LinearMap.snd R M₂ M₁ := LinearMap.ext fun _ ↦ rfl
  have h₂ : LinearMap.snd R M₁ M₂ ∘ₗ (LinearEquiv.prodComm R M₂ M₁).toLinearMap =
      LinearMap.fst R M₂ M₁ := LinearMap.ext fun _ ↦ rfl
  rw [prodRight_eq_baseChange_fst_snd, LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, h₁, baseChange_snd_prodRight_symm, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, h₂, baseChange_fst_prodRight_symm]

end ProdRightHelpers

namespace LinearMap

section CompPolynomialLaw₂

variable {R : Type u} [CommSemiring R] {Q M₁ M₂ P : Type*} [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P]

/-- Bilinear composition of polynomial laws `f₁ : Q →ₚₗ[R] M₁` and `f₂ : Q →ₚₗ[R] M₂` along
`B : M₁ →ₗ[R] M₂ →ₗ[R] P`, evaluating `B.baseChange₂ S` pointwise. -/
def compPolynomialLaw₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂) :
    Q →ₚₗ[R] P where
  toFun' S _ _ x := B.baseChange₂ S (f₁.toFun' S x) (f₂.toFun' S x)
  isCompat' φ := funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, _root_.LinearMap.rTensor_baseChange₂_apply,
      f₁.isCompat_apply', f₂.isCompat_apply']

/-- Definitional formula for `PaperLib.LinearMap.compPolynomialLaw₂` on `S : Type u`. -/
theorem compPolynomialLaw₂_def (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂)
    (S : Type u) [CommSemiring S] [Algebra R S] (x : S ⊗[R] Q) :
    (compPolynomialLaw₂ B f₁ f₂).toFun' S x = B.baseChange₂ S (f₁.toFun' S x) (f₂.toFun' S x) :=
  (rfl)

/-- Component formula for `compPolynomialLaw₂ B f₁ f₂` at a commutative `R`-algebra
`S : Type u`. -/
@[grind =]
theorem compPolynomialLaw₂_toFun' (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂)
    (S : Type u) [CommSemiring S] [Algebra R S] (x : S ⊗[R] Q) :
    (compPolynomialLaw₂ B f₁ f₂).toFun' S x = B.baseChange₂ S (f₁.toFun' S x) (f₂.toFun' S x) :=
  (rfl)

/-- Component formula for `compPolynomialLaw₂ B f₁ f₂` at `S` in any universe. -/
@[simp, grind =]
theorem compPolynomialLaw₂_toFun (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂)
    (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] Q) :
    (compPolynomialLaw₂ B f₁ f₂).toFun S x = B.baseChange₂ S (f₁.toFun S x) (f₂.toFun S x) := by
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift x
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun, compPolynomialLaw₂_toFun',
    _root_.LinearMap.rTensor_baseChange₂_apply, PolynomialLaw.toFun'_eq_toFun,
    PolynomialLaw.isCompat_apply, PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.isCompat_apply]

/-- Ground map of `compPolynomialLaw₂ B f₁ f₂`. -/
@[simp, grind =]
theorem ground_compPolynomialLaw₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂)
    (q : Q) :
    (compPolynomialLaw₂ B f₁ f₂).ground q = B (f₁.ground q) (f₂.ground q) := by
  rw [PolynomialLaw.ground_apply, compPolynomialLaw₂_toFun', ← f₁.one_tmul_ground_apply',
    ← f₂.one_tmul_ground_apply', _root_.LinearMap.baseChange₂_tmul, mul_one,
    TensorProduct.lid_tmul, _root_.one_smul]

/-- Bilinear composition along the zero bilinear map vanishes. -/
@[simp, grind =]
theorem zero_compPolynomialLaw₂ (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ (0 : M₁ →ₗ[R] M₂ →ₗ[R] P) f₁ f₂ = 0 := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition is additive in the bilinear map. -/
@[simp, grind =]
theorem add_compPolynomialLaw₂ (B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁)
    (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ (B₁ + B₂) f₁ f₂ =
      compPolynomialLaw₂ B₁ f₁ f₂ + compPolynomialLaw₂ B₂ f₁ f₂ := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition is `R`-homogeneous in the bilinear map. -/
@[simp, grind =]
theorem smul_compPolynomialLaw₂ (r : R) (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁)
    (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ (r • B) f₁ f₂ = r • compPolynomialLaw₂ B f₁ f₂ := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition vanishes when its left polynomial-law argument is zero. -/
@[simp, grind =]
theorem compPolynomialLaw₂_zero_left (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ B (0 : Q →ₚₗ[R] M₁) f₂ = 0 := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition is additive in its left polynomial-law argument. -/
@[simp, grind =]
theorem compPolynomialLaw₂_add_left (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ f₁' : Q →ₚₗ[R] M₁)
    (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ B (f₁ + f₁') f₂ =
      compPolynomialLaw₂ B f₁ f₂ + compPolynomialLaw₂ B f₁' f₂ := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition is `R`-homogeneous in its left polynomial-law argument. -/
@[simp, grind =]
theorem compPolynomialLaw₂_smul_left (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (r : R) (f₁ : Q →ₚₗ[R] M₁)
    (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ B (r • f₁) f₂ = r • compPolynomialLaw₂ B f₁ f₂ := by
  ext S _ _ x
  rw [compPolynomialLaw₂_toFun', PolynomialLaw.smul_def, Pi.smul_apply,
    _root_.LinearMap.map_smul_of_tower, _root_.LinearMap.smul_apply, PolynomialLaw.smul_def,
    Pi.smul_apply, compPolynomialLaw₂_toFun']

/-- Bilinear composition vanishes when its right polynomial-law argument is zero. -/
@[simp, grind =]
theorem compPolynomialLaw₂_zero_right (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) :
    compPolynomialLaw₂ B f₁ (0 : Q →ₚₗ[R] M₂) = 0 := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition is additive in its right polynomial-law argument. -/
@[simp, grind =]
theorem compPolynomialLaw₂_add_right (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁)
    (f₂ f₂' : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ B f₁ (f₂ + f₂') =
      compPolynomialLaw₂ B f₁ f₂ + compPolynomialLaw₂ B f₁ f₂' := by
  ext; simp [compPolynomialLaw₂_def]

/-- Bilinear composition is `R`-homogeneous in its right polynomial-law argument. -/
@[simp, grind =]
theorem compPolynomialLaw₂_smul_right (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (r : R)
    (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ B f₁ (r • f₂) = r • compPolynomialLaw₂ B f₁ f₂ := by
  ext S _ _ x
  rw [compPolynomialLaw₂_toFun', PolynomialLaw.smul_def, Pi.smul_apply,
    _root_.LinearMap.map_smul_of_tower, PolynomialLaw.smul_def, Pi.smul_apply,
    compPolynomialLaw₂_toFun']

/-- Precomposition distributes into both arguments of `PaperLib.LinearMap.compPolynomialLaw₂`. -/
theorem compPolynomialLaw₂_comp {Q' : Type*} [AddCommMonoid Q'] [Module R Q']
    (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂) (g : Q' →ₚₗ[R] Q) :
    (compPolynomialLaw₂ B f₁ f₂).comp g = compPolynomialLaw₂ B (f₁.comp g) (f₂.comp g) := by
  ext; rfl

/-- Evaluating `B.toPolynomialLaw₂.toFun S` on `(TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)`
recovers `B.baseChange₂ S x₁ x₂`. -/
theorem toPolynomialLaw₂_toFun_prodRight_symm (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (S : Type*)
    [CommSemiring S] [Algebra R S] (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    B.toPolynomialLaw₂.toFun S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) =
      B.baseChange₂ S x₁ x₂ := by
  rw [_root_.LinearMap.toPolynomialLaw₂_toFun, BilinMap.baseChange_eq_baseChange₂,
    _root_.LinearMap.baseChange₂_compl₁₂, _root_.LinearMap.compl₁₂_apply,
    baseChange_fst_prodRight_symm, baseChange_snd_prodRight_symm]

/-- `LinearMap.toPolynomialLaw₂ B` is `compPolynomialLaw₂ B` on the coordinate projections. -/
theorem toPolynomialLaw₂_eq_compPolynomialLaw₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    B.toPolynomialLaw₂ =
      compPolynomialLaw₂ B (_root_.LinearMap.fst R M₁ M₂).toPolynomialLaw
        (_root_.LinearMap.snd R M₁ M₂).toPolynomialLaw := by
  ext S _ _ x
  rw [_root_.LinearMap.toPolynomialLaw₂_toFun', compPolynomialLaw₂_toFun',
    _root_.LinearMap.toPolynomialLaw_toFun', _root_.LinearMap.toPolynomialLaw_toFun',
    BilinMap.baseChange_eq_baseChange₂, _root_.LinearMap.baseChange₂_compl₁₂,
    _root_.LinearMap.compl₁₂_apply]

/-- `compPolynomialLaw₂ B f₁ f₂` factors as `B.toPolynomialLaw₂` composed with `f₁.prod f₂`. -/
theorem compPolynomialLaw₂_eq_toPolynomialLaw₂_comp_prod (B : M₁ →ₗ[R] M₂ →ₗ[R] P)
    (f₁ : Q →ₚₗ[R] M₁) (f₂ : Q →ₚₗ[R] M₂) :
    compPolynomialLaw₂ B f₁ f₂ = B.toPolynomialLaw₂.comp (f₁.prod f₂) := by
  rw [toPolynomialLaw₂_eq_compPolynomialLaw₂, compPolynomialLaw₂_comp,
    PolynomialLaw.fst_comp_prod, PolynomialLaw.snd_comp_prod]

/-- An `R`-bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] P` is uniquely determined by `B.toPolynomialLaw₂`. -/
theorem toPolynomialLaw₂_injective :
    Function.Injective
      (_root_.LinearMap.toPolynomialLaw₂ : (M₁ →ₗ[R] M₂ →ₗ[R] P) → (M₁ × M₂ →ₚₗ[R] P)) :=
  fun _ _ h ↦ _root_.LinearMap.ext fun m₁ ↦ _root_.LinearMap.ext fun m₂ ↦ by
    simpa using congr(PolynomialLaw.ground $h (m₁, m₂))

/-- Two `R`-bilinear maps induce equal polynomial laws `toPolynomialLaw₂` if and only if they are
equal. -/
theorem toPolynomialLaw₂_inj {B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] P} :
    B₁.toPolynomialLaw₂ = B₂.toPolynomialLaw₂ ↔ B₁ = B₂ := toPolynomialLaw₂_injective.eq_iff

/-- The polynomial law of the zero `R`-bilinear map is zero. -/
theorem toPolynomialLaw₂_zero : (0 : M₁ →ₗ[R] M₂ →ₗ[R] P).toPolynomialLaw₂ = 0 := by
  rw [toPolynomialLaw₂_eq_compPolynomialLaw₂, zero_compPolynomialLaw₂]

/-- `LinearMap.toPolynomialLaw₂` preserves addition of `R`-bilinear maps. -/
theorem toPolynomialLaw₂_add (B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (B₁ + B₂).toPolynomialLaw₂ = B₁.toPolynomialLaw₂ + B₂.toPolynomialLaw₂ := by
  simp_rw [toPolynomialLaw₂_eq_compPolynomialLaw₂, add_compPolynomialLaw₂]

/-- `LinearMap.toPolynomialLaw₂` preserves scalar multiplication of `R`-bilinear maps. -/
theorem toPolynomialLaw₂_smul (r : R) (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (r • B).toPolynomialLaw₂ = r • B.toPolynomialLaw₂ := by
  simp_rw [toPolynomialLaw₂_eq_compPolynomialLaw₂, smul_compPolynomialLaw₂]

variable (R M₁ M₂ P) in
/-- `LinearMap.toPolynomialLaw₂` bundled as an `R`-linear map. -/
def toPolynomialLaw₂LinearMap : (M₁ →ₗ[R] M₂ →ₗ[R] P) →ₗ[R] (M₁ × M₂ →ₚₗ[R] P) where
  toFun := _root_.LinearMap.toPolynomialLaw₂
  map_add' := toPolynomialLaw₂_add
  map_smul' := toPolynomialLaw₂_smul

/-- Applying `PaperLib.LinearMap.toPolynomialLaw₂LinearMap` to `B` gives `B.toPolynomialLaw₂`. -/
@[simp, grind =]
theorem toPolynomialLaw₂LinearMap_apply (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    toPolynomialLaw₂LinearMap R M₁ M₂ P B = B.toPolynomialLaw₂ := (rfl)

end CompPolynomialLaw₂

end LinearMap

namespace PolynomialLaw.IsHomogeneousOfDegree

/-- Bilinear composition of homogeneous polynomial laws of degrees `d₁` and `d₂` along `B` is
homogeneous of degree `d₁ + d₂`. -/
theorem compPolynomialLaw₂ {R : Type u} [CommSemiring R] {Q M₁ M₂ P : Type*}
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P] {d₁ d₂ : ℕ}
    {f₁ : Q →ₚₗ[R] M₁} {f₂ : Q →ₚₗ[R] M₂} (B : M₁ →ₗ[R] M₂ →ₗ[R] P)
    (hf₁ : f₁.IsHomogeneousOfDegree d₁) (hf₂ : f₂.IsHomogeneousOfDegree d₂) :
    (LinearMap.compPolynomialLaw₂ B f₁ f₂).IsHomogeneousOfDegree (d₁ + d₂) :=
  _root_.PolynomialLaw.isHomogeneousOfDegree_iff.mpr fun S _ _ s x ↦ by
    simp only [LinearMap.compPolynomialLaw₂_toFun', hf₁.toFun'_smul, hf₂.toFun'_smul, map_smul,
      _root_.LinearMap.smul_apply, smul_smul, ← pow_add, mul_comm (s ^ d₂)]

end PolynomialLaw.IsHomogeneousOfDegree

namespace PolynomialLaw

section Bihomogeneous

variable {R : Type u} [CommSemiring R] {M₁ M₂ P : Type*}
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P]

/-- A polynomial law `F : M₁ × M₂ →ₚₗ[R] P` is bihomogeneous of bidegree `(d₁, d₂)` if scaling
the two tensor factors independently by `s₁, s₂` multiplies the output by `s₁ ^ d₁ * s₂ ^ d₂`. -/
def IsBihomogeneousOfDegree (d₁ d₂ : ℕ) (F : M₁ × M₂ →ₚₗ[R] P) : Prop :=
  ∀ (S : Type u) [CommSemiring S] [Algebra R S] (s₁ s₂ : S) (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂),
    F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (s₁ • x₁, s₂ • x₂)) =
      (s₁ ^ d₁ * s₂ ^ d₂) • F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂))

/-- Definitional expansion of `PaperLib.PolynomialLaw.IsBihomogeneousOfDegree`. -/
theorem isBihomogeneousOfDegree_def {d₁ d₂ : ℕ} {F : M₁ × M₂ →ₚₗ[R] P} :
    IsBihomogeneousOfDegree d₁ d₂ F =
      (∀ (S : Type u) [CommSemiring S] [Algebra R S] (s₁ s₂ : S) (x₁ : S ⊗[R] M₁)
        (x₂ : S ⊗[R] M₂),
        F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (s₁ • x₁, s₂ • x₂)) =
          (s₁ ^ d₁ * s₂ ^ d₂) •
            F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂))) :=
  (rfl)

/-- Characterization of `(d₁, d₂)`-bihomogeneity for polynomial laws on `M₁ × M₂`. -/
theorem isBihomogeneousOfDegree_iff {d₁ d₂ : ℕ} {F : M₁ × M₂ →ₚₗ[R] P} :
    IsBihomogeneousOfDegree d₁ d₂ F ↔
      ∀ (S : Type u) [CommSemiring S] [Algebra R S] (s₁ s₂ : S) (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂),
        F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (s₁ • x₁, s₂ • x₂)) =
          (s₁ ^ d₁ * s₂ ^ d₂) • F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) :=
  Iff.rfl

namespace IsBihomogeneousOfDegree

variable {d₁ d₂ : ℕ} {F : M₁ × M₂ →ₚₗ[R] P}

/-- Bihomogeneity of bidegree `(d₁, d₂)` over commutative `R`-algebras `S : Type u`. -/
theorem toFun'_prodRight_symm_smul (hF : IsBihomogeneousOfDegree d₁ d₂ F) (S : Type u)
    [CommSemiring S] [Algebra R S] (s₁ s₂ : S) (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (s₁ • x₁, s₂ • x₂)) =
      (s₁ ^ d₁ * s₂ ^ d₂) • F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) :=
  hF S s₁ s₂ x₁ x₂

/-- Bihomogeneity of bidegree `(d₁, d₂)` holds over commutative `R`-algebras in any universe. -/
theorem toFun_prodRight_symm_smul (hF : IsBihomogeneousOfDegree d₁ d₂ F) {S : Type*}
    [CommSemiring S] [Algebra R S] (s₁ s₂ : S) (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    F.toFun S ((TensorProduct.prodRight R S S M₁ M₂).symm (s₁ • x₁, s₂ • x₂)) =
      (s₁ ^ d₁ * s₂ ^ d₂) • F.toFun S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) := by
  obtain ⟨m, a, v₁, rfl⟩ := TensorProduct.exists_sum_tmul_eq x₁
  obtain ⟨n, b, v₂, rfl⟩ := TensorProduct.exists_sum_tmul_eq x₂
  let σ : Type := Fin m ⊕ Fin n ⊕ Fin 2
  let ψ : MvPolynomial σ R →ₐ[R] S := MvPolynomial.aeval (Sum.elim a (Sum.elim b ![s₁, s₂]))
  let p₁ : MvPolynomial σ R ⊗[R] M₁ := ∑ i : Fin m, MvPolynomial.X (Sum.inl i) ⊗ₜ[R] v₁ i
  let p₂ : MvPolynomial σ R ⊗[R] M₂ :=
    ∑ j : Fin n, MvPolynomial.X (Sum.inr (Sum.inl j)) ⊗ₜ[R] v₂ j
  let q₁ : MvPolynomial σ R := MvPolynomial.X (Sum.inr (Sum.inr 0))
  let q₂ : MvPolynomial σ R := MvPolynomial.X (Sum.inr (Sum.inr 1))
  have hp₁ : ψ.toLinearMap.rTensor M₁ p₁ = ∑ i : Fin m, a i ⊗ₜ[R] v₁ i := by simp [ψ, p₁]
  have hp₂ : ψ.toLinearMap.rTensor M₂ p₂ = ∑ j : Fin n, b j ⊗ₜ[R] v₂ j := by simp [ψ, p₂]
  have hq₁ : ψ q₁ = s₁ := by simp [ψ, q₁]
  have hq₂ : ψ q₂ = s₂ := by simp [ψ, q₂]
  rw [← hq₁, ← hq₂, ← hp₁, ← hp₂, ← AlgHom.rTensor_toLinearMap_apply_smul,
    ← AlgHom.rTensor_toLinearMap_apply_smul, ← rTensor_prodRight_symm,
    ← _root_.PolynomialLaw.isCompat_apply, ← _root_.PolynomialLaw.toFun'_eq_toFun,
    hF.toFun'_prodRight_symm_smul (MvPolynomial σ R) q₁ q₂ p₁ p₂,
    AlgHom.rTensor_toLinearMap_apply_smul, map_mul, map_pow, map_pow,
    _root_.PolynomialLaw.toFun'_eq_toFun, _root_.PolynomialLaw.isCompat_apply,
    rTensor_prodRight_symm]

/-- Ground-map scaling law for a `(d₁, d₂)`-bihomogeneous polynomial law. -/
theorem ground_smul (hF : IsBihomogeneousOfDegree d₁ d₂ F) (r₁ r₂ : R) (m₁ : M₁) (m₂ : M₂) :
    F.ground (r₁ • m₁, r₂ • m₂) = (r₁ ^ d₁ * r₂ ^ d₂) • F.ground (m₁, m₂) := by
  rw [_root_.PolynomialLaw.ground_apply, _root_.PolynomialLaw.ground_apply,
    ← prodRight_symm_tmul 1 (r₁ • m₁) (r₂ • m₂), ← prodRight_symm_tmul 1 m₁ m₂, tmul_smul,
    tmul_smul, hF.toFun'_prodRight_symm_smul R r₁ r₂, map_smul]

/-- The sum of two `(d₁, d₂)`-bihomogeneous polynomial laws is `(d₁, d₂)`-bihomogeneous. -/
theorem add {G : M₁ × M₂ →ₚₗ[R] P} (hF : IsBihomogeneousOfDegree d₁ d₂ F)
    (hG : IsBihomogeneousOfDegree d₁ d₂ G) : IsBihomogeneousOfDegree d₁ d₂ (F + G) :=
  fun S _ _ s₁ s₂ x₁ x₂ ↦ by
    simp only [_root_.PolynomialLaw.add_def, Pi.add_apply, hF.toFun'_prodRight_symm_smul S,
      hG.toFun'_prodRight_symm_smul S, smul_add]

/-- Scaling a `(d₁, d₂)`-bihomogeneous polynomial law by `r : R` preserves bidegree `(d₁, d₂)`. -/
theorem smul (hF : IsBihomogeneousOfDegree d₁ d₂ F) (r : R) :
    IsBihomogeneousOfDegree d₁ d₂ (r • F) := fun S _ _ s₁ s₂ x₁ x₂ ↦ by
  simp only [_root_.PolynomialLaw.smul_def, Pi.smul_apply, hF.toFun'_prodRight_symm_smul S,
    smul_comm r]

/-- Swapping the two input factors via `LinearEquiv.prodComm` swaps the bidegree. -/
theorem comp_prodComm (hF : IsBihomogeneousOfDegree d₁ d₂ F) :
    IsBihomogeneousOfDegree d₂ d₁
      (F.comp (LinearEquiv.prodComm R M₂ M₁).toLinearMap.toPolynomialLaw) :=
  fun S _ _ s₂ s₁ x₂ x₁ ↦ by
    simp only [_root_.PolynomialLaw.comp_toFun', Function.comp_apply,
      _root_.LinearMap.toPolynomialLaw_toFun', baseChange_prodComm_prodRight_symm,
      hF.toFun'_prodRight_symm_smul S, mul_comm]

/-- Every `(d₁, d₂)`-bihomogeneous polynomial law is homogeneous of total degree `d₁ + d₂`. -/
theorem isHomogeneousOfDegree_add (hF : IsBihomogeneousOfDegree d₁ d₂ F) :
    F.IsHomogeneousOfDegree (d₁ + d₂) :=
  _root_.PolynomialLaw.isHomogeneousOfDegree_iff.mpr fun S _ _ s x ↦ by
    let y := TensorProduct.prodRight R S S M₁ M₂ x
    have hx : x = (TensorProduct.prodRight R S S M₁ M₂).symm (y.1, y.2) :=
      (LinearEquiv.symm_apply_apply _ x).symm
    have hsx : s • x = (TensorProduct.prodRight R S S M₁ M₂).symm (s • y.1, s • y.2) := by
      rw [← Prod.smul_mk, map_smul, ← hx]
    rw [hsx, hx, hF.toFun'_prodRight_symm_smul S s s y.1 y.2, ← pow_add]

end IsBihomogeneousOfDegree

/-- The zero polynomial law on `M₁ × M₂` is bihomogeneous of every bidegree `(d₁, d₂)`. -/
theorem isBihomogeneousOfDegree_zero (d₁ d₂ : ℕ) :
    IsBihomogeneousOfDegree d₁ d₂ (0 : M₁ × M₂ →ₚₗ[R] P) := fun _ _ _ _ _ _ _ ↦ by simp

variable (R M₁ M₂ P) in
/-- The `R`-submodule of polynomial laws `M₁ × M₂ →ₚₗ[R] P` bihomogeneous of bidegree `(d₁, d₂)`. -/
def bihomogeneousSubmodule (d₁ d₂ : ℕ) : Submodule R (M₁ × M₂ →ₚₗ[R] P) where
  carrier := {F | IsBihomogeneousOfDegree d₁ d₂ F}
  add_mem' := IsBihomogeneousOfDegree.add
  zero_mem' := isBihomogeneousOfDegree_zero d₁ d₂
  smul_mem' r _ hF := hF.smul r

/-- Membership in `PaperLib.PolynomialLaw.bihomogeneousSubmodule` is `(d₁, d₂)`-bihomogeneity. -/
@[simp, grind =]
theorem mem_bihomogeneousSubmodule {d₁ d₂ : ℕ} {F : M₁ × M₂ →ₚₗ[R] P} :
    F ∈ bihomogeneousSubmodule R M₁ M₂ P d₁ d₂ ↔ IsBihomogeneousOfDegree d₁ d₂ F := Iff.rfl

/-- The `(d₁, d₂)`-bihomogeneous submodule is contained in the `(d₁ + d₂)`-homogeneous submodule. -/
theorem bihomogeneousSubmodule_le_homogeneousSubmodule (d₁ d₂ : ℕ) :
    bihomogeneousSubmodule R M₁ M₂ P d₁ d₂ ≤
      _root_.PolynomialLaw.homogeneousSubmodule R (M₁ × M₂) P (d₁ + d₂) :=
  fun _ hF ↦
    _root_.PolynomialLaw.mem_homogeneousSubmodule.mpr
      (mem_bihomogeneousSubmodule.mp hF).isHomogeneousOfDegree_add

end Bihomogeneous

end PolynomialLaw

/-- `B.toPolynomialLaw₂` is bihomogeneous of bidegree `(1, 1)` for every `R`-bilinear map `B`. -/
theorem LinearMap.isBihomogeneousOfDegree_toPolynomialLaw₂ {R : Type u} [CommSemiring R]
    {M₁ M₂ P : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid P] [Module R P] (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    PolynomialLaw.IsBihomogeneousOfDegree 1 1 B.toPolynomialLaw₂ :=
  PolynomialLaw.isBihomogeneousOfDegree_iff.mpr fun S _ _ s₁ s₂ x₁ x₂ ↦ by
    simp only [_root_.PolynomialLaw.toFun'_eq_toFun,
      LinearMap.toPolynomialLaw₂_toFun_prodRight_symm, map_smul, _root_.LinearMap.smul_apply,
      smul_smul, pow_one, mul_comm s₂ s₁]

namespace PolynomialLaw

section BihomogeneousOneOne

variable {R : Type u} [CommSemiring R] {M₁ M₂ P : Type*}
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P]

namespace IsBihomogeneousOfDegree

variable {F : M₁ × M₂ →ₚₗ[R] P}

/-- A `(1, 1)`-bihomogeneous polynomial law is additive in its first tensor argument over `S`. -/
theorem toFun'_prodRight_symm_add_left (hF : IsBihomogeneousOfDegree 1 1 F) (S : Type u)
    [CommSemiring S] [Algebra R S] (x₁ x₁' : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) :
    F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁ + x₁', x₂)) =
      F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) +
        F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁', x₂)) := by
  -- Step 1: Lift to `S[T₀, T₁]` and test along `Tᵢ ↦ aᵢ X` before extracting the `X`-coefficient.
  let ι : S →ₐ[R] MvPolynomial (Fin 2) S := IsScalarTower.toAlgHom R S (MvPolynomial (Fin 2) S)
  let j : S →ₐ[R] S[X] := IsScalarTower.toAlgHom R S S[X]
  let z₁ : MvPolynomial (Fin 2) S ⊗[R] M₁ :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) • ι.toLinearMap.rTensor M₁ x₁ +
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) S) • ι.toLinearMap.rTensor M₁ x₁'
  let z : MvPolynomial (Fin 2) S ⊗[R] (M₁ × M₂) :=
    (TensorProduct.prodRight R (MvPolynomial (Fin 2) S) (MvPolynomial (Fin 2) S) M₁ M₂).symm
      (z₁, ι.toLinearMap.rTensor M₂ x₂)
  let ψ (a : Fin 2 → S) : MvPolynomial (Fin 2) S →ₐ[R] S[X] :=
    (MvPolynomial.aeval fun i ↦ Polynomial.C (a i) * Polynomial.X).restrictScalars R
  let c : S[X] →ₗ[R] S := (Polynomial.lcoeff S 1).restrictScalars R
  have hψι (a : Fin 2 → S) : (ψ a).comp ι = j :=
    AlgHom.ext fun s ↦ by simp [ψ, ι, j, Polynomial.C_eq_algebraMap]
  -- Step 2: By `(1, 1)`-bihomogeneity, `c ∘ ψ a` extracts `F_S (a₀ • x₁ + a₁ • x₁', x₂)`.
  have key (a : Fin 2 → S) :
      (c ∘ₗ (ψ a).toLinearMap).rTensor P (F.toFun' (MvPolynomial (Fin 2) S) z) =
        F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (a 0 • x₁ + a 1 • x₁', x₂)) := by
    have hz₁ : (ψ a).toLinearMap.rTensor M₁ z₁ =
        (Polynomial.X : S[X]) • j.toLinearMap.rTensor M₁ (a 0 • x₁ + a 1 • x₁') := by
      simp only [z₁, map_add, AlgHom.rTensor_toLinearMap_apply_smul,
        ← _root_.LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hψι, smul_add, smul_smul]
      simp [ψ, j, Polynomial.C_eq_algebraMap, mul_comm]
    have hz₂ : (ψ a).toLinearMap.rTensor M₂ (ι.toLinearMap.rTensor M₂ x₂) =
        (1 : S[X]) • j.toLinearMap.rTensor M₂ x₂ := by
      simp only [← _root_.LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hψι,
        _root_.one_smul]
    rw [_root_.LinearMap.rTensor_comp_apply, F.isCompat_apply', rTensor_prodRight_symm, hz₁, hz₂,
      hF.toFun'_prodRight_symm_smul S[X] Polynomial.X 1, pow_one, one_pow, mul_one,
      ← rTensor_prodRight_symm, ← F.isCompat_apply', TauCeti.rTensor_lcoeff_one_X_smul]
  -- Step 3: Compare `a = (1, 1)` with `(1, 0) + (0, 1)` in the linear coefficient functional.
  have hsum : c ∘ₗ (ψ ![1, 1]).toLinearMap =
      c ∘ₗ (ψ ![1, 0]).toLinearMap + c ∘ₗ (ψ ![0, 1]).toLinearMap :=
    _root_.LinearMap.ext fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C s => simp [ψ, c]
      | add p q hp hq => simp_all only [_root_.LinearMap.add_apply, map_add]
      | mul_X p i _ =>
        simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, ψ, c, AlgHom.coe_restrictScalars',
          _root_.LinearMap.coe_restrictScalars, Polynomial.lcoeff_apply,
          MvPolynomial.coeff_one_aeval_C_mul_X_mul_X]
        fin_cases i <;> simp
  have h := key ![1, 1]
  rw [hsum, _root_.LinearMap.rTensor_add, _root_.LinearMap.add_apply, key, key] at h
  simpa using h.symm

/-- A `(1, 1)`-bihomogeneous polynomial law is additive in its second tensor argument over `S`. -/
theorem toFun'_prodRight_symm_add_right (hF : IsBihomogeneousOfDegree 1 1 F) (S : Type u)
    [CommSemiring S] [Algebra R S] (x₁ : S ⊗[R] M₁) (x₂ x₂' : S ⊗[R] M₂) :
    F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂ + x₂')) =
      F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂)) +
        F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂')) := by
  simpa only [_root_.PolynomialLaw.comp_toFun', Function.comp_apply,
    _root_.LinearMap.toPolynomialLaw_toFun', baseChange_prodComm_prodRight_symm] using
    hF.comp_prodComm.toFun'_prodRight_symm_add_left S x₂ x₂' x₁

/-- The ground map of a `(1, 1)`-bihomogeneous polynomial law, bundled as an `R`-bilinear map. -/
def toBilinMap (hF : IsBihomogeneousOfDegree 1 1 F) : M₁ →ₗ[R] M₂ →ₗ[R] P where
  toFun m₁ :=
    { toFun m₂ := F.ground (m₁, m₂)
      map_add' m₂ m₂' := by
        rw [_root_.PolynomialLaw.ground_apply, _root_.PolynomialLaw.ground_apply,
          _root_.PolynomialLaw.ground_apply, ← prodRight_symm_tmul 1 m₁ (m₂ + m₂'),
          ← prodRight_symm_tmul 1 m₁ m₂, ← prodRight_symm_tmul 1 m₁ m₂', tmul_add,
          hF.toFun'_prodRight_symm_add_right, map_add]
      map_smul' r m₂ := by simpa using hF.ground_smul 1 r m₁ m₂ }
  map_add' m₁ m₁' := _root_.LinearMap.ext fun m₂ ↦ by
    change F.ground (m₁ + m₁', m₂) = F.ground (m₁, m₂) + F.ground (m₁', m₂)
    rw [_root_.PolynomialLaw.ground_apply, _root_.PolynomialLaw.ground_apply,
      _root_.PolynomialLaw.ground_apply, ← prodRight_symm_tmul 1 (m₁ + m₁') m₂,
      ← prodRight_symm_tmul 1 m₁ m₂, ← prodRight_symm_tmul 1 m₁' m₂, tmul_add,
      hF.toFun'_prodRight_symm_add_left, map_add]
  map_smul' r m₁ := _root_.LinearMap.ext fun m₂ ↦ by simpa using hF.ground_smul r 1 m₁ m₂

/-- Evaluating `hF.toBilinMap` at `(m₁, m₂)` gives `F.ground (m₁, m₂)`. -/
@[simp, grind =]
theorem toBilinMap_apply (hF : IsBihomogeneousOfDegree 1 1 F) (m₁ : M₁) (m₂ : M₂) :
    hF.toBilinMap m₁ m₂ = F.ground (m₁, m₂) := (rfl)

/-- Every `(1, 1)`-bihomogeneous polynomial law equals `hF.toBilinMap.toPolynomialLaw₂`. -/
@[simp, grind =]
theorem toPolynomialLaw₂_toBilinMap (hF : IsBihomogeneousOfDegree 1 1 F) :
    hF.toBilinMap.toPolynomialLaw₂ = F := by
  ext S _ _ x
  let G : (S ⊗[R] M₁) →ₗ[S] (S ⊗[R] M₂) →ₗ[S] (S ⊗[R] P) :=
    { toFun x₁ :=
        { toFun x₂ := F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (x₁, x₂))
          map_add' := hF.toFun'_prodRight_symm_add_right S x₁
          map_smul' s₂ x₂ := by simpa using hF.toFun'_prodRight_symm_smul S 1 s₂ x₁ x₂ }
      map_add' x₁ x₁' :=
        _root_.LinearMap.ext fun x₂ ↦ hF.toFun'_prodRight_symm_add_left S x₁ x₁' x₂
      map_smul' s₁ x₁ :=
        _root_.LinearMap.ext fun x₂ ↦ by simpa using hF.toFun'_prodRight_symm_smul S s₁ 1 x₁ x₂ }
  have hG : G = hF.toBilinMap.baseChange₂ S :=
      _root_.LinearMap.eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by
    change F.toFun' S ((TensorProduct.prodRight R S S M₁ M₂).symm (1 ⊗ₜ[R] m₁, 1 ⊗ₜ[R] m₂)) =
      1 ⊗ₜ[R] hF.toBilinMap m₁ m₂
    rw [prodRight_symm_tmul, ← F.one_tmul_ground_apply', toBilinMap_apply]
  let y := TensorProduct.prodRight R S S M₁ M₂ x
  have hx : x = (TensorProduct.prodRight R S S M₁ M₂).symm (y.1, y.2) :=
    (LinearEquiv.symm_apply_apply _ x).symm
  rw [hx, _root_.PolynomialLaw.toFun'_eq_toFun, LinearMap.toPolynomialLaw₂_toFun_prodRight_symm,
    ← hG]
  rfl

end IsBihomogeneousOfDegree

end BihomogeneousOneOne

end PolynomialLaw

/-- Recovering the bilinear map from `B.toPolynomialLaw₂` returns `B`. -/
@[simp, grind =]
theorem LinearMap.toBilinMap_isBihomogeneousOfDegree_toPolynomialLaw₂ {R : Type u} [CommSemiring R]
    {M₁ M₂ P : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid P] [Module R P] (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (LinearMap.isBihomogeneousOfDegree_toPolynomialLaw₂ B).toBilinMap = B := by
  ext m₁ m₂; simp

namespace PolynomialLaw

section BihomogeneousOneOneEquiv

variable {R : Type u} [CommSemiring R] {M₁ M₂ P : Type*}
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P]

/-- A polynomial law `F : M₁ × M₂ →ₚₗ[R] P` is bihomogeneous of bidegree `(1, 1)` if and only if
it equals `B.toPolynomialLaw₂` for an `R`-bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] P`. -/
theorem isBihomogeneousOfDegree_one_one_iff {F : M₁ × M₂ →ₚₗ[R] P} :
    IsBihomogeneousOfDegree 1 1 F ↔ ∃ B : M₁ →ₗ[R] M₂ →ₗ[R] P, B.toPolynomialLaw₂ = F :=
  ⟨fun hF ↦ ⟨hF.toBilinMap, hF.toPolynomialLaw₂_toBilinMap⟩,
    fun ⟨B, hB⟩ ↦ hB ▸ LinearMap.isBihomogeneousOfDegree_toPolynomialLaw₂ B⟩

variable (R M₁ M₂ P) in
/-- Canonical `R`-linear equivalence identifying `R`-bilinear maps `M₁ →ₗ[R] M₂ →ₗ[R] P` with
polynomial laws on `M₁ × M₂` bihomogeneous of bidegree `(1, 1)`. -/
def bihomogeneousOneOneEquiv :
    (M₁ →ₗ[R] M₂ →ₗ[R] P) ≃ₗ[R] bihomogeneousSubmodule R M₁ M₂ P 1 1 where
  toFun B :=
    ⟨B.toPolynomialLaw₂,
      mem_bihomogeneousSubmodule.mpr (LinearMap.isBihomogeneousOfDegree_toPolynomialLaw₂ B)⟩
  invFun F := (mem_bihomogeneousSubmodule.mp F.2).toBilinMap
  map_add' B₁ B₂ := Subtype.ext (LinearMap.toPolynomialLaw₂_add B₁ B₂)
  map_smul' r B := Subtype.ext (LinearMap.toPolynomialLaw₂_smul r B)
  left_inv := LinearMap.toBilinMap_isBihomogeneousOfDegree_toPolynomialLaw₂
  right_inv F := Subtype.ext (mem_bihomogeneousSubmodule.mp F.2).toPolynomialLaw₂_toBilinMap

/-- Coercing `PaperLib.PolynomialLaw.bihomogeneousOneOneEquiv R M₁ M₂ P B` to a polynomial law
gives `B.toPolynomialLaw₂`. -/
@[simp, grind =]
theorem coe_bihomogeneousOneOneEquiv_apply (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (bihomogeneousOneOneEquiv R M₁ M₂ P B : M₁ × M₂ →ₚₗ[R] P) = B.toPolynomialLaw₂ := (rfl)

/-- The inverse of `PaperLib.PolynomialLaw.bihomogeneousOneOneEquiv` sends `F` to `toBilinMap`. -/
@[simp, grind =]
theorem bihomogeneousOneOneEquiv_symm_apply (F : bihomogeneousSubmodule R M₁ M₂ P 1 1) :
    (bihomogeneousOneOneEquiv R M₁ M₂ P).symm F = (mem_bihomogeneousSubmodule.mp F.2).toBilinMap :=
  (rfl)

end BihomogeneousOneOneEquiv

section Polarization

variable {R : Type u} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The polarization (cross-term) polynomial law `M × M →ₚₗ[R] N` of `f : M →ₚₗ[R] N`, sending
`(x, y)` to `f(x + y) - f(x) - f(y)`. -/
def polarize (f : M →ₚₗ[R] N) : M × M →ₚₗ[R] N :=
  f.comp (_root_.LinearMap.fst R M M + _root_.LinearMap.snd R M M).toPolynomialLaw -
    f.comp (_root_.LinearMap.fst R M M).toPolynomialLaw -
    f.comp (_root_.LinearMap.snd R M M).toPolynomialLaw

/-- Definitional formula for `PaperLib.PolynomialLaw.polarize`. -/
theorem polarize_def (f : M →ₚₗ[R] N) :
    polarize f =
      f.comp (_root_.LinearMap.fst R M M + _root_.LinearMap.snd R M M).toPolynomialLaw -
        f.comp (_root_.LinearMap.fst R M M).toPolynomialLaw -
        f.comp (_root_.LinearMap.snd R M M).toPolynomialLaw :=
  (rfl)

private theorem polarize_toFun_prodRight_symm_smul_neg_one (f : M →ₚₗ[R] N) (S : Type*)
    [CommSemiring S] [Algebra R S] (x y : S ⊗[R] M) :
    (polarize f).toFun S ((TensorProduct.prodRight R S S M M).symm (x, y)) =
      f.toFun S (x + y) + (-1 : R) • f.toFun S x + (-1 : R) • f.toFun S y := by
  rw [polarize_def, sub_eq_add_neg, sub_eq_add_neg, _root_.PolynomialLaw.toFun_add_apply,
    _root_.PolynomialLaw.toFun_add_apply, _root_.PolynomialLaw.toFun_neg, Pi.smul_apply,
    _root_.PolynomialLaw.toFun_neg, Pi.smul_apply, _root_.PolynomialLaw.toFun_comp_apply,
    _root_.PolynomialLaw.toFun_comp_apply, _root_.PolynomialLaw.toFun_comp_apply,
    _root_.LinearMap.toPolynomialLaw_toFun, _root_.LinearMap.toPolynomialLaw_toFun,
    _root_.LinearMap.toPolynomialLaw_toFun, _root_.LinearMap.baseChange_add,
    _root_.LinearMap.add_apply, baseChange_fst_prodRight_symm, baseChange_snd_prodRight_symm]

/-- Over any commutative `R`-algebra `S` with `CommRing S`, `polarize f` sends `(x, y)` to
`f.toFun S (x + y) - f.toFun S x - f.toFun S y`. -/
@[simp, grind =]
theorem polarize_toFun_prodRight_symm (f : M →ₚₗ[R] N) (S : Type*) [CommRing S] [Algebra R S]
    (x y : S ⊗[R] M) :
    (polarize f).toFun S ((TensorProduct.prodRight R S S M M).symm (x, y)) =
      f.toFun S (x + y) - f.toFun S x - f.toFun S y := by
  have hneg (z : S ⊗[R] N) : (-1 : R) • z = -z := by
    rw [← algebraMap_smul S (-1 : R) z, map_neg, map_one, neg_one_smul]
  rw [polarize_toFun_prodRight_symm_smul_neg_one, hneg, hneg, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Ground map formula for `PaperLib.PolynomialLaw.polarize`. -/
@[simp, grind =]
theorem ground_polarize (f : M →ₚₗ[R] N) (x : M × M) :
    (polarize f).ground x = f.ground (x.1 + x.2) - f.ground x.1 - f.ground x.2 := by
  simp [polarize_def]

private theorem polarize_sum_tmul_eq {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) {S : Type*}
    [CommSemiring S] [Algebra R S] {m n : ℕ} (u : Fin m → M) (v : Fin n → M) (a : Fin m → S)
    (b : Fin n → S) :
    (polarize f).toFun S ((TensorProduct.prodRight R S S M M).symm
        (∑ i : Fin m, a i ⊗ₜ[R] u i, ∑ j : Fin n, b j ⊗ₜ[R] v j)) =
      ∑ k ∈ (_root_.PolynomialLaw.coeff R N (Sum.elim u v) f).support,
        if (∑ i : Fin m, k (Sum.inl i)) = 1 ∧ (∑ j : Fin n, k (Sum.inr j)) = 1 then
          ((∏ i : Fin m, a i ^ k (Sum.inl i)) * (∏ j : Fin n, b j ^ k (Sum.inr j))) ⊗ₜ[R]
            _root_.PolynomialLaw.coeff R N (Sum.elim u v) f k else 0 := by
  -- Step 1: Express `x + y`, `x`, and `y` in the common spanning family `Sum.elim u v`.
  have hxy : (∑ i : Fin m, a i ⊗ₜ[R] u i) + (∑ j : Fin n, b j ⊗ₜ[R] v j) =
      ∑ p : Fin m ⊕ Fin n, Sum.elim a b p ⊗ₜ[R] Sum.elim u v p := by simp [Fintype.sum_sum_type]
  have hx : (∑ i : Fin m, a i ⊗ₜ[R] u i) =
      ∑ p : Fin m ⊕ Fin n, Sum.elim a 0 p ⊗ₜ[R] Sum.elim u v p := by simp [Fintype.sum_sum_type]
  have hy : (∑ j : Fin n, b j ⊗ₜ[R] v j) =
      ∑ p : Fin m ⊕ Fin n, Sum.elim 0 b p ⊗ₜ[R] Sum.elim u v p := by simp [Fintype.sum_sum_type]
  rw [polarize_toFun_prodRight_symm_smul_neg_one, hxy]
  conv_lhs => arg 1; arg 2; rw [hx]
  conv_lhs => arg 2; rw [hy]
  rw [_root_.PolynomialLaw.toFun_sum_tmul_eq_coeff_sum,
    _root_.PolynomialLaw.toFun_sum_tmul_eq_coeff_sum,
    _root_.PolynomialLaw.toFun_sum_tmul_eq_coeff_sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- Step 2: By degree-2 homogeneity, each nonzero monomial has total degree 2, leaving `(1, 1)`.
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdeg : (∑ i : Fin m, k (Sum.inl i)) + (∑ j : Fin n, k (Sum.inr j)) = 2 := by
    rw [← Fintype.sum_sum_type]
    by_contra hne
    exact Finsupp.mem_support_iff.mp hk (hf.coeff_eq_zero (Sum.elim u v) hne)
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    ← TensorProduct.tmul_smul, neg_one_smul]
  by_cases h11 : (∑ i : Fin m, k (Sum.inl i)) = 1 ∧ (∑ j : Fin n, k (Sum.inr j)) = 1
  · rcases h11 with ⟨hd₁, hd₂⟩
    simp [hd₁, hd₂, Finset.prod_pow_eq_pow_sum]
  · rw [ite_eq_right h11]
    rcases (show ((∑ i : Fin m, k (Sum.inl i)) = 2 ∧ (∑ j : Fin n, k (Sum.inr j)) = 0) ∨
        ((∑ i : Fin m, k (Sum.inl i)) = 0 ∧ (∑ j : Fin n, k (Sum.inr j)) = 2) by omega) with
      ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
    · simp [fun j ↦ Finset.sum_eq_zero_iff.mp hd₂ j (Finset.mem_univ j),
        Finset.prod_pow_eq_pow_sum, hd₁, ← tmul_add]
    · simp [fun i ↦ Finset.sum_eq_zero_iff.mp hd₁ i (Finset.mem_univ i),
        Finset.prod_pow_eq_pow_sum, hd₂, ← tmul_add]

namespace IsHomogeneousOfDegree

/-- The polarization `polarize f` of a quadratic polynomial law `f` (`f.IsHomogeneousOfDegree 2`)
is bihomogeneous of bidegree `(1, 1)`. -/
theorem isBihomogeneousOfDegree_polarize {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) :
    IsBihomogeneousOfDegree 1 1 (polarize f) :=
  isBihomogeneousOfDegree_iff.mpr fun S _ _ s₁ s₂ x₁ x₂ ↦ by
    obtain ⟨m, a, u, rfl⟩ := TensorProduct.exists_sum_tmul_eq x₁
    obtain ⟨n, b, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq x₂
    have hs₁ : s₁ • ∑ i : Fin m, a i ⊗ₜ[R] u i = ∑ i : Fin m, (s₁ * a i) ⊗ₜ[R] u i := by
      simp [Finset.smul_sum, TensorProduct.smul_tmul']
    have hs₂ : s₂ • ∑ j : Fin n, b j ⊗ₜ[R] v j = ∑ j : Fin n, (s₂ * b j) ⊗ₜ[R] v j := by
      simp [Finset.smul_sum, TensorProduct.smul_tmul']
    rw [_root_.PolynomialLaw.toFun'_eq_toFun, hs₁, hs₂, polarize_sum_tmul_eq hf,
      polarize_sum_tmul_eq hf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h11
    · rcases h11 with ⟨hd₁, hd₂⟩
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd₁, hd₂,
        TensorProduct.smul_tmul', smul_eq_mul]
      congr 1; ring
    · rw [smul_zero]

/-- The symmetric `R`-bilinear map `M →ₗ[R] M →ₗ[R] N` associated by polarization to `f`. -/
def polarBilin {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) : BilinMap R M N :=
  (isBihomogeneousOfDegree_polarize hf).toBilinMap

/-- Evaluating `polarBilin hf` at `(m₁, m₂)` yields
`f.ground (m₁ + m₂) - f.ground m₁ - f.ground m₂`. -/
@[simp, grind =]
theorem polarBilin_apply {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) (m₁ m₂ : M) :
    polarBilin hf m₁ m₂ = f.ground (m₁ + m₂) - f.ground m₁ - f.ground m₂ := by
  rw [polarBilin, IsBihomogeneousOfDegree.toBilinMap_apply, ground_polarize]

/-- The polarized bilinear map `polarBilin hf` belongs to `LinearMap.BilinMap.symmSubmodule`. -/
theorem polarBilin_mem_symmSubmodule {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) :
    polarBilin hf ∈ BilinMap.symmSubmodule R M N :=
  BilinMap.mem_symmSubmodule_iff.mpr fun m₁ m₂ ↦ by
    rw [polarBilin_apply, polarBilin_apply, add_comm m₁ m₂]; abel

/-- Symmetry of the polarized bilinear map: `polarBilin hf m₁ m₂ = polarBilin hf m₂ m₁`. -/
theorem polarBilin_symm {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) (m₁ m₂ : M) :
    polarBilin hf m₁ m₂ = polarBilin hf m₂ m₁ :=
  BilinMap.mem_symmSubmodule_iff.mp (polarBilin_mem_symmSubmodule hf) m₁ m₂

/-- For a scalar-valued quadratic polynomial law `f : M →ₚₗ[R] R`, `polarBilin hf` is symmetric. -/
theorem isSymm_polarBilin {f : M →ₚₗ[R] R} (hf : f.IsHomogeneousOfDegree 2) :
    (polarBilin hf).IsSymm :=
  ⟨fun x y ↦ by simpa using polarBilin_symm hf x y⟩

/-- The polynomial law induced by `polarBilin hf` coincides with `polarize f`. -/
@[simp, grind =]
theorem toPolynomialLaw₂_polarBilin {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) :
    (polarBilin hf).toPolynomialLaw₂ = polarize f :=
  (isBihomogeneousOfDegree_polarize hf).toPolynomialLaw₂_toBilinMap

/-- Universal Taylor expansion of a quadratic polynomial law over a commutative `R`-algebra `S`. -/
theorem toFun_add_eq_add_baseChange_polarBilin {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2)
    (S : Type*) [CommSemiring S] [Algebra R S] (x y : S ⊗[R] M) :
    f.toFun S (x + y) =
      f.toFun S x + f.toFun S y + BilinMap.baseChange S (polarBilin hf) x y := by
  have hpol : BilinMap.baseChange S (polarBilin hf) x y =
      f.toFun S (x + y) + (-1 : R) • f.toFun S x + (-1 : R) • f.toFun S y := by
    rw [BilinMap.baseChange_eq_baseChange₂, ← LinearMap.toPolynomialLaw₂_toFun_prodRight_symm,
      toPolynomialLaw₂_polarBilin hf, polarize_toFun_prodRight_symm_smul_neg_one]
  have hcancel (a b : S ⊗[R] N) : b + (a + (-1 : R) • b) = a := by
    calc b + (a + (-1 : R) • b) = a + (b + (-1 : R) • b) := add_left_comm b a _
      _ = a + ((1 : R) • b + (-1 : R) • b) := by
        conv_lhs => arg 2; arg 1; rw [← _root_.one_smul R b]
      _ = a + ((1 + -1 : R) • b) := by rw [← _root_.add_smul]
      _ = a := by simp
  calc f.toFun S (x + y) = f.toFun S x + (f.toFun S y + ((f.toFun S (x + y) +
        (-1 : R) • f.toFun S x) + (-1 : R) • f.toFun S y)) := by rw [hcancel, hcancel]
    _ = f.toFun S x + f.toFun S y + BilinMap.baseChange S (polarBilin hf) x y := by
      rw [← add_assoc (f.toFun S x), hpol]

/-- Universal diagonal identity for a quadratic polynomial law over `S`. -/
theorem baseChange_polarBilin_self {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) (S : Type*)
    [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    BilinMap.baseChange S (polarBilin hf) x x = (2 : R) • f.toFun S x := by
  have h2x : x + x = (2 : R) • x := by
    rw [show (2 : R) = 1 + 1 by norm_num, _root_.add_smul, _root_.one_smul]
  have h2fx : f.toFun S x + f.toFun S x = (2 : R) • f.toFun S x := by
    rw [show (2 : R) = 1 + 1 by norm_num, _root_.add_smul, _root_.one_smul]
  have h4 : f.toFun S (x + x) = (4 : R) • f.toFun S x := by
    rw [h2x, ← algebraMap_smul S (2 : R) x, hf.toFun_smul, ← map_pow, algebraMap_smul]; norm_num
  have h :=
    congrArg (((-2 : R) • f.toFun S x) + ·) (toFun_add_eq_add_baseChange_polarBilin hf S x x)
  rw [h4, h2fx] at h
  simp only [← add_assoc, ← _root_.add_smul] at h
  have h24 : (-2 : R) + 4 = 2 := by norm_num
  have h22 : (-2 : R) + 2 = 0 := by norm_num
  rw [h24, h22, _root_.zero_smul, zero_add] at h
  exact h.symm

/-- Ground diagonal identity: `polarBilin hf m m = (2 : R) • f.ground m`. -/
theorem polarBilin_self {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 2) (m : M) :
    polarBilin hf m m = (2 : R) • f.ground m := by
  have h := congrArg (TensorProduct.lid R N) (baseChange_polarBilin_self hf R (1 ⊗ₜ[R] m))
  rwa [BilinMap.baseChange_eq_baseChange₂, _root_.LinearMap.baseChange₂_tmul, mul_one,
    TensorProduct.lid_tmul, _root_.one_smul, map_smul, ← _root_.PolynomialLaw.toFun'_eq_toFun,
    ← _root_.PolynomialLaw.ground_apply] at h

/-- When `2` is invertible in `R`,
`f = ⅟(2 : R) • PaperLib.LinearMap.compPolynomialLaw₂ (polarBilin hf) id id`. -/
theorem eq_invOf_two_smul_compPolynomialLaw₂ [Invertible (2 : R)] {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree 2) :
    f = ⅟(2 : R) • LinearMap.compPolynomialLaw₂ (polarBilin hf) _root_.PolynomialLaw.id
      _root_.PolynomialLaw.id := by
  ext S _ _ x
  rw [_root_.PolynomialLaw.smul_def, Pi.smul_apply, LinearMap.compPolynomialLaw₂_toFun',
    _root_.PolynomialLaw.id_apply', id_eq, ← BilinMap.baseChange_eq_baseChange₂,
    baseChange_polarBilin_self hf, ← _root_.PolynomialLaw.toFun'_eq_toFun, smul_smul,
    invOf_mul_self, _root_.one_smul]

end IsHomogeneousOfDegree

variable (R M N) in
/-- Away from characteristic `2` (`[Invertible (2 : R)]`), polarization `f ↦ polarBilin hf` and
`B ↦ ⅟(2 : R) • LinearMap.compPolynomialLaw₂ B id id` identify `homogeneousSubmodule R M N 2` with
`LinearMap.BilinMap.symmSubmodule R M N`. -/
def quadraticSymmBilinEquiv [Invertible (2 : R)] :
    _root_.PolynomialLaw.homogeneousSubmodule R M N 2 ≃ₗ[R] BilinMap.symmSubmodule R M N where
  toFun f :=
    ⟨IsHomogeneousOfDegree.polarBilin (_root_.PolynomialLaw.mem_homogeneousSubmodule.mp f.2),
      IsHomogeneousOfDegree.polarBilin_mem_symmSubmodule
        (_root_.PolynomialLaw.mem_homogeneousSubmodule.mp f.2)⟩
  invFun B :=
    ⟨⅟(2 : R) • LinearMap.compPolynomialLaw₂ B.1 _root_.PolynomialLaw.id _root_.PolynomialLaw.id,
      _root_.PolynomialLaw.mem_homogeneousSubmodule.mpr <|
        (IsHomogeneousOfDegree.compPolynomialLaw₂ B.1 _root_.PolynomialLaw.isHomogeneousOfDegree_id
          _root_.PolynomialLaw.isHomogeneousOfDegree_id).smul ⅟(2 : R)⟩
  map_add' f₁ f₂ := Subtype.ext <| _root_.LinearMap.ext fun m₁ ↦ _root_.LinearMap.ext fun m₂ ↦ by
    simp only [Submodule.coe_add, _root_.LinearMap.add_apply,
      IsHomogeneousOfDegree.polarBilin_apply, _root_.PolynomialLaw.ground_add, Pi.add_apply]
    abel
  map_smul' r f := Subtype.ext <| _root_.LinearMap.ext fun m₁ ↦ _root_.LinearMap.ext fun m₂ ↦ by
    simp [IsHomogeneousOfDegree.polarBilin_apply, _root_.PolynomialLaw.ground_smul, smul_sub]
  left_inv f := Subtype.ext
    (IsHomogeneousOfDegree.eq_invOf_two_smul_compPolynomialLaw₂
      (_root_.PolynomialLaw.mem_homogeneousSubmodule.mp f.2)).symm
  right_inv B := Subtype.ext <| _root_.LinearMap.ext fun m₁ ↦ _root_.LinearMap.ext fun m₂ ↦ by
    have hsymm : B.1 m₂ m₁ = B.1 m₁ m₂ := BilinMap.mem_symmSubmodule_iff.mp B.2 m₂ m₁
    simp only [IsHomogeneousOfDegree.polarBilin_apply, _root_.PolynomialLaw.ground_smul,
      Pi.smul_apply, LinearMap.ground_compPolynomialLaw₂, _root_.PolynomialLaw.ground_id_apply,
      map_add, _root_.LinearMap.add_apply, hsymm]
    rw [← smul_sub, ← smul_sub]
    have hdiag :
        B.1 m₁ m₁ + B.1 m₁ m₂ + (B.1 m₁ m₂ + B.1 m₂ m₂) - B.1 m₁ m₁ - B.1 m₂ m₂ =
          (2 : R) • B.1 m₁ m₂ := by
      rw [two_smul]; abel
    rw [hdiag, smul_smul, invOf_mul_self, _root_.one_smul]

/-- Coercing `PaperLib.PolynomialLaw.quadraticSymmBilinEquiv R M N f` to a bilinear map yields
`polarBilin hf`. -/
@[simp, grind =]
theorem coe_quadraticSymmBilinEquiv_apply [Invertible (2 : R)]
    (f : _root_.PolynomialLaw.homogeneousSubmodule R M N 2) :
    (quadraticSymmBilinEquiv R M N f : BilinMap R M N) =
      IsHomogeneousOfDegree.polarBilin (_root_.PolynomialLaw.mem_homogeneousSubmodule.mp f.2) :=
  (rfl)

/-- Coercing `(PaperLib.PolynomialLaw.quadraticSymmBilinEquiv R M N).symm B` to a polynomial law
gives `⅟(2 : R) • LinearMap.compPolynomialLaw₂ B.1 id id`. -/
@[simp, grind =]
theorem coe_quadraticSymmBilinEquiv_symm_apply [Invertible (2 : R)]
    (B : BilinMap.symmSubmodule R M N) :
    ((quadraticSymmBilinEquiv R M N).symm B : M →ₚₗ[R] N) =
      ⅟(2 : R) • LinearMap.compPolynomialLaw₂ B.1 _root_.PolynomialLaw.id
        _root_.PolynomialLaw.id :=
  (rfl)

end Polarization

section Witnesses

/-- Over `ZMod 2`, the squaring polynomial law `power (ZMod 2) (ZMod 2) 2` is nonzero. -/
theorem power_two_zmod_two_ne_zero :
    _root_.PolynomialLaw.power (ZMod 2) (ZMod 2) 2 ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun g ↦ g.ground 1) h
  rw [_root_.PolynomialLaw.ground_power, one_pow, _root_.PolynomialLaw.ground_zero,
    Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Over `ZMod 2`, the polarized bilinear form of `power (ZMod 2) (ZMod 2) 2` vanishes. -/
theorem polarBilin_power_two_zmod_two :
    IsHomogeneousOfDegree.polarBilin
      (_root_.PolynomialLaw.isHomogeneousOfDegree_power (R := ZMod 2) (A := ZMod 2) 2) = 0 :=
  _root_.LinearMap.ext fun x ↦ _root_.LinearMap.ext fun y ↦ by
    rw [IsHomogeneousOfDegree.polarBilin_apply, _root_.PolynomialLaw.ground_power,
      _root_.PolynomialLaw.ground_power, _root_.PolynomialLaw.ground_power,
      _root_.LinearMap.zero_apply, _root_.LinearMap.zero_apply]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc (x + y) ^ 2 - x ^ 2 - y ^ 2 = (2 : ZMod 2) * x * y := by ring
      _ = 0 := by rw [h2, zero_mul, zero_mul]

/-- Over `ZMod 2`, `polarize (power (ZMod 2) (ZMod 2) 2) = 0` despite `power ... 2 ≠ 0`. -/
theorem polarize_power_two_zmod_two :
    polarize (_root_.PolynomialLaw.power (ZMod 2) (ZMod 2) 2) = 0 := by
  rw [← IsHomogeneousOfDegree.toPolynomialLaw₂_polarBilin
      (_root_.PolynomialLaw.isHomogeneousOfDegree_power (R := ZMod 2) (A := ZMod 2) 2),
    polarBilin_power_two_zmod_two, LinearMap.toPolynomialLaw₂_zero]

/-- Non-vacuity theorem on `ℤ × ℤ`: `(_root_.LinearMap.mul ℤ ℤ).toPolynomialLaw₂` is
`(1, 1)`-bihomogeneous and nonzero. -/
theorem exists_isBihomogeneousOfDegree_one_one_ne_zero :
    ∃ F : ℤ × ℤ →ₚₗ[ℤ] ℤ, IsBihomogeneousOfDegree 1 1 F ∧ F ≠ 0 := by
  refine ⟨(_root_.LinearMap.mul ℤ ℤ).toPolynomialLaw₂,
    LinearMap.isBihomogeneousOfDegree_toPolynomialLaw₂ (_root_.LinearMap.mul ℤ ℤ), fun h ↦ ?_⟩
  have h1 := congrArg (fun G ↦ G.ground (1, 1)) h
  simp at h1

/-- Separation theorem on `ℤ × ℤ`: `(x, y) ↦ x ^ 2` is homogeneous of degree `2` yet not
bihomogeneous of bidegree `(1, 1)`. -/
theorem exists_not_isBihomogeneousOfDegree_one_one :
    ∃ F : ℤ × ℤ →ₚₗ[ℤ] ℤ, F.IsHomogeneousOfDegree 2 ∧ ¬ IsBihomogeneousOfDegree 1 1 F := by
  let F : ℤ × ℤ →ₚₗ[ℤ] ℤ :=
    (_root_.PolynomialLaw.power ℤ ℤ 2).comp (_root_.LinearMap.fst ℤ ℤ ℤ).toPolynomialLaw
  have hhom : F.IsHomogeneousOfDegree 2 := by
    simpa using (_root_.PolynomialLaw.isHomogeneousOfDegree_power (R := ℤ) (A := ℤ) 2).comp
      (_root_.LinearMap.fst ℤ ℤ ℤ).isHomogeneousOfDegree_toPolynomialLaw
  refine ⟨F, hhom, fun hbi ↦ ?_⟩
  have h0 := hbi.ground_smul 1 0 1 0
  simp [F] at h0

end Witnesses

end PolynomialLaw

end PaperLib
