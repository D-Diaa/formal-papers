/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CompactFirstCover
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import PaperLib.Geometry.IndexTheory.FiberPoincare
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Vertically Compactly Supported Künneth Theorem and Mayer–Vietoris Gluing

This module defines the vertically compactly supported de Rham Künneth map on product manifolds
`U × M₂` (`U : Opens M₁`) and proves Mayer–Vietoris gluing and bijectivity on finite unions of
open boxes in `ℝ^N`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Künneth map**: for any open subset `U : Opens M₁` of a `C²` manifold `M₁`, any `C²` manifold
   `M₂`, and any degree `k`, the exterior wedge product `compactFirstDeRhamCohomology.extWedge`
   induces an `ℝ`-linear map
   `kunnethMap : kunnethTerm I₁ I₂ U M₂ k →ₗ[ℝ] compactFirstDeRhamCohomology I₁ I₂ U M₂ k`,
   where `kunnethTerm I₁ I₂ U M₂ k = ∏_{p=0}^k H^p_c(U) ⊗_ℝ H^{k-p}_dR(M₂)`.
2. **General-manifold Mayer–Vietoris naturality and gluing**: on any Hausdorff σ-compact
   finite-dimensional `C^∞` manifold `M₁` and any `C^∞` manifold `M₂`, `kunnethMap` intertwines
   the induced extension-by-zero (`kunnethExtK`) and Mayer–Vietoris connecting (`kunnethDelta`)
   maps (`kunnethMap_extendByZero`, `kunnethMap_mayerVietorisδ`) between exact Künneth rows
   (`exact_kunneth_FG`, `exact_kunneth_Gδ`, `exact_kunneth_δF`), yielding the general
   Mayer–Vietoris Five-Lemma gluing step `bijective_kunnethMap_sup` and empty base case
   `bijective_kunnethMap_bot`.
3. **Open boxes and finite box unions**: combining the Fiber Poincaré Lemma on open boxes
   (`bijective_kunnethMap_openBox`) with Mayer–Vietoris gluing proves Künneth bijectivity
   `bijective_kunnethMap_listBoxUnion` on every finite union of open boxes `listBoxUnion L` in
   `ℝ^N`.

## Main definitions

* `PaperLib.Geometry.IndexTheory.kunnethTerm`: Künneth direct sum
  `∏_{p=0}^k H^p_c(U) ⊗_ℝ H^{k-p}_dR(M₂)`.
* `PaperLib.Geometry.IndexTheory.kunnethMap`: exterior-wedge Künneth map
  `kunnethTerm I₁ I₂ U M₂ k →ₗ[ℝ] compactFirstDeRhamCohomology I₁ I₂ U M₂ k`.
* `PaperLib.Geometry.IndexTheory.kunnethExtK`: extension by zero on `kunnethTerm` along `A ≤ B`.
* `PaperLib.Geometry.IndexTheory.kunnethDelta`: Mayer–Vietoris connecting homomorphism on
  `kunnethTerm`.

## Main results

* `PaperLib.Geometry.IndexTheory.kunnethMap_apply`,
  `PaperLib.Geometry.IndexTheory.kunnethMap_single`: pointwise and pure-tensor evaluations of
  `kunnethMap`.
* `PaperLib.Geometry.IndexTheory.kunnethMap_extendByZero`,
  `PaperLib.Geometry.IndexTheory.kunnethMap_mayerVietorisδ`: naturality of `kunnethMap` under
  extension by zero and the compact-first Mayer–Vietoris connecting homomorphism.
* `PaperLib.Geometry.IndexTheory.exact_kunneth_FG`,
  `PaperLib.Geometry.IndexTheory.exact_kunneth_Gδ`,
  `PaperLib.Geometry.IndexTheory.exact_kunneth_δF`: exactness of the Mayer–Vietoris sequence on
  `kunnethTerm`.
* `PaperLib.Geometry.IndexTheory.bijective_kunnethMap_bot`,
  `PaperLib.Geometry.IndexTheory.bijective_kunnethMap_sup`: empty base case and general-manifold
  Mayer–Vietoris gluing for `kunnethMap`.
* `PaperLib.Geometry.IndexTheory.bijective_kunnethMap_openBox`,
  `PaperLib.Geometry.IndexTheory.bijective_kunnethMap_listBoxUnion`: Künneth bijectivity on open
  boxes and finite unions of open boxes in `ℝ^N`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics,
  vol. 82, Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4757-3951-0`.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics, vol. 94, Springer-Verlag, New York, 1983, `doi:10.1007/978-1-4757-1799-0`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.

## Tags

de Rham cohomology, compactly supported cohomology, Künneth theorem, Mayer-Vietoris,
product manifold
-/

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace PaperLib.Geometry.IndexTheory

open TauCeti

noncomputable section

/-! ### Künneth Domain and Exterior-Wedge Map -/

section BoxKunnethSection

variable {E₁ H₁ M₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}

variable (I₁ I₂) in
/-- The Künneth direct sum `∏_{p=0}^k H^p_c(U) ⊗_ℝ H^{k-p}_dR(M₂)`. -/
public abbrev kunnethTerm (U : Opens M₁) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂] (k : ℕ) : Type _ :=
  (p : Fin (k + 1)) →
    compactlySupportedDeRhamCohomology I₁ U p.1 ⊗[ℝ] deRhamCohomology I₂ M₂ (k - p.1)

variable (I₁ I₂) in
/-- The Künneth map `∏_{p=0}^k H^p_c(U) ⊗_ℝ H^{k-p}_dR(M₂) →ₗ H^k_{c,1}(U × M₂)` given by summing
the exterior wedge products in complementary degrees. -/
public def kunnethMap (U : Opens M₁) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂] (k : ℕ) :
    kunnethTerm I₁ I₂ U M₂ k →ₗ[ℝ] compactFirstDeRhamCohomology I₁ I₂ U M₂ k :=
  ∑ p : Fin (k + 1),
    ((compactFirstDeRhamCohomology.castDegree I₁ I₂ (M₁ := U) (M₂ := M₂)
        (by omega : p.1 + (k - p.1) = k)).toLinearMap.comp
      (TensorProduct.lift (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂)
        (M₁ := U) (M₂ := M₂) p.1 (k - p.1)))).comp
      (LinearMap.proj p)

section KunnethMapProps

variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]

/-- Pointwise formula for `kunnethMap` as the sum over degrees `p : Fin (k + 1)` of lifted exterior
wedge products. -/
public theorem kunnethMap_apply (U : Opens M₁) (k : ℕ) (x : kunnethTerm I₁ I₂ U M₂ k) :
    kunnethMap I₁ I₂ U M₂ k x =
      ∑ p : Fin (k + 1),
        compactFirstDeRhamCohomology.castDegree I₁ I₂ (by omega : p.1 + (k - p.1) = k)
          (TensorProduct.lift (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂)
            (M₁ := U) (M₂ := M₂) p.1 (k - p.1)) (x p)) := by
  simp [kunnethMap]

/-- Evaluation of `kunnethMap` on a pure tensor supported in a single bidegree `p`. -/
@[simp]
public theorem kunnethMap_single (U : Opens M₁) (k : ℕ) (p : Fin (k + 1))
    (c : compactlySupportedDeRhamCohomology I₁ U p.1)
    (d : deRhamCohomology I₂ M₂ (k - p.1)) :
    kunnethMap I₁ I₂ U M₂ k (Pi.single p (c ⊗ₜ[ℝ] d)) =
      compactFirstDeRhamCohomology.castDegree I₁ I₂ (by omega : p.1 + (k - p.1) = k)
        (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂) p.1 (k - p.1) c d) := by
  rw [kunnethMap_apply, Finset.sum_eq_single p]
  · simp
  · intro p' _ hp'
    simp [Pi.single_eq_of_ne hp']
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

end KunnethMapProps

end BoxKunnethSection

/-! ### General-Manifold Künneth Mayer–Vietoris Helpers -/

section KunnethMVHelpers

private def deRhamCast {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] {a b : ℕ} (h : a = b) :
    deRhamCohomology I M a ≃ₗ[ℝ] deRhamCohomology I M b :=
  h ▸ LinearEquiv.refl ℝ _

private theorem compactFirst_castDegree_rfl {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 2 M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂]
    {A : Opens M₁} {a : ℕ} (z : compactFirstDeRhamCohomology I₁ I₂ A M₂ a) :
    compactFirstDeRhamCohomology.castDegree I₁ I₂ rfl z = z := by
  obtain ⟨φ, rfl⟩ := compactFirstDeRhamCohomology.mk_surjective I₁ I₂ a z
  rw [compactFirstDeRhamCohomology.castDegree_mk]
  rfl

section GeneralExtByZero

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [T2Space M₁] [IsManifold I₁ 2 M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ 2 M₂]

variable (I₁ I₂) in
/-- Extension by zero on `kunnethTerm` induced by an inclusion of open subsets `A ≤ B` in `M₁`. -/
public def kunnethExtK {A B : Opens M₁} (hAB : A ≤ B) (j : ℕ) :
    kunnethTerm I₁ I₂ A M₂ j →ₗ[ℝ] kunnethTerm I₁ I₂ B M₂ j :=
  LinearMap.pi fun p ↦
    ((compactlySupportedDeRhamCohomology.extendByZero (I := I₁) hAB p.1).rTensor
      (deRhamCohomology I₂ M₂ (j - p.1))).comp (LinearMap.proj p)

/-- Naturality of `kunnethMap` with respect to extension by zero along `A ≤ B` in `M₁`. -/
public theorem kunnethMap_extendByZero {A B : Opens M₁} (hAB : A ≤ B) (j : ℕ)
    (x : kunnethTerm I₁ I₂ A M₂ j) :
    compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) hAB j
        (kunnethMap I₁ I₂ A M₂ j x) =
      kunnethMap I₁ I₂ B M₂ j (kunnethExtK I₁ I₂ hAB j x) := by
  rw [kunnethMap_apply, kunnethMap_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change compactFirstDeRhamCohomology.extendByZero hAB j
      (compactFirstDeRhamCohomology.castDegree I₁ I₂
        (by omega : p.1 + (j - p.1) = j) (TensorProduct.lift _ (x p))) =
    compactFirstDeRhamCohomology.castDegree I₁ I₂
      (by omega : p.1 + (j - p.1) = j)
      (TensorProduct.lift _
        ((compactlySupportedDeRhamCohomology.extendByZero (I := I₁) hAB p.1).rTensor _ (x p)))
  refine TensorProduct.inductionOn (x p) (fun c d ↦ ?_)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  simp only [TensorProduct.lift.tmul, LinearMap.rTensor_tmul]
  have hcast_comm : ∀ {a b : ℕ} (hab : a = b)
      (z : compactFirstDeRhamCohomology I₁ I₂ A M₂ a),
      compactFirstDeRhamCohomology.extendByZero hAB b
        (compactFirstDeRhamCohomology.castDegree I₁ I₂ hab z) =
      compactFirstDeRhamCohomology.castDegree I₁ I₂ hab
        (compactFirstDeRhamCohomology.extendByZero hAB a z) := by
    rintro a _ rfl z
    rw [compactFirst_castDegree_rfl, compactFirst_castDegree_rfl]
  rw [hcast_comm, compactFirstDeRhamCohomology.extendByZero_extWedge]

private def kunnethCastT {A : Opens M₁} (k : ℕ) (p : Fin (k + 1)) :
    (compactlySupportedDeRhamCohomology I₁ A (p.1 + 1) ⊗[ℝ]
        deRhamCohomology I₂ M₂ (k - p.1)) ≃ₗ[ℝ]
      (compactlySupportedDeRhamCohomology I₁ A p.succ.1 ⊗[ℝ]
        deRhamCohomology I₂ M₂ (k + 1 - p.succ.1)) :=
  TensorProduct.congr (LinearEquiv.refl ℝ _)
    (deRhamCast (I := I₂) (M := M₂) (by simp [Fin.val_succ]))

private theorem kunnethCastT_rTensor {A B : Opens M₁} (hAB : A ≤ B)
    (k : ℕ) (p : Fin (k + 1))
    (w : compactlySupportedDeRhamCohomology I₁ A (p.1 + 1) ⊗[ℝ]
      deRhamCohomology I₂ M₂ (k - p.1)) :
    (compactlySupportedDeRhamCohomology.extendByZero (I := I₁) hAB p.succ.1).rTensor
        (deRhamCohomology I₂ M₂ (k + 1 - p.succ.1))
        (kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p w) =
      kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p
        ((compactlySupportedDeRhamCohomology.extendByZero (I := I₁) hAB (p.1 + 1)).rTensor
          (deRhamCohomology I₂ M₂ (k - p.1)) w) := by
  have hgen : ∀ {a b : ℕ} (hab : a = b)
      (z : compactlySupportedDeRhamCohomology I₁ A (p.1 + 1) ⊗[ℝ] deRhamCohomology I₂ M₂ a),
      (compactlySupportedDeRhamCohomology.extendByZero (I := I₁) hAB (p.1 + 1)).rTensor
          (deRhamCohomology I₂ M₂ b)
          (TensorProduct.congr (LinearEquiv.refl ℝ _) (deRhamCast (I := I₂) (M := M₂) hab) z) =
        TensorProduct.congr (LinearEquiv.refl ℝ _) (deRhamCast (I := I₂) (M := M₂) hab)
          ((compactlySupportedDeRhamCohomology.extendByZero (I := I₁) hAB (p.1 + 1)).rTensor
            (deRhamCohomology I₂ M₂ a) z) := by
    rintro a _ rfl z
    simp [deRhamCast]
  exact hgen (by simp [Fin.val_succ]) w

end GeneralExtByZero

section GeneralMayerVietoris

variable {E₁ H₁ M₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [T2Space M₁] [SigmaCompactSpace M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}

variable (I₁ I₂) in
/-- The Mayer–Vietoris connecting homomorphism on `kunnethTerm` induced by
`compactlySupportedMayerVietorisδ` in the first factor. -/
public def kunnethDelta (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] (k : ℕ) :
    kunnethTerm I₁ I₂ (U ⊔ V : Opens M₁) M₂ k →ₗ[ℝ]
      kunnethTerm I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1) :=
  LinearMap.pi fun p' ↦
    Fin.cases
      (0 : kunnethTerm I₁ I₂ (U ⊔ V : Opens M₁) M₂ k →ₗ[ℝ] _)
      (fun p : Fin (k + 1) ↦
        (kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p).toLinearMap.comp
          (((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor
            (deRhamCohomology I₂ M₂ (k - p.1))).comp (LinearMap.proj p)))
      p'

private theorem kunnethDelta_zero {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂] (U V : Opens M₁) (k : ℕ)
    (x : kunnethTerm I₁ I₂ (U ⊔ V : Opens M₁) M₂ k) :
    kunnethDelta I₁ I₂ U V M₂ k x 0 = 0 :=
  rfl

private theorem kunnethDelta_succ {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂] (U V : Opens M₁) (k : ℕ)
    (x : kunnethTerm I₁ I₂ (U ⊔ V : Opens M₁) M₂ k) (p : Fin (k + 1)) :
    kunnethDelta I₁ I₂ U V M₂ k x p.succ =
      kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p
        ((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _ (x p)) :=
  rfl

/-- Compatibility of `kunnethMap` with the compact-first Mayer–Vietoris connecting homomorphism.
-/
public theorem kunnethMap_mayerVietorisδ {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂] (U V : Opens M₁) (k : ℕ)
    (x : kunnethTerm I₁ I₂ (U ⊔ V : Opens M₁) M₂ k) :
    compactFirstMayerVietorisδ I₁ I₂ U V M₂ k
        (kunnethMap I₁ I₂ (U ⊔ V : Opens M₁) M₂ k x) =
      kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1)
        (kunnethDelta I₁ I₂ U V M₂ k x) := by
  rw [kunnethMap_apply, kunnethMap_apply, map_sum]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [kunnethDelta_zero, map_zero, map_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcastT_lift : ∀ {a b : ℕ} (hab : a = b) (ha : (p.1 + 1) + a = k + 1)
      (hb : (p.1 + 1) + b = k + 1)
      (z : compactlySupportedDeRhamCohomology I₁ (U ⊓ V : Opens M₁) (p.1 + 1) ⊗[ℝ]
        deRhamCohomology I₂ M₂ a),
      compactFirstDeRhamCohomology.castDegree I₁ I₂ hb
        (TensorProduct.lift (compactFirstDeRhamCohomology.extWedge
          (I₁ := I₁) (I₂ := I₂) (M₁ := (U ⊓ V : Opens M₁)) (M₂ := M₂) (p.1 + 1) b)
          (TensorProduct.congr (LinearEquiv.refl ℝ _)
            (deRhamCast (I := I₂) (M := M₂) hab) z)) =
      compactFirstDeRhamCohomology.castDegree I₁ I₂ ha
        (TensorProduct.lift (compactFirstDeRhamCohomology.extWedge
          (I₁ := I₁) (I₂ := I₂) (M₁ := (U ⊓ V : Opens M₁)) (M₂ := M₂) (p.1 + 1) a) z) := by
    rintro a _ rfl ha hb z
    simp [deRhamCast]
  rw [kunnethDelta_succ]
  dsimp only [kunnethCastT]
  change _ = compactFirstDeRhamCohomology.castDegree I₁ I₂
      (by simp [Fin.val_succ]; omega : (p.1 + 1) + (k + 1 - p.succ.1) = k + 1)
      (TensorProduct.lift (compactFirstDeRhamCohomology.extWedge
        (I₁ := I₁) (I₂ := I₂) (M₁ := (U ⊓ V : Opens M₁)) (M₂ := M₂)
        (p.1 + 1) (k + 1 - p.succ.1)) _)
  rw [hcastT_lift (by simp [Fin.val_succ]) (by omega)]
  refine TensorProduct.inductionOn (x p) (fun c d ↦ ?_)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  simp only [TensorProduct.lift.tmul, LinearMap.rTensor_tmul]
  have hδ_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : compactFirstDeRhamCohomology I₁ I₂ (U ⊔ V : Opens M₁) M₂ a),
      compactFirstMayerVietorisδ I₁ I₂ U V M₂ b
        (compactFirstDeRhamCohomology.castDegree I₁ I₂ hab z) =
      compactFirstDeRhamCohomology.castDegree I₁ I₂
        (congrArg (· + 1) hab)
        (compactFirstMayerVietorisδ I₁ I₂ U V M₂ a z) := by
    rintro a _ rfl z
    rw [compactFirst_castDegree_rfl, compactFirst_castDegree_rfl]
  have hcast_comp : ∀ {a b c' : ℕ} (hab : a = b) (hbc : b = c')
      (z : compactFirstDeRhamCohomology I₁ I₂ (U ⊓ V : Opens M₁) M₂ a),
      compactFirstDeRhamCohomology.castDegree I₁ I₂ hbc
        (compactFirstDeRhamCohomology.castDegree I₁ I₂ hab z) =
      compactFirstDeRhamCohomology.castDegree I₁ I₂ (hab.trans hbc) z := by
    rintro a _ _ rfl rfl z
    rw [compactFirst_castDegree_rfl, compactFirst_castDegree_rfl]
  rw [hδ_cast, compactFirstMayerVietorisδ_extWedge, hcast_comp]

private theorem rTensor_coprod_prodLeft_symm {A B C D : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] C) (a : A ⊗[ℝ] D) (b : B ⊗[ℝ] D) :
    (f.coprod g).rTensor D ((TensorProduct.prodLeft ℝ ℝ A B D).symm (a, b)) =
      f.rTensor D a + g.rTensor D b := by
  let eP := TensorProduct.prodLeft ℝ ℝ A B D
  have hsplit : eP.symm (a, b) = eP.symm (a, 0) + eP.symm (0, b) := by
    rw [← map_add]; simp
  rw [hsplit, map_add]
  congr 1
  · refine TensorProduct.inductionOn a (fun c d ↦ ?_)
      (fun a₁ a₂ ha₁ ha₂ ↦ by
        have : eP.symm (a₁ + a₂, 0) = eP.symm (a₁, 0) + eP.symm (a₂, 0) := by
          rw [← map_add]; simp
        rw [this, map_add, ha₁, ha₂, map_add])
    have he1 : eP.symm (c ⊗ₜ[ℝ] d, 0) = (c, 0) ⊗ₜ[ℝ] d := eP.injective (by simp [eP])
    rw [he1, LinearMap.rTensor_tmul, LinearMap.coprod_apply, map_zero, add_zero,
      LinearMap.rTensor_tmul]
  · refine TensorProduct.inductionOn b (fun c d ↦ ?_)
      (fun b₁ b₂ hb₁ hb₂ ↦ by
        have : eP.symm (0, b₁ + b₂) = eP.symm (0, b₁) + eP.symm (0, b₂) := by
          rw [← map_add]; simp
        rw [this, map_add, hb₁, hb₂, map_add])
    have he2 : eP.symm (0, c ⊗ₜ[ℝ] d) = (0, c) ⊗ₜ[ℝ] d := eP.injective (by simp [eP])
    rw [he2, LinearMap.rTensor_tmul, LinearMap.coprod_apply, map_zero, zero_add,
      LinearMap.rTensor_tmul]

private theorem prodLeft_rTensor_prod_neg {A B C D : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (f : A →ₗ[ℝ] B) (g : A →ₗ[ℝ] C) (z : A ⊗[ℝ] D) :
    TensorProduct.prodLeft ℝ ℝ B C D ((f.prod (-g)).rTensor D z) =
      (f.rTensor D z, -(g.rTensor D z)) := by
  refine TensorProduct.inductionOn z (fun c d ↦ ?_)
    (fun a b ha hb ↦ by
      rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]; rfl)
  simp [TensorProduct.neg_tmul]

variable (I₁ I₂) in
/-- Exactness of the Mayer–Vietoris sequence on `kunnethTerm` at `K(U) × K(V)`. -/
public theorem exact_kunneth_FG (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] (k : ℕ) :
    Function.Exact
      ((kunnethExtK I₁ I₂ (M₂ := M₂) (inf_le_left : U ⊓ V ≤ U) k).prod
        (-kunnethExtK I₁ I₂ (M₂ := M₂) (inf_le_right : U ⊓ V ≤ V) k))
      ((kunnethExtK I₁ I₂ (M₂ := M₂) (le_sup_left : U ≤ U ⊔ V) k).coprod
        (kunnethExtK I₁ I₂ (M₂ := M₂) (le_sup_right : V ≤ U ⊔ V) k)) := by
  rintro ⟨x₁, x₂⟩
  constructor
  · intro hx
    have hcomp : ∀ p : Fin (k + 1),
        ∃ z : compactlySupportedDeRhamCohomology I₁ (U ⊓ V : Opens M₁) p.1 ⊗[ℝ]
            deRhamCohomology I₂ M₂ (k - p.1),
          ((compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
              (inf_le_left : U ⊓ V ≤ U) p.1).rTensor _ z = x₁ p) ∧
            (-((compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
              (inf_le_right : U ⊓ V ≤ V) p.1).rTensor _ z) = x₂ p) := by
      intro p
      have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Free.of_divisionRing ℝ _
      have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Flat.of_free
      have hMVp := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V p.1
      have hexp := Module.Flat.rTensor_exact (deRhamCohomology I₂ M₂ (k - p.1)) hMVp.2.1
      let eP := TensorProduct.prodLeft ℝ ℝ
        (compactlySupportedDeRhamCohomology I₁ U p.1)
        (compactlySupportedDeRhamCohomology I₁ V p.1)
        (deRhamCohomology I₂ M₂ (k - p.1))
      have hGc_eq : ((compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
          (le_sup_left : U ≤ U ⊔ V) p.1).coprod
          (compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
          (le_sup_right : V ≤ U ⊔ V) p.1)).rTensor (deRhamCohomology I₂ M₂ (k - p.1))
          (eP.symm (x₁ p, x₂ p)) = 0 := by
        rw [rTensor_coprod_prodLeft_symm]
        exact congrFun hx p
      obtain ⟨z, hz⟩ := (hexp _).mp hGc_eq
      have hez : eP (((compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
          (inf_le_left : U ⊓ V ≤ U) p.1).prod
          (-compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
          (inf_le_right : U ⊓ V ≤ V) p.1)).rTensor (deRhamCohomology I₂ M₂ (k - p.1)) z) =
          (x₁ p, x₂ p) := by
        rw [hz, LinearEquiv.apply_symm_apply]
      rw [prodLeft_rTensor_prod_neg, Prod.mk.injEq] at hez
      exact ⟨z, hez⟩
    choose z hz using hcomp
    refine ⟨z, Prod.ext (funext fun p ↦ (hz p).1) (funext fun p ↦ (hz p).2)⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    funext p
    change (compactlySupportedDeRhamCohomology.extendByZero (le_sup_left : U ≤ U ⊔ V) p.1).rTensor
        _ ((compactlySupportedDeRhamCohomology.extendByZero (inf_le_left : U ⊓ V ≤ U) p.1).rTensor
          _ (z p)) +
      (compactlySupportedDeRhamCohomology.extendByZero (le_sup_right : V ≤ U ⊔ V) p.1).rTensor
        _ (-((compactlySupportedDeRhamCohomology.extendByZero
          (inf_le_right : U ⊓ V ≤ V) p.1).rTensor _ (z p))) = 0
    rw [map_neg, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp]
    have hcomp_eq :
        (compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
            (le_sup_left : U ≤ U ⊔ V) p.1).comp
          (compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
            (inf_le_left : U ⊓ V ≤ U) p.1) =
        (compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
            (le_sup_right : V ≤ U ⊔ V) p.1).comp
          (compactlySupportedDeRhamCohomology.extendByZero (I := I₁)
            (inf_le_right : U ⊓ V ≤ V) p.1) := by
      ext c
      simp only [LinearMap.comp_apply,
        compactlySupportedDeRhamCohomology.extendByZero_extendByZero]
    rw [hcomp_eq, add_neg_cancel]

variable (I₁ I₂) in
/-- Exactness of the Mayer–Vietoris sequence on `kunnethTerm` at `K(U ⊔ V)`. -/
public theorem exact_kunneth_Gδ (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] (k : ℕ) :
    Function.Exact
      ((kunnethExtK I₁ I₂ (M₂ := M₂) (le_sup_left : U ≤ U ⊔ V) k).coprod
        (kunnethExtK I₁ I₂ (M₂ := M₂) (le_sup_right : V ≤ U ⊔ V) k))
      (kunnethDelta I₁ I₂ U V M₂ k) := by
  intro x
  constructor
  · intro hx
    have hcomp : ∀ p : Fin (k + 1),
        ∃ a b,
          (compactlySupportedDeRhamCohomology.extendByZero
              (I := I₁) (le_sup_left : U ≤ U ⊔ V) p.1).rTensor
              (deRhamCohomology I₂ M₂ (k - p.1)) a +
            (compactlySupportedDeRhamCohomology.extendByZero
              (I := I₁) (le_sup_right : V ≤ U ⊔ V) p.1).rTensor
              (deRhamCohomology I₂ M₂ (k - p.1)) b = x p := by
      intro p
      have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Free.of_divisionRing ℝ _
      have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Flat.of_free
      have hMVp := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V p.1
      have hexp := Module.Flat.rTensor_exact (deRhamCohomology I₂ M₂ (k - p.1)) hMVp.2.2.1
      have hxp : (compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _ (x p) = 0 := by
        have h0 : kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p
            ((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _ (x p)) = 0 := by
          simpa [kunnethDelta_succ] using congrFun hx p.succ
        exact (kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p).injective
          (h0.trans (map_zero _).symm)
      obtain ⟨w, hw⟩ := (hexp (x p)).mp hxp
      let eP := TensorProduct.prodLeft ℝ ℝ
        (compactlySupportedDeRhamCohomology I₁ U p.1)
        (compactlySupportedDeRhamCohomology I₁ V p.1)
        (deRhamCohomology I₂ M₂ (k - p.1))
      refine ⟨(eP w).1, (eP w).2, ?_⟩
      rw [← rTensor_coprod_prodLeft_symm, Prod.mk.eta, LinearEquiv.symm_apply_apply, hw]
    choose a b hab using hcomp
    exact ⟨(a, b), funext hab⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    funext p'
    refine Fin.cases (kunnethDelta_zero U V k _) (fun p ↦ ?_) p'
    have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Free.of_divisionRing ℝ _
    have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Flat.of_free
    have hMVp := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V p.1
    have hcomp_zero :=
      (Module.Flat.rTensor_exact (deRhamCohomology I₂ M₂ (k - p.1)) hMVp.2.2.1 _).mpr
        ⟨(TensorProduct.prodLeft ℝ ℝ _ _ _).symm (a p, b p), rfl⟩
    rw [kunnethDelta_succ]
    change kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p
        ((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _
          ((compactlySupportedDeRhamCohomology.extendByZero (le_sup_left : U ≤ U ⊔ V) p.1).rTensor
              _ (a p) +
            (compactlySupportedDeRhamCohomology.extendByZero (le_sup_right : V ≤ U ⊔ V) p.1).rTensor
              _ (b p))) = 0
    rw [← rTensor_coprod_prodLeft_symm, hcomp_zero, map_zero]

variable (I₁ I₂) in
/-- Exactness of the Mayer–Vietoris sequence on `kunnethTerm` at `K(U ⊓ V)`. -/
public theorem exact_kunneth_δF (U V : Opens M₁) (M₂ : Type*)
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] (k : ℕ) :
    Function.Exact
      (kunnethDelta I₁ I₂ U V M₂ k)
      ((kunnethExtK I₁ I₂ (M₂ := M₂) (inf_le_left : U ⊓ V ≤ U) (k + 1)).prod
        (-kunnethExtK I₁ I₂ (M₂ := M₂) (inf_le_right : U ⊓ V ≤ V) (k + 1))) := by
  intro y
  constructor
  · intro hy
    have h0 : y 0 = 0 := by
      have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k + 1)) := Module.Free.of_divisionRing ℝ _
      have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k + 1)) := Module.Flat.of_free
      have hMV0 := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V 0
      have hinj0 := Module.Flat.rTensor_preserves_injective_linearMap
        (M := deRhamCohomology I₂ M₂ (k + 1)) _ hMV0.2.2.2
      let y0 : compactlySupportedDeRhamCohomology I₁
          (U ⊓ V : Opens M₁) 0 ⊗[ℝ] deRhamCohomology I₂ M₂ (k + 1) := y 0
      let eP := TensorProduct.prodLeft ℝ ℝ
        (compactlySupportedDeRhamCohomology I₁ U 0)
        (compactlySupportedDeRhamCohomology I₁ V 0)
        (deRhamCohomology I₂ M₂ (k + 1))
      have hFc0 : eP (((compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_left : U ⊓ V ≤ U) 0).prod
          (-compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_right : U ⊓ V ≤ V) 0)).rTensor
          (deRhamCohomology I₂ M₂ (k + 1)) y0) = (0, 0) := by
        rw [prodLeft_rTensor_prod_neg]
        exact Prod.ext (congrFun (congrArg Prod.fst hy) 0) (congrFun (congrArg Prod.snd hy) 0)
      have hFc0' : (((compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_left : U ⊓ V ≤ U) 0).prod
          (-compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_right : U ⊓ V ≤ V) 0)).rTensor
          (deRhamCohomology I₂ M₂ (k + 1)) y0) = 0 :=
        eP.injective (hFc0.trans (map_zero eP).symm)
      exact hinj0 (hFc0'.trans (map_zero _).symm)
    have hsucc : ∀ p : Fin (k + 1),
        ∃ z : compactlySupportedDeRhamCohomology I₁
            (U ⊔ V : Opens M₁) p.1 ⊗[ℝ] deRhamCohomology I₂ M₂ (k - p.1),
          kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p
              ((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _ z) = y p.succ := by
      intro p
      have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Free.of_divisionRing ℝ _
      have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Flat.of_free
      have hMVp := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V p.1
      have hexp := Module.Flat.rTensor_exact (deRhamCohomology I₂ M₂ (k - p.1)) hMVp.1
      let y' := (kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p).symm (y p.succ)
      let eP := TensorProduct.prodLeft ℝ ℝ
        (compactlySupportedDeRhamCohomology I₁ U (p.1 + 1))
        (compactlySupportedDeRhamCohomology I₁ V (p.1 + 1))
        (deRhamCohomology I₂ M₂ (k - p.1))
      have hFcp : ((compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_left : U ⊓ V ≤ U) (p.1 + 1)).prod
          (-compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_right : U ⊓ V ≤ V) (p.1 + 1))).rTensor
          (deRhamCohomology I₂ M₂ (k - p.1)) y' = 0 := by
        apply eP.injective
        rw [map_zero, prodLeft_rTensor_prod_neg]
        have hL0 : (compactlySupportedDeRhamCohomology.extendByZero
            (I := I₁) (inf_le_left : U ⊓ V ≤ U) (p.1 + 1)).rTensor _ y' = 0 := by
          apply (kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p).injective
          rw [map_zero, ← kunnethCastT_rTensor (inf_le_left : U ⊓ V ≤ U) k p y',
            LinearEquiv.apply_symm_apply]
          exact congrFun (congrArg Prod.fst hy) p.succ
        have hR0 : -((compactlySupportedDeRhamCohomology.extendByZero
            (I := I₁) (inf_le_right : U ⊓ V ≤ V) (p.1 + 1)).rTensor _ y') = 0 := by
          apply (kunnethCastT (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k p).injective
          rw [map_zero, map_neg, ← kunnethCastT_rTensor (inf_le_right : U ⊓ V ≤ V) k p y',
            LinearEquiv.apply_symm_apply]
          exact congrFun (congrArg Prod.snd hy) p.succ
        exact Prod.ext hL0 hR0
      obtain ⟨z, hz⟩ := (hexp y').mp hFcp
      exact ⟨z, by rw [hz, LinearEquiv.apply_symm_apply]⟩
    choose z hz using hsucc
    refine ⟨z, funext fun p' ↦ Fin.cases ?_ (fun p ↦ ?_) p'⟩
    · rw [kunnethDelta_zero, h0]
    · rw [kunnethDelta_succ, hz p]
  · rintro ⟨x, rfl⟩
    apply Prod.ext <;> funext p' <;> refine Fin.cases ?_ (fun p ↦ ?_) p'
    · change (compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_left : U ⊓ V ≤ U) (0 : Fin (k + 2)).1).rTensor _
          (kunnethDelta I₁ I₂ U V M₂ k x 0) = 0
      rw [kunnethDelta_zero, map_zero]
    · have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Free.of_divisionRing ℝ _
      have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Flat.of_free
      have hMVp := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V p.1
      have h0 := (Module.Flat.rTensor_exact (deRhamCohomology I₂ M₂ (k - p.1)) hMVp.1 _).mpr
        ⟨x p, rfl⟩
      have hzero : (compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_left : U ⊓ V ≤ U) (p.1 + 1)).rTensor _
          ((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _ (x p)) = 0 := by
        have := congrArg (fun t ↦ (TensorProduct.prodLeft ℝ ℝ _ _ _ t).1) h0
        rw [prodLeft_rTensor_prod_neg] at this
        simpa using this
      change (compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_left : U ⊓ V ≤ U) p.succ.1).rTensor _
          (kunnethDelta I₁ I₂ U V M₂ k x p.succ) = 0
      rw [kunnethDelta_succ, kunnethCastT_rTensor, hzero, map_zero]
    · change -((compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_right : U ⊓ V ≤ V) (0 : Fin (k + 2)).1).rTensor _
          (kunnethDelta I₁ I₂ U V M₂ k x 0)) = 0
      rw [kunnethDelta_zero, map_zero, neg_zero]
    · have : Module.Free ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Free.of_divisionRing ℝ _
      have : Module.Flat ℝ (deRhamCohomology I₂ M₂ (k - p.1)) := Module.Flat.of_free
      have hMVp := exact_compactlySupportedMayerVietoris_cohomology (I := I₁) U V p.1
      have h0 := (Module.Flat.rTensor_exact (deRhamCohomology I₂ M₂ (k - p.1)) hMVp.1 _).mpr
        ⟨x p, rfl⟩
      have hzero : -((compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_right : U ⊓ V ≤ V) (p.1 + 1)).rTensor _
          ((compactlySupportedMayerVietorisδ I₁ U V p.1).rTensor _ (x p))) = 0 := by
        have := congrArg (fun t ↦ (TensorProduct.prodLeft ℝ ℝ _ _ _ t).2) h0
        rw [prodLeft_rTensor_prod_neg] at this
        simpa using this
      change -((compactlySupportedDeRhamCohomology.extendByZero
          (I := I₁) (inf_le_right : U ⊓ V ≤ V) p.succ.1).rTensor _
          (kunnethDelta I₁ I₂ U V M₂ k x p.succ)) = 0
      rw [kunnethDelta_succ, kunnethCastT_rTensor, ← map_neg, hzero, map_zero]

end GeneralMayerVietoris

end KunnethMVHelpers

/-! ### Empty Base Case and Mayer–Vietoris Five-Lemma Gluing -/

section KunnethGluing

/-- **Empty base case for `kunnethMap`.** On the empty open subset `⊥ : Opens M₁`, `kunnethMap`
is bijective in every degree `k`. -/
public theorem bijective_kunnethMap_bot
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 2 M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂] (k : ℕ) :
    Function.Bijective (kunnethMap I₁ I₂ (⊥ : Opens M₁) M₂ k) := by
  have : IsEmpty (⊥ : Opens M₁) := ⟨fun x ↦ x.2⟩
  have hsub1 : Subsingleton (kunnethTerm I₁ I₂ (⊥ : Opens M₁) M₂ k) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ funext fun p ↦ ?_
    change x p = 0
    have : Subsingleton (compactlySupportedDeRhamCohomology I₁ (⊥ : Opens M₁) p.1) :=
      subsingleton_compactlySupportedDeRhamCohomology_of_isEmpty _ p.1
    refine TensorProduct.inductionOn (x p) (fun c d ↦ ?_)
      (fun a b ha hb ↦ by rw [ha, hb, add_zero])
    rw [Subsingleton.elim c 0, TensorProduct.zero_tmul]
  have hsub2 : Subsingleton (compactFirstDeRhamCohomology I₁ I₂ (⊥ : Opens M₁) M₂ k) :=
    compactFirstDeRhamCohomology.subsingleton_of_isEmpty _ _ k
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- **Mayer–Vietoris Five-Lemma gluing for `kunnethMap`.** If `kunnethMap I₁ I₂ _ M₂ j` is
bijective on `U`, `V`, and `U ⊓ V` in every degree `j`, then it is bijective on `U ⊔ V` in every
degree `k`. -/
public theorem bijective_kunnethMap_sup
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁] [T2Space M₁] [SigmaCompactSpace M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂]
    (U V : Opens M₁)
    (hU : ∀ j : ℕ, Function.Bijective (kunnethMap I₁ I₂ U M₂ j))
    (hV : ∀ j : ℕ, Function.Bijective (kunnethMap I₁ I₂ V M₂ j))
    (hUV : ∀ j : ℕ, Function.Bijective (kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ j))
    (k : ℕ) :
    Function.Bijective (kunnethMap I₁ I₂ (U ⊔ V : Opens M₁) M₂ k) := by
  let FK (j : ℕ) :=
    (kunnethExtK I₁ I₂ (M₂ := M₂) (inf_le_left : U ⊓ V ≤ U) j).prod
      (-kunnethExtK I₁ I₂ (M₂ := M₂) (inf_le_right : U ⊓ V ≤ V) j)
  let GK (j : ℕ) :=
    (kunnethExtK I₁ I₂ (M₂ := M₂) (le_sup_left : U ≤ U ⊔ V) j).coprod
      (kunnethExtK I₁ I₂ (M₂ := M₂) (le_sup_right : V ≤ U ⊔ V) j)
  let FF (j : ℕ) :=
    (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_left : U ⊓ V ≤ U) j).prod
      (-compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (inf_le_right : U ⊓ V ≤ V) j)
  let GF (j : ℕ) :=
    (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (le_sup_left : U ≤ U ⊔ V) j).coprod
      (compactFirstDeRhamCohomology.extendByZero (I₁ := I₁) (I₂ := I₂) (M₂ := M₂)
        (le_sup_right : V ≤ U ⊔ V) j)
  let Kprod (j : ℕ) :=
    LinearMap.prodMap (kunnethMap I₁ I₂ U M₂ j) (kunnethMap I₁ I₂ V M₂ j)
  have hsq1 (j : ℕ) (x : kunnethTerm I₁ I₂ (U ⊓ V : Opens M₁) M₂ j) :
      FF j (kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ j x) = (1 : ℝˣ) • Kprod j (FK j x) := by
    rw [one_smul]
    ext : 1
    · exact kunnethMap_extendByZero (inf_le_left : U ⊓ V ≤ U) j x
    · change -(compactFirstDeRhamCohomology.extendByZero (inf_le_right : U ⊓ V ≤ V) j
          (kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ j x)) =
        kunnethMap I₁ I₂ V M₂ j (-(kunnethExtK I₁ I₂ (inf_le_right : U ⊓ V ≤ V) j x))
      rw [map_neg, kunnethMap_extendByZero (inf_le_right : U ⊓ V ≤ V) j x]
  have hsq2 (x : kunnethTerm I₁ I₂ U M₂ k × kunnethTerm I₁ I₂ V M₂ k) :
      GF k (Kprod k x) = (1 : ℝˣ) • kunnethMap I₁ I₂ (U ⊔ V : Opens M₁) M₂ k (GK k x) := by
    rw [one_smul]
    simp only [GF, GK, Kprod, LinearMap.coprod_apply, LinearMap.prodMap_apply, map_add]
    rw [kunnethMap_extendByZero (le_sup_left : U ≤ U ⊔ V) k x.1,
      kunnethMap_extendByZero (le_sup_right : V ≤ U ⊔ V) k x.2]
  have hsq3 (x : kunnethTerm I₁ I₂ (U ⊔ V : Opens M₁) M₂ k) :
      compactFirstMayerVietorisδ I₁ I₂ U V M₂ k
          (kunnethMap I₁ I₂ (U ⊔ V : Opens M₁) M₂ k x) =
        (1 : ℝˣ) • kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1)
          (kunnethDelta I₁ I₂ U V M₂ k x) := by
    rw [one_smul]
    exact kunnethMap_mayerVietorisδ U V k x
  have hMVF := exact_compactFirstMayerVietoris_cohomology (I₁ := I₁) (I₂ := I₂) (M₂ := M₂) U V k
  have hKprod_bij (j : ℕ) : Function.Bijective (Kprod j) :=
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext ((hU j).1 (congrArg Prod.fst h))
        ((hV j).1 (congrArg Prod.snd h)),
      fun ⟨y₁, y₂⟩ ↦ let ⟨x₁, hx₁⟩ := (hU j).2 y₁; let ⟨x₂, hx₂⟩ := (hV j).2 y₂
        ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩⟩
  exact bijective_of_five_lemma_units
    (f₁ := FK k) (f₂ := GK k) (f₃ := kunnethDelta I₁ I₂ U V M₂ k) (f₄ := FK (k + 1))
    (g₁ := FF k) (g₂ := GF k) (g₃ := compactFirstMayerVietorisδ I₁ I₂ U V M₂ k)
    (g₄ := FF (k + 1))
    (α₁ := kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ k)
    (α₂ := Kprod k)
    (α₃ := kunnethMap I₁ I₂ (U ⊔ V : Opens M₁) M₂ k)
    (α₄ := kunnethMap I₁ I₂ (U ⊓ V : Opens M₁) M₂ (k + 1))
    (α₅ := Kprod (k + 1))
    (exact_kunneth_FG I₁ I₂ U V M₂ k) (exact_kunneth_Gδ I₁ I₂ U V M₂ k)
    (exact_kunneth_δF I₁ I₂ U V M₂ k)
    hMVF.2.1 hMVF.2.2.1 hMVF.1
    1 1 1 1
    (hsq1 k) hsq2 hsq3 (hsq1 (k + 1))
    (hUV k).2 (hKprod_bij k) (hUV (k + 1)) (hKprod_bij (k + 1)).1

end KunnethGluing

/-! ### Künneth Bijectivity on Open Boxes and Finite Box Unions -/

section OpenBoxAndUnion

/-- **Künneth theorem for a single open box in `ℝ^N`.** For any open box `B : OpenBox N`, any
smooth manifold `M`, and any degree `k`, `kunnethMap` is a linear bijection
`∏_{p=0}^k H^p_c(B) ⊗_ℝ H^{k-p}_dR(M) ≃ₗ H^k_{c,1}(B × M)`. -/
public theorem bijective_kunnethMap_openBox {N : ℕ} (B : OpenBox N)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (k : ℕ) :
    Function.Bijective (kunnethMap 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I B.toOpens M k) := by
  let EN := EuclideanSpace ℝ (Fin N)
  have hsub_ne : ∀ p : ℕ, p ≠ N →
      Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens p) := fun p hp ↦
    have := subsingleton_compactlySupportedDeRhamCohomology_normedSpace EN (k := p)
      (by rw [finrank_euclideanSpace_fin]; exact hp)
    (compactlySupportedDeRhamCohomology.equivOfDiffeomorph
      B.diffeomorphEuclidean p).toEquiv.subsingleton
  by_cases hk : k < N
  · have hsub1 : Subsingleton (kunnethTerm 𝓘(ℝ, EN) I B.toOpens M k) := by
      refine subsingleton_of_forall_eq 0 fun x ↦ funext fun p ↦ ?_
      change x p = 0
      have : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens p.1) :=
        hsub_ne p.1 (by omega)
      refine TensorProduct.inductionOn (x p) (fun c d ↦ ?_)
        (fun a b ha hb ↦ by rw [ha, hb, add_zero])
      rw [Subsingleton.elim c 0, TensorProduct.zero_tmul]
    have hsub2 : Subsingleton (compactFirstDeRhamCohomology 𝓘(ℝ, EN) I B.toOpens M k) :=
      subsingleton_compactFirstDeRhamCohomology_openBox_of_lt B hk
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · push Not at hk
    let p₀ : Fin (k + 1) := ⟨N, by omega⟩
    let oB := (euclideanOrientation N).restrict B.toOpens
    have hint := compactlySupportedDeRhamCohomology.bijective_integral_of_diffeomorph_normedSpace
      oB B.diffeomorphEuclidean
    obtain ⟨e, he⟩ := hint.2 1
    have he_ne : e ≠ 0 := by
      intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
    let eLin : ℝ ≃ₗ[ℝ] compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens N :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ e)
        ⟨fun r₁ r₂ h ↦ by
          have := congrArg (compactlySupportedDeRhamCohomology.integral oB) h
          simpa [he] using this,
        fun c ↦ ⟨compactlySupportedDeRhamCohomology.integral oB c,
          hint.1 (by simp [he])⟩⟩
    let eTens : deRhamCohomology I M (k - N) ≃ₗ[ℝ]
        compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens N ⊗[ℝ]
          deRhamCohomology I M (k - N) :=
      (TensorProduct.lid ℝ (deRhamCohomology I M (k - N))).symm.trans
        (TensorProduct.congr eLin (LinearEquiv.refl ℝ _))
    let eDom : deRhamCohomology I M (k - N) ≃ₗ[ℝ]
        kunnethTerm 𝓘(ℝ, EN) I B.toOpens M k :=
      LinearEquiv.ofBijective
        ((LinearMap.single ℝ (fun p : Fin (k + 1) ↦
          compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens p.1 ⊗[ℝ]
            deRhamCohomology I M (k - p.1)) p₀).comp eTens.toLinearMap)
        ⟨(Pi.single_injective p₀).comp eTens.injective, fun x ↦ by
          refine ⟨eTens.symm (x p₀), funext fun p ↦ ?_⟩
          by_cases hp : p = p₀
          · subst hp; simp
          · simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne hp]
            have : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens p.1) :=
              hsub_ne p.1 (fun h ↦ hp (Fin.ext h))
            symm
            refine TensorProduct.inductionOn (x p) (fun c d ↦ ?_)
              (fun a b ha hb ↦ by rw [ha, hb, add_zero])
            rw [Subsingleton.elim c 0, TensorProduct.zero_tmul]⟩
    have hcomp :
        (kunnethMap 𝓘(ℝ, EN) I B.toOpens M k).comp eDom.toLinearMap =
        (compactFirstDeRhamCohomology.castDegree 𝓘(ℝ, EN) I
            (by omega : N + (k - N) = k)).toLinearMap.comp
          (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓘(ℝ, EN)) (I₂ := I)
            (M₁ := B.toOpens) (M₂ := M) N (k - N) e) := by
      ext d
      have heDom : eDom d = Pi.single p₀ (e ⊗ₜ[ℝ] d) := by
        change Pi.single (M := fun p : Fin (k + 1) ↦
          compactlySupportedDeRhamCohomology 𝓘(ℝ, EN) B.toOpens p.1 ⊗[ℝ]
            deRhamCohomology I M (k - p.1)) p₀ (eTens d) = _
        simp only [eTens, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
          TensorProduct.congr_tmul, LinearEquiv.refl_apply]
        congr 1
        change (LinearMap.toSpanSingleton ℝ _ e (1 : ℝ)) ⊗ₜ[ℝ] d = e ⊗ₜ[ℝ] d
        rw [LinearMap.toSpanSingleton_apply, one_smul]
      change kunnethMap 𝓘(ℝ, EN) I B.toOpens M k (eDom d) = _
      rw [heDom]
      exact kunnethMap_single B.toOpens k p₀ e d
    have hbij : Function.Bijective
        ((kunnethMap 𝓘(ℝ, EN) I B.toOpens M k).comp eDom.toLinearMap) := by
      rw [hcomp]
      exact (compactFirstDeRhamCohomology.castDegree 𝓘(ℝ, EN) I
        (by omega : N + (k - N) = k)).bijective.comp
        (bijective_extWedge_openBox B (k - N) e he_ne)
    simpa [Function.comp_def] using hbij.comp eDom.symm.bijective

/-- **Künneth theorem for finite unions of open boxes in `ℝ^N`.** For any finite box union
`U = listBoxUnion L`, any smooth manifold `M`, and any degree `k`, `kunnethMap` is a linear
bijection `∏_{p=0}^k H^p_c(U) ⊗_ℝ H^{k-p}_dR(M) ≃ₗ H^k_{c,1}(U × M)`. -/
public theorem bijective_kunnethMap_listBoxUnion {N : ℕ} (L : List (OpenBox N))
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (k : ℕ) :
    Function.Bijective (kunnethMap 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I (listBoxUnion L) M k) :=
  listBoxUnion_induction
    (fun U ↦ ∀ j : ℕ,
      Function.Bijective (kunnethMap 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I U M j))
    (fun j ↦ bijective_kunnethMap_bot j)
    (fun B j ↦ bijective_kunnethMap_openBox B j)
    (fun U V hU hV hUV j ↦ bijective_kunnethMap_sup U V hU hV hUV j) L k

end OpenBoxAndUnion

end

end PaperLib.Geometry.IndexTheory
