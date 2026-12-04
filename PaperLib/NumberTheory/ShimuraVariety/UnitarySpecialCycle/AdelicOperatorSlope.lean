/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.BostEvaluationSlope
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.BostSlopeHeight
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Adelic Operator Logarithmic Height and Arakelov Slope Comparison for Linear Maps

Develops the textbook adelic operator height of $K$-linear maps between Hermitian-metrized adelic
vector bundles over number fields (extending `Arakelov.SlopeStability.AdelicBundle`), together with
exterior-power subspace degree inequalities and Bost maximal/minimal Arakelov slope comparison under
linear injections and equivalences, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Local Euclidean Operator Norm and Intertwined Frame Matrices**:
   attaches to any complex matrix $M \in M_{\iota_2 \times \iota_1}(\mathbb{C})$ its genuine
   Euclidean operator norm $\|M\|_{\mathrm{op}}$ on $\ell^2(\iota_1, \mathbb{C}) \to
   \ell^2(\iota_2, \mathbb{C})$, proves submultiplicativity, conjugation/transpose invariance,
   entry lower bounds, and Frobenius comparison, and packages the intertwined frame matrix
   $A(g_1, g_2, \varphi)$ of $g_2 \circ \varphi \circ g_1^{-1}$.
2. **Adelic Operator Multiplicative and Logarithmic Height**:
   defines `adelicOperatorMulHeight` and `adelicOperatorLogHeight` as the global product over all
   archimedean places (with Euclidean operator norm) and nonarchimedean places (with ultrametric
   sup-entry norm), proving exact normalization on $0$ and $\mathrm{id}$, nonnegativity via the
   number-field product formula, $K^\times$-invariance, submultiplicativity with constant $0$,
   transpose invariance, and comparison with the Frobenius matrix Arakelov height.
3. **Exterior-Power Subspace Degree Inequality and Slope Comparison**:
   proves the local archimedean Plücker norm bound via Loewner congruence and determinant
   monotonicity (`Matrix.PosSemidef.det_le_det`) and the nonarchimedean Plücker norm bound via
   Cauchy–Binet (`TauCeti.det_mul_transpose_eq_sum_plucker_mul`) and Hadamard's ultrametric bound,
   yielding `adelicTwistDegree_le_map_add_mul_adelicOperatorLogHeight`,
   `hasArakelovHeightBound_adelicTwistDegree`, maximal and minimal Arakelov slope comparison under
   linear injections, rank-shifted Bost slope comparison, and dual quotient-slope comparison under
   linear equivalences (verified by a closed `0`-binder private non-vacuity realization over
   $\mathbb{Q}^2$).

## References

* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. **82**
  (1996), no. 1, 21–70.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–231.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs **4**,
  Cambridge University Press, 2006, §2.8.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Semin. Mat.
  Univ. Padova **119** (2008), 21–95.
-/

public noncomputable section

open Complex Finset Matrix Module NumberField Submodule TauCeti
open PaperLib.BostSlopeHeight
open scoped BigOperators ComplexOrder Matrix MatrixOrder Real

namespace PaperLib.AdelicOperatorSlope

/-! ### Section 1: Local Euclidean Operator Norm and Intertwined Frame Matrices -/

section LocalOperatorAndFrames

/-- Continuous `ℂ`-linear Euclidean operator `EuclideanSpace ℂ ι₁ →L[ℂ] EuclideanSpace ℂ ι₂`
induced by matrix-vector multiplication `u ↦ M *ᵥ u`. -/
@[expose] def euclideanMatrixOp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) : EuclideanSpace ℂ ι₁ →L[ℂ] EuclideanSpace ℂ ι₂ :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (ι₂ → ℂ)).symm.toLinearMap.comp
      (M.mulVecLin.comp (WithLp.linearEquiv 2 ℂ (ι₁ → ℂ)).toLinearMap))

/-- Coordinate action of `euclideanMatrixOp M`. -/
theorem euclideanMatrixOp_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) (u : EuclideanSpace ℂ ι₁) (i : ι₂) :
    euclideanMatrixOp M u i = (M *ᵥ u.ofLp) i := rfl
/-- `euclideanMatrixOp 0 = 0`. -/
@[scoped simp]
theorem euclideanMatrixOp_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    euclideanMatrixOp (0 : Matrix ι₂ ι₁ ℂ) = 0 := by ext u i; simp [euclideanMatrixOp_apply]
/-- `euclideanMatrixOp 1 = ContinuousLinearMap.id ℂ _`. -/
@[scoped simp]
theorem euclideanMatrixOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    euclideanMatrixOp (1 : Matrix ι ι ℂ) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext u i; simp [euclideanMatrixOp_apply]

/-- Functoriality `euclideanMatrixOp (B * A) = (euclideanMatrixOp B).comp (euclideanMatrixOp A)`. -/
theorem euclideanMatrixOp_mul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (B : Matrix ι₃ ι₂ ℂ) (A : Matrix ι₂ ι₁ ℂ) :
    euclideanMatrixOp (B * A) = (euclideanMatrixOp B).comp (euclideanMatrixOp A) := by
  ext u i
  simp only [euclideanMatrixOp_apply, ContinuousLinearMap.comp_apply]
  change ((B * A) *ᵥ u.ofLp) i = (B *ᵥ (A *ᵥ u.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Scalar homogeneity `euclideanMatrixOp (c • M) = c • euclideanMatrixOp M`. -/
theorem euclideanMatrixOp_smul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : ℂ) (M : Matrix ι₂ ι₁ ℂ) :
    euclideanMatrixOp (c • M) = c • euclideanMatrixOp M := by
  ext u i; simp [euclideanMatrixOp_apply, Matrix.smul_mulVec]

/-- Submultiplicativity of the Euclidean matrix operator norm:
`‖euclideanMatrixOp (B * A)‖ ≤ ‖euclideanMatrixOp B‖ * ‖euclideanMatrixOp A‖`. -/
theorem norm_euclideanMatrixOp_mul_le {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (B : Matrix ι₃ ι₂ ℂ) (A : Matrix ι₂ ι₁ ℂ) :
    ‖euclideanMatrixOp (B * A)‖ ≤ ‖euclideanMatrixOp B‖ * ‖euclideanMatrixOp A‖ := by
  rw [euclideanMatrixOp_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Entrywise lower bound: every matrix entry satisfies `‖M i j‖ ≤ ‖euclideanMatrixOp M‖`. -/
theorem norm_entry_le_norm_euclideanMatrixOp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) (i : ι₂) (j : ι₁) :
    ‖M i j‖ ≤ ‖euclideanMatrixOp M‖ := by
  classical
  let e : EuclideanSpace ℂ ι₁ := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, Pi.single_apply, apply_ite]
    nlinarith [norm_nonneg e]
  have hcoord : ‖M i j‖ ≤ ‖euclideanMatrixOp M e‖ := by
    have hsq : ‖M i j‖ ^ 2 ≤ ‖euclideanMatrixOp M e‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ‖euclideanMatrixOp M e i‖ ^ 2 = ‖M i j‖ ^ 2 := by
        rw [euclideanMatrixOp_apply]
        simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun k ↦ ‖euclideanMatrixOp M e k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hop := ContinuousLinearMap.le_opNorm (euclideanMatrixOp M) e
  rw [he_norm, mul_one] at hop
  exact hcoord.trans hop

/-- Frobenius upper bound: `‖euclideanMatrixOp M‖ ≤ √(∑ i, ∑ j, ‖M i j‖^2)`. -/
theorem norm_euclideanMatrixOp_le_frobenius {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) :
    ‖euclideanMatrixOp M‖ ≤ Real.sqrt (∑ i : ι₂, ∑ j : ι₁, ‖M i j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hf_nn : 0 ≤ ∑ i : ι₂, ∑ j : ι₁, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖euclideanMatrixOp M u‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι₂, ∑ j : ι₁, ‖M i j‖ ^ 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [euclideanMatrixOp_apply]
    have htri : ‖(M *ᵥ u.ofLp) i‖ ≤ ∑ j : ι₁, ‖M i j‖ * ‖u.ofLp j‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖u.ofLp j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Complex-conjugation invariance `‖euclideanMatrixOp (M.map star)‖ = ‖euclideanMatrixOp M‖`. -/
theorem norm_euclideanMatrixOp_conj {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) :
    ‖euclideanMatrixOp (M.map (starRingEnd ℂ))‖ = ‖euclideanMatrixOp M‖ := by
  have hle : ∀ N : Matrix ι₂ ι₁ ℂ,
      ‖euclideanMatrixOp (N.map (starRingEnd ℂ))‖ ≤ ‖euclideanMatrixOp N‖ := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    let u' : EuclideanSpace ℂ ι₁ := WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (u.ofLp j))
    have hu' : ‖u'‖ = ‖u‖ := by
      have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [u']
      nlinarith [norm_nonneg u', norm_nonneg u]
    have hmu : ‖euclideanMatrixOp (N.map (starRingEnd ℂ)) u‖ = ‖euclideanMatrixOp N u'‖ := by
      have hsq : ‖euclideanMatrixOp (N.map (starRingEnd ℂ)) u‖ ^ 2 =
          ‖euclideanMatrixOp N u'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [euclideanMatrixOp_apply, euclideanMatrixOp_apply, Matrix.mulVec, Matrix.mulVec,
          dotProduct, dotProduct]
        have hconj : ∑ j : ι₁, (N.map (starRingEnd ℂ)) i j * u.ofLp j =
            starRingEnd ℂ (∑ j : ι₁, N i j * u'.ofLp j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [u']
        rw [hconj, Complex.norm_conj]
      nlinarith [norm_nonneg (euclideanMatrixOp (N.map (starRingEnd ℂ)) u),
        norm_nonneg (euclideanMatrixOp N u')]
    rw [hmu, ← hu']
    exact ContinuousLinearMap.le_opNorm (euclideanMatrixOp N) u'
  refine le_antisymm (hle M) ?_
  have hinv : (M.map (starRingEnd ℂ)).map (starRingEnd ℂ) = M := by ext i j; simp
  calc ‖euclideanMatrixOp M‖
      = ‖euclideanMatrixOp ((M.map (starRingEnd ℂ)).map (starRingEnd ℂ))‖ := by rw [hinv]
    _ ≤ ‖euclideanMatrixOp (M.map (starRingEnd ℂ))‖ := hle _

private theorem norm_euclideanMatrixOp_conjTranspose_le {α β : Type*} [Fintype α] [Fintype β]
    (N : Matrix β α ℂ) :
    ‖euclideanMatrixOp Nᴴ‖ ≤ ‖euclideanMatrixOp N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ α := euclideanMatrixOp Nᴴ v
  by_cases hw : ‖w‖ = 0
  · rw [show ‖euclideanMatrixOp Nᴴ v‖ = 0 from hw]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hinner_eq : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ v (euclideanMatrixOp N w) := by
      have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ j : α, w.ofLp j * starRingEnd ℂ (w.ofLp j) := by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 : inner ℂ v (euclideanMatrixOp N w) =
          ∑ j : α, w.ofLp j * starRingEnd ℂ (w.ofLp j) := by
        rw [PiLp.inner_apply]
        have hsum1 : ∑ i : β, inner ℂ (v.ofLp i) ((euclideanMatrixOp N w).ofLp i) =
            ∑ i : β, ∑ j : α, w.ofLp j * (N i j * starRingEnd ℂ (v.ofLp i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, euclideanMatrixOp_apply, Matrix.mulVec, dotProduct,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have hconj : starRingEnd ℂ (w.ofLp j) = ∑ i : β, N i j * starRingEnd ℂ (v.ofLp i) := by
          change starRingEnd ℂ ((Nᴴ *ᵥ v.ofLp) j) = _
          rw [Matrix.mulVec, dotProduct, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.conjTranspose_apply]
        exact hconj.symm
      exact h1.trans h2.symm
    have hre : ‖w‖ ^ 2 = (inner ℂ v (euclideanMatrixOp N w)).re := by
      have h := congrArg Complex.re hinner_eq
      rwa [Complex.ofReal_re] at h
    have hcs : (inner ℂ v (euclideanMatrixOp N w)).re ≤ ‖v‖ * ‖euclideanMatrixOp N w‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hop := ContinuousLinearMap.le_opNorm (euclideanMatrixOp N) w
    have hsq : ‖w‖ * ‖w‖ ≤ (‖euclideanMatrixOp N‖ * ‖v‖) * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq _).symm
        _ ≤ ‖v‖ * ‖euclideanMatrixOp N w‖ := hre ▸ hcs
        _ ≤ ‖v‖ * (‖euclideanMatrixOp N‖ * ‖w‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
        _ = (‖euclideanMatrixOp N‖ * ‖v‖) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right hsq hw_pos

/-- Hermitian-adjoint invariance `‖euclideanMatrixOp Mᴴ‖ = ‖euclideanMatrixOp M‖`. -/
theorem norm_euclideanMatrixOp_conjTranspose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) :
    ‖euclideanMatrixOp Mᴴ‖ = ‖euclideanMatrixOp M‖ :=
  le_antisymm (norm_euclideanMatrixOp_conjTranspose_le M)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using
      norm_euclideanMatrixOp_conjTranspose_le Mᴴ)

/-- Transpose invariance `‖euclideanMatrixOp Mᵀ‖ = ‖euclideanMatrixOp M‖`. -/
theorem norm_euclideanMatrixOp_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₂ ι₁ ℂ) :
    ‖euclideanMatrixOp Mᵀ‖ = ‖euclideanMatrixOp M‖ := by
  have hEq : Mᵀ = (M.map (starRingEnd ℂ))ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hEq, norm_euclideanMatrixOp_conjTranspose, norm_euclideanMatrixOp_conj]

variable {K : Type*} [Field K]

/-- Intertwined linear map `g₂ ∘ φ ∘ g₁⁻¹` expressing `φ : (ι₁ → K) →ₗ[K] (ι₂ → K)` in the
untwisted standard adelic frames of `(ι₁ → K, g₁)` and `(ι₂ → K, g₂)`. -/
@[expose] def intertwinedMap {ι₁ ι₂ : Type*}
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) : (ι₁ → K) →ₗ[K] (ι₂ → K) :=
  g₂.toLinearMap.comp (φ.comp g₁.symm.toLinearMap)

/-- Definitional unfolding of `intertwinedMap`. -/
theorem intertwinedMap_def {ι₁ ι₂ : Type*}
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    intertwinedMap g₁ g₂ φ = g₂.toLinearMap.comp (φ.comp g₁.symm.toLinearMap) := rfl
/-- Pointwise evaluation of `intertwinedMap`. -/
theorem intertwinedMap_apply {ι₁ ι₂ : Type*}
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ → K) :
    intertwinedMap g₁ g₂ φ x = g₂ (φ (g₁.symm x)) := rfl

/-- `intertwinedMap` preserves zero, identity, scalar multiples, and composition. -/
theorem intertwinedMap_basic {ι₁ ι₂ ι₃ : Type*}
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (g₃ : (ι₃ → K) ≃ₗ[K] (ι₃ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) (ψ : (ι₂ → K) →ₗ[K] (ι₃ → K)) (c : K) :
    intertwinedMap g₁ g₂ 0 = 0 ∧
      intertwinedMap g₁ g₁ LinearMap.id = LinearMap.id ∧
      intertwinedMap g₁ g₂ (c • φ) = c • intertwinedMap g₁ g₂ φ ∧
      intertwinedMap g₁ g₃ (ψ.comp φ) =
        (intertwinedMap g₂ g₃ ψ).comp (intertwinedMap g₁ g₂ φ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x i <;> simp [intertwinedMap_apply]

/-- Standard-basis matrix `A(g₁, g₂, φ) : Matrix ι₂ ι₁ K` of `intertwinedMap g₁ g₂ φ`. -/
@[expose] def intertwinedMatrix {ι₁ ι₂ : Type*}
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) : Matrix ι₂ ι₁ K := by
  classical
  exact fun i j ↦ intertwinedMap g₁ g₂ φ (Pi.single j (1 : K)) i

/-- Matrix-vector evaluation recovers `intertwinedMap g₁ g₂ φ`. -/
theorem intertwinedMatrix_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ → K) :
    intertwinedMatrix g₁ g₂ φ *ᵥ x = intertwinedMap g₁ g₂ φ x := by
  classical
  have hx : x = ∑ j : ι₁, x j • Pi.single j (1 : K) := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext i
  simp [Matrix.mulVec, dotProduct, intertwinedMatrix, mul_comm]

/-- `intertwinedMatrix g₁ g₂ φ = 0` iff `φ = 0`. -/
theorem intertwinedMatrix_eq_zero_iff {ι₁ ι₂ : Type*} [Finite ι₁]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    intertwinedMatrix g₁ g₂ φ = 0 ↔ φ = 0 := by
  let _ := Fintype.ofFinite ι₁
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · apply LinearMap.ext; intro x
    have hmap : intertwinedMap g₁ g₂ φ (g₁ x) = 0 := by
      rw [← intertwinedMatrix_mulVec, h0, Matrix.zero_mulVec]
    rw [intertwinedMap_apply, g₁.symm_apply_apply] at hmap
    exact g₂.injective (hmap.trans (map_zero g₂).symm)
  · subst h0; ext i j; simp [intertwinedMatrix, intertwinedMap_apply]

/-- Identity matrix identity for `intertwinedMatrix`. -/
theorem intertwinedMatrix_id {ι : Type*} [DecidableEq ι]
    (g : (ι → K) ≃ₗ[K] (ι → K)) :
    intertwinedMatrix g g LinearMap.id = (1 : Matrix ι ι K) := by
  classical
  ext i j
  simp [intertwinedMatrix, intertwinedMap_apply, Pi.single_apply, Matrix.one_apply]

/-- Scalar and composition functoriality of `intertwinedMatrix`. -/
theorem intertwinedMatrix_smul_and_comp {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (g₃ : (ι₃ → K) ≃ₗ[K] (ι₃ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) (ψ : (ι₂ → K) →ₗ[K] (ι₃ → K)) (c : K) :
    intertwinedMatrix g₁ g₂ (c • φ) = c • intertwinedMatrix g₁ g₂ φ ∧
      intertwinedMatrix g₁ g₃ (ψ.comp φ) =
        intertwinedMatrix g₂ g₃ ψ * intertwinedMatrix g₁ g₂ φ := by
  classical
  refine ⟨by ext i j; simp [intertwinedMatrix, intertwinedMap_apply], ?_⟩
  ext i j
  have h1 := congrFun (intertwinedMatrix_mulVec g₂ g₃ ψ
    (intertwinedMap g₁ g₂ φ (Pi.single j (1 : K)))) i
  simpa [intertwinedMatrix, intertwinedMap_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    using h1.symm

end LocalOperatorAndFrames

/-! ### Section 2: Adelic Operator Multiplicative and Logarithmic Height -/

section AdelicOperatorHeight

variable {K : Type*} [Field K] [NumberField K]

/-- Multiplicative adelic operator height of a `K`-linear map `φ : (ι₁ → K) →ₗ[K] (ι₂ → K)`
between twisted adelic vector bundles `(ι₁ → K, g₁)` and `(ι₂ → K, g₂)`: equals `1` if `φ = 0`,
and otherwise `(∏ w, ‖A_w‖_op^{w.mult}) * ∏ᶠ v, ⨆ (i, j), v (A i j)` where
`A = intertwinedMatrix g₁ g₂ φ`. -/
@[expose] def adelicOperatorMulHeight {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) : ℝ := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let A := intertwinedMatrix g₁ g₂ φ
  exact if A = 0 then 1 else
    (∏ w : InfinitePlace K, ‖euclideanMatrixOp (A.map w.embedding)‖ ^ w.mult) *
      ∏ᶠ v : FinitePlace K, ⨆ q : ι₂ × ι₁, v (A q.1 q.2)

/-- Logarithmic adelic operator height `log (adelicOperatorMulHeight g₁ g₂ φ)`. -/
@[expose] def adelicOperatorLogHeight {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) : ℝ :=
  Real.log (adelicOperatorMulHeight g₁ g₂ φ)

/-- Definitional relation `adelicOperatorLogHeight g₁ g₂ φ = log (adelicOperatorMulHeight g₁ g₂ φ)`.
-/
theorem adelicOperatorLogHeight_def {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    adelicOperatorLogHeight g₁ g₂ φ = Real.log (adelicOperatorMulHeight g₁ g₂ φ) :=
  rfl

private theorem norm_euclideanMatrixOp_congr_fintype {ι₁ ι₂ : Type*}
    (f₁ f₁' : Fintype ι₁) (f₂ f₂' : Fintype ι₂) (M : Matrix ι₂ ι₁ ℂ) :
    (let _ := f₁; let _ := f₂; ‖euclideanMatrixOp M‖) =
      (let _ := f₁'; let _ := f₂'; ‖euclideanMatrixOp M‖) := by
  cases Subsingleton.elim f₁ f₁'
  cases Subsingleton.elim f₂ f₂'
  rfl

/-- Local product formula for `adelicOperatorMulHeight` of a nonzero map `φ ≠ 0`. -/
theorem adelicOperatorMulHeight_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : φ ≠ 0) :
    adelicOperatorMulHeight g₁ g₂ φ =
      (∏ w : InfinitePlace K,
          ‖euclideanMatrixOp ((intertwinedMatrix g₁ g₂ φ).map w.embedding)‖ ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ q : ι₂ × ι₁, v (intertwinedMatrix g₁ g₂ φ q.1 q.2) := by
  have hA : intertwinedMatrix g₁ g₂ φ ≠ 0 := by rwa [ne_eq, intertwinedMatrix_eq_zero_iff]
  unfold adelicOperatorMulHeight
  simp only [hA, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ w.mult) ?_
  exact norm_euclideanMatrixOp_congr_fintype (Fintype.ofFinite ι₁) _ (Fintype.ofFinite ι₂) _ _

/-- Zero-map normalization: `adelicOperatorMulHeight g₁ g₂ 0 = 1`. -/
@[scoped simp]
theorem adelicOperatorMulHeight_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K)) :
    adelicOperatorMulHeight g₁ g₂ 0 = 1 := by
  have h0 : intertwinedMatrix g₁ g₂ (0 : (ι₁ → K) →ₗ[K] (ι₂ → K)) = 0 :=
    (intertwinedMatrix_eq_zero_iff g₁ g₂ 0).mpr rfl
  unfold adelicOperatorMulHeight
  simp [h0]

/-- Zero-map logarithmic height vanishes: `adelicOperatorLogHeight g₁ g₂ 0 = 0`. -/
@[scoped simp]
theorem adelicOperatorLogHeight_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K)) :
    adelicOperatorLogHeight g₁ g₂ 0 = 0 := by
  rw [adelicOperatorLogHeight_def, adelicOperatorMulHeight_zero, Real.log_one]
/-- Frame-intertwining reduction: `adelicOperatorMulHeight g₁ g₂ φ` equals the untwisted operator
height of `intertwinedMap g₁ g₂ φ`. -/
theorem adelicOperatorMulHeight_intertwined {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    adelicOperatorMulHeight g₁ g₂ φ =
      adelicOperatorMulHeight (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K))
        (intertwinedMap g₁ g₂ φ) := by
  have hmat : intertwinedMatrix g₁ g₂ φ =
      intertwinedMatrix (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K))
        (intertwinedMap g₁ g₂ φ) := by ext i j; simp [intertwinedMatrix, intertwinedMap_apply]
  unfold adelicOperatorMulHeight; rw [hmat]
/-- Logarithmic frame-intertwining reduction. -/
theorem adelicOperatorLogHeight_intertwined {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    adelicOperatorLogHeight g₁ g₂ φ =
      adelicOperatorLogHeight (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K))
        (intertwinedMap g₁ g₂ φ) := by
  rw [adelicOperatorLogHeight_def, adelicOperatorLogHeight_def,
    adelicOperatorMulHeight_intertwined]

/-- Identity-map normalization: `adelicOperatorMulHeight g g LinearMap.id = 1`. -/
@[scoped simp]
theorem adelicOperatorMulHeight_id {ι : Type*} [Finite ι] (g : (ι → K) ≃ₗ[K] (ι → K)) :
    adelicOperatorMulHeight g g LinearMap.id = 1 := by
  classical
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hid0 : (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) = 0 := by
      apply LinearMap.ext; intro x; ext i; exact hE.elim i
    rw [hid0, adelicOperatorMulHeight_zero]
  · have hid_ne : (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) ≠ 0 := fun h0 ↦ by
      obtain ⟨i₀⟩ := hNE
      have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single i₀ (1 : K))) i₀
      simp at h1
    rw [adelicOperatorMulHeight_eq g g hid_ne, intertwinedMatrix_id g]
    have hinf : ∀ w : InfinitePlace K,
        ‖euclideanMatrixOp ((1 : Matrix ι ι K).map w.embedding)‖ ^ w.mult = 1 := fun w ↦ by
      have hm : (1 : Matrix ι ι K).map w.embedding = (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Matrix.one_apply]
      rw [hm, euclideanMatrixOp_one]
      have hnt : Nontrivial (EuclideanSpace ℂ ι) := by
        obtain ⟨i₀⟩ := hNE
        refine ⟨WithLp.toLp 2 (Pi.single i₀ 1), 0, fun h ↦ ?_⟩
        have h1 := congrFun (congrArg WithLp.ofLp h) i₀
        simp at h1
      rw [ContinuousLinearMap.norm_id, one_pow]
    have hfin : ∀ v : FinitePlace K, ⨆ q : ι × ι, v ((1 : Matrix ι ι K) q.1 q.2) = 1 := fun v ↦ by
      refine le_antisymm (ciSup_le fun q ↦ ?_) ?_
      · simp only [Matrix.one_apply]; split_ifs <;> simp
      · obtain ⟨i₀⟩ := hNE
        exact Finite.le_ciSup_of_le (i₀, i₀) (by simp)
    simp_rw [hinf, hfin]
    simp

/-- Identity-map logarithmic operator height vanishes:
`adelicOperatorLogHeight g g LinearMap.id = 0`. -/
@[scoped simp]
theorem adelicOperatorLogHeight_id {ι : Type*} [Finite ι] (g : (ι → K) ≃ₗ[K] (ι → K)) :
    adelicOperatorLogHeight g g LinearMap.id = 0 := by
  rw [adelicOperatorLogHeight_def, adelicOperatorMulHeight_id, Real.log_one]

/-- Frame-isometry vanishing: `g₂⁻¹ ∘ g₁` has adelic operator log-height `0`. -/
theorem adelicOperatorLogHeight_frameIsometry {ι : Type*} [Finite ι]
    (g₁ g₂ : (ι → K) ≃ₗ[K] (ι → K)) :
    adelicOperatorLogHeight g₁ g₂ (g₂.symm.toLinearMap.comp g₁.toLinearMap) = 0 := by
  rw [adelicOperatorLogHeight_intertwined]
  have hid : intertwinedMap g₁ g₂ (g₂.symm.toLinearMap.comp g₁.toLinearMap) = LinearMap.id := by
    apply LinearMap.ext; intro x; ext i; simp [intertwinedMap_apply]
  rw [hid, adelicOperatorLogHeight_id]

/-- **Product-Formula Lower Bound**: `1 ≤ adelicOperatorMulHeight g₁ g₂ φ` for every linear map
`φ : (ι₁ → K) →ₗ[K] (ι₂ → K)`. -/
theorem one_le_adelicOperatorMulHeight {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    1 ≤ adelicOperatorMulHeight g₁ g₂ φ := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  rcases eq_or_ne φ 0 with rfl | hφ
  · rw [adelicOperatorMulHeight_zero]
  · rw [adelicOperatorMulHeight_eq g₁ g₂ hφ]
    set A := intertwinedMatrix g₁ g₂ φ
    have hA_ne : A ≠ 0 := by rwa [ne_eq, intertwinedMatrix_eq_zero_iff]
    have ha_ne : (fun q : ι₂ × ι₁ ↦ A q.1 q.2) ≠ 0 := fun h0 ↦
      hA_ne (Matrix.ext fun i j ↦ congrFun h0 (i, j))
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ι₂ × ι₁, A q₀.1 q₀.2 ≠ 0 := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    rw [← NumberField.prod_abs_eq_one hq₀]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun v ↦ v.val.nonneg _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (norm_nonneg _) _)
    · refine Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (AbsoluteValue.nonneg w.val _) _)
        fun w _ ↦ ?_
      refine pow_le_pow_left₀ (AbsoluteValue.nonneg w.val _) ?_ w.mult
      have hw_eq : w (A q₀.1 q₀.2) = ‖w.embedding (A q₀.1 q₀.2)‖ :=
        (InfinitePlace.norm_embedding_eq w (A q₀.1 q₀.2)).symm
      exact (le_of_eq hw_eq).trans
        (norm_entry_le_norm_euclideanMatrixOp (A.map w.embedding) q₀.1 q₀.2)
    · exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hq₀)
        (fun v ↦ v.val.nonneg _)
        (NumberField.FinitePlace.hasFiniteMulSupport_iSup ha_ne)
        fun v ↦ Finite.le_ciSup_of_le q₀ le_rfl

/-- Strict positivity `0 < adelicOperatorMulHeight g₁ g₂ φ`. -/
theorem adelicOperatorMulHeight_pos {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    0 < adelicOperatorMulHeight g₁ g₂ φ :=
  lt_of_lt_of_le zero_lt_one (one_le_adelicOperatorMulHeight g₁ g₂ φ)
/-- **Nonnegativity of Adelic Operator Log-Height**: `0 ≤ adelicOperatorLogHeight g₁ g₂ φ`. -/
theorem adelicOperatorLogHeight_nonneg {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    0 ≤ adelicOperatorLogHeight g₁ g₂ φ :=
  Real.log_nonneg (one_le_adelicOperatorMulHeight g₁ g₂ φ)

/-- **Projective `Kˣ`-Scalar Invariance** of `adelicOperatorMulHeight`. -/
theorem adelicOperatorMulHeight_smul {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) {c : K} (hc : c ≠ 0) :
    adelicOperatorMulHeight g₁ g₂ (c • φ) = adelicOperatorMulHeight g₁ g₂ φ := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  · have hcφ : c • φ ≠ 0 := smul_ne_zero hc hφ
    rw [adelicOperatorMulHeight_eq g₁ g₂ hcφ, adelicOperatorMulHeight_eq g₁ g₂ hφ]
    set A := intertwinedMatrix g₁ g₂ φ
    have hA_ne : A ≠ 0 := by rwa [ne_eq, intertwinedMatrix_eq_zero_iff]
    have ha_ne : (fun q : ι₂ × ι₁ ↦ A q.1 q.2) ≠ 0 := fun h0 ↦
      hA_ne (Matrix.ext fun i j ↦ congrFun h0 (i, j))
    have hmat : intertwinedMatrix g₁ g₂ (c • φ) = c • A := by
      ext i j; simp [A, intertwinedMatrix, intertwinedMap_apply]
    rw [hmat]
    have hinf : ∀ w : InfinitePlace K,
        ‖euclideanMatrixOp ((c • A).map w.embedding)‖ ^ w.mult =
          w c ^ w.mult * ‖euclideanMatrixOp (A.map w.embedding)‖ ^ w.mult := fun w ↦ by
      have hm : (c • A).map w.embedding = w.embedding c • A.map w.embedding := by ext i j; simp
      rw [hm, euclideanMatrixOp_smul, norm_smul, mul_pow, InfinitePlace.norm_embedding_eq]
    have hfin : ∀ v : FinitePlace K,
        (⨆ q : ι₂ × ι₁, v ((c • A) q.1 q.2)) = v c * ⨆ q : ι₂ × ι₁, v (A q.1 q.2) := fun v ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (Real.mul_iSup_of_nonneg (v.val.nonneg c) fun q : ι₂ × ι₁ ↦ v (A q.1 q.2)).symm
    simp_rw [hinf, hfin]
    rw [Finset.prod_mul_distrib,
      finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc)
        (NumberField.FinitePlace.hasFiniteMulSupport_iSup ha_ne),
      mul_mul_mul_comm, NumberField.prod_abs_eq_one hc, one_mul]

/-- **Projective `Kˣ`-Scalar Invariance** of `adelicOperatorLogHeight`. -/
theorem adelicOperatorLogHeight_smul {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) {c : K} (hc : c ≠ 0) :
    adelicOperatorLogHeight g₁ g₂ (c • φ) = adelicOperatorLogHeight g₁ g₂ φ := by
  rw [adelicOperatorLogHeight_def, adelicOperatorLogHeight_def,
    adelicOperatorMulHeight_smul g₁ g₂ φ hc]

private theorem finitePlace_iSup_matrix_mul_le {ι₁ ι₂ ι₃ : Type*}
    [Finite ι₁] [Fintype ι₂] [Finite ι₃] [Nonempty ι₂]
    (v : FinitePlace K) (B : Matrix ι₃ ι₂ K) (A : Matrix ι₂ ι₁ K) :
    (⨆ q : ι₃ × ι₁, v ((B * A) q.1 q.2)) ≤
      (⨆ q : ι₃ × ι₂, v (B q.1 q.2)) * (⨆ q : ι₂ × ι₁, v (A q.1 q.2)) := by
  rcases isEmpty_or_nonempty (ι₃ × ι₁) with _ | _
  · simp only [iSup_of_empty', Real.sSup_empty]
    exact mul_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _)
      (Real.iSup_nonneg_of_nonnegHomClass v _)
  · refine ciSup_le fun q ↦ ?_
    rw [Matrix.mul_apply]
    refine (IsNonarchimedean.apply_sum_le_sup (FinitePlace.add_le v)
      (Finset.univ_nonempty : (Finset.univ : Finset ι₂).Nonempty)).trans ?_
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [map_mul]
    exact mul_le_mul (Finite.le_ciSup_of_le (q.1, j) le_rfl)
      (Finite.le_ciSup_of_le (j, q.2) le_rfl) (v.val.nonneg _)
      (Real.iSup_nonneg_of_nonnegHomClass v _)

/-- **Submultiplicativity of `adelicOperatorMulHeight`** with constant `1`:
`adelicOperatorMulHeight g₁ g₃ (ψ.comp φ) ≤ adelicOperatorMulHeight g₂ g₃ ψ *
adelicOperatorMulHeight g₁ g₂ φ`. -/
theorem adelicOperatorMulHeight_comp_le {ι₁ ι₂ ι₃ : Type*} [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (g₃ : (ι₃ → K) ≃ₗ[K] (ι₃ → K))
    (ψ : (ι₂ → K) →ₗ[K] (ι₃ → K)) (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    adelicOperatorMulHeight g₁ g₃ (ψ.comp φ) ≤
      adelicOperatorMulHeight g₂ g₃ ψ * adelicOperatorMulHeight g₁ g₂ φ := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let _ := Fintype.ofFinite ι₃
  rcases eq_or_ne (ψ.comp φ) 0 with h0 | hne
  · rw [h0, adelicOperatorMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_adelicOperatorMulHeight g₂ g₃ ψ) (one_le_adelicOperatorMulHeight g₁ g₂ φ)
  · have hψ : ψ ≠ 0 := fun h ↦ hne (by simp [h])
    have hφ : φ ≠ 0 := fun h ↦ hne (by simp [h])
    rw [adelicOperatorMulHeight_eq g₁ g₃ hne, adelicOperatorMulHeight_eq g₂ g₃ hψ,
      adelicOperatorMulHeight_eq g₁ g₂ hφ, mul_mul_mul_comm]
    set B := intertwinedMatrix g₂ g₃ ψ
    set A := intertwinedMatrix g₁ g₂ φ
    have hcomp : intertwinedMatrix g₁ g₃ (ψ.comp φ) = B * A :=
      (intertwinedMatrix_smul_and_comp g₁ g₂ g₃ φ ψ 1).2
    rw [hcomp]
    have hBA_ne : B * A ≠ 0 := by rw [← hcomp]; rwa [ne_eq, intertwinedMatrix_eq_zero_iff]
    have hι₂ : Nonempty ι₂ := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hBA_ne (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply])
    have hB_ne : B ≠ 0 := fun h ↦ hBA_ne (by simp [h])
    have hA_ne : A ≠ 0 := fun h ↦ hBA_ne (by simp [h])
    have hba : (fun q : ι₃ × ι₁ ↦ (B * A) q.1 q.2) ≠ 0 := fun h ↦
      hBA_ne (Matrix.ext fun i j ↦ congrFun h (i, j))
    have hb : (fun q : ι₃ × ι₂ ↦ B q.1 q.2) ≠ 0 := fun h ↦
      hB_ne (Matrix.ext fun i j ↦ congrFun h (i, j))
    have ha : (fun q : ι₂ × ι₁ ↦ A q.1 q.2) ≠ 0 := fun h ↦
      hA_ne (Matrix.ext fun i j ↦ congrFun h (i, j))
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun w _ ↦ ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ w.mult
      have hmap : (B * A).map w.embedding = B.map w.embedding * A.map w.embedding := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmap]
      exact norm_euclideanMatrixOp_mul_le _ _
    · rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport_iSup hb)
        (NumberField.FinitePlace.hasFiniteMulSupport_iSup ha)]
      exact finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport_iSup hba)
        (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
        ((NumberField.FinitePlace.hasFiniteMulSupport_iSup hb).mul
          (NumberField.FinitePlace.hasFiniteMulSupport_iSup ha))
        fun v ↦ finitePlace_iSup_matrix_mul_le v B A

/-- **Logarithmic Subadditivity (Submultiplicativity)** of `adelicOperatorLogHeight`:
`adelicOperatorLogHeight g₁ g₃ (ψ.comp φ) ≤ adelicOperatorLogHeight g₂ g₃ ψ +
adelicOperatorLogHeight g₁ g₂ φ`. -/
theorem adelicOperatorLogHeight_comp_le {ι₁ ι₂ ι₃ : Type*} [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (g₃ : (ι₃ → K) ≃ₗ[K] (ι₃ → K))
    (ψ : (ι₂ → K) →ₗ[K] (ι₃ → K)) (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    adelicOperatorLogHeight g₁ g₃ (ψ.comp φ) ≤
      adelicOperatorLogHeight g₂ g₃ ψ + adelicOperatorLogHeight g₁ g₂ φ := by
  rw [adelicOperatorLogHeight_def, adelicOperatorLogHeight_def, adelicOperatorLogHeight_def,
    ← Real.log_mul (adelicOperatorMulHeight_pos g₂ g₃ ψ).ne'
      (adelicOperatorMulHeight_pos g₁ g₂ φ).ne']
  exact Real.log_le_log (adelicOperatorMulHeight_pos g₁ g₃ (ψ.comp φ))
    (adelicOperatorMulHeight_comp_le g₁ g₂ g₃ ψ φ)

/-- **Comparison with TauCeti Matrix Arakelov Log-Height**: the Euclidean operator log-height is
bounded above by the Frobenius matrix Arakelov log-height of `intertwinedMatrix g₁ g₂ φ`. -/
theorem adelicOperatorLogHeight_le_matrixArakelovLogHeight {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (φ : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    adelicOperatorLogHeight g₁ g₂ φ ≤
      TauCeti.arakelovLogHeight (fun q : ι₂ × ι₁ ↦ intertwinedMatrix g₁ g₂ φ q.1 q.2) := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  rw [adelicOperatorLogHeight_def, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight]
  refine Real.log_le_log (adelicOperatorMulHeight_pos g₁ g₂ φ) ?_
  rcases eq_or_ne φ 0 with rfl | hφ
  · rw [adelicOperatorMulHeight_zero]; exact TauCeti.one_le_arakelovMulHeight _
  · set A := intertwinedMatrix g₁ g₂ φ
    have hA_ne : A ≠ 0 := by rwa [ne_eq, intertwinedMatrix_eq_zero_iff]
    have ha_ne : (fun q : ι₂ × ι₁ ↦ A q.1 q.2) ≠ 0 := fun h0 ↦
      hA_ne (Matrix.ext fun i j ↦ congrFun h0 (i, j))
    rw [adelicOperatorMulHeight_eq g₁ g₂ hφ, TauCeti.arakelovMulHeight_eq ha_ne]
    refine mul_le_mul_of_nonneg_right ?_
      (finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun w _ ↦ ?_
    have hfr := norm_euclideanMatrixOp_le_frobenius (A.map w.embedding)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hfr w.mult
    have hsum_eq : (∑ i : ι₂, ∑ j : ι₁, ‖(A.map w.embedding) i j‖ ^ 2) =
        @Finset.sum (ι₂ × ι₁) ℝ _ (@Finset.univ (ι₂ × ι₁) (Fintype.ofFinite (ι₂ × ι₁)))
          (fun q ↦ ‖w.embedding (A q.1 q.2)‖ ^ 2) := by
      rw [Subsingleton.elim (Fintype.ofFinite (ι₂ × ι₁)) (instFintypeProd ι₂ ι₁),
        Fintype.sum_prod_type]
      rfl
    have hsum_nn : 0 ≤ ∑ i : ι₂, ∑ j : ι₁, ‖(A.map w.embedding) i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ‖euclideanMatrixOp (A.map w.embedding)‖ ^ w.mult
        ≤ (Real.sqrt (∑ i : ι₂, ∑ j : ι₁, ‖(A.map w.embedding) i j‖ ^ 2)) ^ w.mult := hpow
      _ = (∑ i : ι₂, ∑ j : ι₁, ‖(A.map w.embedding) i j‖ ^ 2) ^ ((w.mult : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]; congr 1; ring
      _ = _ := by rw [hsum_eq]

/-- **Exact Transpose Invariance** of `adelicOperatorMulHeight` for untwisted matrix maps
`A.mulVecLin` and `Aᵀ.mulVecLin`. -/
theorem adelicOperatorMulHeight_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₂ ι₁ K) :
    adelicOperatorMulHeight (LinearEquiv.refl K (ι₂ → K)) (LinearEquiv.refl K (ι₁ → K))
        Aᵀ.mulVecLin =
      adelicOperatorMulHeight (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K))
        A.mulVecLin := by
  classical
  have hmatA : intertwinedMatrix (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K))
      A.mulVecLin = A := by ext i j; simp [intertwinedMatrix, intertwinedMap_apply]
  have hmatAT : intertwinedMatrix (LinearEquiv.refl K (ι₂ → K)) (LinearEquiv.refl K (ι₁ → K))
      Aᵀ.mulVecLin = Aᵀ := by ext i j; simp [intertwinedMatrix, intertwinedMap_apply]
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hA_lin : A.mulVecLin ≠ 0 := fun h0 ↦ hA <| by
      rw [← hmatA]; exact (intertwinedMatrix_eq_zero_iff _ _ _).mpr h0
    have hAT_lin : Aᵀ.mulVecLin ≠ 0 := fun h0 ↦ hA <| by
      have h1 : Aᵀ = 0 := by rw [← hmatAT]; exact (intertwinedMatrix_eq_zero_iff _ _ _).mpr h0
      exact Matrix.transpose_inj.mp (h1.trans Matrix.transpose_zero.symm)
    rw [adelicOperatorMulHeight_eq _ _ hAT_lin, adelicOperatorMulHeight_eq _ _ hA_lin,
      hmatA, hmatAT]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hmap : Aᵀ.map w.embedding = (A.map w.embedding)ᵀ := by ext i j; rfl
      rw [hmap, norm_euclideanMatrixOp_transpose]
    · refine finprod_congr fun v ↦ ?_
      exact (Equiv.prodComm ι₁ ι₂).iSup_comp (g := fun q : ι₂ × ι₁ ↦ v (A q.1 q.2))

/-- **Exact Transpose Invariance** of `adelicOperatorLogHeight` for untwisted matrix maps. -/
theorem adelicOperatorLogHeight_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₂ ι₁ K) :
    adelicOperatorLogHeight (LinearEquiv.refl K (ι₂ → K)) (LinearEquiv.refl K (ι₁ → K))
        Aᵀ.mulVecLin =
      adelicOperatorLogHeight (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K))
        A.mulVecLin := by
  rw [adelicOperatorLogHeight_def, adelicOperatorLogHeight_def, adelicOperatorMulHeight_transpose]

end AdelicOperatorHeight

/-! ### Section 3: Exterior-Power Subspace Degree Inequality and Arakelov Slope Comparison -/

section SubspaceAndSlopeComparison

variable {K : Type*} [Field K] [NumberField K]

private theorem det_mul_conjTranspose_re_eq_sum_norm_plucker_sq {α : Type*}
    [LinearOrder α] [Fintype α] {p : ℕ} (Z : Matrix (Fin p) α ℂ) :
    (Z * Zᴴ).det.re = ∑ s : Set.powersetCard α p, ‖TauCeti.plucker Z.row s‖ ^ 2 := by
  have h := TauCeti.sum_norm_plucker_sq_eq_re_det_gram (𝕜 := ℂ) Z.row
  have hg : Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (Z.row i)) = (Z * Zᴴ).transpose := by
    ext i j
    simp [Matrix.gram_apply, Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp, dotProduct]
  rw [hg, Matrix.det_transpose] at h
  exact h.symm

private theorem loewner_transpose_mul_conjTranspose_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] (M : Matrix ι₂ ι₁ ℂ) :
    Mᵀ * (Mᵀ)ᴴ ≤ ((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι₁ ι₁ ℂ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · have h1 : (((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι₁ ι₁ ℂ)).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        eq_comm]
      split_ifs <;> simp
    exact h1.sub (Matrix.isHermitian_mul_conjTranspose_self Mᵀ)
  · have hnorm_u : star u ⬝ᵥ u = ((‖WithLp.toLp 2 (star u)‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, Complex.norm_conj]
    have hquad : star u ⬝ᵥ ((Mᵀ * (Mᵀ)ᴴ) *ᵥ u) =
        ((‖euclideanMatrixOp M (WithLp.toLp 2 (star u))‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [euclideanMatrixOp_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      have hright : ∑ j, (Mᵀ)ᴴ i j * u j = starRingEnd ℂ (∑ j, M i j * (star u) j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.conjTranspose_apply]
      rw [hright, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsub : star u ⬝ᵥ ((((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι₁ ι₁ ℂ) -
        Mᵀ * (Mᵀ)ᴴ) *ᵥ u) =
        (((‖euclideanMatrixOp M‖ ^ 2 * ‖WithLp.toLp 2 (star u)‖ ^ 2 -
            ‖euclideanMatrixOp M (WithLp.toLp 2 (star u))‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hnorm_u, hquad]
      push_cast; rfl
    rw [hsub, Complex.zero_le_real]
    have hop := ContinuousLinearMap.le_opNorm (euclideanMatrixOp M) (WithLp.toLp 2 (star u))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow] at hsq
    linarith

private theorem archimedean_plucker_mulVec_le {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Fintype ι₁] [LinearOrder ι₂] [Fintype ι₂] {p : ℕ}
    (M : Matrix ι₂ ι₁ ℂ) (x : Fin p → ι₁ → ℂ) :
    ∑ t : Set.powersetCard ι₂ p, ‖TauCeti.plucker (fun i ↦ M *ᵥ x i) t‖ ^ 2 ≤
      ‖euclideanMatrixOp M‖ ^ (2 * p) *
        ∑ s : Set.powersetCard ι₁ p, ‖TauCeti.plucker x s‖ ^ 2 := by
  classical
  let X : Matrix (Fin p) ι₁ ℂ := Matrix.of x
  let Y : Matrix (Fin p) ι₂ ℂ := X * Mᵀ
  have hY_row : Y.row = fun i ↦ M *ᵥ x i := by
    ext i j; simp [Y, X, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hcong : Y * Yᴴ ≤ ((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) • (X * Xᴴ) := by
    have hmul :=
      (Matrix.le_iff.mp (loewner_transpose_mul_conjTranspose_le M)).mul_mul_conjTranspose_same X
    rw [Matrix.le_iff]
    have heq : X * (((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι₁ ι₁ ℂ) -
          Mᵀ * (Mᵀ)ᴴ) * Xᴴ =
        ((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) • (X * Xᴴ) - Y * Yᴴ := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [heq] at hmul
  have hpsd_Y : (Y * Yᴴ).PosSemidef := by
    simpa using (Matrix.PosSemidef.one (n := ι₂) (R := ℂ)).mul_mul_conjTranspose_same Y
  have hdet_le := hpsd_Y.det_le_det hcong
  rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
  have hre_le : (Y * Yᴴ).det.re ≤ (‖euclideanMatrixOp M‖ ^ 2) ^ p * (X * Xᴴ).det.re := by
    have hre := (Complex.le_def.mp hdet_le).1
    have hrhs : (((‖euclideanMatrixOp M‖ ^ 2 : ℝ) : ℂ) ^ p * (X * Xᴴ).det).re =
        (‖euclideanMatrixOp M‖ ^ 2) ^ p * (X * Xᴴ).det.re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rwa [hrhs] at hre
  rw [det_mul_conjTranspose_re_eq_sum_norm_plucker_sq Y,
    det_mul_conjTranspose_re_eq_sum_norm_plucker_sq X, hY_row, ← pow_mul] at hre_le
  exact hre_le

private theorem finitePlace_plucker_mulVec_le {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Fintype ι₁] [LinearOrder ι₂] [Finite ι₂] {p : ℕ}
    (v : FinitePlace K) (A : Matrix ι₂ ι₁ K) (x : Fin p → ι₁ → K) :
    (⨆ t : Set.powersetCard ι₂ p, v (TauCeti.plucker (fun i ↦ A *ᵥ x i) t)) ≤
      (⨆ q : ι₂ × ι₁, v (A q.1 q.2)) ^ p *
        (⨆ s : Set.powersetCard ι₁ p, v (TauCeti.plucker x s)) := by
  classical
  let _ := Fintype.ofFinite ι₂
  rcases isEmpty_or_nonempty (Set.powersetCard ι₂ p) with _ | _
  · simp only [iSup_of_empty', Real.sSup_empty]
    exact mul_nonneg (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _)
      (Real.iSup_nonneg_of_nonnegHomClass v _)
  · refine ciSup_le fun t ↦ ?_
    let At : Matrix (Fin p) ι₁ K := fun k j ↦ A (Set.powersetCard.ofFinEmbEquiv.symm t k) j
    have hcb : TauCeti.plucker (fun i ↦ A *ᵥ x i) t =
        ∑ s : Set.powersetCard ι₁ p, TauCeti.plucker x s * TauCeti.plucker At s := by
      rw [TauCeti.plucker_apply, ← TauCeti.det_mul_transpose_eq_sum_plucker_mul x At]
      congr 1; ext i k
      simp [At, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hcb]
    rcases isEmpty_or_nonempty (Set.powersetCard ι₁ p) with _ | _
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
      exact mul_nonneg (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _)
        (Real.iSup_nonneg_of_nonnegHomClass v _)
    · refine (IsNonarchimedean.apply_sum_le_sup (FinitePlace.add_le v)
        (Finset.univ_nonempty : (Finset.univ : Finset (Set.powersetCard ι₁ p)).Nonempty)).trans ?_
      refine Finset.sup'_le _ _ fun s _ ↦ ?_
      rw [map_mul, mul_comm]
      refine mul_le_mul ?_ (Finite.le_ciSup_of_le s le_rfl) (v.val.nonneg _)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _)
      refine (v.val.plucker_le_prod_iSup (FinitePlace.add_le v) At s).trans ?_
      rw [show (⨆ q : ι₂ × ι₁, v (A q.1 q.2)) ^ p =
          ∏ _k : Fin p, ⨆ q : ι₂ × ι₁, v (A q.1 q.2) by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun k _ ↦ ?_
      rcases isEmpty_or_nonempty ι₁ with _ | _
      · simp only [iSup_of_empty', Real.sSup_empty]
        exact le_rfl
      · exact ciSup_le fun j ↦
          Finite.le_ciSup_of_le (Set.powersetCard.ofFinEmbEquiv.symm t k, j) le_rfl

/-- **Exterior-Power Multiplicative Subspace Height Bound under Linear Injections**:
for any injective `φ : (ι₁ → K) →ₗ[K] (ι₂ → K)` and subspace `V ≤ (ι₁ → K)` of rank `p`,
`(V.map φ).relativeSubspaceArakelovHeight ≤
(adelicOperatorMulHeight (.refl) (.refl) φ)^p * V.relativeSubspaceArakelovHeight`. -/
theorem relativeSubspaceArakelovHeight_map_le {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ) (V : Submodule K (ι₁ → K)) :
    (V.map φ).relativeSubspaceArakelovHeight ≤
      adelicOperatorMulHeight (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K)) φ ^
          Module.finrank K V *
        V.relativeSubspaceArakelovHeight := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  rcases eq_or_ne V ⊥ with rfl | hV
  · simp
  · have hφ_ne : φ ≠ 0 := fun h0 ↦ hV <| eq_bot_iff.mpr fun x _ ↦
      (Submodule.mem_bot K).mpr (hφ (by simp [h0]))
    let p := Module.finrank K V
    let bV : Basis (Fin p) K V := Module.finBasis K V
    let x : Fin p → ι₁ → K := fun i ↦ (bV i : ι₁ → K)
    let A : Matrix ι₂ ι₁ K :=
      intertwinedMatrix (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K)) φ
    have hA_mulVec : ∀ v : ι₁ → K, A *ᵥ v = φ v := fun v ↦
      intertwinedMatrix_mulVec (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K)) φ v
    let y : Fin p → ι₂ → K := fun i ↦ A *ᵥ x i
    have hx_li : LinearIndependent K x := bV.linearIndependent_coe_basis
    have hy_li : LinearIndependent K y := by
      rw [show y = φ ∘ x from funext fun i ↦ hA_mulVec (x i)]
      exact hx_li.map' φ (LinearMap.ker_eq_bot.mpr hφ)
    have hV_span : V = Submodule.span K (Set.range x) := by
      rw [← Submodule.range_subtype V, ← Submodule.map_top V.subtype, ← bV.span_eq,
        Submodule.map_span, ← Set.range_comp]
      rfl
    have hW_span : V.map φ = Submodule.span K (Set.range y) := by
      rw [hV_span, Submodule.map_span, ← Set.range_comp]
      congr 1; ext v; simp [y, hA_mulVec]
    have hpx_ne : TauCeti.plucker x ≠ 0 := (TauCeti.plucker_ne_zero_iff x).2 hx_li
    have hpy_ne : TauCeti.plucker y ≠ 0 := (TauCeti.plucker_ne_zero_iff y).2 hy_li
    have hA_ne : A ≠ 0 := by rwa [ne_eq, intertwinedMatrix_eq_zero_iff]
    have ha_ne : (fun q : ι₂ × ι₁ ↦ A q.1 q.2) ≠ 0 := fun h0 ↦
      hA_ne (Matrix.ext fun i j ↦ congrFun h0 (i, j))
    have hV_ht : V.relativeSubspaceArakelovHeight = TauCeti.arakelovMulHeight (TauCeti.plucker x) :=
      by rw [hV_span, Submodule.relativeSubspaceArakelovHeight_span_range hx_li]
    have hW_ht : (V.map φ).relativeSubspaceArakelovHeight =
        TauCeti.arakelovMulHeight (TauCeti.plucker y) := by
      rw [hW_span, Submodule.relativeSubspaceArakelovHeight_span_range hy_li]
    rw [hW_ht, hV_ht, show Module.finrank K V = p from rfl,
      TauCeti.arakelovMulHeight_eq hpy_ne, TauCeti.arakelovMulHeight_eq hpx_ne,
      adelicOperatorMulHeight_eq _ _ hφ_ne, mul_pow, mul_mul_mul_comm]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
      (mul_nonneg (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
    · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) fun w _ ↦ ?_
      have harch := archimedean_plucker_mulVec_le (A.map w.embedding)
        (fun i j ↦ w.embedding (x i j))
      have hmap_y : (fun i ↦ (A.map w.embedding) *ᵥ (fun j ↦ w.embedding (x i j))) =
          fun i j ↦ w.embedding (y i j) := by ext i j; simp [y, Matrix.mulVec, dotProduct]
      rw [hmap_y] at harch
      simp_rw [TauCeti.plucker_map] at harch
      rw [Subsingleton.elim (Fintype.ofFinite (Set.powersetCard ι₂ p))
            (Set.powersetCard.instFintypeElemFinset ι₂ p),
          Subsingleton.elim (Fintype.ofFinite (Set.powersetCard ι₁ p))
            (Set.powersetCard.instFintypeElemFinset ι₁ p)]
      have hsum_nn : 0 ≤ ∑ s : Set.powersetCard ι₁ p, ‖w.embedding (TauCeti.plucker x s)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) harch
        (by positivity : 0 ≤ (w.mult : ℝ) / 2)
      rw [Real.mul_rpow (pow_nonneg (norm_nonneg _) _) hsum_nn, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)] at hrpow
      have hexp : ((2 * p : ℕ) : ℝ) * ((w.mult : ℝ) / 2) = ((w.mult * p : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul] at hrpow
      exact hrpow
    · have hsuppA : (fun v : FinitePlace K ↦ ⨆ q : ι₂ × ι₁, v (A q.1 q.2)).HasFiniteMulSupport :=
        NumberField.FinitePlace.hasFiniteMulSupport_iSup ha_ne
      have hsuppAp : (fun v : FinitePlace K ↦
          (⨆ q : ι₂ × ι₁, v (A q.1 q.2)) ^ p).HasFiniteMulSupport :=
        hsuppA.comp (g := fun z : ℝ ↦ z ^ p) (one_pow p)
      rw [finprod_pow hsuppA,
        ← finprod_mul_distrib hsuppAp (NumberField.FinitePlace.hasFiniteMulSupport_iSup hpx_ne)]
      exact finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport_iSup hpy_ne)
        (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
        (hsuppAp.mul (NumberField.FinitePlace.hasFiniteMulSupport_iSup hpx_ne))
        fun v ↦ finitePlace_plucker_mulVec_le v A x

/-- **Logarithmic Exterior-Power Subspace Height Bound under Linear Injections**:
`(V.map φ).relativeSubspaceArakelovLogHeight ≤
(Module.finrank K V : ℝ) * adelicOperatorLogHeight (.refl) (.refl) φ +
V.relativeSubspaceArakelovLogHeight`. -/
theorem relativeSubspaceArakelovLogHeight_map_le {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ) (V : Submodule K (ι₁ → K)) :
    (V.map φ).relativeSubspaceArakelovLogHeight ≤
      (Module.finrank K V : ℝ) *
          adelicOperatorLogHeight (LinearEquiv.refl K (ι₁ → K)) (LinearEquiv.refl K (ι₂ → K)) φ +
        V.relativeSubspaceArakelovLogHeight := by
  rw [Submodule.relativeSubspaceArakelovLogHeight_eq_log_relativeSubspaceArakelovHeight,
    Submodule.relativeSubspaceArakelovLogHeight_eq_log_relativeSubspaceArakelovHeight,
    adelicOperatorLogHeight_def, ← Real.log_pow,
    ← Real.log_mul (pow_pos (adelicOperatorMulHeight_pos _ _ φ) _).ne'
      (Submodule.relativeSubspaceArakelovHeight_pos V).ne']
  exact Real.log_le_log (Submodule.relativeSubspaceArakelovHeight_pos _)
    (relativeSubspaceArakelovHeight_map_le hφ V)

/-- **Fundamental Adelic Twist-Degree Inequality under Linear Injections**:
for any twisted adelic vector bundles `(ι₁ → K, g₁)` and `(ι₂ → K, g₂)`, any injective `K`-linear
map `φ : (ι₁ → K) →ₗ[K] (ι₂ → K)`, and any subspace `U : Submodule K (ι₁ → K)`:
`adelicTwistDegree g₁ U ≤ adelicTwistDegree g₂ (U.map φ) +
(Module.finrank K U : ℝ) * adelicOperatorLogHeight g₁ g₂ φ`. -/
theorem adelicTwistDegree_le_map_add_mul_adelicOperatorLogHeight {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ) (U : Submodule K (ι₁ → K)) :
    Submodule.adelicTwistDegree g₁ U ≤
      Submodule.adelicTwistDegree g₂ (U.map φ) +
        (Module.finrank K U : ℝ) * adelicOperatorLogHeight g₁ g₂ φ := by
  let V : Submodule K (ι₁ → K) := U.map g₁.toLinearMap
  let ψ : (ι₁ → K) →ₗ[K] (ι₂ → K) := intertwinedMap g₁ g₂ φ
  have hψ : Function.Injective ψ := g₂.injective.comp (hφ.comp g₁.symm.injective)
  have hmap : V.map ψ = (U.map φ).map g₂.toLinearMap := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1; apply LinearMap.ext; intro x; ext i; simp [ψ, intertwinedMap_apply]
  have hrk : Module.finrank K V = Module.finrank K U := by
    have h := (LinearEquiv.ofInjective (g₁.toLinearMap.comp U.subtype)
      (g₁.injective.comp U.subtype_injective)).finrank_eq
    rw [LinearMap.range_comp, Submodule.range_subtype] at h
    exact h.symm
  have hlog := relativeSubspaceArakelovLogHeight_map_le hψ V
  rw [hmap, hrk, ← adelicOperatorLogHeight_intertwined g₁ g₂ φ] at hlog
  rw [Submodule.adelicTwistDegree_def, Submodule.adelicTwistDegree_def]
  dsimp only [V] at hlog
  linarith

/-- **Constructive `HasArakelovHeightBound` for Injective Adelic Bundle Morphisms**. -/
theorem hasArakelovHeightBound_adelicTwistDegree {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ) :
    HasArakelovHeightBound (Submodule.adelicTwistDegree g₁) (Submodule.adelicTwistDegree g₂) φ
      (adelicOperatorLogHeight g₁ g₂ φ) := by
  rw [hasArakelovHeightBound_iff_of_injective hφ]
  intro U _
  exact adelicTwistDegree_le_map_add_mul_adelicOperatorLogHeight g₁ g₂ hφ U

/-- **Maximal and Minimal Arakelov Slope Comparison under Linear Injections**:
for every injective `φ : (ι₁ → K) →ₗ[K] (ι₂ → K)` and nonzero `W ≤ (ι₁ → K)`:
1. `arakelovSlope (adelicTwistDegree g₁) W ≤ arakelovSlope (adelicTwistDegree g₂) (W.map φ) + h_op`,
2. `maximalArakelovSlope (adelicTwistDegree g₁) W ≤`
   `maximalArakelovSlope (adelicTwistDegree g₂) (W.map φ) + h_op`,
3. `minimalArakelovSlope (adelicTwistDegree g₁) W ≤`
   `maximalArakelovSlope (adelicTwistDegree g₂) (W.map φ) + h_op`. -/
theorem slope_comparison_adelicTwistDegree_of_injective {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ)
    {W : Submodule K (ι₁ → K)} (hW : W ≠ ⊥) :
    Submodule.arakelovSlope (Submodule.adelicTwistDegree g₁) W ≤
        Submodule.arakelovSlope (Submodule.adelicTwistDegree g₂) (W.map φ) +
          adelicOperatorLogHeight g₁ g₂ φ ∧
      Submodule.maximalArakelovSlope (Submodule.adelicTwistDegree g₁) W ≤
        Submodule.maximalArakelovSlope (Submodule.adelicTwistDegree g₂) (W.map φ) +
          adelicOperatorLogHeight g₁ g₂ φ ∧
      minimalArakelovSlope (Submodule.adelicTwistDegree g₁) W ≤
        Submodule.maximalArakelovSlope (Submodule.adelicTwistDegree g₂) (W.map φ) +
          adelicOperatorLogHeight g₁ g₂ φ := by
  have hb := hasArakelovHeightBound_adelicTwistDegree g₁ g₂ hφ
  have hmax := bost_maximalArakelovSlope_le_of_injective hφ hb hW
  have hsand := minimalArakelovSlope_le_arakelovSlope_le_maximalArakelovSlope
    (d := Submodule.adelicTwistDegree g₁) hW
  exact ⟨hmax.1, hmax.2.1, hsand.1.trans (hsand.2.trans hmax.2.1)⟩

/-- Exact ambient minimal Arakelov slope of an untwisted/frame-twisted adelic bundle:
`minimalArakelovSlope (adelicTwistDegree g) ⊤ = 0` when `Nonempty ι`. -/
theorem minimalArakelovSlope_adelicTwistDegree_top {ι : Type*}
    [LinearOrder ι] [Finite ι] [Nonempty ι] (g : (ι → K) ≃ₗ[K] (ι → K)) :
    minimalArakelovSlope (Submodule.adelicTwistDegree g) ⊤ = 0 := by
  have hss := Submodule.isSlopeSemistable_adelicTwistDegree_top g
  have heq := (isSlopeSemistable_iff_minimalArakelovSlope_eq
    (d := Submodule.adelicTwistDegree g) (top_ne_bot : (⊤ : Submodule K (ι → K)) ≠ ⊥)).1.mp hss
  rw [heq, Submodule.arakelovSlope_adelicTwistDegree_top]

/-- **Rank-Shifted Adelic Twist Degree Inequality and `HasArakelovHeightBound`**:
twisting source by `c₁` and target by `c₂` shifts the operator height bound by `c₁ - c₂`. -/
theorem hasArakelovHeightBound_rankShift_adelicTwist {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K)) (c₁ c₂ : ℝ)
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ) :
    HasArakelovHeightBound
      (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₁) c₁)
      (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₂) c₂)
      φ (c₁ - c₂ + adelicOperatorLogHeight g₁ g₂ φ) := by
  have : Submodule.IsArakelovDegree
      (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₁) c₁) :=
    Submodule.isArakelovDegree_rankShiftDegree c₁
  rw [hasArakelovHeightBound_iff_of_injective hφ]
  intro U _
  have hdeg := adelicTwistDegree_le_map_add_mul_adelicOperatorLogHeight g₁ g₂ hφ U
  have hrk : Module.finrank K (U.map φ) = Module.finrank K U := by
    have h := (LinearEquiv.ofInjective (φ.comp U.subtype)
      (hφ.comp U.subtype_injective)).finrank_eq
    rw [LinearMap.range_comp, Submodule.range_subtype] at h
    exact h.symm
  rw [Submodule.rankShiftDegree_def, Submodule.rankShiftDegree_def, hrk]
  linarith

/-- **Rank-Shifted Maximal and Minimal Arakelov Slope Comparison under Linear Injections**. -/
theorem slope_comparison_rankShift_adelicTwist_of_injective {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K)) (c₁ c₂ : ℝ)
    {φ : (ι₁ → K) →ₗ[K] (ι₂ → K)} (hφ : Function.Injective φ)
    {W : Submodule K (ι₁ → K)} (hW : W ≠ ⊥) :
    Submodule.maximalArakelovSlope
        (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₁) c₁) W ≤
      Submodule.maximalArakelovSlope
        (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₂) c₂) (W.map φ) +
        (c₁ - c₂ + adelicOperatorLogHeight g₁ g₂ φ) ∧
    minimalArakelovSlope
        (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₁) c₁) W ≤
      Submodule.maximalArakelovSlope
        (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₂) c₂) (W.map φ) +
        (c₁ - c₂ + adelicOperatorLogHeight g₁ g₂ φ) := by
  have : Submodule.IsArakelovDegree
      (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₁) c₁) :=
    Submodule.isArakelovDegree_rankShiftDegree c₁
  have : Submodule.IsArakelovDegree
      (Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₂) c₂) :=
    Submodule.isArakelovDegree_rankShiftDegree c₂
  have hb := hasArakelovHeightBound_rankShift_adelicTwist g₁ g₂ c₁ c₂ hφ
  have hmax := (bost_maximalArakelovSlope_le_of_injective hφ hb hW).2.1
  have hsand := minimalArakelovSlope_le_arakelovSlope_le_maximalArakelovSlope
    (d := Submodule.rankShiftDegree (Submodule.adelicTwistDegree g₁) c₁) hW
  exact ⟨hmax, hsand.1.trans (hsand.2.trans hmax)⟩

/-- **Exact Dual Quotient-Slope Inequality at `⊤` under Linear Equivalences**:
for any linear equivalence `e : (ι₁ → K) ≃ₗ[K] (ι₂ → K)` and any proper subspace `U < ⊤`,
`quotientArakelovSlope (adelicTwistDegree g₁) U ⊤ ≤
quotientArakelovSlope (adelicTwistDegree g₂) (U.map e.toLinearMap) ⊤ +
adelicOperatorLogHeight g₁ g₂ e.toLinearMap`. -/
theorem quotientArakelovSlope_adelicTwistDegree_top_le_map_equiv {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (e : (ι₁ → K) ≃ₗ[K] (ι₂ → K)) {U : Submodule K (ι₁ → K)} (hU : U < ⊤) :
    Submodule.quotientArakelovSlope (Submodule.adelicTwistDegree g₁) U ⊤ ≤
      Submodule.quotientArakelovSlope (Submodule.adelicTwistDegree g₂) (U.map e.toLinearMap) ⊤ +
        adelicOperatorLogHeight g₁ g₂ e.toLinearMap := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let ψ : (ι₁ → K) ≃ₗ[K] (ι₂ → K) := g₁.symm.trans (e.trans g₂)
  let A : Matrix ι₂ ι₁ K := intertwinedMatrix g₁ g₂ e.toLinearMap
  have hA_mulVec : ∀ x : ι₁ → K, A *ᵥ x = ψ x := fun x ↦
    intertwinedMatrix_mulVec g₁ g₂ e.toLinearMap x
  let V : Submodule K (ι₁ → K) := U.map g₁.toLinearMap
  let W : Submodule K (ι₂ → K) := (U.map e.toLinearMap).map g₂.toLinearMap
  have hW_eq : W = V.map ψ.toLinearMap := by
    dsimp only [V, W]
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1; apply LinearMap.ext; intro x; ext i; simp [ψ]
  have hAT_inj : Function.Injective Aᵀ.mulVecLin := by
    intro u₁ u₂ hu
    have hdot : ∀ x : ι₁ → K, u₁ ⬝ᵥ (A *ᵥ x) = u₂ ⬝ᵥ (A *ᵥ x) := fun x ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_transpose]
      exact congrArg (· ⬝ᵥ x) hu
    ext j
    obtain ⟨x, hx⟩ := ψ.surjective (Pi.single j (1 : K))
    have hxA : A *ᵥ x = Pi.single j (1 : K) := (hA_mulVec x).trans hx
    simpa [hxA, dotProduct, Pi.single_apply] using hdot x
  have hdual_map : W.euclideanDual.map Aᵀ.mulVecLin = V.euclideanDual := by
    have hle : W.euclideanDual.map Aᵀ.mulVecLin ≤ V.euclideanDual := by
      rintro y ⟨w, hw, rfl⟩
      change w ∈ W.euclideanDual at hw
      rw [Submodule.mem_euclideanDual] at hw ⊢
      intro v hv
      have hvw : A *ᵥ v ∈ W := by rw [hW_eq]; exact ⟨v, hv, (hA_mulVec v).symm⟩
      have htr : v ⬝ᵥ (Aᵀ.mulVecLin w) = (A *ᵥ v) ⬝ᵥ w := by
        change v ⬝ᵥ (Aᵀ *ᵥ w) = _
        rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [htr]
      exact hw (A *ᵥ v) hvw
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hrk_map : Module.finrank K (W.euclideanDual.map Aᵀ.mulVecLin) =
        Module.finrank K W.euclideanDual := by
      have h := (LinearEquiv.ofInjective (Aᵀ.mulVecLin.comp W.euclideanDual.subtype)
        (hAT_inj.comp W.euclideanDual.subtype_injective)).finrank_eq
      rw [LinearMap.range_comp, Submodule.range_subtype] at h; exact h.symm
    have hrk_W : Module.finrank K W = Module.finrank K V := by
      have h := (LinearEquiv.ofInjective (ψ.toLinearMap.comp V.subtype)
        (ψ.injective.comp V.subtype_injective)).finrank_eq
      rw [LinearMap.range_comp, Submodule.range_subtype, ← hW_eq] at h; exact h.symm
    have hcard : Fintype.card ι₁ = Fintype.card ι₂ := by
      simpa [Module.finrank_fintype_fun_eq_card] using ψ.finrank_eq
    have hdV := Submodule.finrank_add_finrank_euclideanDual V
    have hdW := Submodule.finrank_add_finrank_euclideanDual W
    rw [hrk_map]; omega
  have hlog := relativeSubspaceArakelovLogHeight_map_le hAT_inj W.euclideanDual
  rw [hdual_map, Submodule.relativeSubspaceArakelovLogHeight_euclideanDual,
    Submodule.relativeSubspaceArakelovLogHeight_euclideanDual,
    adelicOperatorLogHeight_transpose A] at hlog
  have hA_eq_h : adelicOperatorLogHeight (LinearEquiv.refl K (ι₁ → K))
      (LinearEquiv.refl K (ι₂ → K)) A.mulVecLin =
      adelicOperatorLogHeight g₁ g₂ e.toLinearMap := by
    rw [adelicOperatorLogHeight_intertwined g₁ g₂ e.toLinearMap]
    congr 1; exact LinearMap.ext hA_mulVec
  rw [hA_eq_h] at hlog
  have hrk_U : Module.finrank K (U.map e.toLinearMap) = Module.finrank K U := by
    have h := (LinearEquiv.ofInjective (e.toLinearMap.comp U.subtype)
      (e.injective.comp U.subtype_injective)).finrank_eq
    rw [LinearMap.range_comp, Submodule.range_subtype] at h; exact h.symm
  have hrk_top : Module.finrank K (⊤ : Submodule K (ι₂ → K)) =
      Module.finrank K (⊤ : Submodule K (ι₁ → K)) := by
    rw [finrank_top, finrank_top]; exact e.finrank_eq.symm
  have hrk_dual : (Module.finrank K W.euclideanDual : ℝ) =
      (Module.finrank K (⊤ : Submodule K (ι₁ → K)) : ℝ) - (Module.finrank K U : ℝ) := by
    have hrk_W : Module.finrank K W = Module.finrank K U := by
      have h1 := (LinearEquiv.ofInjective (g₂.toLinearMap.comp (U.map e.toLinearMap).subtype)
        (g₂.injective.comp (U.map e.toLinearMap).subtype_injective)).finrank_eq
      rw [LinearMap.range_comp, Submodule.range_subtype] at h1; exact h1.symm.trans hrk_U
    have hdW := Submodule.finrank_add_finrank_euclideanDual W
    have hcard : Fintype.card ι₂ = Module.finrank K (⊤ : Submodule K (ι₁ → K)) := by
      rw [← hrk_top, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hnat : Module.finrank K W.euclideanDual + Module.finrank K U =
        Module.finrank K (⊤ : Submodule K (ι₁ → K)) := by omega
    exact eq_sub_of_add_eq (by exact_mod_cast hnat)
  have hpos : (0 : ℝ) < (Module.finrank K (⊤ : Submodule K (ι₁ → K)) : ℝ) -
      (Module.finrank K U : ℝ) :=
    sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hU)
  rw [Submodule.quotientArakelovSlope_def, Submodule.quotientArakelovSlope_def,
    Submodule.adelicTwistDegree_top, Submodule.adelicTwistDegree_top,
    Submodule.adelicTwistDegree_def, Submodule.adelicTwistDegree_def,
    zero_sub, zero_sub, neg_neg, neg_neg, hrk_top, hrk_U]
  rw [hrk_dual] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hpos.le
  rw [add_div, mul_div_cancel_left₀ _ hpos.ne'] at hdiv
  dsimp only [V, W] at hdiv
  linarith

/-- **Two-Sided Arakelov Slope Distortion Bound under Linear Equivalences**:
for any linear equivalence `e : (ι₁ → K) ≃ₗ[K] (ι₂ → K)` and nonzero `W ≤ (ι₁ → K)`:
`|maximalArakelovSlope d₁ W - maximalArakelovSlope d₂ (W.map e)| ≤
max (adelicOperatorLogHeight g₁ g₂ e) (adelicOperatorLogHeight g₂ g₁ e.symm)`. -/
theorem abs_maximalArakelovSlope_sub_map_equiv_le {ι₁ ι₂ : Type*}
    [LinearOrder ι₁] [Finite ι₁] [LinearOrder ι₂] [Finite ι₂]
    (g₁ : (ι₁ → K) ≃ₗ[K] (ι₁ → K)) (g₂ : (ι₂ → K) ≃ₗ[K] (ι₂ → K))
    (e : (ι₁ → K) ≃ₗ[K] (ι₂ → K)) {W : Submodule K (ι₁ → K)} (hW : W ≠ ⊥) :
    |Submodule.maximalArakelovSlope (Submodule.adelicTwistDegree g₁) W -
        Submodule.maximalArakelovSlope (Submodule.adelicTwistDegree g₂) (W.map e.toLinearMap)| ≤
      max (adelicOperatorLogHeight g₁ g₂ e.toLinearMap)
        (adelicOperatorLogHeight g₂ g₁ e.symm.toLinearMap) := by
  have hW' : W.map e.toLinearMap ≠ ⊥ := fun h0 ↦ hW <| eq_bot_iff.mpr fun x hx ↦
    (Submodule.mem_bot K).mpr (e.injective (by
      have : e x ∈ (⊥ : Submodule K (ι₂ → K)) := h0 ▸ Submodule.mem_map_of_mem hx
      simpa using this))
  have hfwd := (slope_comparison_adelicTwistDegree_of_injective g₁ g₂ e.injective hW).2.1
  have hbwd := (slope_comparison_adelicTwistDegree_of_injective g₂ g₁ e.symm.injective hW').2.1
  have hback : (W.map e.toLinearMap).map e.symm.toLinearMap = W := by
    rw [← Submodule.map_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro x; ext i; simp
    rw [hid, Submodule.map_id]
  rw [hback] at hbwd
  have hm1 := le_max_left (adelicOperatorLogHeight g₁ g₂ e.toLinearMap)
    (adelicOperatorLogHeight g₂ g₁ e.symm.toLinearMap)
  have hm2 := le_max_right (adelicOperatorLogHeight g₁ g₂ e.toLinearMap)
    (adelicOperatorLogHeight g₂ g₁ e.symm.toLinearMap)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end SubspaceAndSlopeComparison

/-! ### Section 4: Closed `0`-Binder Concrete Non-Vacuity Realization over `ℚ²` -/

section ConcreteWitness

private theorem norm_euclideanMatrixOp_diag_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖euclideanMatrixOp (Matrix.diagonal ![(a : ℂ), (b : ℂ)])‖ = max a b := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans ha (le_max_left a b)) fun u ↦ ?_
    have hsq : ‖euclideanMatrixOp M u‖ ^ 2 ≤ (max a b * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ‖euclideanMatrixOp M u 0‖ ^ 2 = a ^ 2 * ‖u.ofLp 0‖ ^ 2 := by
        rw [euclideanMatrixOp_apply]
        simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.norm_real,
          Real.norm_of_nonneg ha, mul_pow]
      have h1 : ‖euclideanMatrixOp M u 1‖ ^ 2 = b ^ 2 * ‖u.ofLp 1‖ ^ 2 := by
        rw [euclideanMatrixOp_apply]
        simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.norm_real,
          Real.norm_of_nonneg hb, mul_pow]
      have ha2 : a ^ 2 ≤ max a b ^ 2 := pow_le_pow_left₀ ha (le_max_left a b) 2
      have hb2 : b ^ 2 ≤ max a b ^ 2 := pow_le_pow_left₀ hb (le_max_right a b) 2
      rw [h0, h1]
      nlinarith [sq_nonneg ‖u.ofLp 0‖, sq_nonneg ‖u.ofLp 1‖]
    exact le_of_sq_le_sq hsq (mul_nonneg (le_trans ha (le_max_left a b)) (norm_nonneg u))
  · refine max_le ?_ ?_
    · have h := norm_entry_le_norm_euclideanMatrixOp M 0 0
      simpa [M, Complex.norm_real, Real.norm_of_nonneg ha] using h
    · have h := norm_entry_le_norm_euclideanMatrixOp M 1 1
      simpa [M, Complex.norm_real, Real.norm_of_nonneg hb] using h

private theorem adelicOperatorLogHeight_diag_int_fin2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : a = 1 ∨ b = 1) :
    adelicOperatorLogHeight (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (Matrix.diagonal ![(a : ℚ), (b : ℚ)]).mulVecLin =
      Real.log (max (a : ℝ) (b : ℝ)) := by
  let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![(a : ℚ), (b : ℚ)]
  have hmat : intertwinedMatrix (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)) D.mulVecLin = D := by
    ext i j; simp [intertwinedMatrix, intertwinedMap_apply]
  have hne : D.mulVecLin ≠ 0 := fun h0 ↦ by
    have h := congrFun (LinearMap.congr_fun h0 ![1, 0]) 0
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [D, Matrix.mulVec_diagonal, ha0] at h
  rw [adelicOperatorLogHeight_def, adelicOperatorMulHeight_eq _ _ hne, hmat]
  have hnat_le_one : ∀ (v : FinitePlace ℚ) (n : ℕ), v (n : ℚ) ≤ 1 := fun v n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (FinitePlace.add_le v (m : ℚ) 1).trans (max_le ih (by simp))
  have hfin : ∀ v : FinitePlace ℚ, ⨆ q : Fin 2 × Fin 2, v (D q.1 q.2) = 1 := fun v ↦ by
    refine le_antisymm (ciSup_le fun q ↦ ?_) ?_
    · rcases q with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · simpa [D] using hnat_le_one v a
      · simp [D]
      · simp [D]
      · simpa [D] using hnat_le_one v b
    · rcases h1 with rfl | rfl
      · exact Finite.le_ciSup_of_le (0, 0) (by simp [D])
      · exact Finite.le_ciSup_of_le (1, 1) (by simp [D])
  have hw : (default : InfinitePlace ℚ).IsReal := by
    rw [Subsingleton.elim default Rat.infinitePlace]; exact Rat.isReal_infinitePlace
  simp_rw [hfin, finprod_one, mul_one]
  rw [Finset.univ_unique, Finset.prod_singleton]
  have hmult : (default : InfinitePlace ℚ).mult = 1 := by simp [InfinitePlace.mult, hw]
  have hemb : D.map (default : InfinitePlace ℚ).embedding =
      Matrix.diagonal ![((a : ℝ) : ℂ), ((b : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  rw [hmult, pow_one, hemb,
    norm_euclideanMatrixOp_diag_fin2 (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

private theorem adelicTwistDegree_refl_span_int_fin2 {a b : ℤ}
    (hgcd : Finset.univ.gcd ![a, b] = 1) (hne : ![(a : ℚ), (b : ℚ)] ≠ 0) :
    Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(a : ℚ), (b : ℚ)]) =
      -Real.log (Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
  have hcast : (((↑) : ℤ → ℚ) ∘ ![a, b]) = ![(a : ℚ), (b : ℚ)] := by
    ext i; fin_cases i <;> rfl
  have h2 := TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one hgcd
  rw [hcast, Fin.sum_univ_two] at h2
  rw [Submodule.adelicTwistDegree_def,
    show (ℚ ∙ ![(a : ℚ), (b : ℚ)]).map (LinearEquiv.refl ℚ (Fin 2 → ℚ)).toLinearMap =
      (ℚ ∙ ![(a : ℚ), (b : ℚ)]) from Submodule.map_id _,
    Submodule.relativeSubspaceArakelovLogHeight_span_singleton,
    TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    TauCeti.arakelovMulHeight_of_ne_zero hne, Module.finrank_self, pow_one, h2]
  simp

-- Closed `0`-binder non-vacuity realization of `AdelicOperatorSlope` over `ℚ²`:
-- verifies exact adelic operator log-heights `log 2` for both `diag(2, 1)` and `diag(1/2, 1)`,
-- strict submultiplicativity `h_op(diag(1/2, 1) ∘ diag(2, 1)) = 0 < log 2 + log 2`, exact subspace
-- degrees `-log √2` on `ℚ ∙ (1, 1)` and `-log √5` on its image `ℚ ∙ (2, 1)`, and the fundamental
-- degree inequality `adelicTwistDegree_le_map_add_mul_adelicOperatorLogHeight`.
private example :
    let g0 := LinearEquiv.refl ℚ (Fin 2 → ℚ)
    let φ := (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin
    let ψ := (Matrix.diagonal ![(1 / 2 : ℚ), 1]).mulVecLin
    adelicOperatorLogHeight g0 g0 φ = Real.log 2 ∧
      adelicOperatorLogHeight g0 g0 ψ = Real.log 2 ∧
      adelicOperatorLogHeight g0 g0 (ψ.comp φ) = 0 ∧
      adelicOperatorLogHeight g0 g0 (ψ.comp φ) <
        adelicOperatorLogHeight g0 g0 ψ + adelicOperatorLogHeight g0 g0 φ ∧
      Submodule.adelicTwistDegree g0 (ℚ ∙ ![(1 : ℚ), 1]) = -Real.log (Real.sqrt 2) ∧
      Submodule.adelicTwistDegree g0 ((ℚ ∙ ![(1 : ℚ), 1]).map φ) = -Real.log (Real.sqrt 5) ∧
      Submodule.adelicTwistDegree g0 (ℚ ∙ ![(1 : ℚ), 1]) ≤
        Submodule.adelicTwistDegree g0 ((ℚ ∙ ![(1 : ℚ), 1]).map φ) +
          (Module.finrank ℚ (ℚ ∙ ![(1 : ℚ), 1] : Submodule ℚ (Fin 2 → ℚ)) : ℝ) *
            adelicOperatorLogHeight g0 g0 φ := by
  dsimp only
  have h1 : adelicOperatorLogHeight (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin = Real.log 2 := by
    simpa using adelicOperatorLogHeight_diag_int_fin2 (a := 2) (b := 1) (by decide) (by decide)
      (Or.inr rfl)
  have h2 : adelicOperatorLogHeight (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (Matrix.diagonal ![(1 / 2 : ℚ), 1]).mulVecLin =
      Real.log 2 := by
    rw [← adelicOperatorLogHeight_smul _ _ _ (by norm_num : (2 : ℚ) ≠ 0)]
    have hsm : (2 : ℚ) • (Matrix.diagonal ![(1 / 2 : ℚ), 1]).mulVecLin =
        (Matrix.diagonal ![(1 : ℚ), 2]).mulVecLin := by
      apply LinearMap.ext; intro x; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
    rw [hsm]
    simpa using adelicOperatorLogHeight_diag_int_fin2 (a := 1) (b := 2) (by decide) (by decide)
      (Or.inl rfl)
  have hcomp_id : (Matrix.diagonal ![(1 / 2 : ℚ), 1]).mulVecLin.comp
      (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin = LinearMap.id := by
    apply LinearMap.ext; intro x; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have h3 : adelicOperatorLogHeight (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      ((Matrix.diagonal ![(1 / 2 : ℚ), 1]).mulVecLin.comp
        (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin) = 0 := by
    rw [hcomp_id, adelicOperatorLogHeight_id]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmap : (ℚ ∙ ![(1 : ℚ), 1]).map (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin =
      (ℚ ∙ ![(2 : ℚ), 1]) := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 1; apply Set.singleton_eq_singleton_iff.mpr
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hdeg1 : Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(1 : ℚ), 1]) =
      -Real.log (Real.sqrt 2) := by
    have h := adelicTwistDegree_refl_span_int_fin2 (a := 1) (b := 1) (by decide)
      (fun h0 ↦ by simpa using congrFun h0 0)
    norm_num at h; exact h
  have hdeg2 : Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      ((ℚ ∙ ![(1 : ℚ), 1]).map (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin) =
      -Real.log (Real.sqrt 5) := by
    rw [hmap]
    have h := adelicTwistDegree_refl_span_int_fin2 (a := 2) (b := 1) (by decide)
      (fun h0 ↦ by simpa using congrFun h0 1)
    norm_num at h; exact h
  have hinj : Function.Injective (Matrix.diagonal ![(2 : ℚ), 1]).mulVecLin := by
    intro x y h
    ext i; fin_cases i
    · have h0 := congrFun h 0; simpa [Matrix.mulVec_diagonal] using h0
    · have h1' := congrFun h 1; simpa [Matrix.mulVec_diagonal] using h1'
  have hineq := adelicTwistDegree_le_map_add_mul_adelicOperatorLogHeight
    (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (LinearEquiv.refl ℚ (Fin 2 → ℚ)) hinj (ℚ ∙ ![(1 : ℚ), 1])
  exact ⟨h1, h2, h3, by linarith, hdeg1, hdeg2, hineq⟩

end ConcreteWitness

end PaperLib.AdelicOperatorSlope
