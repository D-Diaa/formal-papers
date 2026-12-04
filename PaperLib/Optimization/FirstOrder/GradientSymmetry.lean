/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import PaperLib.Analysis.Matrix.SimpleEigenvalueDeriv
public import Mathlib.LinearAlgebra.FixedSubmodule

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient and Hessian Symmetries under Linear Isometries

Symmetry equivariance and subspace reduction for gradients, discrete gradient descent trajectories
(`Optimization.gdIter`), and Hilbert-space Hessian operators (`TauCeti.hessianOperator`) under
real linear isometry equivalences and scaled isometric embeddings:

1. **Gradient and GD equivariance**: for an `ℝ`-linear isometry `U : E ≃ₗᵢ[ℝ] E` leaving `f`
   invariant (`∀ x, f (U x) = f x`), the gradient satisfies `∇ f (U x) = U (∇ f x)` without
   regularity hypotheses, so gradient descent commutes with `U` and preserves fixed points of `U`.
2. **Fixed-point submodule and invariant subspaces**: `LinearMap.fixedSubmodule U.toLinearMap` is
   invariant under `∇ f` and `gdIter (∇ f) h`; the intersection
   `⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap` over an arbitrary family of symmetries is
   likewise invariant.
3. **Hessian conjugation and top-eigenvalue invariance**: `TauCeti.hessianOperator f (U x)` is
   isometrically conjugate to `TauCeti.hessianOperator f x`, preserving eigenvalues, symmetry,
   and (in nontrivial finite-dimensional Hilbert spaces) the largest eigenvalue `maxEigenvalue`.
4. **Scaled isometric embedding reduction**: for a linear map `Φ : F →ₗ[ℝ] E` satisfying
   `⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ` with `c > 0`, differentiating `y ↦ c⁻¹ * f (Φ y)` matches the
   ambient gradient whenever `∇ f (Φ y) ∈ LinearMap.range Φ`, reducing `gdIter (∇ f)` on
   `LinearMap.range Φ` (and in particular on `⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap`) to
   reduced `gdIter` on `F`.
5. **Sharpness counterexamples**: explicit `EuclideanSpace ℝ (Fin 2)` counterexamples showing
   necessity of objective invariance and ambient differentiability.

## Main declarations

- **Equivariance**: `Optimization.gradient_comp_linearIsometryEquiv_of_invariant`,
  `Optimization.gdIter_linearIsometryEquiv`, `Optimization.gdIter_fixed_of_linearIsometryEquiv`.
- **Invariant fixed-point subspaces**: `Optimization.gradient_mem_fixedSubmodule`,
  `Optimization.gdIter_mem_fixedSubmodule`, `Optimization.gdIter_mem_iInf_fixedSubmodule`.
- **Hessian symmetries**: `Optimization.hessianOperator_linearIsometryEquiv_conj`,
  `Optimization.hasEigenvalue_hessianOperator_linearIsometryEquiv`,
  `Optimization.isSymmetric_hessianOperator_linearIsometryEquiv`,
  `Optimization.maxEigenvalue_hessianOperator_linearIsometryEquiv`.
- **Scaled isometric reduction**: `Optimization.gradient_comp_scaledIsometry`,
  `Optimization.gradient_inv_smul_comp_scaledIsometry`,
  `Optimization.gdIter_scaledIsometry_eq`,
  `Optimization.gdIter_scaledIsometry_eq_of_isometry_family`.
- **Counterexamples**: `Optimization.exists_gdIter_not_fixed_of_not_invariant`,
  `Optimization.exists_gradient_scaledIsometry_ne_of_not_differentiableAt`.
-/

public section

noncomputable section

open InnerProductSpace
open scoped Gradient

namespace Optimization

/-! ### 1. Gradient and gradient-descent isometric equivariance -/
section Equivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If an `ℝ`-linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E` leaves `f : E → ℝ` invariant, then
the gradient of `f` is `U`-equivariant: `∇ f (U x) = U (∇ f x)`. No differentiability assumption
is needed because `gradient` is totalized via `fderiv`. -/
theorem gradient_comp_linearIsometryEquiv_of_invariant (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ}
    (hf : ∀ x, f (U x) = f x) (x : E) : ∇ f (U x) = U (∇ f x) := by
  have hcomp : f ∘ U = f := funext hf
  have hright := TauCeti.gradient_comp_linearIsometryEquiv_right U f x
  rw [hcomp] at hright
  calc ∇ f (U x) = U (U.symm (∇ f (U x))) := (U.apply_symm_apply _).symm
    _ = U (∇ f x) := by rw [← hright]

/-- Gradient descent iterates commute with every `ℝ`-linear isometry equivalence `U` leaving the
objective `f` invariant: `U (gdIter (∇ f) h x₀ t) = gdIter (∇ f) h (U x₀) t`. -/
theorem gdIter_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ} (hf : ∀ x, f (U x) = f x)
    (h : ℕ → ℝ) (x₀ : E) (t : ℕ) :
    U (gdIter (∇ f) h x₀ t) = gdIter (∇ f) h (U x₀) t := by
  induction t with
  | zero => simp [gdIter_zero]
  | succ k ih =>
    rw [gdIter_succ, gdIter_succ, map_sub, map_smul, ih,
      ← gradient_comp_linearIsometryEquiv_of_invariant U hf, ih]

/-- If `x₀` is fixed by a symmetry `U` of `f`, then every gradient descent iterate
`gdIter (∇ f) h x₀ t` remains fixed by `U`. -/
theorem gdIter_fixed_of_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ}
    (hf : ∀ x, f (U x) = f x) (h : ℕ → ℝ) {x₀ : E} (hx₀ : U x₀ = x₀) (t : ℕ) :
    U (gdIter (∇ f) h x₀ t) = gdIter (∇ f) h x₀ t :=
  (gdIter_linearIsometryEquiv U hf h x₀ t).trans (by rw [hx₀])

end Equivariance

/-! ### 2. Fixed-point submodule invariance -/
section FixedSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The fixed-point subspace of an objective symmetry `U` is invariant under `∇ f`. -/
theorem gradient_mem_fixedSubmodule (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ} (hf : ∀ x, f (U x) = f x)
    {x : E} (hx : x ∈ LinearMap.fixedSubmodule U.toLinearMap) :
    ∇ f x ∈ LinearMap.fixedSubmodule U.toLinearMap := by
  rw [LinearMap.mem_fixedSubmodule_iff] at hx ⊢
  change U (∇ f x) = ∇ f x
  rw [← gradient_comp_linearIsometryEquiv_of_invariant U hf x]
  exact congrArg (∇ f) hx

/-- Gradient descent initialized in the fixed-point subspace of an objective symmetry `U`
remains in `LinearMap.fixedSubmodule U.toLinearMap` at every step `t`. -/
theorem gdIter_mem_fixedSubmodule (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ} (hf : ∀ x, f (U x) = f x)
    (h : ℕ → ℝ) {x₀ : E} (hx₀ : x₀ ∈ LinearMap.fixedSubmodule U.toLinearMap) (t : ℕ) :
    gdIter (∇ f) h x₀ t ∈ LinearMap.fixedSubmodule U.toLinearMap := by
  rw [LinearMap.mem_fixedSubmodule_iff] at hx₀ ⊢
  exact gdIter_fixed_of_linearIsometryEquiv U hf h hx₀ t

/-- For any indexed family `U : ι → E ≃ₗᵢ[ℝ] E` of symmetries of `f`, gradient descent
initialized in `⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap` remains inside it for every
iteration `t`. -/
theorem gdIter_mem_iInf_fixedSubmodule {ι : Type*} (U : ι → E ≃ₗᵢ[ℝ] E) {f : E → ℝ}
    (hf : ∀ i x, f (U i x) = f x) (h : ℕ → ℝ) {x₀ : E}
    (hx₀ : x₀ ∈ ⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap) (t : ℕ) :
    gdIter (∇ f) h x₀ t ∈ ⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap := by
  rw [Submodule.mem_iInf] at hx₀ ⊢
  intro i
  exact gdIter_mem_fixedSubmodule (U i) (hf i) h (hx₀ i) t

end FixedSubmodule

/-! ### 3. Hessian operator conjugation and top eigenvalue invariance -/
section HessianSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `U : E ≃ₗᵢ[ℝ] E` leaves `f : E → ℝ` invariant, then the Hilbert-space Hessian operator
at `U x` is conjugate by `U` to the Hessian operator at `x`. -/
theorem hessianOperator_linearIsometryEquiv_conj (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ}
    (hf : ∀ x, f (U x) = f x) (x : E) :
    TauCeti.hessianOperator f (U x) =
      (U : E →L[ℝ] E) ∘L TauCeti.hessianOperator f x ∘L (U.symm : E →L[ℝ] E) := by
  have hfun : (∇ f) ∘ U.toContinuousLinearEquiv = U.toContinuousLinearEquiv ∘ ∇ f := by
    ext y
    exact gradient_comp_linearIsometryEquiv_of_invariant U hf y
  have hderiv := congrArg (fun g : E → E ↦ fderiv ℝ g x) hfun
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.comp_fderiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hderiv
  have hid : (U : E →L[ℝ] E) ∘L (U.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    ext v; simp
  calc TauCeti.hessianOperator f (U x)
      = fderiv ℝ (∇ f) (U x) := (TauCeti.fderiv_gradient f (U x)).symm
    _ = (fderiv ℝ (∇ f) (U x) ∘L (U : E →L[ℝ] E)) ∘L (U.symm : E →L[ℝ] E) := by
        rw [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id]
    _ = ((U : E →L[ℝ] E) ∘L fderiv ℝ (∇ f) x) ∘L (U.symm : E →L[ℝ] E) := by
        rw [hderiv]
    _ = (U : E →L[ℝ] E) ∘L TauCeti.hessianOperator f x ∘L (U.symm : E →L[ℝ] E) := by
        rw [TauCeti.fderiv_gradient f x, ContinuousLinearMap.comp_assoc]

/-- Real eigenvalues of the Hessian operator are invariant along symmetry orbits `x ↦ U x`. -/
theorem hasEigenvalue_hessianOperator_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ}
    (hf : ∀ x, f (U x) = f x) (x : E) (μ : ℝ) :
    Module.End.HasEigenvalue (TauCeti.hessianOperator f (U x)).toLinearMap μ ↔
      Module.End.HasEigenvalue (TauCeti.hessianOperator f x).toLinearMap μ := by
  have hconj := hessianOperator_linearIsometryEquiv_conj U hf x
  constructor
  · intro hμ
    obtain ⟨w, hw_eig⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := U.symm w) ?_
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ hw_eig.2 ?_⟩
    · have h1 := hw_eig.apply_eq_smul
      change TauCeti.hessianOperator f (U x) w = μ • w at h1
      rw [hconj] at h1
      have h2 := congrArg U.symm h1
      simpa using h2
    · exact U.symm.injective (by simpa using h0)
  · intro hμ
    obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := U v) ?_
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ hv_eig.2 ?_⟩
    · have h1 := hv_eig.apply_eq_smul
      change TauCeti.hessianOperator f x v = μ • v at h1
      change TauCeti.hessianOperator f (U x) (U v) = μ • U v
      rw [hconj]
      simp [h1, map_smul]
    · exact U.injective (by simpa using h0)

/-- Symmetry (self-adjointness) of the Hessian operator is invariant along symmetry orbits
`x ↦ U x`. -/
theorem isSymmetric_hessianOperator_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ}
    (hf : ∀ x, f (U x) = f x) (x : E) :
    (TauCeti.hessianOperator f (U x)).toLinearMap.IsSymmetric ↔
      (TauCeti.hessianOperator f x).toLinearMap.IsSymmetric := by
  have hconj := hessianOperator_linearIsometryEquiv_conj U hf x
  constructor
  · intro hsymm v w
    calc ⟪(TauCeti.hessianOperator f x).toLinearMap v, w⟫_ℝ
        = ⟪U (TauCeti.hessianOperator f x v), U w⟫_ℝ := (U.inner_map_map _ _).symm
      _ = ⟪TauCeti.hessianOperator f (U x) (U v), U w⟫_ℝ := by
          rw [hconj]; simp
      _ = ⟪U v, TauCeti.hessianOperator f (U x) (U w)⟫_ℝ := hsymm (U v) (U w)
      _ = ⟪U v, U (TauCeti.hessianOperator f x w)⟫_ℝ := by
          rw [hconj]; simp
      _ = ⟪v, (TauCeti.hessianOperator f x).toLinearMap w⟫_ℝ := U.inner_map_map _ _
  · intro hsymm v w
    calc ⟪(TauCeti.hessianOperator f (U x)).toLinearMap v, w⟫_ℝ
        = ⟪U (TauCeti.hessianOperator f x (U.symm v)), U (U.symm w)⟫_ℝ := by
          rw [hconj]; simp
      _ = ⟪TauCeti.hessianOperator f x (U.symm v), U.symm w⟫_ℝ := U.inner_map_map _ _
      _ = ⟪U.symm v, TauCeti.hessianOperator f x (U.symm w)⟫_ℝ := hsymm (U.symm v) (U.symm w)
      _ = ⟪U (U.symm v), U (TauCeti.hessianOperator f x (U.symm w))⟫_ℝ :=
          (U.inner_map_map _ _).symm
      _ = ⟪v, (TauCeti.hessianOperator f (U x)).toLinearMap w⟫_ℝ := by
          rw [hconj]; simp

/-- On a nontrivial finite-dimensional real inner product space, the largest eigenvalue
`maxEigenvalue` of the Hessian operator is invariant along symmetry orbits `x ↦ U x`. -/
theorem maxEigenvalue_hessianOperator_linearIsometryEquiv [FiniteDimensional ℝ E] [Nontrivial E]
    (U : E ≃ₗᵢ[ℝ] E) {f : E → ℝ} (hf : ∀ x, f (U x) = f x) (x : E) :
    (TauCeti.hessianOperator f (U x)).maxEigenvalue =
      (TauCeti.hessianOperator f x).maxEigenvalue := by
  by_cases hsymm : (TauCeti.hessianOperator f x).toLinearMap.IsSymmetric
  · have hsymmU : (TauCeti.hessianOperator f (U x)).toLinearMap.IsSymmetric :=
      (isSymmetric_hessianOperator_linearIsometryEquiv U hf x).mpr hsymm
    have hle₁ :
        (TauCeti.hessianOperator f x).maxEigenvalue ≤
          (TauCeti.hessianOperator f (U x)).maxEigenvalue := by
      refine ContinuousLinearMap.le_maxEigenvalue_of_hasEigenvalue hsymmU ?_
      exact (hasEigenvalue_hessianOperator_linearIsometryEquiv U hf x _).mpr
        (ContinuousLinearMap.hasEigenvalue_maxEigenvalue hsymm)
    have hle₂ :
        (TauCeti.hessianOperator f (U x)).maxEigenvalue ≤
          (TauCeti.hessianOperator f x).maxEigenvalue := by
      refine ContinuousLinearMap.le_maxEigenvalue_of_hasEigenvalue hsymm ?_
      exact (hasEigenvalue_hessianOperator_linearIsometryEquiv U hf x _).mp
        (ContinuousLinearMap.hasEigenvalue_maxEigenvalue hsymmU)
    exact le_antisymm hle₂ hle₁
  · have hnsymmU : ¬ (TauCeti.hessianOperator f (U x)).toLinearMap.IsSymmetric := by
      rwa [isSymmetric_hessianOperator_linearIsometryEquiv U hf x]
    rw [ContinuousLinearMap.maxEigenvalue_of_not_isSymmetric hnsymmU,
      ContinuousLinearMap.maxEigenvalue_of_not_isSymmetric hsymm]

end HessianSymmetry

/-! ### 4. Scaled isometric embedding reduction -/
section ScaledIsometry

section Boundedness

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma scaledIsometry_norm_eq (Φ : F →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ) (u : F) :
    ‖Φ u‖ = Real.sqrt c * ‖u‖ := by
  have hsq : ‖Φ u‖ ^ 2 = (Real.sqrt c * ‖u‖) ^ 2 := by
    calc ‖Φ u‖ ^ 2 = ⟪Φ u, Φ u⟫_ℝ := (real_inner_self_eq_norm_sq (Φ u)).symm
      _ = c * ⟪u, u⟫_ℝ := hΦ u u
      _ = c * ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq u]
      _ = (Real.sqrt c * ‖u‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc.le]
  have hnonneg : 0 ≤ Real.sqrt c * ‖u‖ := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp hsq

private def scaledIsometryCLM (Φ : F →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ) : F →L[ℝ] E :=
  Φ.mkContinuous (Real.sqrt c) fun u ↦ (scaledIsometry_norm_eq Φ hc hΦ u).le

end Boundedness

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Gradient chain rule for a scaled isometric linear embedding `Φ : F →ₗ[ℝ] E` with
`⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ` (`c > 0`): whenever `f` is differentiable at `Φ u` and
`∇ f (Φ u) ∈ LinearMap.range Φ`, the lifted reduced gradient satisfies
`Φ (∇ (f ∘ Φ) u) = c • ∇ f (Φ u)`. -/
theorem gradient_comp_scaledIsometry (Φ : F →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ) {f : E → ℝ} {u : F}
    (hf : DifferentiableAt ℝ f (Φ u)) (hgrad : ∇ f (Φ u) ∈ LinearMap.range Φ) :
    Φ (∇ (f ∘ Φ) u) = c • ∇ f (Φ u) := by
  obtain ⟨g₀, hg₀⟩ := hgrad
  let Φc : F →L[ℝ] E := scaledIsometryCLM Φ hc hΦ
  have hΦ_deriv : HasFDerivAt Φ Φc u := Φc.hasFDerivAt
  have hcomp_deriv : HasFDerivAt (f ∘ Φ) ((fderiv ℝ f (Φ u)).comp Φc) u :=
    hf.hasFDerivAt.comp u hΦ_deriv
  have hcomp_grad : HasGradientAt (f ∘ Φ) (c • g₀) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp_deriv.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
    change fderiv ℝ f (Φ u) (Φ v) = ⟪c • g₀, v⟫_ℝ
    rw [← inner_gradient_left (f := f) (x := Φ u) (y := Φ v), ← hg₀, hΦ g₀ v,
      real_inner_smul_left]
  rw [hcomp_grad.gradient, map_smul, hg₀]

/-- Rescaled gradient identity for a scaled isometric linear embedding `Φ : F →ₗ[ℝ] E` with
`⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ` (`c > 0`):
`Φ (∇ (fun y ↦ c⁻¹ * f (Φ y)) u) = ∇ f (Φ u)`. -/
theorem gradient_inv_smul_comp_scaledIsometry (Φ : F →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ) {f : E → ℝ} {u : F}
    (hf : DifferentiableAt ℝ f (Φ u)) (hgrad : ∇ f (Φ u) ∈ LinearMap.range Φ) :
    Φ (∇ (fun y ↦ c⁻¹ * f (Φ y)) u) = ∇ f (Φ u) := by
  have hsmul : (fun y ↦ c⁻¹ * f (Φ y)) = (c⁻¹ : ℝ) • (f ∘ Φ) := by
    ext y; simp [smul_eq_mul]
  rw [hsmul, TauCeti.gradient_const_smul (c⁻¹ : ℝ)]
  simp only [starRingEnd_apply, star_trivial]
  rw [map_smul, gradient_comp_scaledIsometry Φ hc hΦ hf hgrad, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- Subspace reduction of gradient descent along a scaled isometric linear embedding
`Φ : F →ₗ[ℝ] E` (`c > 0`): if `f` is differentiable on `LinearMap.range Φ` and `∇ f` maps
`LinearMap.range Φ` into itself, then gradient descent on `f` initialized at `Φ u₀` equals the
`Φ`-image of gradient descent on `y ↦ c⁻¹ * f (Φ y)` initialized at `u₀`. -/
theorem gdIter_scaledIsometry_eq (Φ : F →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ) {f : E → ℝ}
    (hf : ∀ y, DifferentiableAt ℝ f (Φ y))
    (hgrad : ∀ y, ∇ f (Φ y) ∈ LinearMap.range Φ)
    (h : ℕ → ℝ) (u₀ : F) (t : ℕ) :
    gdIter (∇ f) h (Φ u₀) t = Φ (gdIter (∇ (fun y ↦ c⁻¹ * f (Φ y))) h u₀ t) := by
  induction t with
  | zero => simp [gdIter_zero]
  | succ k ih =>
    rw [gdIter_succ, gdIter_succ, ih,
      ← gradient_inv_smul_comp_scaledIsometry Φ hc hΦ (hf _) (hgrad _),
      map_sub, map_smul]

/-- Symmetry-induced subspace reduction of gradient descent: if a family `U : ι → E ≃ₗᵢ[ℝ] E`
of linear isometries leaves `f` invariant and
`LinearMap.range Φ = ⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap`, then differentiability of
`f` along `Φ` automatically ensures `∇ f (Φ y) ∈ LinearMap.range Φ`, reducing
`gdIter (∇ f) h (Φ u₀) t` to `Φ (gdIter (∇ (fun y ↦ c⁻¹ * f (Φ y))) h u₀ t)`. -/
theorem gdIter_scaledIsometry_eq_of_isometry_family {ι : Type*} (U : ι → E ≃ₗᵢ[ℝ] E)
    {f : E → ℝ} (hf_inv : ∀ i x, f (U i x) = f x)
    (Φ : F →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c) (hΦ : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = c * ⟪u, v⟫_ℝ)
    (hrange : LinearMap.range Φ = ⨅ i, LinearMap.fixedSubmodule (U i).toLinearMap)
    (hf_diff : ∀ y, DifferentiableAt ℝ f (Φ y))
    (h : ℕ → ℝ) (u₀ : F) (t : ℕ) :
    gdIter (∇ f) h (Φ u₀) t = Φ (gdIter (∇ (fun y ↦ c⁻¹ * f (Φ y))) h u₀ t) := by
  refine gdIter_scaledIsometry_eq Φ hc hΦ hf_diff (fun y ↦ ?_) h u₀ t
  rw [hrange, Submodule.mem_iInf]
  intro i
  refine gradient_mem_fixedSubmodule (U i) (hf_inv i) ?_
  have hy : Φ y ∈ ⨅ j, LinearMap.fixedSubmodule (U j).toLinearMap := by
    rw [← hrange]
    exact LinearMap.mem_range_self Φ y
  exact (Submodule.mem_iInf _).mp hy i

end ScaledIsometry

/-! ### 5. Hypothesis-sharpness counterexamples -/
section Counterexamples

private lemma fin2_swap_apply (z : EuclideanSpace ℝ (Fin 2)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1) z = !₂[z 1, z 0] := by
  ext i
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  fin_cases i <;> simp [Equiv.piCongrLeft']

/-- **Necessity of objective invariance**: with coordinate swap `U` on `EuclideanSpace ℝ (Fin 2)`
and non-invariant linear objective `f z = z 0`, an initial point `x₀` fixed by `U` can leave the
fixed-point subspace after a single gradient descent step. -/
theorem exists_gdIter_not_fixed_of_not_invariant :
    ∃ (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      U x₀ = x₀ ∧ (∃ z, f (U z) ≠ f z) ∧
      U (gdIter (∇ f) h x₀ 1) ≠ gdIter (∇ f) h x₀ 1 := by
  let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  let h : ℕ → ℝ := fun _ ↦ 1
  refine ⟨U, f, h, 0, map_zero U, ?_, ?_⟩
  · refine ⟨!₂[1, 0], ?_⟩
    change (U !₂[1, 0]) 0 ≠ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0
    rw [fin2_swap_apply]
    simp
  · have hgrad0 : ∇ f 0 = !₂[1, 0] := by
      have hg : HasGradientAt f (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hl : f = ⇑(innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) := by
          ext z
          simp [f, PiLp.inner_apply, Fin.sum_univ_two]
        rw [hl]
        exact ContinuousLinearMap.hasFDerivAt _
      exact hg.gradient
    have hiter1 : gdIter (∇ f) h 0 1 = !₂[-1, 0] := by
      rw [gdIter_succ, gdIter_zero, hgrad0, zero_sub]
      ext i
      fin_cases i <;> simp [h]
    rw [hiter1, fin2_swap_apply]
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    simp at h0

/-- **Necessity of ambient differentiability**: for `Φ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)` with
`Φ x = !₂[x, x]` (`c = 2`) and `f z = z 0 + |z 0 - z 1|`, the ambient objective `f` fails to be
differentiable at `Φ 0` (so `∇ f (Φ 0) = 0 ∈ LinearMap.range Φ`), while `f ∘ Φ = id` is smooth
with gradient `1`, violating `Φ (∇ (f ∘ Φ) 0) = 2 • ∇ f (Φ 0)`. -/
theorem exists_gradient_scaledIsometry_ne_of_not_differentiableAt :
    ∃ (Φ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ u v, ⟪Φ u, Φ v⟫_ℝ = (2 : ℝ) * ⟪u, v⟫_ℝ) ∧
      ¬ DifferentiableAt ℝ f (Φ 0) ∧
      ∇ f (Φ 0) ∈ LinearMap.range Φ ∧
      DifferentiableAt ℝ (f ∘ Φ) 0 ∧
      ∇ (f ∘ Φ) 0 = 1 ∧
      Φ (∇ (f ∘ Φ) 0) ≠ (2 : ℝ) • ∇ f (Φ 0) := by
  let Φ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[x, x]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 + |z 0 - z 1|
  have hndiff : ¬ DifferentiableAt ℝ f (Φ 0) := by
    intro hdiff
    let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    have hγ0 : γ 0 = Φ 0 := by
      ext i; fin_cases i <;> simp [γ, Φ]
    have hcomp_diff : DifferentiableAt ℝ (f ∘ γ) 0 :=
      (hγ0 ▸ hdiff).comp 0 γ.differentiableAt
    have heq : abs = (f ∘ γ) - id := by
      ext t
      simp [f, γ]
    exact not_differentiableAt_abs_zero (heq ▸ hcomp_diff.sub differentiableAt_id)
  have hgrad0 : ∇ f (Φ 0) = 0 := by
    rw [gradient, fderiv_zero_of_not_differentiableAt hndiff, map_zero]
  have hcomp : f ∘ Φ = id := by
    ext y
    simp [f, Φ]
  have hgrad_comp : ∇ (f ∘ Φ) 0 = 1 := by
    rw [hcomp]
    simpa using (hasDerivAt_id (0 : ℝ)).hasGradientAt.gradient
  refine ⟨Φ, f, ?_, hndiff, ?_, ?_, hgrad_comp, ?_⟩
  · intro u v
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  · rw [hgrad0]
    exact Submodule.zero_mem _
  · rw [hcomp]
    exact differentiableAt_id
  · rw [hgrad_comp, hgrad0, smul_zero]
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    simp [Φ] at h0

end Counterexamples

end Optimization
