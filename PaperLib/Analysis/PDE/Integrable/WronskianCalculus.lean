/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.Proportional

import PaperLib.LinearAlgebra.Matrix.PluckerDeterminants
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Column-Indexed 1D and 2D Wronskian Determinant Calculus

Column-indexed Wronskian determinants and differential calculus for integrable nonlinear PDEs:

1. **One-dimensional column-indexed Wronskians (`IntegrablePDE.colDet`,
   `IntegrablePDE.wronskian1D`)**: Permutation, column-swap, repeated-column and
   proportional-column vanishing, smoothness, and Freeman–Nimmo column-shift differentiation
   (`hasDerivAt_colDet`, `deriv_colDet`).
2. **Two-dimensional space-time Wronskians (`IntegrablePDE.colDet2D`,
   `IntegrablePDE.wronskian2D`)**: Joint smoothness, spatial and dispersive (`∂ₜ ψᵢ = -∂ₓ² ψᵢ`)
   temporal differentiation, hat-column notation `IntegrablePDE.hatCols`, explicit derivatives up
   to fourth order, and third/fourth-order linear ODE Wronskian relations.

## Main declarations

* `IntegrablePDE.colDet`, `IntegrablePDE.colDet_def`, `IntegrablePDE.colDet_zero_dim`,
  `IntegrablePDE.wronskian1D`, `IntegrablePDE.wronskian1D_def`,
  `IntegrablePDE.wronskian1D_zero_dim`, `IntegrablePDE.colDet_perm`, `IntegrablePDE.colDet_swap`,
  `IntegrablePDE.colDet_eq_zero_of_eq`, `IntegrablePDE.colDet_eq_zero_of_col_eq_smul`,
  `IntegrablePDE.contDiff_colDet`, `IntegrablePDE.contDiff_wronskian1D`,
  `IntegrablePDE.hasDerivAt_colDet`, `IntegrablePDE.deriv_colDet`.
* `IntegrablePDE.partialX`, `IntegrablePDE.partialT`, `IntegrablePDE.colDet2D`,
  `IntegrablePDE.wronskian2D`, `IntegrablePDE.hatCols`, `IntegrablePDE.partialX_colDet2D`,
  `IntegrablePDE.partialT_colDet2D_of_neg_xx`, `IntegrablePDE.deriv_wronskian1D`,
  `IntegrablePDE.iteratedDeriv_two_wronskian1D`, `IntegrablePDE.iteratedDeriv_three_wronskian1D`,
  `IntegrablePDE.iteratedDeriv_four_wronskian1D`, `IntegrablePDE.partialX_wronskian2D`,
  `IntegrablePDE.partialX_two_wronskian2D`, `IntegrablePDE.partialX_three_wronskian2D`,
  `IntegrablePDE.partialX_four_wronskian2D`, `IntegrablePDE.partialT_wronskian2D`,
  `IntegrablePDE.partialT_two_wronskian2D`, `IntegrablePDE.wronskian1D_third_order_rel`,
  `IntegrablePDE.wronskian1D_fourth_order_rel`, `IntegrablePDE.wronskian2D_third_order_rel`,
  `IntegrablePDE.wronskian2D_fourth_order_rel`.
-/

@[expose] public section

noncomputable section

namespace IntegrablePDE

open scoped ContDiff Matrix.Norms.Operator

/-- Column-indexed Wronskian determinant
`|c₀, ..., c_{n-1}|(x) = det (∂_x^{c_j} φ_i(x))_{0 ≤ i, j < n}`. -/
def colDet {n : ℕ} (cols : Fin n → ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Matrix.of fun i j ↦ iteratedDeriv (cols j) (φ i) x).det

/-- Definitional formula for `IntegrablePDE.colDet`. -/
theorem colDet_def {n : ℕ} (cols : Fin n → ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    colDet cols φ x = (Matrix.of fun i j ↦ iteratedDeriv (cols j) (φ i) x).det := rfl

/-- The empty (`0 × 0`) column-indexed Wronskian determinant equals `1`. -/
@[simp, grind =]
theorem colDet_zero_dim (cols : Fin 0 → ℕ) (φ : Fin 0 → ℝ → ℝ) (x : ℝ) :
    colDet cols φ x = 1 := by simp [colDet_def]

/-- Standard 1D Wronskian determinant `W(φ₀, ..., φ_{n-1})(x) = |0, 1, ..., n - 1|(x)`. -/
def wronskian1D {n : ℕ} (φ : Fin n → ℝ → ℝ) (x : ℝ) : ℝ := colDet Fin.val φ x

/-- Definitional formula for `IntegrablePDE.wronskian1D`. -/
theorem wronskian1D_def {n : ℕ} (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    wronskian1D φ x = colDet Fin.val φ x := rfl

/-- The empty (`0 × 0`) 1D Wronskian determinant equals `1`. -/
@[simp, grind =]
theorem wronskian1D_zero_dim (φ : Fin 0 → ℝ → ℝ) (x : ℝ) :
    wronskian1D φ x = 1 := by simp [wronskian1D_def]

/-- Permuting the column orders of `colDet` multiplies the determinant by `σ.sign`. -/
theorem colDet_perm {n : ℕ} (cols : Fin n → ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    colDet (cols ∘ σ) φ x = (Equiv.Perm.sign σ : ℝ) * colDet cols φ x := by
  rw [colDet_def, colDet_def]
  change ((Matrix.of fun i j ↦ iteratedDeriv (cols j) (φ i) x).submatrix id σ).det = _
  rw [Matrix.det_permute']

/-- Swapping two distinct columns `j₁ ≠ j₂` of `colDet` negates the determinant. -/
theorem colDet_swap {n : ℕ} (cols : Fin n → ℕ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    colDet (cols ∘ Equiv.swap j₁ j₂) φ x = -colDet cols φ x := by
  rw [colDet_perm, Equiv.Perm.sign_swap hne]; simp

/-- If two distinct columns have equal derivative orders, `colDet` vanishes. -/
theorem colDet_eq_zero_of_eq {n : ℕ} {cols : Fin n → ℕ} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) (heq : cols j₁ = cols j₂) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    colDet cols φ x = 0 := by
  rw [colDet_def]; exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [heq]

/-- If column `j₁` is a scalar multiple of column `j₂` (`j₁ ≠ j₂`) at `x`, `colDet` vanishes. -/
theorem colDet_eq_zero_of_col_eq_smul {n : ℕ} (cols : Fin n → ℕ) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) {φ : Fin n → ℝ → ℝ} {x c : ℝ}
    (hcol : ∀ i, iteratedDeriv (cols j₁) (φ i) x = c * iteratedDeriv (cols j₂) (φ i) x) :
    colDet cols φ x = 0 := by
  rw [colDet_def]
  exact Matrix.det_eq_zero_of_column_eq_smul hne
    (v := fun i ↦ iteratedDeriv (cols j₂) (φ i) x) (x := c) (y := 1)
    (fun i ↦ by simpa using hcol i) (fun i ↦ by simp)

private lemma contDiff_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  have h : iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  rw [h]; exact hf.differentiable_iteratedDeriv (m + k)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + k)))

private def rowsToMatrix (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
    cont := by
      simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
        Matrix.coe_ofLinearEquiv, id_eq] using
        (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }

private lemma rowsToMatrix_apply (n : ℕ) (M : Fin n → Fin n → ℝ) :
    rowsToMatrix n M = Matrix.of M := rfl

/-- For smooth functions `φ_i`, `colDet cols φ` is smooth on `ℝ`. -/
theorem contDiff_colDet {n : ℕ} (cols : Fin n → ℕ) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : ContDiff ℝ ∞ (colDet cols φ) := by
  let B : ℝ → Fin n → Fin n → ℝ := fun x i j ↦ iteratedDeriv (cols j) (φ i) x
  have hB : ContDiff ℝ ∞ B := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    contDiff_iteratedDeriv_of_contDiff (hφ i) (cols j)
  have hfun : colDet cols φ = Matrix.det ∘ (rowsToMatrix n ∘ B) := by
    ext x; simp [colDet_def, rowsToMatrix_apply, B]
  rw [hfun]
  exact (Matrix.contDiff_det (n := Fin n) (𝕜 := ℝ)).comp ((rowsToMatrix n).contDiff.comp hB)

/-- For smooth functions `φ_i`, `wronskian1D φ` is smooth on `ℝ`. -/
theorem contDiff_wronskian1D {n : ℕ} {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ContDiff ℝ ∞ (wronskian1D φ) := contDiff_colDet Fin.val hφ

private lemma hasDerivAt_det_of_entries {n : ℕ} (B : ℝ → Fin n → Fin n → ℝ)
    (A' : Fin n → Fin n → ℝ) (x : ℝ)
    (hB : ∀ i j, HasDerivAt (fun y ↦ B y i j) (A' i j) x) :
    HasDerivAt (fun y ↦ (Matrix.of (B y)).det)
      (∑ m : Fin n, ((Matrix.of (B x)).updateCol m fun i ↦ A' i m).det) x := by
  let D : ℝ →L[ℝ] Fin n → Fin n → ℝ := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun j ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (A' i j)
  have hFDeriv : HasFDerivAt B D x :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hB i j).hasFDerivAt
  have hMatrix := (rowsToMatrix n).hasFDerivAt.comp x hFDeriv
  have hcomp := ((Matrix.differentiable_det (rowsToMatrix n (B x))).hasFDerivAt.comp x
    hMatrix).hasDerivAt
  have houter := ContinuousLinearMap.comp_apply
    (fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) (rowsToMatrix n (B x)))
    ((rowsToMatrix n).comp D) (1 : ℝ)
  have hdir : ((rowsToMatrix n).comp D) (1 : ℝ) = Matrix.of A' := by
    simp [D, rowsToMatrix_apply]
  have hval : (fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) (rowsToMatrix n (B x)) ∘SL
      ((rowsToMatrix n).comp D)) 1 =
      ∑ m : Fin n, ((Matrix.of (B x)).updateCol m fun i ↦ A' i m).det := by
    rw [houter, hdir, rowsToMatrix_apply, Matrix.fderiv_det_eq_sum_updateRow,
      Matrix.sum_det_updateRow_eq_sum_det_updateCol]; rfl
  exact hval ▸ hcomp

/-- Pointwise derivative of `colDet cols φ` at `x` for smooth functions `φ_i`. -/
theorem hasDerivAt_colDet {n : ℕ} (cols : Fin n → ℕ) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    HasDerivAt (colDet cols φ)
      (∑ m : Fin n, colDet (Function.update cols m (cols m + 1)) φ x) x := by
  let B : ℝ → Fin n → Fin n → ℝ := fun y i j ↦ iteratedDeriv (cols j) (φ i) y
  let A' : Fin n → Fin n → ℝ := fun i j ↦ iteratedDeriv (cols j + 1) (φ i) x
  have hB : ∀ i j, HasDerivAt (fun y ↦ B y i j) (A' i j) x := fun i j ↦ by
    have hd : HasDerivAt (iteratedDeriv (cols j) (φ i))
        (deriv (iteratedDeriv (cols j) (φ i)) x) x :=
      ((contDiff_iteratedDeriv_of_contDiff (hφ i) (cols j)).differentiable (by simp) x).hasDerivAt
    rwa [← iteratedDeriv_succ] at hd
  have h := hasDerivAt_det_of_entries B A' x hB
  have hsum : (∑ m : Fin n, ((Matrix.of (B x)).updateCol m fun i ↦ A' i m).det) =
      ∑ m : Fin n, colDet (Function.update cols m (cols m + 1)) φ x := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [colDet_def]; congr 1; ext i j
    by_cases hjm : j = m
    · subst hjm; simp [A']
    · simp [B, hjm]
  exact hsum ▸ h

/-- Derivative formula `d/dx |c₀, ..., c_{n-1}| = ∑ m, |c₀, ..., c_m + 1, ..., c_{n-1}|`. -/
theorem deriv_colDet {n : ℕ} (cols : Fin n → ℕ) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    deriv (colDet cols φ) x =
      ∑ m : Fin n, colDet (Function.update cols m (cols m + 1)) φ x :=
  (hasDerivAt_colDet cols hφ x).deriv

/-- Spatial partial derivative `∂ₓ f (x, t) = ∂_x f(x, t)` of `f : ℝ × ℝ → ℝ`. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ f (x, p.2)) p.1

/-- Definitional formula for `IntegrablePDE.partialX`. -/
theorem partialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = deriv (fun x ↦ f (x, p.2)) p.1 := rfl

/-- Spatial partial derivative of a constant function vanishes. -/
theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by simp [partialX_def]

/-- Spatial partial derivative of the zero function vanishes. -/
@[simp, grind =]
theorem partialX_zero (p : ℝ × ℝ) : partialX 0 p = 0 := partialX_const 0 p

/-- Temporal partial derivative `∂ₜ f (x, t) = ∂_t f(x, t)` of `f : ℝ × ℝ → ℝ`. -/
def partialT (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t ↦ f (p.1, t)) p.2

/-- Definitional formula for `IntegrablePDE.partialT`. -/
theorem partialT_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT f p = deriv (fun t ↦ f (p.1, t)) p.2 := rfl

/-- Temporal partial derivative of a constant function vanishes. -/
theorem partialT_const (c : ℝ) (p : ℝ × ℝ) : partialT (fun _ ↦ c) p = 0 := by simp [partialT_def]

/-- Temporal partial derivative of the zero function vanishes. -/
@[simp, grind =]
theorem partialT_zero (p : ℝ × ℝ) : partialT 0 p = 0 := partialT_const 0 p

@[inherit_doc] scoped notation "∂ₓ" => partialX
@[inherit_doc] scoped notation "∂ₜ" => partialT

/-- Two-dimensional column-indexed Wronskian determinant
`|c₀, ..., c_{n-1}|(x, t) = det (∂_x^{c_j} ψ_i(x, t))`. -/
def colDet2D {n : ℕ} (cols : Fin n → ℕ) (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  colDet cols (fun i x ↦ ψ i (x, p.2)) p.1

/-- Definitional formula for `IntegrablePDE.colDet2D`. -/
theorem colDet2D_def {n : ℕ} (cols : Fin n → ℕ) (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    colDet2D cols ψ p = colDet cols (fun i x ↦ ψ i (x, p.2)) p.1 := rfl

/-- The empty (`0 × 0`) 2D column-indexed Wronskian determinant equals `1`. -/
@[simp, grind =]
theorem colDet2D_zero_dim (cols : Fin 0 → ℕ) (ψ : Fin 0 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    colDet2D cols ψ p = 1 := by simp [colDet2D_def]

/-- Standard 2D Wronskian determinant `W(ψ₀, ..., ψ_{n-1})(x, t) = |0, 1, ..., n - 1|(x, t)`. -/
def wronskian2D {n : ℕ} (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := colDet2D Fin.val ψ p

/-- Definitional formula for `IntegrablePDE.wronskian2D`. -/
theorem wronskian2D_def {n : ℕ} (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wronskian2D ψ p = colDet2D Fin.val ψ p := rfl

/-- The empty (`0 × 0`) 2D Wronskian determinant equals `1`. -/
@[simp, grind =]
theorem wronskian2D_zero_dim (ψ : Fin 0 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wronskian2D ψ p = 1 := by simp [wronskian2D_def]

/-- Permuting the column orders of `colDet2D` multiplies the determinant by `σ.sign`. -/
theorem colDet2D_perm {n : ℕ} (cols : Fin n → ℕ) (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (σ : Equiv.Perm (Fin n)) :
    colDet2D (cols ∘ σ) ψ p = (Equiv.Perm.sign σ : ℝ) * colDet2D cols ψ p :=
  colDet_perm cols (fun i x ↦ ψ i (x, p.2)) p.1 σ

/-- Swapping two distinct columns `j₁ ≠ j₂` of `colDet2D` negates the determinant. -/
theorem colDet2D_swap {n : ℕ} (cols : Fin n → ℕ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    colDet2D (cols ∘ Equiv.swap j₁ j₂) ψ p = -colDet2D cols ψ p :=
  colDet_swap cols hne (fun i x ↦ ψ i (x, p.2)) p.1

/-- If two distinct columns of `colDet2D` have equal orders, the determinant vanishes. -/
theorem colDet2D_eq_zero_of_eq {n : ℕ} {cols : Fin n → ℕ} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) (heq : cols j₁ = cols j₂) (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    colDet2D cols ψ p = 0 :=
  colDet_eq_zero_of_eq hne heq (fun i x ↦ ψ i (x, p.2)) p.1

private lemma contDiff_slice_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ g (x, t)) := hg.comp (contDiff_id.prodMk contDiff_const)

private lemma iteratedDeriv_fst_eq_iteratedFDeriv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (p : ℝ × ℝ) :
    iteratedDeriv k (fun x ↦ g (x, p.2)) p.1 =
      iteratedFDeriv ℝ k g p (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : (fun x ↦ iteratedDeriv k (fun y ↦ g (y, p.2)) x) =
        (fun q ↦ iteratedFDeriv ℝ k g q (fun _ ↦ (1, 0))) ∘ (fun x ↦ (x, p.2)) := by
      ext x; exact ih (x, p.2)
    change deriv (fun x ↦ iteratedDeriv k (fun y ↦ g (y, p.2)) x) p.1 = _; rw [hfun]
    have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) p :=
      (hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr
        (WithTop.coe_lt_top k))).differentiableAt
    let ev : (ℝ × ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
    have h1 : HasFDerivAt (fun q ↦ iteratedFDeriv ℝ k g q (fun _ ↦ ((1 : ℝ), (0 : ℝ))))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ k g) p)) p := ev.hasFDerivAt.comp p hfd.hasFDerivAt
    have h2 : HasDerivAt (fun x ↦ (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    rw [(h1.comp_hasDerivAt p.1 h2).deriv, ContinuousLinearMap.comp_apply]
    dsimp [ev]; rw [iteratedFDeriv_succ_apply_left]; rfl

private lemma contDiff_iteratedDeriv_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ g (x, p.2)) p.1) := by
  have h : (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ g (x, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k g p (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := by
    ext p; exact iteratedDeriv_fst_eq_iteratedFDeriv hg k p
  rw [h]; exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
    (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).contDiff.comp (hg.iteratedFDeriv_right (by simp))

private lemma partialX_iterate_eq_iteratedDeriv {g : ℝ × ℝ → ℝ} (k : ℕ) (x t : ℝ) :
    ∂ₓ^[k] g (x, t) = iteratedDeriv k (fun y ↦ g (y, t)) x := by
  induction k generalizing g x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (fun y ↦ ∂ₓ^[k] g (y, t)) = iteratedDeriv k (fun y ↦ g (y, t)) :=
      funext fun y ↦ ih y
    rw [partialX_def, hfun, ← iteratedDeriv_succ]

private lemma partialT_iteratedDeriv_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (p : ℝ × ℝ) :
    ∂ₜ (fun q ↦ iteratedDeriv k (fun x ↦ g (x, q.2)) q.1) p =
      iteratedDeriv k (fun x ↦ ∂ₜ g (x, p.2)) p.1 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have h1 : (fun q : ℝ × ℝ ↦ iteratedDeriv (k + 1) (fun x ↦ g (x, q.2)) q.1) =
        ∂ₓ (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ g (x, q.2)) q.1) := by
      ext q; rw [iteratedDeriv_succ]; rfl
    rw [h1]; let h : ℝ × ℝ → ℝ := fun q ↦ iteratedDeriv k (fun x ↦ g (x, q.2)) q.1
    have hh : ContDiff ℝ ∞ h := contDiff_iteratedDeriv_fst hg k
    have hcomm : ∂ₜ (∂ₓ h) p = ∂ₓ (∂ₜ h) p :=
      (deriv_deriv_comm (hh.contDiffAt.of_le (by simp))).symm
    rw [hcomm]
    have hfun : (fun x ↦ ∂ₜ h (x, p.2)) =
        fun x ↦ iteratedDeriv k (fun y ↦ ∂ₜ g (y, p.2)) x := by
      ext x; exact ih (x, p.2)
    rw [partialX_def, hfun, ← iteratedDeriv_succ]

/-- For smooth functions `ψ_i : ℝ × ℝ → ℝ`, `colDet2D cols ψ` is jointly smooth on `ℝ × ℝ`. -/
theorem contDiff_colDet2D {n : ℕ} (cols : Fin n → ℕ) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) : ContDiff ℝ ∞ (colDet2D cols ψ) := by
  let B : ℝ × ℝ → Fin n → Fin n → ℝ :=
    fun p i j ↦ iteratedDeriv (cols j) (fun x ↦ ψ i (x, p.2)) p.1
  have hB : ContDiff ℝ ∞ B := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    contDiff_iteratedDeriv_fst (hψ i) (cols j)
  have hfun : colDet2D cols ψ = Matrix.det ∘ (rowsToMatrix n ∘ B) := by
    ext p; simp [colDet2D_def, colDet_def, rowsToMatrix_apply, B]
  rw [hfun]
  exact (Matrix.contDiff_det (n := Fin n) (𝕜 := ℝ)).comp ((rowsToMatrix n).contDiff.comp hB)

/-- For smooth functions `ψ_i : ℝ × ℝ → ℝ`, `wronskian2D ψ` is jointly smooth on `ℝ × ℝ`. -/
theorem contDiff_wronskian2D {n : ℕ} {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) : ContDiff ℝ ∞ (wronskian2D ψ) :=
  contDiff_colDet2D Fin.val hψ

/-- Spatial partial derivative of `colDet2D`:
`∂ₓ |c₀, ..., c_{n-1}| = ∑ m, |c₀, ..., c_m + 1, ..., c_{n-1}|`. -/
theorem partialX_colDet2D {n : ℕ} (cols : Fin n → ℕ) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    ∂ₓ (colDet2D cols ψ) p =
      ∑ m : Fin n, colDet2D (Function.update cols m (cols m + 1)) ψ p := by
  rw [partialX_def]; exact deriv_colDet cols (fun i ↦ contDiff_slice_fst (hψ i) p.2) p.1

/-- Temporal partial derivative of `colDet2D` when `∂ₜ ψ_i = -∂ₓ² ψ_i`:
`∂ₜ |c₀, ..., c_{n-1}| = -∑ m, |c₀, ..., c_m + 2, ..., c_{n-1}|`. -/
theorem partialT_colDet2D_of_neg_xx {n : ℕ} (cols : Fin n → ℕ) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q)) (p : ℝ × ℝ) :
    ∂ₜ (colDet2D cols ψ) p =
      -∑ m : Fin n, colDet2D (Function.update cols m (cols m + 2)) ψ p := by
  rw [partialT_def]
  let B : ℝ → Fin n → Fin n → ℝ :=
    fun t i j ↦ iteratedDeriv (cols j) (fun x ↦ ψ i (x, t)) p.1
  let A' : Fin n → Fin n → ℝ :=
    fun i j ↦ -iteratedDeriv (cols j + 2) (fun x ↦ ψ i (x, p.2)) p.1
  have hB : ∀ i j, HasDerivAt (fun t ↦ B t i j) (A' i j) p.2 := fun i j ↦ by
    have hdiff : DifferentiableAt ℝ (fun t ↦ B t i j) p.2 :=
      ((contDiff_iteratedDeriv_fst (hψ i) (cols j)).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2
    have hd : deriv (fun t ↦ B t i j) p.2 = A' i j := by
      have h1 : deriv (fun t ↦ B t i j) p.2 =
          ∂ₜ (fun q ↦ iteratedDeriv (cols j) (fun x ↦ ψ i (x, q.2)) q.1) p := rfl
      rw [h1, partialT_iteratedDeriv_fst (hψ i) (cols j) p]
      have hfun : (fun x ↦ ∂ₜ (ψ i) (x, p.2)) =
          fun x ↦ -iteratedDeriv 2 (fun y ↦ ψ i (y, p.2)) x := by
        ext x; rw [hpde i (x, p.2), ← partialX_iterate_eq_iteratedDeriv (g := ψ i) 2 x p.2]; rfl
      rw [hfun, iteratedDeriv_fun_neg]
      simp only [A', iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    exact hd ▸ hdiff.hasDerivAt
  have h := (hasDerivAt_det_of_entries B A' p.2 hB).deriv
  have hfun_det : (fun t ↦ (Matrix.of (B t)).det) = fun t ↦ colDet2D cols ψ (p.1, t) := rfl
  rw [hfun_det] at h; rw [h, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcol : (fun i ↦ A' i m) =
      (-1 : ℝ) • fun i ↦ iteratedDeriv (cols m + 2) (fun x ↦ ψ i (x, p.2)) p.1 := by
    ext i; simp [A']
  rw [hcol, Matrix.det_updateCol_smul, neg_one_mul, neg_inj, colDet2D_def, colDet_def]
  congr 1; ext i j
  by_cases hjm : j = m
  · subst hjm; simp
  · simp [B, hjm]

/-- Column-order tuple `|\widehat{n - k - 1}, tail₀, ..., tail_{k-1}|` of length `n`,
agreeing with `0, 1, ..., n - k - 1` on the first `n - k` entries and `tail` on the last `k`. -/
def hatCols {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n := by omega) : Fin n → ℕ :=
  fun j ↦ if h : j.val < n - k then j.val else tail ⟨j.val - (n - k), by omega⟩

/-- Definitional formula for `IntegrablePDE.hatCols`. -/
theorem hatCols_def {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n := by omega) :
    hatCols tail hk =
      fun j ↦ if h : j.val < n - k then j.val else tail ⟨j.val - (n - k), by omega⟩ := rfl

/-- Pointwise evaluation of `IntegrablePDE.hatCols`. -/
@[simp, grind =]
theorem hatCols_apply {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n := by omega) (j : Fin n) :
    hatCols tail hk j =
      if h : j.val < n - k then j.val else tail ⟨j.val - (n - k), by omega⟩ := rfl

private lemma colDet_hatCols_congr {n k : ℕ} {t₁ t₂ : Fin k → ℕ} {h₁ h₂ : k ≤ n}
    (h : t₁ = t₂) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    colDet (hatCols t₁ h₁) φ x = colDet (hatCols t₂ h₂) φ x := by subst h; rfl

private lemma colDet2D_hatCols_congr {n k : ℕ} {t₁ t₂ : Fin k → ℕ} {h₁ h₂ : k ≤ n}
    (h : t₁ = t₂) (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    colDet2D (hatCols t₁ h₁) ψ p = colDet2D (hatCols t₂ h₂) ψ p := by subst h; rfl

private lemma finVal_eq_hatCols_empty (n : ℕ) :
    (Fin.val : Fin n → ℕ) = hatCols ![] (Nat.zero_le n) := by
  ext j; simp [hatCols_apply, j.isLt]

private lemma hatCols_apply_add {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n) (r : Fin k) :
    hatCols tail hk ⟨n - k + r.val, by omega⟩ = tail r := by
  have hnlt : ¬ ((⟨n - k + r.val, by omega⟩ : Fin n).val < n - k) := by dsimp; omega
  rw [hatCols_apply, dite_eq_right hnlt]; exact congrArg tail (Fin.ext (by dsimp; omega))

private lemma hatCols_cons_eq_update {n k : ℕ} (a : ℕ) (tail : Fin k → ℕ) (hk : k ≤ n)
    (h1 : k + 1 ≤ n) :
    hatCols (Fin.cons a tail) h1 =
      Function.update (hatCols tail hk) ⟨n - k - 1, by omega⟩ a := by
  ext j; have hj := j.isLt; simp only [hatCols_apply, Function.update_apply]
  by_cases hj0 : j = ⟨n - k - 1, by omega⟩
  · rw [hj0]; have hnlt : ¬ ((⟨n - k - 1, by omega⟩ : Fin n).val < n - (k + 1)) := by dsimp; omega
    rw [dite_eq_right hnlt, ite_eq_left rfl]
    have hidx : (⟨(⟨n - k - 1, by omega⟩ : Fin n).val - (n - (k + 1)), by omega⟩ :
        Fin (k + 1)) = 0 := Fin.ext (by dsimp; omega)
    rw [hidx, Fin.cons_zero]
  · rw [ite_eq_right hj0]; have hjv : j.val ≠ n - k - 1 := fun h ↦ hj0 (Fin.ext h)
    by_cases hlt1 : j.val < n - (k + 1)
    · rw [dite_eq_left hlt1, dite_eq_left (by omega : j.val < n - k)]
    · rw [dite_eq_right hlt1, dite_eq_right (by omega : ¬ (j.val < n - k))]
      obtain ⟨r, hr⟩ : ∃ r : ℕ, j.val - (n - (k + 1)) = r + 1 :=
        ⟨j.val - (n - (k + 1)) - 1, by omega⟩
      have hidx : (⟨j.val - (n - (k + 1)), by omega⟩ : Fin (k + 1)) =
          Fin.succ ⟨r, by omega⟩ := Fin.ext (by simp [hr])
      rw [hidx, Fin.cons_succ]; exact congrArg tail (Fin.ext (by dsimp; omega))

private lemma sum_fin_split_tail {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ m : Fin n, f m =
      (∑ j : Fin (n - k), f ⟨j.val, by omega⟩) +
        ∑ r : Fin k, f ⟨n - k + r.val, by omega⟩ := by
  let e : Fin (n - k) ⊕ Fin k ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : (n - k) + k = n))
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
  have s1 : (∑ j : Fin (n - k), f (e (Sum.inl j))) = ∑ j : Fin (n - k), f ⟨j.val, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e, finSumFinEquiv_apply_left]))
  have s2 : (∑ r : Fin k, f (e (Sum.inr r))) = ∑ r : Fin k, f ⟨n - k + r.val, by omega⟩ :=
    Finset.sum_congr rfl fun r _ ↦ congrArg f (Fin.ext (by simp [e, finSumFinEquiv_apply_right]))
  rw [s1, s2]

private lemma hatCols_update_tail {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n) (r : Fin k) (v : ℕ) :
    Function.update (hatCols tail hk) ⟨n - k + r.val, by omega⟩ v =
      hatCols (Function.update tail r v) hk := by
  ext j; simp only [hatCols_apply]
  by_cases hjm : j = ⟨n - k + r.val, by omega⟩
  · subst hjm; simp [Function.update_self]
  · have hjv : j.val ≠ n - k + r.val := fun h ↦ hjm (Fin.ext h)
    rw [Function.update_of_ne hjm]; split_ifs with hj
    · simp [hj]
    · have hne_r : (⟨j.val - (n - k), by omega⟩ : Fin k) ≠ r := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hj, Function.update_of_ne hne_r]

private lemma partialX_colDet2D_hatCols {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n)
    {ψ : Fin n → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    ∂ₓ (colDet2D (hatCols tail hk) ψ) p =
      (if hlt : k < n then colDet2D (hatCols (Fin.cons (n - k) tail) (by omega)) ψ p else 0) +
        ∑ r : Fin k, colDet2D (hatCols (Function.update tail r (tail r + 1)) hk) ψ p := by
  rw [partialX_colDet2D (hatCols tail hk) hψ p, sum_fin_split_tail hk]; congr 1
  · by_cases hlt : k < n
    · rw [dite_eq_left hlt]; let j₀ : Fin (n - k) := ⟨n - k - 1, by omega⟩
      have hsingle : (∑ j : Fin (n - k),
          colDet2D (Function.update (hatCols tail hk) ⟨j.val, by omega⟩
            (hatCols tail hk ⟨j.val, by omega⟩ + 1)) ψ p) =
          colDet2D (Function.update (hatCols tail hk) ⟨j₀.val, by omega⟩
            (hatCols tail hk ⟨j₀.val, by omega⟩ + 1)) ψ p := by
        refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)
        have hjv : j.val ≠ n - k - 1 := fun h ↦ hj (Fin.ext h)
        let m₁ : Fin n := ⟨j.val, by omega⟩; let m₂ : Fin n := ⟨j.val + 1, by omega⟩
        have hne : m₁ ≠ m₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [m₁, m₂] at this; omega
        refine colDet2D_eq_zero_of_eq hne ?_ ψ p
        have hm₁ : m₁.val < n - k := j.isLt; have hm₂ : m₂.val < n - k := by dsimp [m₂]; omega
        simp [m₁, m₂, hm₁, hm₂]
      rw [hsingle, hatCols_cons_eq_update (n - k) tail hk (by omega)]
      congr 2; have hlt0 : (⟨j₀.val, by omega⟩ : Fin n).val < n - k := j₀.isLt
      simp [j₀, hlt0]; omega
    · rw [dite_eq_right hlt]
      have : IsEmpty (Fin (n - k)) := ⟨fun j ↦ by have := j.isLt; omega⟩; simp
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hatCols_apply_add, hatCols_update_tail]

private lemma partialT_colDet2D_hatCols_of_neg_xx {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n)
    {ψ : Fin n → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q)) (p : ℝ × ℝ) :
    ∂ₜ (colDet2D (hatCols tail hk) ψ) p =
      -((if h2 : k + 2 ≤ n then
          -colDet2D (hatCols (Fin.cons (n - k - 1) (Fin.cons (n - k) tail)) (by omega)) ψ p
        else 0) +
        (if h1 : k + 1 ≤ n then
          colDet2D (hatCols (Fin.cons (n - k + 1) tail) (by omega)) ψ p
        else 0) +
        ∑ r : Fin k, colDet2D (hatCols (Function.update tail r (tail r + 2)) hk) ψ p) := by
  rw [partialT_colDet2D_of_neg_xx (hatCols tail hk) hψ hpde p, sum_fin_split_tail hk]
  congr 1; congr 1
  · let f : Fin (n - k) → ℝ := fun j ↦
      colDet2D (Function.update (hatCols tail hk) ⟨j.val, by omega⟩
        (hatCols tail hk ⟨j.val, by omega⟩ + 2)) ψ p
    change ∑ j : Fin (n - k), f j = _
    have hzero : ∀ j : Fin (n - k), j.val + 2 < n - k → f j = 0 := by
      intro j hj; let m₁ : Fin n := ⟨j.val, by omega⟩; let m₂ : Fin n := ⟨j.val + 2, by omega⟩
      have hne : m₁ ≠ m₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [m₁, m₂] at this; omega
      refine colDet2D_eq_zero_of_eq hne ?_ ψ p
      have hm₁ : m₁.val < n - k := j.isLt; have hm₂ : m₂.val < n - k := by dsimp [m₂]; omega
      simp [m₁, m₂, hm₁, hm₂]
    by_cases h1 : k + 1 ≤ n
    · rw [dite_eq_left h1]; let j₁ : Fin (n - k) := ⟨n - k - 1, by omega⟩
      have hj₁_val : f j₁ = colDet2D (hatCols (Fin.cons (n - k + 1) tail) (by omega)) ψ p := by
        dsimp [f]; rw [hatCols_cons_eq_update (n - k + 1) tail hk h1]; congr 2
        have hlt1 : (⟨j₁.val, by omega⟩ : Fin n).val < n - k := j₁.isLt
        simp [j₁, hlt1]; omega
      by_cases h2 : k + 2 ≤ n
      · rw [dite_eq_left h2]; let j₂ : Fin (n - k) := ⟨n - k - 2, by omega⟩
        have hne21 : j₂ ≠ j₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j₂, j₁] at this; omega
        have hj₂_val : f j₂ =
            -colDet2D (hatCols (Fin.cons (n - k - 1) (Fin.cons (n - k) tail)) (by omega)) ψ p := by
          obtain ⟨m₂, hm₂_def⟩ : ∃ m₂ : Fin n, m₂ = ⟨j₂.val, by omega⟩ := ⟨_, rfl⟩
          obtain ⟨m₁, hm₁_def⟩ : ∃ m₁ : Fin n, m₁ = ⟨j₁.val, by omega⟩ := ⟨_, rfl⟩
          have hm₂_v : m₂.val = n - k - 2 := by rw [hm₂_def]
          have hm₁_v : m₁.val = n - k - 1 := by rw [hm₁_def]
          have hm_ne : m₂ ≠ m₁ := fun h ↦ by have := congrArg Fin.val h; omega
          have hm₁_lt : m₁.val < n - k := by omega
          have hm₂_lt : m₂.val < n - k := by omega
          have hupd_eq : Function.update (hatCols tail hk) ⟨j₂.val, by omega⟩
              (hatCols tail hk ⟨j₂.val, by omega⟩ + 2) =
              Function.update (hatCols tail hk) m₂ (n - k) := by
            rw [← hm₂_def, hatCols_apply, dite_eq_left hm₂_lt]; congr 1; omega
          change colDet2D (Function.update (hatCols tail hk) ⟨j₂.val, by omega⟩
            (hatCols tail hk ⟨j₂.val, by omega⟩ + 2)) ψ p = _
          rw [hupd_eq, ← colDet2D_swap _ hm_ne,
            hatCols_cons_eq_update (n - k - 1) (Fin.cons (n - k) tail) (by omega) h2,
            hatCols_cons_eq_update (n - k) tail hk (by omega)]
          have e1 : (⟨n - k - 1, by omega⟩ : Fin n) = m₁ := Fin.ext (by simp [hm₁_v])
          have e2 : (⟨n - (k + 1) - 1, by omega⟩ : Fin n) = m₂ :=
            Fin.ext (by simp [hm₂_v]; omega)
          rw [e1, e2]; congr 1; ext j; simp only [Function.comp_apply]
          by_cases hj2 : j = m₂
          · subst hj2
            simp only [Equiv.swap_apply_left, Function.update_self,
              Function.update_of_ne hm_ne.symm]
          · by_cases hj1 : j = m₁
            · subst hj1
              simp only [Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hj2]
              rw [hatCols_apply, dite_eq_left hm₁_lt, hm₁_v]
            · rw [Equiv.swap_apply_of_ne_of_ne hj2 hj1, Function.update_of_ne hj2,
                Function.update_of_ne hj2, Function.update_of_ne hj1]
        have hsub : ∑ j : Fin (n - k), f j = ∑ j ∈ ({j₂, j₁} : Finset (Fin (n - k))), f j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have : j.val ≠ n - k - 2 := fun h ↦ hj.1 (Fin.ext h)
          have : j.val ≠ n - k - 1 := fun h ↦ hj.2 (Fin.ext h); exact hzero j (by omega)
        rw [hsub, Finset.sum_insert (Finset.notMem_singleton.mpr hne21), Finset.sum_singleton,
          hj₂_val, hj₁_val]
      · rw [dite_eq_right h2, zero_add]
        have hsub : ∑ j : Fin (n - k), f j = f j₁ := Finset.sum_eq_single j₁
          (fun j _ hj ↦ hzero j (by have : j.val ≠ n - k - 1 := fun h ↦ hj (Fin.ext h); omega))
          (fun h ↦ absurd (Finset.mem_univ j₁) h)
        rw [hsub, hj₁_val]
    · have h2 : ¬ (k + 2 ≤ n) := by omega
      rw [dite_eq_right h2, dite_eq_right h1, zero_add]
      have : IsEmpty (Fin (n - k)) := ⟨fun j ↦ by have := j.isLt; omega⟩; simp
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hatCols_apply_add, hatCols_update_tail]

private lemma deriv_colDet_hatCols {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    deriv (colDet (hatCols tail hk) φ) x =
      (if hlt : k < n then colDet (hatCols (Fin.cons (n - k) tail) (by omega)) φ x else 0) +
        ∑ r : Fin k, colDet (hatCols (Function.update tail r (tail r + 1)) hk) φ x := by
  let ψ : Fin n → ℝ × ℝ → ℝ := fun i q ↦ φ i q.1
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦ (hφ i).comp contDiff_fst
  have hcol : ∀ (m : ℕ) (t : Fin m → ℕ) (hm : m ≤ n) (y : ℝ),
      colDet2D (hatCols t hm) ψ (y, 0) = colDet (hatCols t hm) φ y := fun _ _ _ _ ↦ rfl
  have hdx : ∂ₓ (colDet2D (hatCols tail hk) ψ) (x, 0) = deriv (colDet (hatCols tail hk) φ) x := rfl
  rw [← hdx, partialX_colDet2D_hatCols tail hk hψ (x, 0)]; split_ifs with hlt <;> simp [hcol]

private lemma colDet_hatCols_eq_zero_of_tail_eq {n k : ℕ} (tail : Fin k → ℕ) (hk : k ≤ n)
    {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) (heq : tail r₁ = tail r₂) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    colDet (hatCols tail hk) φ x = 0 := by
  let j₁ : Fin n := ⟨n - k + r₁.val, by omega⟩; let j₂ : Fin n := ⟨n - k + r₂.val, by omega⟩
  have hj : j₁ ≠ j₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [j₁, j₂] at this; exact hne (Fin.ext (by omega))
  refine colDet_eq_zero_of_eq hj ?_ φ x; rw [hatCols_apply_add, hatCols_apply_add, heq]

private lemma hatCols_pair_swap_2D {n : ℕ} (hk : 2 ≤ n) (a b : ℕ)
    (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    colDet2D (hatCols ![a, b] hk) ψ p = -colDet2D (hatCols ![b, a] hk) ψ p := by
  let j₁ : Fin n := ⟨n - 2, by omega⟩; let j₂ : Fin n := ⟨n - 1, by omega⟩
  have hne : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  rw [← colDet2D_swap _ hne]; congr 1; ext j; simp only [Function.comp_apply]
  have h1 : ¬ (j₁.val < n - 2) := by dsimp [j₁]; omega
  have h2 : ¬ (j₂.val < n - 2) := by dsimp [j₂]; omega
  have i1 : (⟨j₁.val - (n - 2), by omega⟩ : Fin 2) = 0 := Fin.ext (by simp [j₁])
  have i2 : (⟨j₂.val - (n - 2), by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [j₂]; omega)
  by_cases hj1 : j = j₁
  · subst hj1; rw [Equiv.swap_apply_left]; simp only [hatCols_apply, h1, ↓reduceDIte, h2, i1, i2]
    rfl
  · by_cases hj2 : j = j₂
    · subst hj2; rw [Equiv.swap_apply_right]
      simp only [hatCols_apply, h1, ↓reduceDIte, h2, i1, i2]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hlt : j.val < n - 2 := by
        have : j.val ≠ n - 2 := fun h ↦ hj1 (Fin.ext h)
        have : j.val ≠ n - 1 := fun h ↦ hj2 (Fin.ext h); omega
      simp [hatCols_apply, hlt]

/-- First spatial derivative of the 1D Wronskian (`1 ≤ n`):
`d/dx |0, ..., n - 1| = |\widehat{n-2}, n|`. -/
theorem deriv_wronskian1D {n : ℕ} (hn : 1 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    deriv (wronskian1D φ) x = colDet (hatCols ![n]) φ x := by
  have hfun : wronskian1D φ = colDet (hatCols ![] (Nat.zero_le n)) φ := by
    ext y; rw [wronskian1D_def, finVal_eq_hatCols_empty]
  rw [hfun, deriv_colDet_hatCols ![] (Nat.zero_le n) hφ x,
    dite_eq_left (by omega : 0 < n), Fin.sum_univ_zero, add_zero]
  exact colDet_hatCols_congr (by ext i; fin_cases i; simp) φ x

/-- Second spatial derivative of the 1D Wronskian (`2 ≤ n`):
`d²/dx² |0, ..., n - 1| = |\widehat{n-3}, n - 1, n| + |\widehat{n-2}, n + 1|`. -/
theorem iteratedDeriv_two_wronskian1D {n : ℕ} (hn : 2 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    iteratedDeriv 2 (wronskian1D φ) x =
      colDet (hatCols ![n - 1, n]) φ x + colDet (hatCols ![n + 1]) φ x := by
  have hfun : deriv (wronskian1D φ) = colDet (hatCols ![n]) φ := by
    ext y; exact deriv_wronskian1D (by omega) hφ y
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun, deriv_colDet_hatCols ![n] (by omega) hφ x,
    dite_eq_left (by omega : 1 < n), Fin.sum_univ_one]
  have e1 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp : (Fin.cons (n - 1) ![n] : Fin 2 → ℕ) = ![n - 1, n]) φ x
  have e2 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i; simp :
      (Function.update ![n] 0 (![n] 0 + 1) : Fin 1 → ℕ) = ![n + 1]) φ x
  rw [e1, e2]

/-- Third spatial derivative of the 1D Wronskian (`3 ≤ n`):
`d³/dx³ |0, ..., n - 1| =`
`|\widehat{n-4}, n - 2, n - 1, n| + 2|\widehat{n-3}, n - 1, n + 1| + |\widehat{n-2}, n + 2|`. -/
theorem iteratedDeriv_three_wronskian1D {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    iteratedDeriv 3 (wronskian1D φ) x =
      colDet (hatCols ![n - 2, n - 1, n]) φ x +
        2 * colDet (hatCols ![n - 1, n + 1]) φ x +
        colDet (hatCols ![n + 2]) φ x := by
  have hfun : iteratedDeriv 2 (wronskian1D φ) =
      colDet (hatCols ![n - 1, n]) φ + colDet (hatCols ![n + 1]) φ := by
    ext y; exact iteratedDeriv_two_wronskian1D (by omega) hφ y
  rw [iteratedDeriv_succ, hfun]
  have hd1 := (contDiff_colDet (hatCols ![n - 1, n] (by omega)) hφ).differentiable (by simp) x
  have hd2 := (contDiff_colDet (hatCols ![n + 1] (by omega)) hφ).differentiable (by simp) x
  rw [deriv_add hd1 hd2, deriv_colDet_hatCols ![n - 1, n] (by omega) hφ x,
    deriv_colDet_hatCols ![n + 1] (by omega) hφ x,
    dite_eq_left (by omega : 2 < n), dite_eq_left (by omega : 1 < n),
    Fin.sum_univ_two, Fin.sum_univ_one]
  have t1 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp : Fin.cons (n - 2) ![n - 1, n] = ![n - 2, n - 1, n]) φ x
  have t2 : colDet (hatCols (Function.update ![n - 1, n] 0 (![n - 1, n] 0 + 1)) (by omega)) φ x =
      0 :=
    colDet_hatCols_eq_zero_of_tail_eq _ _ (by decide : (0 : Fin 2) ≠ 1) (by simp; omega) φ x
  have t3 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Function.update (![n - 1, n] : Fin 2 → ℕ) 1 (![n - 1, n] 1 + 1) = ![n - 1, n + 1]) φ x
  have t4 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp : Fin.cons (n - 1) ![n + 1] = ![n - 1, n + 1]) φ x
  have t5 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i; simp :
      Function.update (![n + 1] : Fin 1 → ℕ) 0 (![n + 1] 0 + 1) = ![n + 2]) φ x
  rw [t1, t2, t3, t4, t5]; ring

private lemma deriv_hatCols_three {n : ℕ} (hn : 4 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    deriv (colDet (hatCols ![n - 2, n - 1, n] (by omega)) φ) x =
      colDet (hatCols ![n - 3, n - 2, n - 1, n]) φ x +
        colDet (hatCols ![n - 2, n - 1, n + 1]) φ x := by
  rw [deriv_colDet_hatCols ![n - 2, n - 1, n] (by omega) hφ x,
    dite_eq_left (by omega : 3 < n), Fin.sum_univ_three]
  have s1 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Fin.cons (n - 3) ![n - 2, n - 1, n] = ![n - 3, n - 2, n - 1, n]) φ x
  have s2 : colDet (hatCols (Function.update ![n - 2, n - 1, n] 0 (![n - 2, n - 1, n] 0 + 1))
      (by omega)) φ x = 0 :=
    colDet_hatCols_eq_zero_of_tail_eq _ _ (by decide : (0 : Fin 3) ≠ 1) (by simp; omega) φ x
  have s3 : colDet (hatCols (Function.update ![n - 2, n - 1, n] 1 (![n - 2, n - 1, n] 1 + 1))
      (by omega)) φ x = 0 :=
    colDet_hatCols_eq_zero_of_tail_eq _ _ (by decide : (1 : Fin 3) ≠ 2) (by simp; omega) φ x
  have s4 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Function.update (![n - 2, n - 1, n] : Fin 3 → ℕ) 2 (![n - 2, n - 1, n] 2 + 1) =
        ![n - 2, n - 1, n + 1]) φ x
  rw [s1, s2, s3, s4]; ring

private lemma deriv_hatCols_two {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    deriv (colDet (hatCols ![n - 1, n + 1] (by omega)) φ) x =
      colDet (hatCols ![n - 2, n - 1, n + 1]) φ x +
        colDet (hatCols ![n, n + 1]) φ x + colDet (hatCols ![n - 1, n + 2]) φ x := by
  rw [deriv_colDet_hatCols ![n - 1, n + 1] (by omega) hφ x,
    dite_eq_left (by omega : 2 < n), Fin.sum_univ_two]
  have s5 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Fin.cons (n - 2) ![n - 1, n + 1] = ![n - 2, n - 1, n + 1]) φ x
  have s6 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp; omega :
      Function.update (![n - 1, n + 1] : Fin 2 → ℕ) 0 (![n - 1, n + 1] 0 + 1) = ![n, n + 1]) φ x
  have s7 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Function.update (![n - 1, n + 1] : Fin 2 → ℕ) 1 (![n - 1, n + 1] 1 + 1) =
        ![n - 1, n + 2]) φ x
  rw [s5, s6, s7]; ring

private lemma deriv_hatCols_one_add2 {n : ℕ} (hn : 2 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    deriv (colDet (hatCols ![n + 2] (by omega)) φ) x =
      colDet (hatCols ![n - 1, n + 2]) φ x + colDet (hatCols ![n + 3]) φ x := by
  rw [deriv_colDet_hatCols ![n + 2] (by omega) hφ x,
    dite_eq_left (by omega : 1 < n), Fin.sum_univ_one]
  have s8 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp : Fin.cons (n - 1) ![n + 2] = ![n - 1, n + 2]) φ x
  have s9 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i; simp :
      Function.update (![n + 2] : Fin 1 → ℕ) 0 (![n + 2] 0 + 1) = ![n + 3]) φ x
  rw [s8, s9]

/-- Fourth spatial derivative of the 1D Wronskian (`5 ≤ n`):
`d⁴/dx⁴ |0, ..., n - 1| = |\widehat{n-5}, n - 3, n - 2, n - 1, n| +`
`3|\widehat{n-4}, n - 2, n - 1, n + 1| + 2|\widehat{n-3}, n, n + 1| +`
`3|\widehat{n-3}, n - 1, n + 2| + |\widehat{n-2}, n + 3|`. -/
theorem iteratedDeriv_four_wronskian1D {n : ℕ} (hn : 5 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (x : ℝ) :
    iteratedDeriv 4 (wronskian1D φ) x =
      colDet (hatCols ![n - 3, n - 2, n - 1, n]) φ x +
        3 * colDet (hatCols ![n - 2, n - 1, n + 1]) φ x +
        2 * colDet (hatCols ![n, n + 1]) φ x +
        3 * colDet (hatCols ![n - 1, n + 2]) φ x +
        colDet (hatCols ![n + 3]) φ x := by
  have hfun : iteratedDeriv 3 (wronskian1D φ) =
      (colDet (hatCols ![n - 2, n - 1, n]) φ + (2 : ℝ) • colDet (hatCols ![n - 1, n + 1]) φ) +
        colDet (hatCols ![n + 2]) φ := by
    ext y
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      iteratedDeriv_three_wronskian1D (by omega) hφ y
  rw [iteratedDeriv_succ, hfun]
  have d1 := (contDiff_colDet (hatCols ![n - 2, n - 1, n] (by omega)) hφ).differentiable (by simp) x
  have d2 := (contDiff_colDet (hatCols ![n - 1, n + 1] (by omega)) hφ).differentiable (by simp) x
  have d3 := (contDiff_colDet (hatCols ![n + 2] (by omega)) hφ).differentiable (by simp) x
  rw [deriv_add (d1.add (d2.const_smul 2)) d3, deriv_add d1 (d2.const_smul 2),
    deriv_const_smul 2 d2, smul_eq_mul,
    deriv_hatCols_three (by omega) hφ x, deriv_hatCols_two (by omega) hφ x,
    deriv_hatCols_one_add2 (by omega) hφ x]
  ring

private lemma partialX_iterate_wronskian2D (k : ℕ) {n : ℕ} (ψ : Fin n → ℝ × ℝ → ℝ) (x t : ℝ) :
    ∂ₓ^[k] (wronskian2D ψ) (x, t) =
      iteratedDeriv k (wronskian1D fun i y ↦ ψ i (y, t)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (fun y ↦ ∂ₓ^[k] (wronskian2D ψ) (y, t)) =
        iteratedDeriv k (wronskian1D fun i y ↦ ψ i (y, t)) := funext fun y ↦ ih y
    rw [partialX_def, hfun, ← iteratedDeriv_succ]

/-- First spatial partial derivative of the 2D Wronskian (`1 ≤ n`):
`∂ₓ |0, ..., n - 1| = |\widehat{n-2}, n|`. -/
theorem partialX_wronskian2D {n : ℕ} (hn : 1 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    ∂ₓ (wronskian2D ψ) p = colDet2D (hatCols ![n]) ψ p :=
  deriv_wronskian1D hn (fun i ↦ contDiff_slice_fst (hψ i) p.2) p.1

/-- Second spatial partial derivative of the 2D Wronskian (`2 ≤ n`):
`∂ₓ² |0, ..., n - 1| = |\widehat{n-3}, n - 1, n| + |\widehat{n-2}, n + 1|`. -/
theorem partialX_two_wronskian2D {n : ℕ} (hn : 2 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    ∂ₓ^[2] (wronskian2D ψ) p =
      colDet2D (hatCols ![n - 1, n]) ψ p + colDet2D (hatCols ![n + 1]) ψ p := by
  rw [partialX_iterate_wronskian2D 2]
  exact iteratedDeriv_two_wronskian1D hn (fun i ↦ contDiff_slice_fst (hψ i) p.2) p.1

/-- Third spatial partial derivative of the 2D Wronskian (`3 ≤ n`):
`∂ₓ³ |0, ..., n - 1| =`
`|\widehat{n-4}, n - 2, n - 1, n| + 2|\widehat{n-3}, n - 1, n + 1| + |\widehat{n-2}, n + 2|`. -/
theorem partialX_three_wronskian2D {n : ℕ} (hn : 3 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    ∂ₓ^[3] (wronskian2D ψ) p =
      colDet2D (hatCols ![n - 2, n - 1, n]) ψ p +
        2 * colDet2D (hatCols ![n - 1, n + 1]) ψ p +
        colDet2D (hatCols ![n + 2]) ψ p := by
  rw [partialX_iterate_wronskian2D 3]
  exact iteratedDeriv_three_wronskian1D hn (fun i ↦ contDiff_slice_fst (hψ i) p.2) p.1

/-- Fourth spatial partial derivative of the 2D Wronskian (`5 ≤ n`):
`∂ₓ⁴ |0, ..., n - 1| = |\widehat{n-5}, n - 3, n - 2, n - 1, n| +`
`3|\widehat{n-4}, n - 2, n - 1, n + 1| + 2|\widehat{n-3}, n, n + 1| +`
`3|\widehat{n-3}, n - 1, n + 2| + |\widehat{n-2}, n + 3|`. -/
theorem partialX_four_wronskian2D {n : ℕ} (hn : 5 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    ∂ₓ^[4] (wronskian2D ψ) p =
      colDet2D (hatCols ![n - 3, n - 2, n - 1, n]) ψ p +
        3 * colDet2D (hatCols ![n - 2, n - 1, n + 1]) ψ p +
        2 * colDet2D (hatCols ![n, n + 1]) ψ p +
        3 * colDet2D (hatCols ![n - 1, n + 2]) ψ p +
        colDet2D (hatCols ![n + 3]) ψ p := by
  rw [partialX_iterate_wronskian2D 4]
  exact iteratedDeriv_four_wronskian1D hn (fun i ↦ contDiff_slice_fst (hψ i) p.2) p.1

/-- First temporal partial derivative of the 2D Wronskian (`2 ≤ n`) under `∂ₜ ψ_i = -∂ₓ² ψ_i`:
`∂ₜ |0, ..., n - 1| = |\widehat{n-3}, n - 1, n| - |\widehat{n-2}, n + 1|`. -/
theorem partialT_wronskian2D {n : ℕ} (hn : 2 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q)) (p : ℝ × ℝ) :
    ∂ₜ (wronskian2D ψ) p =
      colDet2D (hatCols ![n - 1, n]) ψ p - colDet2D (hatCols ![n + 1]) ψ p := by
  have hfun : wronskian2D ψ = colDet2D (hatCols ![] (Nat.zero_le n)) ψ := by
    ext q; rw [wronskian2D_def, colDet2D_def, finVal_eq_hatCols_empty, colDet2D_def]
  rw [hfun, partialT_colDet2D_hatCols_of_neg_xx ![] (Nat.zero_le n) hψ hpde p,
    dite_eq_left (by omega : 0 + 2 ≤ n), dite_eq_left (by omega : 0 + 1 ≤ n),
    Fin.sum_univ_zero, add_zero]
  have e1 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Fin.cons (n - 0 - 1) (Fin.cons (n - 0) (![] : Fin 0 → ℕ)) = ![n - 1, n]) ψ p
  have e2 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i; simp :
      Fin.cons (n - 0 + 1) (![] : Fin 0 → ℕ) = ![n + 1]) ψ p
  rw [e1, e2]; ring

private lemma partialT_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₜ (fun q ↦ f q - g q) p = ∂ₜ f p - ∂ₜ g p := by
  rw [partialT_def, partialT_def, partialT_def]
  exact deriv_sub ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2)
    ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2)

/-- Second temporal partial derivative of the 2D Wronskian (`4 ≤ n`) under `∂ₜ ψ_i = -∂ₓ² ψ_i`:
`∂ₜ² |0, ..., n - 1| = |\widehat{n-5}, n - 3, n - 2, n - 1, n| -`
`|\widehat{n-4}, n - 2, n - 1, n + 1| + 2|\widehat{n-3}, n, n + 1| -`
`|\widehat{n-3}, n - 1, n + 2| + |\widehat{n-2}, n + 3|`. -/
theorem partialT_two_wronskian2D {n : ℕ} (hn : 4 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q)) (p : ℝ × ℝ) :
    ∂ₜ^[2] (wronskian2D ψ) p =
      colDet2D (hatCols ![n - 3, n - 2, n - 1, n]) ψ p -
        colDet2D (hatCols ![n - 2, n - 1, n + 1]) ψ p +
        2 * colDet2D (hatCols ![n, n + 1]) ψ p -
        colDet2D (hatCols ![n - 1, n + 2]) ψ p +
        colDet2D (hatCols ![n + 3]) ψ p := by
  have hfun : ∂ₜ (wronskian2D ψ) = fun q ↦
      colDet2D (hatCols ![n - 1, n]) ψ q - colDet2D (hatCols ![n + 1]) ψ q := by
    ext q; exact partialT_wronskian2D (by omega) hψ hpde q
  rw [Function.iterate_succ_apply', Function.iterate_one, hfun,
    partialT_sub (contDiff_colDet2D _ hψ) (contDiff_colDet2D _ hψ) p,
    partialT_colDet2D_hatCols_of_neg_xx ![n - 1, n] (by omega) hψ hpde p,
    partialT_colDet2D_hatCols_of_neg_xx ![n + 1] (by omega) hψ hpde p,
    dite_eq_left (by omega : 2 + 2 ≤ n), dite_eq_left (by omega : 2 + 1 ≤ n),
    dite_eq_left (by omega : 1 + 2 ≤ n), dite_eq_left (by omega : 1 + 1 ≤ n),
    Fin.sum_univ_two, Fin.sum_univ_one]
  have s1 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp; omega :
      Fin.cons (n - 2 - 1) (Fin.cons (n - 2) ![n - 1, n]) = ![n - 3, n - 2, n - 1, n]) ψ p
  have s2 : colDet2D (hatCols (Fin.cons (n - 2 + 1) ![n - 1, n]) (by omega)) ψ p = 0 :=
    colDet_hatCols_eq_zero_of_tail_eq _ _ (by decide : (0 : Fin 3) ≠ 1) (by simp; omega)
      (fun i x ↦ ψ i (x, p.2)) p.1
  have s3 : colDet2D (hatCols (Function.update ![n - 1, n] 0 (![n - 1, n] 0 + 2)) (by omega))
      ψ p = -colDet2D (hatCols ![n, n + 1]) ψ p := by
    have h1 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
      (by ext i; fin_cases i <;> simp; omega :
        Function.update (![n - 1, n] : Fin 2 → ℕ) 0 (![n - 1, n] 0 + 2) = ![n + 1, n]) ψ p
    rw [h1, hatCols_pair_swap_2D (by omega) (n + 1) n ψ p]
  have s4 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp :
      Function.update (![n - 1, n] : Fin 2 → ℕ) 1 (![n - 1, n] 1 + 2) = ![n - 1, n + 2]) ψ p
  have s5 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp; omega :
      Fin.cons (n - 1 - 1) (Fin.cons (n - 1) ![n + 1]) = ![n - 2, n - 1, n + 1]) ψ p
  have s6 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i <;> simp; omega :
      Fin.cons (n - 1 + 1) ![n + 1] = ![n, n + 1]) ψ p
  have s7 := colDet2D_hatCols_congr (h₁ := by omega) (h₂ := by omega)
    (by ext i; fin_cases i; simp :
      Function.update (![n + 1] : Fin 1 → ℕ) 0 (![n + 1] 0 + 2) = ![n + 3]) ψ p
  rw [s1, s2, s3, s4, s5, s6, s7]; ring

/-- Third-order linear ODE identity for 1D Wronskians (`4 ≤ n`):
if `φ_i''' = (3 / 4) φ_i'` for all `i`, then
`|\widehat{n-4}, n - 2, n - 1, n| - |\widehat{n-3}, n - 1, n + 1| +`
`|\widehat{n-2}, n + 2| - (3 / 4) |\widehat{n-2}, n| = 0`. -/
theorem wronskian1D_third_order_rel {n : ℕ} (hn : 4 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hode : ∀ i x, iteratedDeriv 3 (φ i) x = (3 / 4 : ℝ) * deriv (φ i) x) (x : ℝ) :
    colDet (hatCols ![n - 2, n - 1, n]) φ x -
      colDet (hatCols ![n - 1, n + 1]) φ x +
      colDet (hatCols ![n + 2]) φ x -
      (3 / 4 : ℝ) * colDet (hatCols ![n]) φ x = 0 := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ Matrix.of fun i j ↦ iteratedDeriv j.val (φ i) y
  have hsum := Matrix.sum_det_updateRow_iteratedDeriv_eq_updateCol A 3 x
  have hcol_side :
      (∑ k : Fin n, ((A x).updateCol k fun i ↦ iteratedDeriv 3 (fun y ↦ A y i k) x).det) =
        colDet (hatCols ![n - 2, n - 1, n]) φ x -
          colDet (hatCols ![n - 1, n + 1]) φ x +
          colDet (hatCols ![n + 2]) φ x := by
    let f : Fin n → ℝ := fun k ↦
      colDet (Function.update (Fin.val : Fin n → ℕ) k (k.val + 3)) φ x
    have hf_eq : ∀ k : Fin n,
        ((A x).updateCol k fun i ↦ iteratedDeriv 3 (fun y ↦ A y i k) x).det = f k := by
      intro k; dsimp [f]; rw [colDet_def]; congr 1; ext i j
      by_cases hjk : j = k
      · subst hjk; simp only [Matrix.updateCol_self, Matrix.of_apply, Function.update_self]
        change iteratedDeriv 3 (iteratedDeriv j.val (φ i)) x = iteratedDeriv (j.val + 3) (φ i) x
        simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm 3 j.val]
      · simp [A, hjk]
    simp_rw [hf_eq]
    have hzero : ∀ k : Fin n, k.val + 3 < n → f k = 0 := by
      intro k hk; let k' : Fin n := ⟨k.val + 3, hk⟩
      have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
      refine colDet_eq_zero_of_eq hne ?_ φ x; simp [k', Function.update_of_ne hne.symm]
    let k₃ : Fin n := ⟨n - 3, by omega⟩; let k₂ : Fin n := ⟨n - 2, by omega⟩
    let k₁ : Fin n := ⟨n - 1, by omega⟩
    have hne32 : k₃ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₃, k₂] at this; omega
    have hne21 : k₂ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₂, k₁] at this; omega
    have hne31 : k₃ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₃, k₁] at this; omega
    have hk₃ : f k₃ = colDet (hatCols ![n - 2, n - 1, n]) φ x := by
      dsimp [f]
      rw [← neg_neg (colDet (Function.update (Fin.val : Fin n → ℕ) k₃ (k₃.val + 3)) φ x),
        ← colDet_swap _ hne32, ← colDet_swap _ hne21]
      congr 1; ext j; simp only [Function.comp_apply, hatCols_apply]
      by_cases hj3 : j = k₃
      · rw [hj3, Equiv.swap_apply_of_ne_of_ne hne32 hne31, Equiv.swap_apply_left,
          Function.update_of_ne hne32.symm, dite_eq_right (by dsimp [k₃]; omega)]
        have hi : (⟨k₃.val - (n - 3), by omega⟩ : Fin 3) = 0 := Fin.ext (by simp [k₃])
        rw [hi]; simp [k₂]
      · by_cases hj2 : j = k₂
        · rw [hj2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne31.symm hne21.symm,
            Function.update_of_ne hne31.symm, dite_eq_right (by dsimp [k₂]; omega)]
          have hi : (⟨k₂.val - (n - 3), by omega⟩ : Fin 3) = 1 := Fin.ext (by simp [k₂]; omega)
          rw [hi]; simp [k₁]
        · by_cases hj1 : j = k₁
          · rw [hj1, Equiv.swap_apply_right, Equiv.swap_apply_right, Function.update_self,
              dite_eq_right (by dsimp [k₁]; omega)]
            have hi : (⟨k₁.val - (n - 3), by omega⟩ : Fin 3) = 2 := Fin.ext (by simp [k₁]; omega)
            rw [hi]; simp [k₃]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hj2 hj1, Equiv.swap_apply_of_ne_of_ne hj3 hj2,
              Function.update_of_ne hj3, dite_eq_left (by
                have : j.val ≠ n - 1 := fun h ↦ hj1 (Fin.ext h)
                have : j.val ≠ n - 2 := fun h ↦ hj2 (Fin.ext h)
                have : j.val ≠ n - 3 := fun h ↦ hj3 (Fin.ext h); omega)]
    have hk₂ : f k₂ = -colDet (hatCols ![n - 1, n + 1]) φ x := by
      have hcols : hatCols ![n - 1, n + 1] =
          Function.update (Fin.val : Fin n → ℕ) k₂ (k₂.val + 3) ∘ Equiv.swap k₂ k₁ := by
        ext j; simp only [Function.comp_apply, hatCols_apply]
        by_cases hj2 : j = k₂
        · rw [hj2, Equiv.swap_apply_left, Function.update_of_ne hne21.symm,
            dite_eq_right (by dsimp [k₂]; omega)]
          have hi : (⟨k₂.val - (n - 2), by omega⟩ : Fin 2) = 0 := Fin.ext (by simp [k₂])
          rw [hi]; simp [k₁]
        · by_cases hj1 : j = k₁
          · rw [hj1, Equiv.swap_apply_right, Function.update_self,
              dite_eq_right (by dsimp [k₁]; omega)]
            have hi : (⟨k₁.val - (n - 2), by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [k₁]; omega)
            rw [hi]; simp [k₂]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hj2 hj1, Function.update_of_ne hj2, dite_eq_left (by
              have : j.val ≠ n - 1 := fun h ↦ hj1 (Fin.ext h)
              have : j.val ≠ n - 2 := fun h ↦ hj2 (Fin.ext h); omega)]
      rw [hcols, colDet_swap _ hne21, neg_neg]
    have hk₁ : f k₁ = colDet (hatCols ![n + 2]) φ x := by
      have h1 := colDet_hatCols_congr (h₁ := by omega) (h₂ := by omega)
        (by ext i; fin_cases i; simp :
          (Fin.cons (n + 2) (![] : Fin 0 → ℕ) : Fin 1 → ℕ) = ![n + 2]) φ x
      rw [← h1, hatCols_cons_eq_update (n + 2) ![] (Nat.zero_le n) (by omega),
        ← finVal_eq_hatCols_empty]
      dsimp [f]; have hv_eq : k₁.val + 3 = n + 2 := by dsimp [k₁]; omega
      rw [hv_eq]
    have hsub : ∑ k : Fin n, f k = ∑ k ∈ ({k₃, k₂, k₁} : Finset (Fin n)), f k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have : k.val ≠ n - 3 := fun h ↦ hk.1 (Fin.ext h)
      have : k.val ≠ n - 2 := fun h ↦ hk.2.1 (Fin.ext h)
      have : k.val ≠ n - 1 := fun h ↦ hk.2.2 (Fin.ext h); exact hzero k (by omega)
    have hmem32 : k₃ ∉ ({k₂, k₁} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne32, hne31⟩
    rw [hsub, Finset.sum_insert hmem32, Finset.sum_insert (Finset.notMem_singleton.mpr hne21),
      Finset.sum_singleton, hk₃, hk₂, hk₁]; ring
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (3 / 4 : ℝ) * iteratedDeriv (j.val + 1) (φ i) x
  have hrow_side :
      (∑ k : Fin n, ((A x).updateRow k fun j ↦ iteratedDeriv 3 (fun y ↦ A y k j) x).det) =
        (3 / 4 : ℝ) * colDet (hatCols ![n]) φ x := by
    have hB_eq : ∀ k : Fin n, (fun j ↦ iteratedDeriv 3 (fun y ↦ A y k j) x) = B k := by
      intro k; ext j; change iteratedDeriv 3 (iteratedDeriv j.val (φ k)) x = B k j
      have h3 : iteratedDeriv 3 (iteratedDeriv j.val (φ k)) x =
          iteratedDeriv j.val (iteratedDeriv 3 (φ k)) x := by
        simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm 3 j.val]
      have h3_fun : iteratedDeriv 3 (φ k) = (3 / 4 : ℝ) • deriv (φ k) := by
        ext y; exact hode k y
      rw [h3, h3_fun, iteratedDeriv_const_smul_field, ← iteratedDeriv_succ']; rfl
    have hupd : ∑ k : Fin n, ((A x).updateRow k fun j ↦ iteratedDeriv 3 (fun y ↦ A y k j) x).det =
        ∑ k : Fin n, ((A x).updateRow k (B k)).det :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hB_eq k]
    rw [hupd, Matrix.sum_det_updateRow_eq_sum_det_updateCol]
    have hcolB : ∀ k : Fin n,
        ((A x).updateCol k fun i ↦ B i k).det =
          (3 / 4 : ℝ) * colDet (Function.update (Fin.val : Fin n → ℕ) k (k.val + 1)) φ x := by
      intro k
      have hsmul : (fun i ↦ B i k) =
          (3 / 4 : ℝ) • fun i ↦ iteratedDeriv (k.val + 1) (φ i) x := rfl
      rw [hsmul, Matrix.det_updateCol_smul, colDet_def]; congr 2; ext i j; dsimp [A]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hcolB, ← Finset.mul_sum, ← deriv_colDet Fin.val hφ x]
    change (3 / 4 : ℝ) * deriv (wronskian1D φ) x = _
    rw [deriv_wronskian1D (by omega) hφ x]
  rw [← hcol_side, ← hsum, hrow_side, sub_self]

/-- Fourth-order linear ODE identity for 1D Wronskians (`5 ≤ n`):
differentiating `wronskian1D_third_order_rel` gives
`|\widehat{n-5}, n - 3, n - 2, n - 1, n| - |\widehat{n-3}, n, n + 1| +`
`|\widehat{n-2}, n + 3| - (3 / 4) |\widehat{n-3}, n - 1, n| -`
`(3 / 4) |\widehat{n-2}, n + 1| = 0`. -/
theorem wronskian1D_fourth_order_rel {n : ℕ} (hn : 5 ≤ n) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hode : ∀ i x, iteratedDeriv 3 (φ i) x = (3 / 4 : ℝ) * deriv (φ i) x) (x : ℝ) :
    colDet (hatCols ![n - 3, n - 2, n - 1, n]) φ x -
      colDet (hatCols ![n, n + 1]) φ x +
      colDet (hatCols ![n + 3]) φ x -
      (3 / 4 : ℝ) * colDet (hatCols ![n - 1, n]) φ x -
      (3 / 4 : ℝ) * colDet (hatCols ![n + 1]) φ x = 0 := by
  let F : ℝ → ℝ :=
    ((colDet (hatCols ![n - 2, n - 1, n]) φ - colDet (hatCols ![n - 1, n + 1]) φ) +
      colDet (hatCols ![n + 2]) φ) - (3 / 4 : ℝ) • colDet (hatCols ![n]) φ
  have hF0 : F = 0 := by
    ext y
    simpa [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      wronskian1D_third_order_rel (by omega) hφ hode y
  have hdF : deriv F x = 0 := by rw [hF0]; simp
  have d1 := (contDiff_colDet (hatCols ![n - 2, n - 1, n] (by omega)) hφ).differentiable (by simp) x
  have d2 := (contDiff_colDet (hatCols ![n - 1, n + 1] (by omega)) hφ).differentiable (by simp) x
  have d3 := (contDiff_colDet (hatCols ![n + 2] (by omega)) hφ).differentiable (by simp) x
  have d4 := (contDiff_colDet (hatCols ![n] (by omega)) hφ).differentiable (by simp) x
  have hd_eq : deriv F x =
      deriv (colDet (hatCols ![n - 2, n - 1, n]) φ) x -
        deriv (colDet (hatCols ![n - 1, n + 1]) φ) x +
        deriv (colDet (hatCols ![n + 2]) φ) x -
        (3 / 4 : ℝ) * deriv (colDet (hatCols ![n]) φ) x := by
    dsimp [F]
    rw [deriv_sub ((d1.sub d2).add d3) (d4.const_smul (3 / 4)),
      deriv_add (d1.sub d2) d3, deriv_sub d1 d2, deriv_const_smul (3 / 4) d4, smul_eq_mul]
  have hd4 : deriv (colDet (hatCols ![n] (by omega)) φ) x =
      colDet (hatCols ![n - 1, n]) φ x + colDet (hatCols ![n + 1]) φ x := by
    have hfun : colDet (hatCols ![n] (by omega)) φ = deriv (wronskian1D φ) := by
      ext y; exact (deriv_wronskian1D (by omega) hφ y).symm
    rw [hfun]
    have h2 : deriv (deriv (wronskian1D φ)) x = iteratedDeriv 2 (wronskian1D φ) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]; exact iteratedDeriv_two_wronskian1D (by omega) hφ x
  rw [hd_eq, deriv_hatCols_three (by omega) hφ x, deriv_hatCols_two (by omega) hφ x,
    deriv_hatCols_one_add2 (by omega) hφ x, hd4] at hdF
  linarith

/-- Third-order linear ODE identity for 2D Wronskians (`4 ≤ n`):
if `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i` for all `i`, then
`|\widehat{n-4}, n - 2, n - 1, n| - |\widehat{n-3}, n - 1, n + 1| +`
`|\widehat{n-2}, n + 2| - (3 / 4) |\widehat{n-2}, n| = 0`. -/
theorem wronskian2D_third_order_rel {n : ℕ} (hn : 4 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hode : ∀ i q, ∂ₓ^[3] (ψ i) q = (3 / 4 : ℝ) * ∂ₓ (ψ i) q) (p : ℝ × ℝ) :
    colDet2D (hatCols ![n - 2, n - 1, n]) ψ p -
      colDet2D (hatCols ![n - 1, n + 1]) ψ p +
      colDet2D (hatCols ![n + 2]) ψ p -
      (3 / 4 : ℝ) * colDet2D (hatCols ![n]) ψ p = 0 := by
  refine wronskian1D_third_order_rel hn (fun i ↦ contDiff_slice_fst (hψ i) p.2) ?_ p.1
  intro i x; have h := hode i (x, p.2)
  rwa [partialX_iterate_eq_iteratedDeriv 3 x p.2, partialX_def] at h

/-- Fourth-order linear ODE identity for 2D Wronskians (`5 ≤ n`):
if `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i` for all `i`, then
`|\widehat{n-5}, n - 3, n - 2, n - 1, n| - |\widehat{n-3}, n, n + 1| +`
`|\widehat{n-2}, n + 3| - (3 / 4) |\widehat{n-3}, n - 1, n| -`
`(3 / 4) |\widehat{n-2}, n + 1| = 0`. -/
theorem wronskian2D_fourth_order_rel {n : ℕ} (hn : 5 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hode : ∀ i q, ∂ₓ^[3] (ψ i) q = (3 / 4 : ℝ) * ∂ₓ (ψ i) q) (p : ℝ × ℝ) :
    colDet2D (hatCols ![n - 3, n - 2, n - 1, n]) ψ p -
      colDet2D (hatCols ![n, n + 1]) ψ p +
      colDet2D (hatCols ![n + 3]) ψ p -
      (3 / 4 : ℝ) * colDet2D (hatCols ![n - 1, n]) ψ p -
      (3 / 4 : ℝ) * colDet2D (hatCols ![n + 1]) ψ p = 0 := by
  refine wronskian1D_fourth_order_rel hn (fun i ↦ contDiff_slice_fst (hψ i) p.2) ?_ p.1
  intro i x; have h := hode i (x, p.2)
  rwa [partialX_iterate_eq_iteratedDeriv 3 x p.2, partialX_def] at h

end IntegrablePDE
