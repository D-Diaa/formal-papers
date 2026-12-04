module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.RectangularDFT
public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta

import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
import Mathlib.Analysis.Calculus.Taylor

/-!
# Periodic Finite-Difference Stencils, Modified Wavenumbers, and Von Neumann Stability

This module develops the domain-agnostic theory of finitely supported finite-difference derivative
stencils on $\mathbb{R}$, periodic cyclic grids $\mathbb{Z}/N\mathbb{Z}$, and two-dimensional
periodic grids $\mathbb{Z}/N_x\mathbb{Z} \times \mathbb{Z}/N_y\mathbb{Z}$:

1. **1D finite-difference stencils, modified wavenumber, and Taylor order accuracy**:
   `contStencilDeriv`, `contStencilDerivReal`, `stencilSymbol`, `modifiedWavenumber`, the exact
   plane-wave differentiation identity, the moment-condition predicate `IsStencilDerivativeOrder`,
   exact differentiation of polynomials of degree $\le p$, quantitative $\mathcal{O}(|h|^p)$ Taylor
   truncation error bounds (`abs_contStencilDerivReal_sub_deriv_le_of_contDiffOn`,
   `abs_contStencilDerivReal_sub_deriv_le`), and asymptotic `IsBigO` consistency
   (`contStencilDerivReal_sub_deriv_isBigO`).
2. **Periodic 1D stencil operators, DFT diagonalization, explicit RK multipliers, and Von Neumann
   $\ell^2$ stability**:
   `periodicStencilOp`, its exact diagonalization under `ZMod.dft` (`dft_periodicStencilOp`),
   `explicitStepLinearMap` and exact spectral amplification polynomials for explicit
   `ButcherTableau` time integrators (`dft_explicitStep_diagonal`,
   `dft_explicitStep_linearAutonomousOrder`), and the Plancherel--Von Neumann $\ell^2$-stability
   equivalence on `EuclideanSpace ℂ (ZMod N)` (`norm_diagonalOp_le_iff`,
   `norm_iterate_diagonalOp_le`, `exists_norm_iterate_unbounded_of_one_lt`).
3. **2D periodic tensor stencil operators and `ZMod.dft2D` diagonalization**:
   `periodicStencilOp2DX`, `periodicStencilOp2DY`, their commutation and exact 2D DFT
   diagonalization (`dft2D_periodicStencilOp2DX`, `dft2D_periodicStencilOp2DY`), and the 2D
   Plancherel--Von Neumann $\ell^2$-stability equivalence on
   `EuclideanSpace ℂ (ZMod Nx × ZMod Ny)` (`norm_diagonalOp2D_le_iff`,
   `norm_iterate_diagonalOp2D_le`, `exists_norm_iterate_unbounded2D_of_one_lt`).
4. **Nontrivial positive and negative witnesses**:
   order-2 accuracy and imaginary symbol of `centeredTwoPointStencil`, strict order-1 vs.\ order-2
   separation for `backwardTwoPointStencil`, and concrete $\mathbb{Z}/4\mathbb{Z}$ stability and
   instability witnesses for explicit Euler time-stepping.

## Main declarations

* `NumericalAnalysis.contStencilDeriv`, `NumericalAnalysis.contStencilDerivReal`,
  `NumericalAnalysis.stencilSymbol`, `NumericalAnalysis.modifiedWavenumber`,
  `NumericalAnalysis.contStencilDeriv_exp`.
* `NumericalAnalysis.IsStencilDerivativeOrder`, `NumericalAnalysis.IsStencilDerivativeOrder.mono`,
  `NumericalAnalysis.contStencilDerivReal_polynomial`,
  `NumericalAnalysis.abs_contStencilDerivReal_sub_deriv_le_of_contDiffOn`,
  `NumericalAnalysis.abs_contStencilDerivReal_sub_deriv_le`,
  `NumericalAnalysis.contStencilDerivReal_sub_deriv_isBigO`.
* `NumericalAnalysis.periodicStencilOp`, `NumericalAnalysis.dft_periodicStencilOp`,
  `NumericalAnalysis.explicitStepLinearMap`, `NumericalAnalysis.dft_explicitStep_diagonal`,
  `NumericalAnalysis.dft_explicitStep_linearAutonomousOrder`.
* `NumericalAnalysis.norm_diagonalOp_le_iff`, `NumericalAnalysis.norm_iterate_diagonalOp_le`,
  `NumericalAnalysis.exists_norm_iterate_unbounded_of_one_lt`.
* `NumericalAnalysis.periodicStencilOp2DX`, `NumericalAnalysis.periodicStencilOp2DY`,
  `NumericalAnalysis.periodicStencilOp2DX_comm_periodicStencilOp2DY`,
  `NumericalAnalysis.dft2D_periodicStencilOp2DX`, `NumericalAnalysis.dft2D_periodicStencilOp2DY`,
  `NumericalAnalysis.norm_diagonalOp2D_le_iff`, `NumericalAnalysis.norm_iterate_diagonalOp2D_le`,
  `NumericalAnalysis.exists_norm_iterate_unbounded2D_of_one_lt`.
* `NumericalAnalysis.centeredTwoPointStencil`, `NumericalAnalysis.backwardTwoPointStencil`,
  `NumericalAnalysis.isStencilDerivativeOrder_centeredTwoPointStencil`,
  `NumericalAnalysis.not_isStencilDerivativeOrder_centeredTwoPointStencil_three`,
  `NumericalAnalysis.stencilSymbol_centeredTwoPointStencil`,
  `NumericalAnalysis.isStencilDerivativeOrder_backwardTwoPointStencil_one`,
  `NumericalAnalysis.not_isStencilDerivativeOrder_backwardTwoPointStencil_two`,
  `NumericalAnalysis.euler_backwardTwoPoint_zmod4_stable`,
  `NumericalAnalysis.euler_backwardTwoPoint_zmod4_unstable`,
  `NumericalAnalysis.euler_centeredTwoPoint_zmod4_unstable`.
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. 1D Finite-Difference Stencils, Modified Wavenumber, and Taylor Order Accuracy -/

section Stencil1D

/-- Complex-valued continuous first-derivative finite-difference stencil operator at step `h`:
`h⁻¹ * ∑ j, w j * u (x + j * h)`. -/
noncomputable def contStencilDeriv (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (h : ℂ)⁻¹ * w.sum fun j c ↦ (c : ℂ) * u (x + (j : ℝ) * h)

theorem contStencilDeriv_def (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℂ) :
    contStencilDeriv w h u =
      fun x ↦ (h : ℂ)⁻¹ * w.sum fun j c ↦ (c : ℂ) * u (x + (j : ℝ) * h) := rfl

@[simp, grind =]
theorem contStencilDeriv_apply (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv w h u x = (h : ℂ)⁻¹ * w.sum fun j c ↦ (c : ℂ) * u (x + (j : ℝ) * h) := rfl

@[simp] theorem contStencilDeriv_zero_stencil (h : ℝ) (u : ℝ → ℂ) :
    contStencilDeriv 0 h u = 0 := by ext x; simp

@[simp] theorem contStencilDeriv_zero_fun (w : ℤ →₀ ℝ) (h : ℝ) :
    contStencilDeriv w h 0 = 0 := by ext x; simp

@[simp] theorem contStencilDeriv_zero_step (w : ℤ →₀ ℝ) (u : ℝ → ℂ) :
    contStencilDeriv w 0 u = 0 := by ext x; simp

theorem contStencilDeriv_add_stencil (w₁ w₂ : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv (w₁ + w₂) h u x =
      contStencilDeriv w₁ h u x + contStencilDeriv w₂ h u x := by
  simp only [contStencilDeriv_apply]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring), mul_add]

theorem contStencilDeriv_smul_stencil (a : ℝ) (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv (a • w) h u x = (a : ℂ) * contStencilDeriv w h u x := by
  simp only [contStencilDeriv_apply]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp_rw [Finsupp.sum, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem contStencilDeriv_add (w : ℤ →₀ ℝ) (h : ℝ) (u v : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv w h (u + v) x = contStencilDeriv w h u x + contStencilDeriv w h v x := by
  simp only [contStencilDeriv_apply, Pi.add_apply, mul_add, Finsupp.sum_add]

theorem contStencilDeriv_sub (w : ℤ →₀ ℝ) (h : ℝ) (u v : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv w h (u - v) x = contStencilDeriv w h u x - contStencilDeriv w h v x := by
  simp only [contStencilDeriv_apply, Pi.sub_apply, mul_sub, Finsupp.sum_sub]

theorem contStencilDeriv_smul (w : ℤ →₀ ℝ) (h : ℝ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv w h (c • u) x = c * contStencilDeriv w h u x := by
  simp only [contStencilDeriv_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring

theorem contStencilDeriv_single (j : ℤ) (c h : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    contStencilDeriv (Finsupp.single j c) h u x =
      (h : ℂ)⁻¹ * ((c : ℂ) * u (x + (j : ℝ) * h)) := by simp [Finsupp.sum_single_index]

/-- Real-valued continuous first-derivative finite-difference stencil operator at step `h`:
`h⁻¹ * ∑ j, w j * u (x + j * h)`. -/
noncomputable def contStencilDerivReal (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * w.sum fun j c ↦ c * u (x + (j : ℝ) * h)

theorem contStencilDerivReal_def (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℝ) :
    contStencilDerivReal w h u =
      fun x ↦ h⁻¹ * w.sum fun j c ↦ c * u (x + (j : ℝ) * h) := rfl

@[simp, grind =]
theorem contStencilDerivReal_apply (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal w h u x = h⁻¹ * w.sum fun j c ↦ c * u (x + (j : ℝ) * h) := rfl

@[simp] theorem contStencilDerivReal_zero_stencil (h : ℝ) (u : ℝ → ℝ) :
    contStencilDerivReal 0 h u = 0 := by ext x; simp

@[simp] theorem contStencilDerivReal_zero_fun (w : ℤ →₀ ℝ) (h : ℝ) :
    contStencilDerivReal w h 0 = 0 := by ext x; simp

@[simp] theorem contStencilDerivReal_zero_step (w : ℤ →₀ ℝ) (u : ℝ → ℝ) :
    contStencilDerivReal w 0 u = 0 := by ext x; simp

theorem contStencilDerivReal_add_stencil (w₁ w₂ : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal (w₁ + w₂) h u x =
      contStencilDerivReal w₁ h u x + contStencilDerivReal w₂ h u x := by
  simp only [contStencilDerivReal_apply]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), mul_add]

theorem contStencilDerivReal_smul_stencil (a : ℝ) (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal (a • w) h u x = a * contStencilDerivReal w h u x := by
  simp only [contStencilDerivReal_apply]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp_rw [Finsupp.sum, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem contStencilDerivReal_add (w : ℤ →₀ ℝ) (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal w h (u + v) x =
      contStencilDerivReal w h u x + contStencilDerivReal w h v x := by
  simp only [contStencilDerivReal_apply, Pi.add_apply, mul_add, Finsupp.sum_add]

theorem contStencilDerivReal_sub (w : ℤ →₀ ℝ) (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal w h (u - v) x =
      contStencilDerivReal w h u x - contStencilDerivReal w h v x := by
  simp only [contStencilDerivReal_apply, Pi.sub_apply, mul_sub, Finsupp.sum_sub]

theorem contStencilDerivReal_smul (w : ℤ →₀ ℝ) (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal w h (c • u) x = c * contStencilDerivReal w h u x := by
  simp only [contStencilDerivReal_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring

theorem contStencilDerivReal_single (j : ℤ) (c h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    contStencilDerivReal (Finsupp.single j c) h u x = h⁻¹ * (c * u (x + (j : ℝ) * h)) := by
  simp [Finsupp.sum_single_index]

theorem contStencilDeriv_ofReal (w : ℤ →₀ ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    contStencilDeriv w h (fun y ↦ (u y : ℂ)) x = (contStencilDerivReal w h u x : ℂ) := by
  simp only [contStencilDeriv_apply, contStencilDerivReal_apply, Finsupp.sum, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_sum]

/-- Fourier symbol of a finite-difference stencil `w : ℤ →₀ ℝ` at dimensionless wavenumber `θ`:
`∑ j, w j * exp (I * j * θ)`. -/
noncomputable def stencilSymbol (w : ℤ →₀ ℝ) (θ : ℝ) : ℂ :=
  w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ)

theorem stencilSymbol_def (w : ℤ →₀ ℝ) :
    stencilSymbol w =
      fun θ : ℝ ↦ w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) := rfl

@[simp, grind =]
theorem stencilSymbol_apply (w : ℤ →₀ ℝ) (θ : ℝ) :
    stencilSymbol w θ = w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) := rfl

@[simp] theorem stencilSymbol_zero : stencilSymbol 0 = 0 := by ext θ; simp

theorem stencilSymbol_add (w₁ w₂ : ℤ →₀ ℝ) (θ : ℝ) :
    stencilSymbol (w₁ + w₂) θ = stencilSymbol w₁ θ + stencilSymbol w₂ θ := by
  simp only [stencilSymbol_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem stencilSymbol_sub (w₁ w₂ : ℤ →₀ ℝ) (θ : ℝ) :
    stencilSymbol (w₁ - w₂) θ = stencilSymbol w₁ θ - stencilSymbol w₂ θ := by
  simp only [stencilSymbol_apply]
  exact Finsupp.sum_sub_index (fun _ _ _ ↦ by push_cast; ring)

theorem stencilSymbol_neg (w : ℤ →₀ ℝ) (θ : ℝ) :
    stencilSymbol (-w) θ = -stencilSymbol w θ := by
  rw [← zero_sub, stencilSymbol_sub, stencilSymbol_zero, Pi.zero_apply, zero_sub]

theorem stencilSymbol_smul (a : ℝ) (w : ℤ →₀ ℝ) (θ : ℝ) :
    stencilSymbol (a • w) θ = (a : ℂ) * stencilSymbol w θ := by
  simp only [stencilSymbol_apply]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

theorem stencilSymbol_single (j : ℤ) (c θ : ℝ) :
    stencilSymbol (Finsupp.single j c) θ =
      (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) := by simp [Finsupp.sum_single_index]

theorem stencilSymbol_eval_zero (w : ℤ →₀ ℝ) :
    stencilSymbol w 0 = (w.sum (fun _ c ↦ c) : ℂ) := by simp [stencilSymbol_apply, Finsupp.sum]

/-- Modified wavenumber `k*(w, k, h) = (-I / h) * stencilSymbol w (k * h)` of a stencil `w` at
wavenumber `k` and mesh spacing `h`. -/
noncomputable def modifiedWavenumber (w : ℤ →₀ ℝ) (k h : ℝ) : ℂ :=
  (-Complex.I / (h : ℂ)) * stencilSymbol w (k * h)

theorem modifiedWavenumber_def (w : ℤ →₀ ℝ) (k : ℝ) :
    modifiedWavenumber w k = fun h : ℝ ↦ (-Complex.I / (h : ℂ)) * stencilSymbol w (k * h) := rfl

@[simp, grind =]
theorem modifiedWavenumber_apply (w : ℤ →₀ ℝ) (k h : ℝ) :
    modifiedWavenumber w k h = (-Complex.I / (h : ℂ)) * stencilSymbol w (k * h) := rfl

@[simp] theorem modifiedWavenumber_zero (k : ℝ) : modifiedWavenumber 0 k = 0 := by ext h; simp

theorem modifiedWavenumber_zero_step (w : ℤ →₀ ℝ) (k : ℝ) : modifiedWavenumber w k 0 = 0 := by simp

theorem modifiedWavenumber_add (w₁ w₂ : ℤ →₀ ℝ) (k h : ℝ) :
    modifiedWavenumber (w₁ + w₂) k h = modifiedWavenumber w₁ k h + modifiedWavenumber w₂ k h := by
  simp only [modifiedWavenumber_apply, stencilSymbol_add, mul_add]

theorem modifiedWavenumber_sub (w₁ w₂ : ℤ →₀ ℝ) (k h : ℝ) :
    modifiedWavenumber (w₁ - w₂) k h = modifiedWavenumber w₁ k h - modifiedWavenumber w₂ k h := by
  simp only [modifiedWavenumber_apply, stencilSymbol_sub, mul_sub]

theorem modifiedWavenumber_neg (w : ℤ →₀ ℝ) (k h : ℝ) :
    modifiedWavenumber (-w) k h = -modifiedWavenumber w k h := by
  simp only [modifiedWavenumber_apply, stencilSymbol_neg, mul_neg]

theorem modifiedWavenumber_smul (a : ℝ) (w : ℤ →₀ ℝ) (k h : ℝ) :
    modifiedWavenumber (a • w) k h = (a : ℂ) * modifiedWavenumber w k h := by
  simp only [modifiedWavenumber_apply, stencilSymbol_smul]; ring

theorem modifiedWavenumber_single (j : ℤ) (c k h : ℝ) :
    modifiedWavenumber (Finsupp.single j c) k h =
      (-Complex.I / (h : ℂ)) * ((c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (k * h))) := by
  simp [Finsupp.sum_single_index]

/-- **Plane-wave action theorem**: for `h ≠ 0`, `contStencilDeriv w h` acts on the plane wave
`y ↦ exp (I * k * y)` as multiplication by `I * modifiedWavenumber w k h`. -/
theorem contStencilDeriv_exp (w : ℤ →₀ ℝ) (k : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    contStencilDeriv w h (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      Complex.I * modifiedWavenumber w k h * Complex.exp (Complex.I * k * x) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [contStencilDeriv_apply, modifiedWavenumber_apply, stencilSymbol_apply]
  have hsum : (w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * k * ↑(x + (j : ℝ) * h))) =
      (w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ↑(k * h))) *
        Complex.exp (Complex.I * k * x) := by
    simp only [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.I * (k : ℂ) * ↑(x + (j : ℝ) * h) =
        Complex.I * (j : ℂ) * ↑(k * h) + Complex.I * (k : ℂ) * (x : ℂ) := by push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  have hI : Complex.I * (-Complex.I / (h : ℂ)) = (h : ℂ)⁻¹ := by
    field_simp; rw [Complex.I_sq]; norm_num
  rw [hsum]
  calc (h : ℂ)⁻¹ *
      ((w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ↑(k * h))) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      = Complex.I * ((-Complex.I / (h : ℂ)) *
          (w.sum fun j c ↦ (c : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ↑(k * h)))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rw [← hI]; ring

/-- Moment-condition predicate asserting that a finite-difference stencil `w : ℤ →₀ ℝ`
approximates the first derivative to order `p`:
`∑ w_j = 0`, `∑ w_j j = 1`, and `∑ w_j j^m = 0` for `2 ≤ m ≤ p`. -/
def IsStencilDerivativeOrder (w : ℤ →₀ ℝ) (p : ℕ) : Prop :=
  w.sum (fun _ c ↦ c) = 0 ∧ w.sum (fun j c ↦ c * (j : ℝ)) = 1 ∧
    ∀ m ∈ Finset.Icc 2 p, w.sum (fun j c ↦ c * (j : ℝ) ^ m) = 0

theorem isStencilDerivativeOrder_def (w : ℤ →₀ ℝ) (p : ℕ) :
    IsStencilDerivativeOrder w p =
      (w.sum (fun _ c ↦ c) = 0 ∧ w.sum (fun j c ↦ c * (j : ℝ)) = 1 ∧
        ∀ m ∈ Finset.Icc 2 p, w.sum (fun j c ↦ c * (j : ℝ) ^ m) = 0) := rfl

@[simp, grind =]
theorem isStencilDerivativeOrder_iff (w : ℤ →₀ ℝ) (p : ℕ) :
    IsStencilDerivativeOrder w p ↔
      w.sum (fun _ c ↦ c) = 0 ∧ w.sum (fun j c ↦ c * (j : ℝ)) = 1 ∧
        ∀ m ∈ Finset.Icc 2 p, w.sum (fun j c ↦ c * (j : ℝ) ^ m) = 0 := Iff.rfl

/-- Order of accuracy is downward-monotone in `p`. -/
theorem IsStencilDerivativeOrder.mono {w : ℤ →₀ ℝ} {p q : ℕ}
    (hw : IsStencilDerivativeOrder w p) (hqp : q ≤ p) : IsStencilDerivativeOrder w q :=
  ⟨hw.1, hw.2.1, fun m hm ↦ hw.2.2 m
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hqp⟩)⟩

private lemma isStencilDerivativeOrder_moment_sum {w : ℤ →₀ ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hw : IsStencilDerivativeOrder w p) (h : ℝ) (hh : h ≠ 0) (a : ℕ → ℝ) :
    h⁻¹ * w.sum (fun j c ↦ c * ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m) = a 1 := by
  have hsum : (w.sum fun j c ↦ c * ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m) =
      ∑ m ∈ Finset.range (p + 1), a m * h ^ m * w.sum (fun j c ↦ c * (j : ℝ) ^ m) := by
    simp only [Finsupp.sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rw [hsum, Finset.sum_eq_single 1]
  · simp only [pow_one]; rw [hw.2.1, mul_one]; field_simp
  · intro m hm hm1
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [pow_zero, mul_one, hw.1, mul_zero]
    · have hm2 : m ∈ Finset.Icc 2 p :=
        Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩
      rw [hw.2.2 m hm2, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **Exact polynomial differentiation**: if `1 ≤ p` and `IsStencilDerivativeOrder w p`, then
`contStencilDerivReal w h` differentiates every polynomial `q : Polynomial ℝ` with `q.degree ≤ p`
exactly for every nonzero step `h`. -/
theorem contStencilDerivReal_polynomial {w : ℤ →₀ ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hw : IsStencilDerivativeOrder w p) (q : Polynomial ℝ) (hq : q.degree ≤ p)
    {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    contStencilDerivReal w h (fun y ↦ q.eval y) x = q.derivative.eval x := by
  have hdeg : q.degree < ((p + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt hq (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p))
  rw [contStencilDerivReal_apply]
  have heval : ∀ j : ℤ, q.eval (x + (j : ℝ) * h) =
      ∑ m ∈ Finset.range (p + 1),
        ((m.factorial : ℝ)⁻¹ * (Polynomial.derivative^[m] q).eval x) * ((j : ℝ) * h) ^ m := by
    intro j; rw [polynomial_eval_add_eq_sum_derivative q hdeg x ((j : ℝ) * h)]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [heval]
  rw [isStencilDerivativeOrder_moment_sum hp hw h hh]
  simp

private lemma iteratedDerivWithin_uIcc_eq_iteratedDeriv {u : ℝ → ℝ} {x R y : ℝ} {k n : ℕ}
    (hR : 0 < R) (hu : ContDiffOn ℝ n u (Set.Icc (x - R) (x + R)))
    (hyx : y ≠ x) (hk : (k : WithTop ℕ∞) ≤ n) :
    iteratedDerivWithin k u (Set.uIcc x y) x = iteratedDeriv k u x := by
  have hx_nhds : Set.Icc (x - R) (x + R) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hyx.symm)
    ((hu.contDiffAt hx_nhds).of_le hk) Set.left_mem_uIcc

/-- **Quantitative $\mathcal{O}(|h|^p)$ Taylor truncation error bound (`ContDiffOn` version)**:
if `1 ≤ p`, `IsStencilDerivativeOrder w p`, `u` is `C^{p+1}` on `[x - R, x + R]` (`0 < R`) with
`|iteratedDeriv (p + 1) u y| ≤ M` on `(x - R, x + R)`, and all stencil nodes `x + j * h` lie inside
`[x - R, x + R]`, then
`|contStencilDerivReal w h u x - deriv u x|` is at most
`M * (∑ j, |w j| * |j| ^ (p + 1)) * |h| ^ p / (p + 1)!`. -/
theorem abs_contStencilDerivReal_sub_deriv_le_of_contDiffOn {w : ℤ →₀ ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hw : IsStencilDerivativeOrder w p) {u : ℝ → ℝ} {x R M h : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ (p + 1) u (Set.Icc (x - R) (x + R)))
    (hM : ∀ y ∈ Set.Ioo (x - R) (x + R), |iteratedDeriv (p + 1) u y| ≤ M)
    (hh0 : h ≠ 0) (hhR : ∀ j ∈ w.support, |(j : ℝ) * h| ≤ R) :
    |contStencilDerivReal w h u x - deriv u x| ≤
      M * (w.sum fun j c ↦ |c| * |(j : ℝ)| ^ (p + 1)) * |h| ^ p / ((p + 1).factorial : ℝ) := by
  have h0M : 0 ≤ M := (abs_nonneg _).trans (hM x ⟨by linarith, by linarith⟩)
  let a : ℕ → ℝ := fun m ↦ (m.factorial : ℝ)⁻¹ * iteratedDeriv m u x
  have ha1 : a 1 = deriv u x := by simp [a, iteratedDeriv_one]
  have hrem : ∀ j ∈ w.support,
      |u (x + (j : ℝ) * h) - ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m| ≤
        M * |(j : ℝ) * h| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Int.cast_zero, zero_mul, add_zero, abs_zero, zero_pow (by omega : p + 1 ≠ 0),
        mul_zero, zero_div]
      rw [Finset.sum_range_succ']
      simp [a]
    · have hyx : x + (j : ℝ) * h ≠ x := fun heq ↦
        (mul_ne_zero (Int.cast_ne_zero.mpr hj0) hh0) (by linarith)
      have hyIcc : x + (j : ℝ) * h ∈ Set.Icc (x - R) (x + R) := by
        have habs := abs_le.mp (hhR j hj); exact ⟨by linarith, by linarith⟩
      obtain ⟨x', hx', hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hyx.symm
        (hu.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hyIcc))
      have htay_eq : taylorWithinEval u p (Set.uIcc x (x + (j : ℝ) * h)) x (x + (j : ℝ) * h) =
          ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : (m : WithTop ℕ∞) ≤ (p + 1 : ℕ) := by
          exact_mod_cast (Finset.mem_range.mp hm).le
        rw [iteratedDerivWithin_uIcc_eq_iteratedDeriv hR hu hyx hm_le]
        simp only [add_sub_cancel_left, smul_eq_mul, a]; ring
      have hx'Ioo : x' ∈ Set.Ioo (x - R) (x + R) :=
        ⟨(le_min (by linarith) hyIcc.1).trans_lt hx'.1,
          hx'.2.trans_le (max_le (by linarith) hyIcc.2)⟩
      rw [← htay_eq, hlag, add_sub_cancel_left, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM x' hx'Ioo) (pow_nonneg (abs_nonneg _) _))
        (Nat.cast_nonneg _)
  have hdiff : contStencilDerivReal w h u x - deriv u x =
      h⁻¹ * w.sum fun j c ↦
        c * (u (x + (j : ℝ) * h) - ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m) := by
    calc contStencilDerivReal w h u x - deriv u x
        = h⁻¹ * w.sum (fun j c ↦ c * u (x + (j : ℝ) * h)) -
            h⁻¹ * w.sum (fun j c ↦ c * ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m) := by
          rw [contStencilDerivReal_apply, isStencilDerivativeOrder_moment_sum hp hw h hh0 a, ha1]
      _ = h⁻¹ * w.sum fun j c ↦
            c * (u (x + (j : ℝ) * h) - ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m) := by
          rw [← mul_sub, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
          exact congrArg (h⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hdiff, abs_mul, abs_inv]
  have hsum_abs : |w.sum fun j c ↦
        c * (u (x + (j : ℝ) * h) - ∑ m ∈ Finset.range (p + 1), a m * ((j : ℝ) * h) ^ m)| ≤
      w.sum fun j c ↦ |c| * (M * |(j : ℝ) * h| ^ (p + 1) / ((p + 1).factorial : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrem j hj) (abs_nonneg _))
  have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh0
  have hfac : |h|⁻¹ * w.sum (fun j c ↦
        |c| * (M * |(j : ℝ) * h| ^ (p + 1) / ((p + 1).factorial : ℝ))) =
      M * (w.sum fun j c ↦ |c| * |(j : ℝ)| ^ (p + 1)) * |h| ^ p / ((p + 1).factorial : ℝ) := by
    simp only [Finsupp.sum]
    rw [Finset.sum_congr rfl fun j _ ↦ show |w j| * (M * |(j : ℝ) * h| ^ (p + 1) /
        ((p + 1).factorial : ℝ)) =
        (M * |h| ^ (p + 1) / ((p + 1).factorial : ℝ)) * (|w j| * |(j : ℝ)| ^ (p + 1)) by
      rw [abs_mul, mul_pow]; ring, ← Finset.mul_sum, pow_succ]
    field_simp
  exact (mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (abs_nonneg _))).trans_eq hfac

/-- **Quantitative $\mathcal{O}(|h|^p)$ Taylor truncation error bound (`ContDiff` version)**:
if `1 ≤ p`, `IsStencilDerivativeOrder w p`, `u` is globally `C^{p+1}` with
`|iteratedDeriv (p + 1) u y| ≤ M` on `[x - R, x + R]` (`0 < R`), and all stencil nodes `x + j * h`
lie inside `[x - R, x + R]`, then
`|contStencilDerivReal w h u x - deriv u x|` is at most
`M * (∑ j, |w j| * |j| ^ (p + 1)) * |h| ^ p / (p + 1)!`. -/
theorem abs_contStencilDerivReal_sub_deriv_le {w : ℤ →₀ ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hw : IsStencilDerivativeOrder w p) {u : ℝ → ℝ} (hu : ContDiff ℝ (p + 1) u)
    {x R M h : ℝ} (hR : 0 < R)
    (hM : ∀ y ∈ Set.Icc (x - R) (x + R), |iteratedDeriv (p + 1) u y| ≤ M)
    (hh0 : h ≠ 0) (hhR : ∀ j ∈ w.support, |(j : ℝ) * h| ≤ R) :
    |contStencilDerivReal w h u x - deriv u x| ≤
      M * (w.sum fun j c ↦ |c| * |(j : ℝ)| ^ (p + 1)) * |h| ^ p /
        ((p + 1).factorial : ℝ) :=
  abs_contStencilDerivReal_sub_deriv_le_of_contDiffOn hp hw hR hu.contDiffOn
    (fun y hy ↦ hM y (Set.Ioo_subset_Icc_self hy)) hh0 hhR

/-- **Asymptotic $\mathcal{O}(h^p)$ consistency**: for `1 ≤ p`, `IsStencilDerivativeOrder w p`,
and `ContDiff ℝ (p + 1) u`, `contStencilDerivReal w h u x - deriv u x = O(h ^ p)` as `h → 0`,
`h ≠ 0`. -/
theorem contStencilDerivReal_sub_deriv_isBigO {w : ℤ →₀ ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hw : IsStencilDerivativeOrder w p) {u : ℝ → ℝ} (hu : ContDiff ℝ (p + 1) u) (x : ℝ) :
    (fun h : ℝ ↦ contStencilDerivReal w h u x - deriv u x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ p) := by
  have hcont : Continuous (fun y : ℝ ↦ |iteratedDeriv (p + 1) u y|) :=
    continuous_abs.comp (hu.continuous_iteratedDeriv (m := p + 1) (by norm_cast))
  obtain ⟨y₀, _, hy₀⟩ :=
    (isCompact_Icc (a := x - 1) (b := x + 1)).exists_isMaxOn ⟨x, by linarith, by linarith⟩
      hcont.continuousOn
  set M : ℝ := |iteratedDeriv (p + 1) u y₀|
  have hM : ∀ y ∈ Set.Icc (x - 1) (x + 1), |iteratedDeriv (p + 1) u y| ≤ M := fun _ hy ↦ hy₀ hy
  set J : ℕ := max 1 (w.support.sup fun j ↦ j.natAbs)
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hJ : ∀ j ∈ w.support, |(j : ℝ)| ≤ (J : ℝ) := fun j hj ↦ by
    have : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [this]; exact_mod_cast (Finset.le_sup hj).trans (le_max_right _ _)
  set C : ℝ := M * (w.sum fun j c ↦ |c| * |(j : ℝ)| ^ (p + 1)) / ((p + 1).factorial : ℝ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr hJpos))
    (inv_pos.mpr hJpos)) _] with h ⟨hh_Ioo, hh0⟩
  have hh_abs : |h| ≤ (J : ℝ)⁻¹ := abs_le.mpr ⟨hh_Ioo.1.le, hh_Ioo.2.le⟩
  have hhR : ∀ j ∈ w.support, |(j : ℝ) * h| ≤ 1 := fun j hj ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hJ j hj) hh_abs (abs_nonneg _) hJpos.le).trans_eq (mul_inv_cancel₀ hJpos.ne')
  have hbd := abs_contStencilDerivReal_sub_deriv_le hp hw hu one_pos hM (by simpa using hh0) hhR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact hbd.trans_eq (by simp only [C]; ring)

end Stencil1D

/-! ### 2. Periodic 1D Stencil Operators, DFT Diagonalization, and Von Neumann Stability -/

section Periodic1D

/-- Periodic 1D finite-difference stencil operator on `ZMod N → ℂ`, acting by
`(periodicStencilOp N w u) i = ∑ j, w j * u (i + j)`. -/
noncomputable def periodicStencilOp (N : ℕ) (w : ℤ →₀ ℝ) :
    (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun u i := w.sum fun j c ↦ (c : ℂ) * u (i + (j : ZMod N))
  map_add' u v := by ext i; simp only [Pi.add_apply, mul_add, Finsupp.sum_add]
  map_smul' a u := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finsupp.sum]
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum]

theorem periodicStencilOp_def (N : ℕ) (w : ℤ →₀ ℝ) (u : ZMod N → ℂ) :
    periodicStencilOp N w u = fun i ↦ w.sum fun j c ↦ (c : ℂ) * u (i + (j : ZMod N)) := rfl

@[simp, grind =]
theorem periodicStencilOp_apply (N : ℕ) (w : ℤ →₀ ℝ) (u : ZMod N → ℂ) (i : ZMod N) :
    periodicStencilOp N w u i = w.sum fun j c ↦ (c : ℂ) * u (i + (j : ZMod N)) := rfl

@[simp] theorem periodicStencilOp_zero (N : ℕ) : periodicStencilOp N 0 = 0 := by ext u i; simp

theorem periodicStencilOp_add (N : ℕ) (w₁ w₂ : ℤ →₀ ℝ) :
    periodicStencilOp N (w₁ + w₂) = periodicStencilOp N w₁ + periodicStencilOp N w₂ := by
  ext u i; simp only [LinearMap.add_apply, Pi.add_apply, periodicStencilOp_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem periodicStencilOp_sub (N : ℕ) (w₁ w₂ : ℤ →₀ ℝ) :
    periodicStencilOp N (w₁ - w₂) = periodicStencilOp N w₁ - periodicStencilOp N w₂ := by
  ext u i; simp only [LinearMap.sub_apply, Pi.sub_apply, periodicStencilOp_apply]
  exact Finsupp.sum_sub_index (fun _ _ _ ↦ by push_cast; ring)

theorem periodicStencilOp_neg (N : ℕ) (w : ℤ →₀ ℝ) :
    periodicStencilOp N (-w) = -periodicStencilOp N w := by
  rw [← zero_sub, periodicStencilOp_sub, periodicStencilOp_zero, zero_sub]

theorem periodicStencilOp_smul (N : ℕ) (a : ℝ) (w : ℤ →₀ ℝ) :
    periodicStencilOp N (a • w) = (a : ℂ) • periodicStencilOp N w := by
  ext u i; simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, periodicStencilOp_apply]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

theorem periodicStencilOp_single (N : ℕ) (j : ℤ) (c : ℝ) (u : ZMod N → ℂ) (i : ZMod N) :
    periodicStencilOp N (Finsupp.single j c) u i = (c : ℂ) * u (i + (j : ZMod N)) := by
  simp [Finsupp.sum_single_index]

private lemma stdAddChar_intCast_mul_eq_exp {N : ℕ} [NeZero N] (j : ℤ) (m : ZMod N) :
    ZMod.stdAddChar ((j : ZMod N) * m) =
      Complex.exp (Complex.I * (j : ℂ) * ((2 * Real.pi * (m.val : ℝ) / N : ℝ) : ℂ)) := by
  have hm : m = ((m.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [hm, ← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- **Cyclic DFT diagonalization of 1D periodic stencil operators**:
`ZMod.dft (periodicStencilOp N w u) m = stencilSymbol w (2 * Real.pi * m.val / N) * ZMod.dft u m`.
-/
theorem dft_periodicStencilOp {N : ℕ} [NeZero N] (w : ℤ →₀ ℝ) (u : ZMod N → ℂ) (m : ZMod N) :
    ZMod.dft (periodicStencilOp N w u) m =
      stencilSymbol w (2 * Real.pi * (m.val : ℝ) / N) * ZMod.dft u m := by
  have hfun : periodicStencilOp N w u =
      ∑ j ∈ w.support, (w j : ℂ) • ZMod.cyclicTranslate (-(j : ZMod N)) u := by
    ext i; rw [periodicStencilOp_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, ZMod.cyclicTranslate_apply, sub_neg_eq_add]
  rw [hfun, map_sum, Finset.sum_apply, stencilSymbol_apply, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft_cyclicTranslate, smul_eq_mul, neg_mul,
    neg_neg, stdAddChar_intCast_mul_eq_exp, mul_assoc]; ring

private lemma dft_pow_diagonal {N : ℕ} [NeZero N] (L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ))
    {μ : ZMod N → ℂ} (hdiag : ∀ u m, ZMod.dft (L u) m = μ m * ZMod.dft u m) :
    ∀ (k : ℕ) (u : ZMod N → ℂ) (m : ZMod N), ZMod.dft ((L ^ k) u) m = μ m ^ k * ZMod.dft u m
  | 0, u, m => by simp
  | k + 1, u, m => by
    rw [pow_succ', mul_apply_eq_comp, hdiag, dft_pow_diagonal L hdiag k u m, pow_succ']; ring

private lemma restrictScalars_pow_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] E) (u : E) : ∀ k : ℕ, ((L.restrictScalars ℝ) ^ k) u = (L ^ k) u
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, restrictScalars_pow_apply L u k]
    rfl

private lemma explicitStages_add_linear {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : ButcherTableau s) (L : E →ₗ[ℂ] E) (dt : ℝ) (u v : E) (i : Fin s) :
    T.explicitStages (fun y ↦ L y) dt (u + v) i =
      T.explicitStages (fun y ↦ L y) dt u i + T.explicitStages (fun y ↦ L y) dt v i := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      T.explicitStages (fun y ↦ L y) dt (u + v) m =
        T.explicitStages (fun y ↦ L y) dt u m + T.explicitStages (fun y ↦ L y) dt v m from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [T.explicitStages_apply, T.explicitStages_apply, T.explicitStages_apply]
    have hsum : (∑ j : Fin s, if j.1 < m.1 then
          T.matrix m j • L (T.explicitStages (fun y ↦ L y) dt (u + v) j) else 0) =
        (∑ j : Fin s, if j.1 < m.1 then
          T.matrix m j • L (T.explicitStages (fun y ↦ L y) dt u j) else 0) +
        (∑ j : Fin s, if j.1 < m.1 then
          T.matrix m j • L (T.explicitStages (fun y ↦ L y) dt v j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < m.1
      · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, ih j.1 (hm ▸ hj) j rfl,
          L.map_add, smul_add]
      · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, add_zero]
    rw [hsum, smul_add]; abel

private lemma explicitStages_csmul_linear {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : ButcherTableau s) (L : E →ₗ[ℂ] E) (dt : ℝ) (c : ℂ) (u : E) (i : Fin s) :
    T.explicitStages (fun y ↦ L y) dt (c • u) i = c • T.explicitStages (fun y ↦ L y) dt u i := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      T.explicitStages (fun y ↦ L y) dt (c • u) m =
        c • T.explicitStages (fun y ↦ L y) dt u m from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [T.explicitStages_apply, T.explicitStages_apply, smul_add, smul_comm c dt]
    congr 2; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1
    · rw [ite_eq_left hj, ite_eq_left hj, ih j.1 (hm ▸ hj) j rfl, L.map_smul,
        smul_comm (T.matrix m j) c]
    · rw [ite_eq_right hj, ite_eq_right hj, smul_zero]

/-- Explicit Runge--Kutta step `T.explicitStep (fun y ↦ L y) dt` for a `ℂ`-linear operator `L`,
bundled as a `ℂ`-linear endomorphism `E →ₗ[ℂ] E`. -/
def explicitStepLinearMap {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : ButcherTableau s) (L : E →ₗ[ℂ] E) (dt : ℝ) : E →ₗ[ℂ] E where
  toFun u := T.explicitStep (fun y ↦ L y) dt u
  map_add' u v := by
    rw [T.explicitStep_eq_add_smul, T.explicitStep_eq_add_smul, T.explicitStep_eq_add_smul]
    have hsum : (∑ i : Fin s, T.weights i •
          L (T.explicitStages (fun y ↦ L y) dt (u + v) i)) =
        (∑ i : Fin s, T.weights i • L (T.explicitStages (fun y ↦ L y) dt u i)) +
        (∑ i : Fin s, T.weights i • L (T.explicitStages (fun y ↦ L y) dt v i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [explicitStages_add_linear, L.map_add, smul_add]
    rw [hsum, smul_add]; abel
  map_smul' c u := by
    rw [T.explicitStep_eq_add_smul, T.explicitStep_eq_add_smul, RingHom.id_apply, smul_add,
      smul_comm c dt]
    congr 2; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [explicitStages_csmul_linear, L.map_smul, smul_comm (T.weights i) c]

theorem explicitStepLinearMap_def {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : ButcherTableau s) (L : E →ₗ[ℂ] E) (dt : ℝ) :
    (explicitStepLinearMap T L dt : E → E) = T.explicitStep (fun y ↦ L y) dt := rfl

@[simp, grind =]
theorem explicitStepLinearMap_apply {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : ButcherTableau s) (L : E →ₗ[ℂ] E) (dt : ℝ) (u : E) :
    explicitStepLinearMap T L dt u = T.explicitStep (fun y ↦ L y) dt u := rfl

/-- **Explicit Runge--Kutta DFT amplification law**: for any explicit `s`-stage Butcher tableau `T`
and any `ZMod.dft`-diagonalizable linear operator `L` with multiplier `μ : ZMod N → ℂ`,
`ZMod.dft (T.explicitStep (fun v ↦ L v) dt u) m` equals the stage-polynomial amplification factor
times `ZMod.dft u m`. -/
theorem dft_explicitStep_diagonal {s N : ℕ} [NeZero N] {T : ButcherTableau s}
    (hT : T.IsExplicit) (L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)) (μ : ZMod N → ℂ)
    (hdiag : ∀ u m, ZMod.dft (L u) m = μ m * ZMod.dft u m) (dt : ℝ)
    (u : ZMod N → ℂ) (m : ZMod N) :
    ZMod.dft (T.explicitStep (fun v ↦ L v) dt u) m =
      (1 + ∑ l ∈ Finset.range s,
        ((∑ i : Fin s, T.weights i * T.iterStageCoeff i l : ℂ) *
          ((dt : ℂ) * μ m) ^ (l + 1))) * ZMod.dft u m := by
  have hstep := T.explicitStep_linearMap hT (L.restrictScalars ℝ) dt u
  change T.explicitStep (fun v ↦ L v) dt u = _ at hstep
  simp_rw [restrictScalars_pow_apply] at hstep
  rw [hstep, map_add, map_sum, Pi.add_apply, Finset.sum_apply, add_mul, one_mul]
  congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ZMod.dft_const_smul, Pi.smul_apply, Complex.real_smul,
    dft_pow_diagonal L hdiag (l + 1) u m]
  push_cast; rw [mul_pow]; ring

/-- **Linear-autonomous order specialization of explicit RK DFT amplification**: when an explicit
`s`-stage tableau `T` satisfies `IsLinearAutonomousOrder s`, the amplification factor is the
degree-`s` truncated exponential `∑ l ≤ s, (dt * μ m)^l / l!`. -/
theorem dft_explicitStep_linearAutonomousOrder {s N : ℕ} [NeZero N] {T : ButcherTableau s}
    (hT : T.IsExplicit) (hord : T.IsLinearAutonomousOrder s)
    (L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)) (μ : ZMod N → ℂ)
    (hdiag : ∀ u m, ZMod.dft (L u) m = μ m * ZMod.dft u m) (dt : ℝ)
    (u : ZMod N → ℂ) (m : ZMod N) :
    ZMod.dft (T.explicitStep (fun v ↦ L v) dt u) m =
      (∑ l ∈ Finset.range (s + 1), ((dt : ℂ) * μ m) ^ l / (l.factorial : ℂ)) *
        ZMod.dft u m := by
  have hstep := T.explicitStep_linearMap_eq_taylor hT hord (L.restrictScalars ℝ) dt u
  change T.explicitStep (fun v ↦ L v) dt u = _ at hstep
  simp_rw [restrictScalars_pow_apply] at hstep
  rw [hstep, map_sum, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ZMod.dft_const_smul, Pi.smul_apply, Complex.real_smul, dft_pow_diagonal L hdiag l u m]
  push_cast; rw [mul_pow]; ring

private lemma dft_pow_diagonalOp {N : ℕ} [NeZero N]
    (A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)) {G : ZMod N → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp (A u)) m = G m * ZMod.dft (WithLp.ofLp u) m) :
    ∀ (n : ℕ) (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp ((A ^ n) u)) m = G m ^ n * ZMod.dft (WithLp.ofLp u) m
  | 0, u, m => by simp
  | n + 1, u, m => by
    rw [pow_succ', mul_apply_eq_comp, hdiag, dft_pow_diagonalOp A hdiag n u m, pow_succ']; ring

private lemma norm_iterate_single_mode {N : ℕ} [NeZero N]
    (A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)) {G : ZMod N → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp (A u)) m = G m * ZMod.dft (WithLp.ofLp u) m)
    (m : ZMod N) :
    let u : EuclideanSpace ℂ (ZMod N) :=
      (ZMod.unitaryDFT N).symm (WithLp.toLp 2 (Pi.single m (1 : ℂ)))
    ‖u‖ = 1 ∧ ∀ n : ℕ, ‖(A ^ n) u‖ = ‖G m‖ ^ n * ‖u‖ := by
  intro u
  have hu_dft : ZMod.unitaryDFT N u = WithLp.toLp 2 (Pi.single m (1 : ℂ)) :=
    (ZMod.unitaryDFT N).apply_symm_apply _
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [← (ZMod.unitaryDFT N).norm_map u, hu_dft, PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  refine ⟨hu_norm, fun n ↦ ?_⟩
  have hAn_dft : ∀ k : ZMod N,
      ZMod.unitaryDFT N ((A ^ n) u) k = if k = m then G m ^ n else 0 := fun k ↦ by
    rw [ZMod.unitaryDFT_apply, dft_pow_diagonalOp A hdiag n u k]
    have hmul : (Real.sqrt N : ℂ)⁻¹ * (G k ^ n * ZMod.dft (WithLp.ofLp u) k) =
        G k ^ n * ZMod.unitaryDFT N u k := by rw [ZMod.unitaryDFT_apply]; ring
    rw [hmul, hu_dft, PiLp.toLp_apply]
    by_cases hk : k = m
    · subst hk; simp
    · simp [hk]
  have hnorm_sq : ‖(A ^ n) u‖ ^ 2 = (‖G m‖ ^ n) ^ 2 := by
    rw [← (ZMod.unitaryDFT N).norm_map ((A ^ n) u), PiLp.norm_sq_eq_of_L2]
    simp_rw [hAn_dft]
    rw [Finset.sum_eq_single m]
    · simp [norm_pow]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  rw [hu_norm, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp hnorm_sq

/-- **Plancherel--Von Neumann $\ell^2$-stability equivalence**: an operator
`A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)` diagonalized by `ZMod.dft` with
multiplier `G` is $\ell^2$-contractive (`∀ u, ‖A u‖ ≤ ‖u‖`) if and only if `‖G m‖ ≤ 1` for every
Fourier mode `m : ZMod N`. -/
theorem norm_diagonalOp_le_iff {N : ℕ} [NeZero N]
    (A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)) {G : ZMod N → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp (A u)) m = G m * ZMod.dft (WithLp.ofLp u) m) :
    (∀ u : EuclideanSpace ℂ (ZMod N), ‖A u‖ ≤ ‖u‖) ↔ (∀ m : ZMod N, ‖G m‖ ≤ 1) := by
  constructor
  · intro hA m
    obtain ⟨hu_norm, hmode⟩ := norm_iterate_single_mode A hdiag m
    have h1 := hmode 1
    rw [pow_one, pow_one, hu_norm, mul_one] at h1
    have hu := hA ((ZMod.unitaryDFT N).symm (WithLp.toLp 2 (Pi.single m (1 : ℂ))))
    rw [h1, hu_norm] at hu; exact hu
  · intro hG u
    have hsq : ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← (ZMod.unitaryDFT N).norm_map (A u), ← (ZMod.unitaryDFT N).norm_map u,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [ZMod.unitaryDFT_apply, ZMod.unitaryDFT_apply, hdiag u m,
        show (Real.sqrt N : ℂ)⁻¹ * (G m * ZMod.dft (WithLp.ofLp u) m) =
          G m * ((Real.sqrt N : ℂ)⁻¹ * ZMod.dft (WithLp.ofLp u) m) by ring, norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (G m), hG m])
    nlinarith [norm_nonneg (A u), norm_nonneg u]

/-- Uniform $\ell^2$-stability of iterates: if `∀ m, ‖G m‖ ≤ 1`, then `‖(A ^ n) u‖ ≤ ‖u‖` for
every step count `n` and initial datum `u`. -/
theorem norm_iterate_diagonalOp_le {N : ℕ} [NeZero N]
    (A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)) {G : ZMod N → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp (A u)) m = G m * ZMod.dft (WithLp.ofLp u) m)
    (hG : ∀ m : ZMod N, ‖G m‖ ≤ 1) (n : ℕ) (u : EuclideanSpace ℂ (ZMod N)) :
    ‖(A ^ n) u‖ ≤ ‖u‖ := by
  have hstep := (norm_diagonalOp_le_iff A hdiag).mpr hG
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (hstep _).trans ih

/-- **Exponential instability witness for super-unit amplification**: if `∃ m, 1 < ‖G m‖`, then
the inverse unitary DFT mode `u = (ZMod.unitaryDFT N).symm (WithLp.toLp 2 (Pi.single m 1))` is
nonzero, satisfies `‖(A ^ n) u‖ = ‖G m‖ ^ n * ‖u‖`, and diverges to `+∞`. -/
theorem exists_norm_iterate_unbounded_of_one_lt {N : ℕ} [NeZero N]
    (A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)) {G : ZMod N → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp (A u)) m = G m * ZMod.dft (WithLp.ofLp u) m)
    (hm : ∃ m : ZMod N, 1 < ‖G m‖) :
    ∃ u : EuclideanSpace ℂ (ZMod N),
      u ≠ 0 ∧ (∃ m : ZMod N, 1 < ‖G m‖ ∧ ∀ n : ℕ, ‖(A ^ n) u‖ = ‖G m‖ ^ n * ‖u‖) ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖(A ^ n) u‖) Filter.atTop Filter.atTop := by
  obtain ⟨m, hm_lt⟩ := hm
  obtain ⟨hu_norm, hmode⟩ := norm_iterate_single_mode A hdiag m
  refine ⟨(ZMod.unitaryDFT N).symm (WithLp.toLp 2 (Pi.single m (1 : ℂ))),
    fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm,
    ⟨m, hm_lt, hmode⟩, ?_⟩
  simp_rw [hmode, hu_norm, mul_one]
  exact tendsto_pow_atTop_atTop_of_one_lt hm_lt

end Periodic1D

/-! ### 3. 2D Periodic Tensor Stencil Operators and `ZMod.dft2D` Diagonalization -/

section Periodic2D

/-- 2D periodic finite-difference stencil operator acting in the first (`x`) coordinate on
`ZMod Nx × ZMod Ny → ℂ`. -/
noncomputable def periodicStencilOp2DX (Nx Ny : ℕ) (w : ℤ →₀ ℝ) :
    (ZMod Nx × ZMod Ny → ℂ) →ₗ[ℂ] (ZMod Nx × ZMod Ny → ℂ) where
  toFun u p := w.sum fun j c ↦ (c : ℂ) * u (p.1 + (j : ZMod Nx), p.2)
  map_add' u v := by ext p; simp only [Pi.add_apply, mul_add, Finsupp.sum_add]
  map_smul' a u := by
    ext p; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finsupp.sum]
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum]

theorem periodicStencilOp2DX_def (Nx Ny : ℕ) (w : ℤ →₀ ℝ) (u : ZMod Nx × ZMod Ny → ℂ) :
    periodicStencilOp2DX Nx Ny w u =
      fun p ↦ w.sum fun j c ↦ (c : ℂ) * u (p.1 + (j : ZMod Nx), p.2) := rfl

@[simp, grind =]
theorem periodicStencilOp2DX_apply (Nx Ny : ℕ) (w : ℤ →₀ ℝ)
    (u : ZMod Nx × ZMod Ny → ℂ) (p : ZMod Nx × ZMod Ny) :
    periodicStencilOp2DX Nx Ny w u p =
      w.sum fun j c ↦ (c : ℂ) * u (p.1 + (j : ZMod Nx), p.2) := rfl

@[simp] theorem periodicStencilOp2DX_zero (Nx Ny : ℕ) :
    periodicStencilOp2DX Nx Ny 0 = 0 := by ext u p; simp

theorem periodicStencilOp2DX_add (Nx Ny : ℕ) (w₁ w₂ : ℤ →₀ ℝ) :
    periodicStencilOp2DX Nx Ny (w₁ + w₂) =
      periodicStencilOp2DX Nx Ny w₁ + periodicStencilOp2DX Nx Ny w₂ := by
  ext u p; simp only [LinearMap.add_apply, Pi.add_apply, periodicStencilOp2DX_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem periodicStencilOp2DX_smul (Nx Ny : ℕ) (a : ℝ) (w : ℤ →₀ ℝ) :
    periodicStencilOp2DX Nx Ny (a • w) = (a : ℂ) • periodicStencilOp2DX Nx Ny w := by
  ext u p; simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, periodicStencilOp2DX_apply]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

/-- 2D periodic finite-difference stencil operator acting in the second (`y`) coordinate on
`ZMod Nx × ZMod Ny → ℂ`. -/
noncomputable def periodicStencilOp2DY (Nx Ny : ℕ) (w : ℤ →₀ ℝ) :
    (ZMod Nx × ZMod Ny → ℂ) →ₗ[ℂ] (ZMod Nx × ZMod Ny → ℂ) where
  toFun u p := w.sum fun j c ↦ (c : ℂ) * u (p.1, p.2 + (j : ZMod Ny))
  map_add' u v := by ext p; simp only [Pi.add_apply, mul_add, Finsupp.sum_add]
  map_smul' a u := by
    ext p; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finsupp.sum]
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum]

theorem periodicStencilOp2DY_def (Nx Ny : ℕ) (w : ℤ →₀ ℝ) (u : ZMod Nx × ZMod Ny → ℂ) :
    periodicStencilOp2DY Nx Ny w u =
      fun p ↦ w.sum fun j c ↦ (c : ℂ) * u (p.1, p.2 + (j : ZMod Ny)) := rfl

@[simp, grind =]
theorem periodicStencilOp2DY_apply (Nx Ny : ℕ) (w : ℤ →₀ ℝ)
    (u : ZMod Nx × ZMod Ny → ℂ) (p : ZMod Nx × ZMod Ny) :
    periodicStencilOp2DY Nx Ny w u p =
      w.sum fun j c ↦ (c : ℂ) * u (p.1, p.2 + (j : ZMod Ny)) := rfl

@[simp] theorem periodicStencilOp2DY_zero (Nx Ny : ℕ) :
    periodicStencilOp2DY Nx Ny 0 = 0 := by ext u p; simp

theorem periodicStencilOp2DY_add (Nx Ny : ℕ) (w₁ w₂ : ℤ →₀ ℝ) :
    periodicStencilOp2DY Nx Ny (w₁ + w₂) =
      periodicStencilOp2DY Nx Ny w₁ + periodicStencilOp2DY Nx Ny w₂ := by
  ext u p; simp only [LinearMap.add_apply, Pi.add_apply, periodicStencilOp2DY_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem periodicStencilOp2DY_smul (Nx Ny : ℕ) (a : ℝ) (w : ℤ →₀ ℝ) :
    periodicStencilOp2DY Nx Ny (a • w) = (a : ℂ) • periodicStencilOp2DY Nx Ny w := by
  ext u p; simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, periodicStencilOp2DY_apply]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

/-- Directional periodic stencil operators commute:
`periodicStencilOp2DX Nx Ny wx ∘ₗ periodicStencilOp2DY Nx Ny wy =
  periodicStencilOp2DY Nx Ny wy ∘ₗ periodicStencilOp2DX Nx Ny wx`. -/
theorem periodicStencilOp2DX_comm_periodicStencilOp2DY (Nx Ny : ℕ) (wx wy : ℤ →₀ ℝ) :
    periodicStencilOp2DX Nx Ny wx ∘ₗ periodicStencilOp2DY Nx Ny wy =
      periodicStencilOp2DY Nx Ny wy ∘ₗ periodicStencilOp2DX Nx Ny wx := by
  ext u p
  simp only [LinearMap.comp_apply, periodicStencilOp2DX_apply, periodicStencilOp2DY_apply,
    Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **2D DFT diagonalization of `periodicStencilOp2DX`**:
`ZMod.dft2D (periodicStencilOp2DX Nx Ny w u) (k, l) =
  stencilSymbol w (2 * Real.pi * k.val / Nx) * ZMod.dft2D u (k, l)`. -/
theorem dft2D_periodicStencilOp2DX {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (w : ℤ →₀ ℝ)
    (u : ZMod Nx × ZMod Ny → ℂ) (k : ZMod Nx) (l : ZMod Ny) :
    ZMod.dft2D (periodicStencilOp2DX Nx Ny w u) (k, l) =
      stencilSymbol w (2 * Real.pi * (k.val : ℝ) / Nx) * ZMod.dft2D u (k, l) := by
  have hdft_swap : ∀ X : ZMod Nx × ZMod Ny → ℂ,
      ZMod.dft2D X (k, l) = ZMod.dft (fun n ↦ ZMod.dft (fun m ↦ X (m, n)) k) l := fun X ↦ by
    rw [ZMod.dft2D_apply, Fintype.sum_prod_type_right, ZMod.dft_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ZMod.dft_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [smul_eq_mul]; ring
  have hrow : ∀ n : ZMod Ny, ZMod.dft (fun m ↦ periodicStencilOp2DX Nx Ny w u (m, n)) k =
      stencilSymbol w (2 * Real.pi * (k.val : ℝ) / Nx) * ZMod.dft (fun m ↦ u (m, n)) k :=
    fun n ↦ dft_periodicStencilOp w (fun m ↦ u (m, n)) k
  rw [hdft_swap, hdft_swap]
  simp_rw [hrow, ZMod.dft_const_mul]

/-- **2D DFT diagonalization of `periodicStencilOp2DY`**:
`ZMod.dft2D (periodicStencilOp2DY Nx Ny w u) (k, l) =
  stencilSymbol w (2 * Real.pi * l.val / Ny) * ZMod.dft2D u (k, l)`. -/
theorem dft2D_periodicStencilOp2DY {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (w : ℤ →₀ ℝ)
    (u : ZMod Nx × ZMod Ny → ℂ) (k : ZMod Nx) (l : ZMod Ny) :
    ZMod.dft2D (periodicStencilOp2DY Nx Ny w u) (k, l) =
      stencilSymbol w (2 * Real.pi * (l.val : ℝ) / Ny) * ZMod.dft2D u (k, l) := by
  have hcol : ∀ m : ZMod Nx, ZMod.dft (fun n ↦ periodicStencilOp2DY Nx Ny w u (m, n)) l =
      stencilSymbol w (2 * Real.pi * (l.val : ℝ) / Ny) * ZMod.dft (fun n ↦ u (m, n)) l :=
    fun m ↦ dft_periodicStencilOp w (fun n ↦ u (m, n)) l
  rw [ZMod.dft2D_eq_iterated_dft, ZMod.dft2D_eq_iterated_dft]
  simp_rw [hcol, ZMod.dft_const_mul]

private lemma dft2D_pow_diagonalOp2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (A : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) →ₗ[ℂ] EuclideanSpace ℂ (ZMod Nx × ZMod Ny))
    {G : ZMod Nx × ZMod Ny → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) (q : ZMod Nx × ZMod Ny),
      ZMod.dft2D (WithLp.ofLp (A u)) q = G q * ZMod.dft2D (WithLp.ofLp u) q) :
    ∀ (n : ℕ) (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) (q : ZMod Nx × ZMod Ny),
      ZMod.dft2D (WithLp.ofLp ((A ^ n) u)) q = G q ^ n * ZMod.dft2D (WithLp.ofLp u) q
  | 0, u, q => by simp
  | n + 1, u, q => by
    rw [pow_succ', mul_apply_eq_comp, hdiag, dft2D_pow_diagonalOp2D A hdiag n u q, pow_succ']; ring

private lemma norm_iterate_single_mode2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (A : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) →ₗ[ℂ] EuclideanSpace ℂ (ZMod Nx × ZMod Ny))
    {G : ZMod Nx × ZMod Ny → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) (q : ZMod Nx × ZMod Ny),
      ZMod.dft2D (WithLp.ofLp (A u)) q = G q * ZMod.dft2D (WithLp.ofLp u) q)
    (q₀ : ZMod Nx × ZMod Ny) :
    let u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) :=
      WithLp.toLp 2 (ZMod.dft2D.symm (Pi.single q₀ (1 : ℂ)))
    u ≠ 0 ∧ ∀ n : ℕ, ‖(A ^ n) u‖ = ‖G q₀‖ ^ n * ‖u‖ := by
  intro u
  have hN_pos : (0 : ℝ) < (Nx * Ny : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos Nx)) (Nat.cast_pos.mpr (NeZero.pos Ny))
  have hu_dft : ZMod.dft2D (WithLp.ofLp u) = Pi.single q₀ (1 : ℂ) := by
    change ZMod.dft2D (ZMod.dft2D.symm (Pi.single q₀ (1 : ℂ))) = _
    exact ZMod.dft2D.apply_symm_apply _
  have hu_parseval : (Nx * Ny : ℝ) * ‖u‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hp := ZMod.sum_norm_dft2D_sq_eq (WithLp.ofLp u)
    rw [hu_dft] at hp
    have hsum1 : ∑ q : ZMod Nx × ZMod Ny,
        ‖(Pi.single q₀ (1 : ℂ) : ZMod Nx × ZMod Ny → ℂ) q‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single q₀]
      · simp
      · intro q _ hq; simp [hq]
      · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
    rw [hsum1] at hp; exact hp.symm
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, sq, mul_zero, mul_zero] at hu_parseval; exact zero_ne_one hu_parseval
  refine ⟨hu_ne, fun n ↦ ?_⟩
  have hAn_parseval : (Nx * Ny : ℝ) * ‖(A ^ n) u‖ ^ 2 = ‖G q₀‖ ^ (2 * n) := by
    rw [PiLp.norm_sq_eq_of_L2, ← ZMod.sum_norm_dft2D_sq_eq]
    simp_rw [dft2D_pow_diagonalOp2D A hdiag n u, hu_dft]
    rw [Finset.sum_eq_single q₀]
    · simp only [Pi.single_eq_same, mul_one, norm_pow]; ring
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
  have hnorm_sq : ‖(A ^ n) u‖ ^ 2 = (‖G q₀‖ ^ n * ‖u‖) ^ 2 := by
    apply mul_left_cancel₀ hN_pos.ne'
    calc (Nx * Ny : ℝ) * ‖(A ^ n) u‖ ^ 2 = ‖G q₀‖ ^ (2 * n) := hAn_parseval
      _ = (‖G q₀‖ ^ n) ^ 2 * ((Nx * Ny : ℝ) * ‖u‖ ^ 2) := by rw [hu_parseval]; ring
      _ = (Nx * Ny : ℝ) * (‖G q₀‖ ^ n * ‖u‖) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))).mp hnorm_sq

/-- **2D Plancherel--Von Neumann $\ell^2$-stability equivalence**: an operator
`A : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) →ₗ[ℂ] EuclideanSpace ℂ (ZMod Nx × ZMod Ny)`
diagonalized by `ZMod.dft2D` with multiplier `G` is $\ell^2$-contractive (`∀ u, ‖A u‖ ≤ ‖u‖`) if
and only if `‖G q‖ ≤ 1` for every 2D Fourier mode `q : ZMod Nx × ZMod Ny`. -/
theorem norm_diagonalOp2D_le_iff {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (A : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) →ₗ[ℂ] EuclideanSpace ℂ (ZMod Nx × ZMod Ny))
    {G : ZMod Nx × ZMod Ny → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) (q : ZMod Nx × ZMod Ny),
      ZMod.dft2D (WithLp.ofLp (A u)) q = G q * ZMod.dft2D (WithLp.ofLp u) q) :
    (∀ u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny), ‖A u‖ ≤ ‖u‖) ↔
      (∀ q : ZMod Nx × ZMod Ny, ‖G q‖ ≤ 1) := by
  have hN_pos : (0 : ℝ) < (Nx * Ny : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos Nx)) (Nat.cast_pos.mpr (NeZero.pos Ny))
  constructor
  · intro hA q₀
    obtain ⟨hu_ne, hmode⟩ := norm_iterate_single_mode2D A hdiag q₀
    have h1 := hmode 1; rw [pow_one] at h1
    have hle := hA (WithLp.toLp 2 (ZMod.dft2D.symm (Pi.single q₀ (1 : ℂ))))
    rw [h1] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hu_ne)
  · intro hG u
    have hmul_sq : (Nx * Ny : ℝ) * ‖A u‖ ^ 2 ≤ (Nx * Ny : ℝ) * ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← ZMod.sum_norm_dft2D_sq_eq,
        ← ZMod.sum_norm_dft2D_sq_eq]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [hdiag u q, norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (G q), hG q])
    have hsq : ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2 := le_of_mul_le_mul_left hmul_sq hN_pos
    nlinarith [norm_nonneg (A u), norm_nonneg u]

/-- Uniform 2D $\ell^2$-stability of iterates: if `∀ q, ‖G q‖ ≤ 1`, then `‖(A ^ n) u‖ ≤ ‖u‖`
for every step count `n` and initial datum `u`. -/
theorem norm_iterate_diagonalOp2D_le {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (A : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) →ₗ[ℂ] EuclideanSpace ℂ (ZMod Nx × ZMod Ny))
    {G : ZMod Nx × ZMod Ny → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) (q : ZMod Nx × ZMod Ny),
      ZMod.dft2D (WithLp.ofLp (A u)) q = G q * ZMod.dft2D (WithLp.ofLp u) q)
    (hG : ∀ q : ZMod Nx × ZMod Ny, ‖G q‖ ≤ 1)
    (n : ℕ) (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) :
    ‖(A ^ n) u‖ ≤ ‖u‖ := by
  have hstep := (norm_diagonalOp2D_le_iff A hdiag).mpr hG
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (hstep _).trans ih

/-- **2D exponential instability witness**: if `∃ q, 1 < ‖G q‖`, then the inverse 2D DFT mode
diverges exponentially to `+∞` under iteration of `A`. -/
theorem exists_norm_iterate_unbounded2D_of_one_lt {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (A : EuclideanSpace ℂ (ZMod Nx × ZMod Ny) →ₗ[ℂ] EuclideanSpace ℂ (ZMod Nx × ZMod Ny))
    {G : ZMod Nx × ZMod Ny → ℂ}
    (hdiag : ∀ (u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny)) (q : ZMod Nx × ZMod Ny),
      ZMod.dft2D (WithLp.ofLp (A u)) q = G q * ZMod.dft2D (WithLp.ofLp u) q)
    (hq : ∃ q : ZMod Nx × ZMod Ny, 1 < ‖G q‖) :
    ∃ u : EuclideanSpace ℂ (ZMod Nx × ZMod Ny),
      u ≠ 0 ∧ (∃ q : ZMod Nx × ZMod Ny, 1 < ‖G q‖ ∧ ∀ n : ℕ, ‖(A ^ n) u‖ = ‖G q‖ ^ n * ‖u‖) ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖(A ^ n) u‖) Filter.atTop Filter.atTop := by
  obtain ⟨q₀, hq₀⟩ := hq
  obtain ⟨hu_ne, hmode⟩ := norm_iterate_single_mode2D A hdiag q₀
  refine ⟨WithLp.toLp 2 (ZMod.dft2D.symm (Pi.single q₀ (1 : ℂ))), hu_ne,
    ⟨q₀, hq₀, hmode⟩, ?_⟩
  simp_rw [hmode]
  exact (tendsto_pow_atTop_atTop_of_one_lt hq₀).atTop_mul_const (norm_pos_iff.mpr hu_ne)

end Periodic2D

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Centered two-point finite-difference stencil `(1 / 2) • δ₁ - (1 / 2) • δ₋₁`. -/
noncomputable def centeredTwoPointStencil : ℤ →₀ ℝ :=
  (1 / 2 : ℝ) • Finsupp.single 1 1 - (1 / 2 : ℝ) • Finsupp.single (-1) 1

theorem centeredTwoPointStencil_def :
    centeredTwoPointStencil =
      (1 / 2 : ℝ) • Finsupp.single 1 1 - (1 / 2 : ℝ) • Finsupp.single (-1) 1 := rfl

/-- Backward two-point finite-difference stencil `δ₀ - δ₋₁`. -/
noncomputable def backwardTwoPointStencil : ℤ →₀ ℝ :=
  Finsupp.single 0 1 - Finsupp.single (-1) 1

theorem backwardTwoPointStencil_def :
    backwardTwoPointStencil = Finsupp.single 0 1 - Finsupp.single (-1) 1 := rfl

private lemma centeredTwoPointStencil_sum (g : ℤ → ℝ → ℝ) (hg0 : ∀ j, g j 0 = 0)
    (hgsub : ∀ j a b, g j (a - b) = g j a - g j b) :
    centeredTwoPointStencil.sum g = g 1 (1 / 2 : ℝ) - g (-1) (1 / 2 : ℝ) := by
  rw [centeredTwoPointStencil_def, Finsupp.sum_sub_index hgsub]
  have h1 : ((1 / 2 : ℝ) • Finsupp.single (1 : ℤ) (1 : ℝ)).sum g = g 1 (1 / 2 : ℝ) := by
    rw [Finsupp.sum_smul_index' hg0, Finsupp.sum_single_index (by rw [smul_zero, hg0])]; simp
  have h2 : ((1 / 2 : ℝ) • Finsupp.single (-1 : ℤ) (1 : ℝ)).sum g = g (-1) (1 / 2 : ℝ) := by
    rw [Finsupp.sum_smul_index' hg0, Finsupp.sum_single_index (by rw [smul_zero, hg0])]; simp
  rw [h1, h2]

private lemma backwardTwoPointStencil_sum (g : ℤ → ℝ → ℝ) (hg0 : ∀ j, g j 0 = 0)
    (hgsub : ∀ j a b, g j (a - b) = g j a - g j b) :
    backwardTwoPointStencil.sum g = g 0 1 - g (-1) 1 := by
  rw [backwardTwoPointStencil_def, Finsupp.sum_sub_index hgsub,
    Finsupp.sum_single_index (hg0 0), Finsupp.sum_single_index (hg0 (-1))]

/-- Positive witness: `centeredTwoPointStencil` achieves second-order accuracy
(`IsStencilDerivativeOrder centeredTwoPointStencil 2`). -/
theorem isStencilDerivativeOrder_centeredTwoPointStencil :
    IsStencilDerivativeOrder centeredTwoPointStencil 2 := by
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · rw [centeredTwoPointStencil_sum (fun _ c ↦ c) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; ring
  · rw [centeredTwoPointStencil_sum (fun j c ↦ c * (j : ℝ)) (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ sub_mul _ _ _)]; norm_num
  · have hm2 : m = 2 := by have := Finset.mem_Icc.mp hm; omega
    subst hm2
    rw [centeredTwoPointStencil_sum (fun j c ↦ c * (j : ℝ) ^ 2) (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ sub_mul _ _ _)]; norm_num

/-- Sharpness witness: `centeredTwoPointStencil` fails third-order accuracy
(`¬ IsStencilDerivativeOrder centeredTwoPointStencil 3`). -/
theorem not_isStencilDerivativeOrder_centeredTwoPointStencil_three :
    ¬ IsStencilDerivativeOrder centeredTwoPointStencil 3 := fun h ↦ by
  have h3 := h.2.2 3 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [centeredTwoPointStencil_sum (fun j c ↦ c * (j : ℝ) ^ 3) (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ sub_mul _ _ _)] at h3
  norm_num at h3

/-- The Fourier symbol of `centeredTwoPointStencil` is purely imaginary:
`stencilSymbol centeredTwoPointStencil θ = Complex.I * Complex.sin θ`. -/
theorem stencilSymbol_centeredTwoPointStencil (θ : ℝ) :
    stencilSymbol centeredTwoPointStencil θ = Complex.I * Complex.sin θ := by
  rw [centeredTwoPointStencil_def, stencilSymbol_sub, stencilSymbol_smul, stencilSymbol_smul,
    stencilSymbol_single, stencilSymbol_single]
  push_cast
  rw [show Complex.I * 1 * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show Complex.I * -1 * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring,
    Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Positive witness: `backwardTwoPointStencil` achieves first-order accuracy
(`IsStencilDerivativeOrder backwardTwoPointStencil 1`). -/
theorem isStencilDerivativeOrder_backwardTwoPointStencil_one :
    IsStencilDerivativeOrder backwardTwoPointStencil 1 := by
  refine ⟨?_, ?_, fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega⟩
  · rw [backwardTwoPointStencil_sum (fun _ c ↦ c) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; ring
  · rw [backwardTwoPointStencil_sum (fun j c ↦ c * (j : ℝ)) (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ sub_mul _ _ _)]; norm_num

/-- Negative witness: `backwardTwoPointStencil` fails second-order accuracy
(`¬ IsStencilDerivativeOrder backwardTwoPointStencil 2`). -/
theorem not_isStencilDerivativeOrder_backwardTwoPointStencil_two :
    ¬ IsStencilDerivativeOrder backwardTwoPointStencil 2 := fun h ↦ by
  have h2 := h.2.2 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [backwardTwoPointStencil_sum (fun j c ↦ c * (j : ℝ) ^ 2) (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ sub_mul _ _ _)] at h2
  norm_num at h2

private lemma stencilSymbol_backwardTwoPointStencil (θ : ℝ) :
    stencilSymbol backwardTwoPointStencil θ = 1 - Complex.exp (-Complex.I * θ) := by
  rw [backwardTwoPointStencil_def, stencilSymbol_sub, stencilSymbol_single, stencilSymbol_single]
  push_cast; simp [mul_neg]

private lemma euler_stencil_diag {N : ℕ} [NeZero N] (w : ℤ →₀ ℝ) (dt : ℝ) :
    let L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) := -periodicStencilOp N w
    let A : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N) :=
      LinearMap.withLpMap 2 (explicitStepLinearMap forwardEulerTableau L dt)
    let G : ZMod N → ℂ := fun m ↦
      1 - (dt : ℂ) * stencilSymbol w (2 * Real.pi * (m.val : ℝ) / N)
    ∀ (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N),
      ZMod.dft (WithLp.ofLp (A u)) m = G m * ZMod.dft (WithLp.ofLp u) m := by
  intro L A G u m
  have hL : ∀ (v : ZMod N → ℂ) (k : ZMod N),
      ZMod.dft (L v) k = (-stencilSymbol w (2 * Real.pi * (k.val : ℝ) / N)) * ZMod.dft v k :=
    fun v k ↦ by change ZMod.dft (-periodicStencilOp N w v) k = _; rw [map_neg, Pi.neg_apply,
      dft_periodicStencilOp]; ring
  have hA : WithLp.ofLp (A u) =
      forwardEulerTableau.explicitStep (fun v ↦ L v) dt (WithLp.ofLp u) := by simp [A]
  rw [hA, dft_explicitStep_linearAutonomousOrder forwardEulerTableau_isExplicit
    ButcherTableau.forwardEulerTableau_isLinearAutonomousOrder_one L _ hL dt (WithLp.ofLp u) m]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  congr 1; simp only [G]; ring

/-- **Concrete `ZMod 4` stability witness**: Forward Euler time-stepping with `dt = 1 / 2` on
`-periodicStencilOp 4 backwardTwoPointStencil` satisfies `‖G m‖ ≤ 1` for every mode `m : ZMod 4`
and is $\ell^2$-contractive for all iterates (`‖(A ^ n) u‖ ≤ ‖u‖`). -/
theorem euler_backwardTwoPoint_zmod4_stable :
    let L : (ZMod 4 → ℂ) →ₗ[ℂ] (ZMod 4 → ℂ) := -periodicStencilOp 4 backwardTwoPointStencil
    let A : EuclideanSpace ℂ (ZMod 4) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 4) :=
      LinearMap.withLpMap 2 (explicitStepLinearMap forwardEulerTableau L (1 / 2))
    let G : ZMod 4 → ℂ := fun m ↦
      1 - ((1 / 2 : ℝ) : ℂ) * stencilSymbol backwardTwoPointStencil (2 * Real.pi * (m.val : ℝ) / 4)
    (∀ m : ZMod 4, ‖G m‖ ≤ 1) ∧
      (∀ u : EuclideanSpace ℂ (ZMod 4), ‖A u‖ ≤ ‖u‖) ∧
        (∀ (n : ℕ) (u : EuclideanSpace ℂ (ZMod 4)), ‖(A ^ n) u‖ ≤ ‖u‖) := by
  intro L A G
  have hG : ∀ m : ZMod 4, ‖G m‖ ≤ 1 := by
    intro m
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    dsimp only [G]; rw [stencilSymbol_backwardTwoPointStencil]
    rcases hm with rfl | rfl | rfl | rfl
    · rw [show (0 : ZMod 4).val = 0 by rfl]; norm_num
    · rw [show (1 : ZMod 4).val = 1 by rfl,
        show -Complex.I * ((2 * Real.pi * ((1 : ℕ) : ℝ) / 4 : ℝ) : ℂ) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
      have hsq : ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (1 - ((0 : ℝ) + (-1 : ℝ) * Complex.I))‖ ^ 2 =
          (1 / 2 : ℝ) := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg ((1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (1 - ((0 : ℝ) + (-1 : ℝ) * Complex.I)))]
    · rw [show (2 : ZMod 4).val = 2 by rfl,
        show -Complex.I * ((2 * Real.pi * ((2 : ℕ) : ℝ) / 4 : ℝ) : ℂ) =
          -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_neg_pi_mul_I]
      norm_num
    · rw [show (3 : ZMod 4).val = 3 by rfl,
        show -Complex.I * ((2 * Real.pi * ((3 : ℕ) : ℝ) / 4 : ℝ) : ℂ) =
          ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, Real.sin_add_pi, Real.sin_pi_div_two]
      have hsq : ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (1 - ((-0 : ℝ) + (-(-1) : ℝ) * Complex.I))‖ ^ 2 =
          (1 / 2 : ℝ) := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg
        ((1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (1 - ((-0 : ℝ) + (-(-1) : ℝ) * Complex.I)))]
  have hdiag := euler_stencil_diag backwardTwoPointStencil (1 / 2 : ℝ) (N := 4)
  exact ⟨hG, (norm_diagonalOp_le_iff A hdiag).mpr hG, norm_iterate_diagonalOp_le A hdiag hG⟩

/-- **Concrete `ZMod 4` CFL instability witness**: Forward Euler time-stepping with `dt = 2` on
`-periodicStencilOp 4 backwardTwoPointStencil` produces Nyquist amplification `‖G 2‖ = 3 > 1`,
violating $\ell^2$-contractivity and producing exponentially growing iterates. -/
theorem euler_backwardTwoPoint_zmod4_unstable :
    let L : (ZMod 4 → ℂ) →ₗ[ℂ] (ZMod 4 → ℂ) := -periodicStencilOp 4 backwardTwoPointStencil
    let A : EuclideanSpace ℂ (ZMod 4) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 4) :=
      LinearMap.withLpMap 2 (explicitStepLinearMap forwardEulerTableau L 2)
    let G : ZMod 4 → ℂ := fun m ↦
      1 - (2 : ℂ) * stencilSymbol backwardTwoPointStencil (2 * Real.pi * (m.val : ℝ) / 4)
    1 < ‖G 2‖ ∧ ¬ (∀ u : EuclideanSpace ℂ (ZMod 4), ‖A u‖ ≤ ‖u‖) ∧
      ∃ u : EuclideanSpace ℂ (ZMod 4), u ≠ 0 ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖(A ^ n) u‖) Filter.atTop Filter.atTop := by
  intro L A G
  have hG2 : 1 < ‖G 2‖ := by
    dsimp only [G]
    rw [stencilSymbol_backwardTwoPointStencil, show (2 : ZMod 4).val = 2 by rfl,
      show -Complex.I * ((2 * Real.pi * ((2 : ℕ) : ℝ) / 4 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg_pi_mul_I]
    norm_num
  have hdiag := euler_stencil_diag backwardTwoPointStencil (2 : ℝ) (N := 4)
  have hnot : ¬ (∀ u : EuclideanSpace ℂ (ZMod 4), ‖A u‖ ≤ ‖u‖) := fun h ↦
    (not_le_of_gt hG2) ((norm_diagonalOp_le_iff A hdiag).mp h 2)
  obtain ⟨u, hu_ne, _, htend⟩ := exists_norm_iterate_unbounded_of_one_lt A hdiag ⟨2, hG2⟩
  exact ⟨hG2, hnot, u, hu_ne, htend⟩

/-- **Unconditional instability witness for Forward Euler + centered difference on `ZMod 4`**:
for every nonzero step `dt : ℝ`, mode `m = 1` has amplification factor `1 - dt * I` of modulus
`√(1 + dt ^ 2) > 1`, refuting $\ell^2$-contractivity and producing unbounded iterates. -/
theorem euler_centeredTwoPoint_zmod4_unstable {dt : ℝ} (hdt : dt ≠ 0) :
    let L : (ZMod 4 → ℂ) →ₗ[ℂ] (ZMod 4 → ℂ) := -periodicStencilOp 4 centeredTwoPointStencil
    let A : EuclideanSpace ℂ (ZMod 4) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 4) :=
      LinearMap.withLpMap 2 (explicitStepLinearMap forwardEulerTableau L dt)
    let G : ZMod 4 → ℂ := fun m ↦
      1 - (dt : ℂ) * stencilSymbol centeredTwoPointStencil (2 * Real.pi * (m.val : ℝ) / 4)
    1 < ‖G 1‖ ∧ ¬ (∀ u : EuclideanSpace ℂ (ZMod 4), ‖A u‖ ≤ ‖u‖) ∧
      ∃ u : EuclideanSpace ℂ (ZMod 4), u ≠ 0 ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖(A ^ n) u‖) Filter.atTop Filter.atTop := by
  intro L A G
  have hG1 : 1 < ‖G 1‖ := by
    dsimp only [G]
    rw [stencilSymbol_centeredTwoPointStencil, show (1 : ZMod 4).val = 1 by rfl,
      show 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, mul_one]
    have hsq : ‖1 - (dt : ℂ) * Complex.I‖ ^ 2 = 1 + dt ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hdt_sq : 0 < dt ^ 2 := sq_pos_of_ne_zero hdt
    nlinarith [norm_nonneg (1 - (dt : ℂ) * Complex.I)]
  have hdiag := euler_stencil_diag centeredTwoPointStencil dt (N := 4)
  have hnot : ¬ (∀ u : EuclideanSpace ℂ (ZMod 4), ‖A u‖ ≤ ‖u‖) := fun h ↦
    (not_le_of_gt hG1) ((norm_diagonalOp_le_iff A hdiag).mp h 1)
  obtain ⟨u, hu_ne, _, htend⟩ := exists_norm_iterate_unbounded_of_one_lt A hdiag ⟨1, hG1⟩
  exact ⟨hG1, hnot, u, hu_ne, htend⟩

end Witnesses

end NumericalAnalysis
