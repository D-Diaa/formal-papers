/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonlinear Boundary Spectral Problem for Degenerate Elliptic Operators

Reusable infrastructure for the nonlinear principal-eigenvalue boundary spectral problem
`M(γ) φ = 0` associated with boundary-degenerate elliptic operators
`L_y + z² α(y) ∂_z² + z β(y) ∂_z + z D_y ∂_z` acting on homogeneous test functions
`φ(y) z^γ`:

1. **Tilted boundary operator `M(γ)`** (`PaperLib.PDE.tiltedBoundaryOp`): algebraic evaluation,
   zero/unit parameter reductions, constant-function evaluation, and pointwise linearity.
2. **Feynman–Hellmann derivative identities** (`PaperLib.PDE.hasDerivAt_tiltedBoundaryOp`,
   `PaperLib.PDE.tiltedBoundaryOp_deriv_eq_of_eigen`,
   `PaperLib.PDE.deriv_principalEigenvalue_at_zero`): differentiating the principal eigenpair
   equation `M(γ) φ_γ = λ_γ φ_γ` and integrating at `γ = 0` against an invariant probability
   measure `μ` to obtain `λ'(0) = ∫ (β - α) dμ`.
3. **Root existence and minimum-point coercivity** (`PaperLib.PDE.exists_pos_root_of_deriv_neg`,
   `PaperLib.PDE.exists_neg_root_of_deriv_pos`, `PaperLib.PDE.le_eigenvalue_of_min_point`,
   `PaperLib.PDE.tendsto_eigenvalue_atTop_of_min_point`,
   `PaperLib.PDE.tendsto_eigenvalue_atBot_of_min_point`): intermediate-value existence of nonzero
   roots from the slope at `0` and quadratic growth from positive minimum points.
4. **Two-point optional-stopping uniqueness and eigenfunction normalization**
   (`PaperLib.PDE.unique_pos_root_of_twoPoint_comparison`,
   `PaperLib.PDE.unique_neg_root_of_twoPoint_comparison`,
   `PaperLib.PDE.eq_of_proportional_of_integral_eq`): proved under standard Lean axioms, uniqueness
   of positive and negative scaling exponents from two-sided convex-combination exit bounds, and
   normalization uniqueness of proportional eigenfunctions.
5. **Constant-ratio closed forms and trivial roots**
   (`PaperLib.PDE.tiltedBoundaryOp_of_ratio_eq_const`, `PaperLib.PDE.tiltedBoundaryOp_constRatio`,
   `PaperLib.PDE.tiltedBoundaryOp_zero_const_one`).

## Main definitions

* `PaperLib.PDE.tiltedBoundaryOp`: the tilted nonlinear boundary spectral operator `M(γ)`.

## Main results

* `PaperLib.PDE.tiltedBoundaryOp_def`, `PaperLib.PDE.tiltedBoundaryOp_apply`,
  `PaperLib.PDE.tiltedBoundaryOp_zero_param`, `PaperLib.PDE.tiltedBoundaryOp_one_param`,
  `PaperLib.PDE.tiltedBoundaryOp_const`, `PaperLib.PDE.tiltedBoundaryOp_add`,
  `PaperLib.PDE.tiltedBoundaryOp_smul`
* `PaperLib.PDE.hasDerivAt_tiltedBoundaryOp`, `PaperLib.PDE.tiltedBoundaryOp_deriv_eq_of_eigen`,
  `PaperLib.PDE.deriv_principalEigenvalue_at_zero`
* `PaperLib.PDE.exists_pos_root_of_deriv_neg`, `PaperLib.PDE.exists_neg_root_of_deriv_pos`,
  `PaperLib.PDE.le_eigenvalue_of_min_point`, `PaperLib.PDE.tendsto_eigenvalue_atTop_of_min_point`,
  `PaperLib.PDE.tendsto_eigenvalue_atBot_of_min_point`
* `PaperLib.PDE.unique_pos_root_of_twoPoint_comparison`,
  `PaperLib.PDE.unique_neg_root_of_twoPoint_comparison`,
  `PaperLib.PDE.eq_of_proportional_of_integral_eq`
* `PaperLib.PDE.tiltedBoundaryOp_of_ratio_eq_const`, `PaperLib.PDE.tiltedBoundaryOp_constRatio`,
  `PaperLib.PDE.tiltedBoundaryOp_zero_const_one`

## References

* G. M. Lieberman, *Boundary regularity for solutions of degenerate elliptic equations*,
  Nonlinear Analysis: Theory, Methods & Applications 12 (1988), no. 11, 1203–1219,
  DOI: `10.1016/0362-546x(88)90053-3`.
* G. Barles, *Nonlinear Neumann Boundary Conditions for Quasilinear Degenerate Elliptic Equations
  and Applications*, Journal of Differential Equations 154 (1999), no. 1, 191–224,
  DOI: `10.1006/jdeq.1998.3568`.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*,
  Graduate Studies in Mathematics 12, AMS, 1996, DOI: `10.1090/gsm/012`.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*,
  World Scientific, 1996, DOI: `10.1142/3302`.
* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993,
  DOI: `10.1007/978-1-4612-0895-2`.
* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*,
  AMS Colloquium Publications 43, 1995, DOI: `10.1090/coll/043`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open MeasureTheory Set Filter Topology

/-! ### Private calculus and asymptotic helpers -/

private lemma hasDerivAt_id_mul_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun γ ↦ γ * g γ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : (fun γ ↦ slope (fun t ↦ t * g t) 0 γ) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    simp only [slope_def_field, zero_mul, sub_zero]
    exact mul_div_cancel_left₀ (g γ) hγ
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm

private lemma hasDerivAt_const_mul_id (a γ₀ : ℝ) :
    HasDerivAt (fun γ : ℝ ↦ a * γ) a γ₀ := by
  have h : HasDerivAt (fun γ : ℝ ↦ a * γ) (a * 1) γ₀ := (hasDerivAt_id' γ₀).const_mul a
  rwa [mul_one] at h

private lemma hasDerivAt_quad_coeff (a γ₀ : ℝ) :
    HasDerivAt (fun γ : ℝ ↦ a * γ * (γ - 1)) (a * (2 * γ₀ - 1)) γ₀ := by
  have h1 : HasDerivAt (fun γ : ℝ ↦ a * γ) a γ₀ := hasDerivAt_const_mul_id a γ₀
  have h2 : HasDerivAt (fun γ : ℝ ↦ γ - 1) 1 γ₀ := (hasDerivAt_id' γ₀).sub_const 1
  have hprod := h1.fun_mul h2
  convert hprod using 1
  ring

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ r ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ r ^ p) 0 :=
    continuousAt_id.rpow_const (Or.inr hp.le)
  simpa only [Real.zero_rpow hp.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma not_twoPoint_comparison_of_pos_lt
    {γ₁ γ₂ z c₂ C₁ a₁ a₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hlt : γ₁ < γ₂) (hz : 0 < z)
    (hc₂ : 0 < c₂) (hC₁ : 0 ≤ C₁) (ha₁ : 0 < a₁)
    (hcomp : ∀ r R, 0 < r → r < z → z < R →
      ∃ p ∈ Icc (0 : ℝ) 1,
        a₁ * z ^ γ₁ ≤ C₁ * (r ^ γ₁ * (1 - p) + R ^ γ₁ * p) ∧
        c₂ * (r ^ γ₂ * (1 - p) + R ^ γ₂ * p) ≤ a₂ * z ^ γ₂) :
    False := by
  have hzγ₁ : 0 < z ^ γ₁ := Real.rpow_pos_of_pos hz γ₁
  have hε : 0 < a₁ * z ^ γ₁ := mul_pos ha₁ hzγ₁
  have hhalf : 0 < a₁ * z ^ γ₁ / 2 := half_pos hε
  have hr_tend : Tendsto (fun r : ℝ ↦ C₁ * r ^ γ₁) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_nhdsGT_zero hγ₁).const_mul C₁
  have hr_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), C₁ * r ^ γ₁ < a₁ * z ^ γ₁ / 2 :=
    hr_tend.eventually (Iio_mem_nhds hhalf)
  have hIoo_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 z := Ioo_mem_nhdsGT hz
  obtain ⟨r, ⟨hr_pos, hrz⟩, hr_lt⟩ := (hIoo_ev.and hr_ev).exists
  have hdiff_neg : γ₁ - γ₂ < 0 := sub_neg.mpr hlt
  have hR_rpow : Tendsto (fun R : ℝ ↦ R ^ (γ₁ - γ₂)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (neg_pos.mpr hdiff_neg) |>.congr fun R ↦ by rw [neg_neg]
  set K : ℝ := C₁ * a₂ * z ^ γ₂ / c₂
  have hR_tend : Tendsto (fun R : ℝ ↦ K * R ^ (γ₁ - γ₂)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR_rpow.const_mul K
  have hR_ev : ∀ᶠ R in atTop, K * R ^ (γ₁ - γ₂) < a₁ * z ^ γ₁ / 2 :=
    hR_tend.eventually (Iio_mem_nhds hhalf)
  obtain ⟨R, hRz, hR_lt⟩ := ((eventually_gt_atTop z).and hR_ev).exists
  have hR_pos : 0 < R := hz.trans hRz
  obtain ⟨p, hp, hup, hlow⟩ := hcomp r R hr_pos hrz hRz
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hRγ₂_pos : 0 < R ^ γ₂ := Real.rpow_pos_of_pos hR_pos γ₂
  have hc₂Rγ₂_pos : 0 < c₂ * R ^ γ₂ := mul_pos hc₂ hRγ₂_pos
  have hp_bound : p ≤ a₂ * z ^ γ₂ / (c₂ * R ^ γ₂) := by
    rw [le_div_iff₀ hc₂Rγ₂_pos]
    have hr_nonneg : 0 ≤ c₂ * (r ^ γ₂ * (1 - p)) :=
      mul_nonneg hc₂.le (mul_nonneg (Real.rpow_nonneg hr_pos.le γ₂) hp1)
    linarith
  have hterm1 : C₁ * (r ^ γ₁ * (1 - p)) ≤ C₁ * r ^ γ₁ := by
    apply mul_le_mul_of_nonneg_left _ hC₁
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr_pos.le γ₁) (by linarith)
  have hterm2 : C₁ * (R ^ γ₁ * p) ≤ K * R ^ (γ₁ - γ₂) := by
    have h1 : C₁ * (R ^ γ₁ * p) ≤ C₁ * (R ^ γ₁ * (a₂ * z ^ γ₂ / (c₂ * R ^ γ₂))) := by
      apply mul_le_mul_of_nonneg_left _ hC₁
      exact mul_le_mul_of_nonneg_left hp_bound (Real.rpow_nonneg hR_pos.le γ₁)
    have h2 : C₁ * (R ^ γ₁ * (a₂ * z ^ γ₂ / (c₂ * R ^ γ₂))) = K * R ^ (γ₁ - γ₂) := by
      rw [Real.rpow_sub hR_pos]
      dsimp only [K]
      field_simp [hc₂.ne', hRγ₂_pos.ne']
    exact h2 ▸ h1
  have hsum : a₁ * z ^ γ₁ ≤ C₁ * r ^ γ₁ + K * R ^ (γ₁ - γ₂) := by
    calc a₁ * z ^ γ₁
        ≤ C₁ * (r ^ γ₁ * (1 - p) + R ^ γ₁ * p) := hup
      _ = C₁ * (r ^ γ₁ * (1 - p)) + C₁ * (R ^ γ₁ * p) := mul_add _ _ _
      _ ≤ C₁ * r ^ γ₁ + K * R ^ (γ₁ - γ₂) := add_le_add hterm1 hterm2
  linarith [hsum]

/-! ### 1. Tilted elliptic boundary operator -/

/-- Tilted elliptic boundary operator
`M(γ) φ(y) = L_y φ(y) + α(y) γ (γ - 1) φ(y) + β(y) γ φ(y) + γ D_y φ(y)`,
arising from applying a homogeneous boundary-degenerate elliptic operator to `φ(y) z^γ`. -/
def tiltedBoundaryOp {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (γ : ℝ) (φ : S → ℝ) (y : S) : ℝ :=
  Ly φ y + α y * γ * (γ - 1) * φ y + β y * γ * φ y + γ * Dy φ y

/-- Definitional formula for `tiltedBoundaryOp` as a function on `S`. -/
theorem tiltedBoundaryOp_def {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (γ : ℝ) (φ : S → ℝ) :
    tiltedBoundaryOp Ly Dy α β γ φ =
      fun y ↦ Ly φ y + α y * γ * (γ - 1) * φ y + β y * γ * φ y + γ * Dy φ y := by
  rfl

@[grind =]
theorem tiltedBoundaryOp_apply {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (γ : ℝ) (φ : S → ℝ) (y : S) :
    tiltedBoundaryOp Ly Dy α β γ φ y =
      Ly φ y + α y * γ * (γ - 1) * φ y + β y * γ * φ y + γ * Dy φ y := by
  rfl

@[simp]
theorem tiltedBoundaryOp_zero_param {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (φ : S → ℝ) :
    tiltedBoundaryOp Ly Dy α β 0 φ = Ly φ := by
  ext y
  simp [tiltedBoundaryOp_apply]

/-- At `γ = 1`, the quadratic diffusion term vanishes:
`M(1) φ(y) = L_y φ(y) + β(y) φ(y) + D_y φ(y)`. -/
theorem tiltedBoundaryOp_one_param {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (φ : S → ℝ) (y : S) :
    tiltedBoundaryOp Ly Dy α β 1 φ y = Ly φ y + β y * φ y + Dy φ y := by
  simp [tiltedBoundaryOp_apply]

/-- On the constant function `1`, if `L_y 1 = 0` and `D_y 1 = 0`, then
`M(γ)(1)(y) = α(y) γ (γ - 1) + β(y) γ`. -/
theorem tiltedBoundaryOp_const {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (γ : ℝ) (hL : Ly (fun _ ↦ 1) = 0) (hD : Dy (fun _ ↦ 1) = 0) (y : S) :
    tiltedBoundaryOp Ly Dy α β γ (fun _ ↦ 1) y = α y * γ * (γ - 1) + β y * γ := by
  simp [tiltedBoundaryOp_apply, hL, hD]

/-- Additivity of `tiltedBoundaryOp` when `L_y` and `D_y` are additive on `φ, ψ`. -/
theorem tiltedBoundaryOp_add {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (γ : ℝ) (φ ψ : S → ℝ)
    (hL : Ly (φ + ψ) = Ly φ + Ly ψ) (hD : Dy (φ + ψ) = Dy φ + Dy ψ) :
    tiltedBoundaryOp Ly Dy α β γ (φ + ψ) =
      tiltedBoundaryOp Ly Dy α β γ φ + tiltedBoundaryOp Ly Dy α β γ ψ := by
  ext y
  simp only [tiltedBoundaryOp_apply, hL, hD, Pi.add_apply]
  ring

/-- Scalar homogeneity of `tiltedBoundaryOp` when `L_y` and `D_y` are homogeneous on `c • φ`. -/
theorem tiltedBoundaryOp_smul {S : Type*} (Ly Dy : (S → ℝ) → S → ℝ) (α β : S → ℝ)
    (γ c : ℝ) (φ : S → ℝ)
    (hL : Ly (c • φ) = c • Ly φ) (hD : Dy (c • φ) = c • Dy φ) :
    tiltedBoundaryOp Ly Dy α β γ (c • φ) = c • tiltedBoundaryOp Ly Dy α β γ φ := by
  ext y
  simp only [tiltedBoundaryOp_apply, hL, hD, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Feynman–Hellmann derivative identities -/

/-- Pointwise derivative of `γ ↦ M(γ) (φ γ) y` at an arbitrary parameter `γ₀`. -/
theorem hasDerivAt_tiltedBoundaryOp {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ} (α β : S → ℝ)
    {φ : ℝ → S → ℝ} {dφ : S → ℝ} {γ₀ : ℝ} {y : S}
    (hL_deriv : HasDerivAt (fun γ ↦ Ly (φ γ) y) (Ly dφ y) γ₀)
    (hD_deriv : HasDerivAt (fun γ ↦ Dy (φ γ) y) (Dy dφ y) γ₀)
    (hφ_deriv : HasDerivAt (fun γ ↦ φ γ y) (dφ y) γ₀) :
    HasDerivAt (fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y)
      (tiltedBoundaryOp Ly Dy α β γ₀ dφ y +
        (α y * (2 * γ₀ - 1) + β y) * φ γ₀ y + Dy (φ γ₀) y) γ₀ := by
  have hα := (hasDerivAt_quad_coeff (α y) γ₀).fun_mul hφ_deriv
  have hβ := (hasDerivAt_const_mul_id (β y) γ₀).fun_mul hφ_deriv
  have hD := (hasDerivAt_id' γ₀).fun_mul hD_deriv
  have hsum := ((hL_deriv.fun_add hα).fun_add hβ).fun_add hD
  have hfn :
      (fun γ ↦ Ly (φ γ) y + α y * γ * (γ - 1) * φ γ y + β y * γ * φ γ y + γ * Dy (φ γ) y) =
        fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y :=
    funext fun γ ↦ (tiltedBoundaryOp_apply Ly Dy α β γ (φ γ) y).symm
  rw [hfn] at hsum
  convert hsum using 1
  simp only [tiltedBoundaryOp_apply]
  ring

/-- Pointwise Feynman–Hellmann identity obtained by differentiating `M(γ) φ_γ = λ_γ φ_γ` at `γ₀`:
`M(γ₀) φ'_{γ₀} + (α (2 γ₀ - 1) + β) φ_{γ₀} + D_y φ_{γ₀} = λ'_{γ₀} φ_{γ₀} + λ_{γ₀} φ'_{γ₀}`. -/
theorem tiltedBoundaryOp_deriv_eq_of_eigen {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ} {α β : S → ℝ}
    {lam : ℝ → ℝ} {φ : ℝ → S → ℝ} {dφ : S → ℝ} {γ₀ dlam : ℝ} {y : S}
    (h_eig : ∀ γ, tiltedBoundaryOp Ly Dy α β γ (φ γ) y = lam γ * φ γ y)
    (hlam_deriv : HasDerivAt lam dlam γ₀)
    (hL_deriv : HasDerivAt (fun γ ↦ Ly (φ γ) y) (Ly dφ y) γ₀)
    (hD_deriv : HasDerivAt (fun γ ↦ Dy (φ γ) y) (Dy dφ y) γ₀)
    (hφ_deriv : HasDerivAt (fun γ ↦ φ γ y) (dφ y) γ₀) :
    tiltedBoundaryOp Ly Dy α β γ₀ dφ y + (α y * (2 * γ₀ - 1) + β y) * φ γ₀ y + Dy (φ γ₀) y =
      dlam * φ γ₀ y + lam γ₀ * dφ y := by
  have hlhs := hasDerivAt_tiltedBoundaryOp α β hL_deriv hD_deriv hφ_deriv
  have hrhs : HasDerivAt (fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y)
      (dlam * φ γ₀ y + lam γ₀ * dφ y) γ₀ := by
    have hmul := hlam_deriv.fun_mul hφ_deriv
    rwa [show (fun γ ↦ lam γ * φ γ y) = (fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y) from
      funext fun γ ↦ (h_eig γ).symm] at hmul
  exact hlhs.unique hrhs

/-- Integrated Feynman–Hellmann derivative formula at `γ = 0`:
if `μ` is an invariant probability measure for `L_y` (in the sense `∫ L_y dφ dμ = 0`),
`D_y 1 = 0`, and the eigenpair curve `(lam, φ)` satisfies `M(γ) φ_γ = λ_γ φ_γ` with
`φ 0 = 1` and `lam 0 = 0`, then `lam'(0) = ∫ (β - α) dμ`. -/
theorem deriv_principalEigenvalue_at_zero {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ]
    {Ly Dy : (S → ℝ) → S → ℝ} {α β : S → ℝ} {lam : ℝ → ℝ} {φ : ℝ → S → ℝ}
    {dφ : S → ℝ} {dlam : ℝ}
    (hL_int : ∫ y, Ly dφ y ∂μ = 0)
    (hD_one : Dy (fun _ ↦ 1) = 0)
    (h_eig : ∀ γ y, tiltedBoundaryOp Ly Dy α β γ (φ γ) y = lam γ * φ γ y)
    (hφ0 : φ 0 = fun _ ↦ 1)
    (hlam0 : lam 0 = 0)
    (hlam_deriv : HasDerivAt lam dlam 0)
    (hL_deriv : ∀ y, HasDerivAt (fun γ ↦ Ly (φ γ) y) (Ly dφ y) 0)
    (hφ_deriv : ∀ y, HasDerivAt (fun γ ↦ φ γ y) (dφ y) 0)
    (hD_cont : ∀ y, ContinuousAt (fun γ ↦ Dy (φ γ) y) 0)
    (hα_int : Integrable α μ) (hβ_int : Integrable β μ)
    (hLdφ_int : Integrable (Ly dφ) μ) :
    dlam = ∫ y, (β y - α y) ∂μ := by
  have hpt : ∀ y, Ly dφ y + (β y - α y) = dlam := by
    intro y
    have hα : HasDerivAt (fun γ ↦ α y * γ * (γ - 1) * φ γ y) (-α y) 0 := by
      have hprod := (hasDerivAt_quad_coeff (α y) 0).fun_mul (hφ_deriv y)
      convert hprod using 1
      rw [hφ0]
      ring
    have hβ : HasDerivAt (fun γ ↦ β y * γ * φ γ y) (β y) 0 := by
      have hprod := (hasDerivAt_const_mul_id (β y) 0).fun_mul (hφ_deriv y)
      convert hprod using 1
      rw [hφ0]
      ring
    have hD : HasDerivAt (fun γ ↦ γ * Dy (φ γ) y) 0 0 := by
      have h0 : Dy (φ 0) y = 0 := by simp [hφ0, hD_one]
      simpa only [h0] using hasDerivAt_id_mul_of_continuousAt (hD_cont y)
    have hlhs : HasDerivAt (fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y)
        (Ly dφ y + (β y - α y)) 0 := by
      have hsum := (((hL_deriv y).fun_add hα).fun_add hβ).fun_add hD
      have hfn :
          (fun γ ↦ Ly (φ γ) y + α y * γ * (γ - 1) * φ γ y + β y * γ * φ γ y + γ * Dy (φ γ) y) =
            fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y :=
        funext fun γ ↦ (tiltedBoundaryOp_apply Ly Dy α β γ (φ γ) y).symm
      rw [hfn] at hsum
      convert hsum using 1
      ring
    have hrhs : HasDerivAt (fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y) dlam 0 := by
      have hmul := hlam_deriv.fun_mul (hφ_deriv y)
      have hval : dlam * φ 0 y + lam 0 * dφ y = dlam := by
        rw [hφ0, hlam0]
        ring
      rw [hval] at hmul
      rwa [show (fun γ ↦ lam γ * φ γ y) = (fun γ ↦ tiltedBoundaryOp Ly Dy α β γ (φ γ) y) from
        funext fun γ ↦ (h_eig γ y).symm] at hmul
    exact hlhs.unique hrhs
  have hint_const : ∫ _ : S, dlam ∂μ = dlam := by
    simp [integral_const]
  calc dlam
      = ∫ _ : S, dlam ∂μ := hint_const.symm
    _ = ∫ y, (Ly dφ y + (β y - α y)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ (hpt y).symm)
    _ = (∫ y, Ly dφ y ∂μ) + ∫ y, (β y - α y) ∂μ := integral_add hLdφ_int (hβ_int.sub hα_int)
    _ = ∫ y, (β y - α y) ∂μ := by rw [hL_int, zero_add]

/-! ### 3. Principal eigenvalue root existence and minimum-point coercivity -/

/-- Existence of a strictly positive root via the intermediate value theorem:
if `lam` is continuous on `[0, ∞)` with `lam 0 = 0`, `lam'(0) < 0`, and `0 ≤ lam R` for some
`R > 0`, then there exists `γ > 0` with `lam γ = 0`. -/
theorem exists_pos_root_of_deriv_neg {lam : ℝ → ℝ} {dlam : ℝ}
    (hcont : ContinuousOn lam (Ici 0)) (h0 : lam 0 = 0)
    (hderiv : HasDerivAt lam dlam 0) (hdlam : dlam < 0)
    (hR : ∃ R > 0, 0 ≤ lam R) :
    ∃ γ > 0, lam γ = 0 := by
  obtain ⟨R, hR_pos, hlamR⟩ := hR
  have hslope : Tendsto (fun t : ℝ ↦ slope lam 0 t) (𝓝[>] 0) (𝓝 dlam) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
  have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope lam 0 t < 0 :=
    hslope.eventually (Iio_mem_nhds hdlam)
  have hIoo_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 R := Ioo_mem_nhdsGT hR_pos
  obtain ⟨δ, ⟨hδ_pos, hδR⟩, hδ_slope⟩ := (hIoo_ev.and hneg_ev).exists
  have hlamδ : lam δ < 0 := by
    rw [slope_def_field, h0, sub_zero, sub_zero, div_lt_iff₀ hδ_pos, zero_mul] at hδ_slope
    exact hδ_slope
  have hcont_Icc : ContinuousOn lam (Icc δ R) :=
    hcont.mono fun x hx ↦ hδ_pos.le.trans hx.1
  have h0_mem : (0 : ℝ) ∈ Icc (lam δ) (lam R) := ⟨hlamδ.le, hlamR⟩
  obtain ⟨γ, hγ_mem, hγ_zero⟩ := intermediate_value_Icc hδR.le hcont_Icc h0_mem
  exact ⟨γ, hδ_pos.trans_le hγ_mem.1, hγ_zero⟩

/-- Existence of a strictly negative root via the intermediate value theorem:
if `lam` is continuous on `(-∞, 0]` with `lam 0 = 0`, `0 < lam'(0)`, and `0 ≤ lam R` for some
`R < 0`, then there exists `γ < 0` with `lam γ = 0`. -/
theorem exists_neg_root_of_deriv_pos {lam : ℝ → ℝ} {dlam : ℝ}
    (hcont : ContinuousOn lam (Iic 0)) (h0 : lam 0 = 0)
    (hderiv : HasDerivAt lam dlam 0) (hdlam : 0 < dlam)
    (hR : ∃ R < 0, 0 ≤ lam R) :
    ∃ γ < 0, lam γ = 0 := by
  let g : ℝ → ℝ := fun t ↦ lam (-t)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hcont.comp continuous_neg.continuousOn fun t ht ↦ neg_nonpos.mpr ht
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hg_deriv : HasDerivAt g (-dlam) 0 := by
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
    have hcomp : HasDerivAt (fun t : ℝ ↦ lam (-t)) (dlam * (-1)) 0 :=
      (show HasDerivAt lam dlam (-0) by simpa only [neg_zero] using hderiv).comp 0 hneg
    rwa [mul_neg_one] at hcomp
  obtain ⟨R, hR_neg, hlamR⟩ := hR
  have hgR : ∃ R' > 0, 0 ≤ g R' := ⟨-R, neg_pos.mpr hR_neg, by simpa [g] using hlamR⟩
  obtain ⟨γ', hγ'_pos, hγ'_zero⟩ :=
    exists_pos_root_of_deriv_neg hg_cont hg0 hg_deriv (neg_lt_zero.mpr hdlam) hgR
  exact ⟨-γ', neg_lt_zero.mpr hγ'_pos, hγ'_zero⟩

/-- Pointwise eigenvalue lower bound at a positive minimum point `y₀` where `L_y φ(y₀) ≥ 0` and
`D_y φ(y₀) = 0`: `α(y₀) γ (γ - 1) + β(y₀) γ ≤ lam`. -/
theorem le_eigenvalue_of_min_point {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ} {α β : S → ℝ}
    {γ lam : ℝ} {φ : S → ℝ} {y₀ : S}
    (hφ_pos : 0 < φ y₀) (hL_nonneg : 0 ≤ Ly φ y₀) (hD_zero : Dy φ y₀ = 0)
    (h_eig : tiltedBoundaryOp Ly Dy α β γ φ y₀ = lam * φ y₀) :
    α y₀ * γ * (γ - 1) + β y₀ * γ ≤ lam := by
  rw [tiltedBoundaryOp_apply, hD_zero, mul_zero, add_zero] at h_eig
  have hmul : (α y₀ * γ * (γ - 1) + β y₀ * γ) * φ y₀ ≤ lam * φ y₀ := by
    linarith
  exact le_of_mul_le_mul_right hmul hφ_pos

/-- Quadratic coercivity as `γ → +∞` from a uniform positive lower bound `α ≥ α₀ > 0`,
bounded drift `|β| ≤ B`, and positive minimum points `y₀` for each eigenfunction `φ γ`. -/
theorem tendsto_eigenvalue_atTop_of_min_point {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ}
    {α β : S → ℝ} {lam : ℝ → ℝ} {φ : ℝ → S → ℝ} {α₀ B : ℝ}
    (hα₀ : 0 < α₀) (hα : ∀ y, α₀ ≤ α y) (hβ : ∀ y, |β y| ≤ B)
    (hmin : ∀ γ, ∃ y₀, 0 < φ γ y₀ ∧ 0 ≤ Ly (φ γ) y₀ ∧ Dy (φ γ) y₀ = 0 ∧
      tiltedBoundaryOp Ly Dy α β γ (φ γ) y₀ = lam γ * φ γ y₀) :
    Tendsto lam atTop atTop := by
  have hquad : Tendsto (fun γ : ℝ ↦ γ * (α₀ * (γ - 1) - B)) atTop atTop := by
    have hlin : Tendsto (fun γ : ℝ ↦ α₀ * (γ - 1) - B) atTop atTop :=
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hα₀).atTop_add tendsto_const_nhds
    exact tendsto_id.atTop_mul_atTop₀ hlin
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ hγ
  obtain ⟨y₀, hφ_pos, hL_nn, hD_z, h_eig⟩ := hmin γ
  have hle := le_eigenvalue_of_min_point hφ_pos hL_nn hD_z h_eig
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hγ_sub : 0 ≤ γ - 1 := sub_nonneg.mpr hγ
  have h1 : α₀ * γ * (γ - 1) ≤ α y₀ * γ * (γ - 1) := by
    have h := mul_le_mul_of_nonneg_right (hα y₀) (mul_nonneg hγ0 hγ_sub)
    linarith
  have h2 : -B * γ ≤ β y₀ * γ :=
    mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hβ y₀)) hγ0
  linarith

/-- Quadratic coercivity as `γ → -∞` from a uniform positive lower bound `α ≥ α₀ > 0`,
bounded drift `|β| ≤ B`, and positive minimum points `y₀` for each eigenfunction `φ γ`. -/
theorem tendsto_eigenvalue_atBot_of_min_point {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ}
    {α β : S → ℝ} {lam : ℝ → ℝ} {φ : ℝ → S → ℝ} {α₀ B : ℝ}
    (hα₀ : 0 < α₀) (hα : ∀ y, α₀ ≤ α y) (hβ : ∀ y, |β y| ≤ B)
    (hmin : ∀ γ, ∃ y₀, 0 < φ γ y₀ ∧ 0 ≤ Ly (φ γ) y₀ ∧ Dy (φ γ) y₀ = 0 ∧
      tiltedBoundaryOp Ly Dy α β γ (φ γ) y₀ = lam γ * φ γ y₀) :
    Tendsto lam atBot atTop := by
  have hquad : Tendsto (fun γ : ℝ ↦ (-γ) * (α₀ * (-γ + 1) - B)) atBot atTop := by
    have hneg : Tendsto (fun γ : ℝ ↦ -γ) atBot atTop := tendsto_neg_atBot_atTop
    have hlin : Tendsto (fun γ : ℝ ↦ α₀ * (-γ + 1) - B) atBot atTop :=
      ((hneg.atTop_add tendsto_const_nhds).const_mul_atTop hα₀).atTop_add tendsto_const_nhds
    exact hneg.atTop_mul_atTop₀ hlin
  refine tendsto_atTop_mono' atBot ?_ hquad
  filter_upwards [eventually_le_atBot (0 : ℝ)] with γ hγ
  obtain ⟨y₀, hφ_pos, hL_nn, hD_z, h_eig⟩ := hmin γ
  have hle := le_eigenvalue_of_min_point hφ_pos hL_nn hD_z h_eig
  have hγ_prod : 0 ≤ γ * (γ - 1) := mul_nonneg_of_nonpos_of_nonpos hγ (by linarith)
  have h1 : α₀ * γ * (γ - 1) ≤ α y₀ * γ * (γ - 1) := by
    have h := mul_le_mul_of_nonneg_right (hα y₀) hγ_prod
    linarith
  have h2 : B * γ ≤ β y₀ * γ :=
    mul_le_mul_of_nonpos_right (le_of_abs_le (hβ y₀)) hγ
  linarith

/-! ### 4. Two-point optional-stopping uniqueness and eigenfunction normalization -/

/-- Under standard Lean axioms, uniqueness of positive scaling exponents `γ₁, γ₂ > 0` from
two-sided convex
exit-distribution bounds: if for every `0 < r < z < R` there exists `p ∈ [0, 1]` satisfying
both upper and lower comparison inequalities for `(γ₁, a₁)` and `(γ₂, a₂)`, then `γ₁ = γ₂`. -/
theorem unique_pos_root_of_twoPoint_comparison
    {γ₁ γ₂ z c₁ C₁ c₂ C₂ a₁ a₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hz : 0 < z)
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcomp : ∀ r R, 0 < r → r < z → z < R →
      ∃ p ∈ Icc (0 : ℝ) 1,
        c₁ * (r ^ γ₁ * (1 - p) + R ^ γ₁ * p) ≤ a₁ * z ^ γ₁ ∧
        a₁ * z ^ γ₁ ≤ C₁ * (r ^ γ₁ * (1 - p) + R ^ γ₁ * p) ∧
        c₂ * (r ^ γ₂ * (1 - p) + R ^ γ₂ * p) ≤ a₂ * z ^ γ₂ ∧
        a₂ * z ^ γ₂ ≤ C₂ * (r ^ γ₂ * (1 - p) + R ^ γ₂ * p)) :
    γ₁ = γ₂ := by
  rcases lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
  · exfalso
    exact not_twoPoint_comparison_of_pos_lt hγ₁ hlt hz hc₂ hC₁ ha₁ fun r R hr hrz hRz ↦ by
      obtain ⟨p, hp, _, hup₁, hlow₂, _⟩ := hcomp r R hr hrz hRz
      exact ⟨p, hp, hup₁, hlow₂⟩
  · exact heq
  · exfalso
    exact not_twoPoint_comparison_of_pos_lt hγ₂ hgt hz hc₁ hC₂ ha₂ fun r R hr hrz hRz ↦ by
      obtain ⟨p, hp, hlow₁, _, _, hup₂⟩ := hcomp r R hr hrz hRz
      exact ⟨p, hp, hup₂, hlow₁⟩

/-- Under standard Lean axioms, uniqueness of negative scaling exponents `γ₁, γ₂ < 0` from
two-sided convex
exit-distribution bounds: dual to `unique_pos_root_of_twoPoint_comparison` under inversion
`t ↦ t⁻¹` and `p ↦ 1 - p`. -/
theorem unique_neg_root_of_twoPoint_comparison
    {γ₁ γ₂ z c₁ C₁ c₂ C₂ a₁ a₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : γ₂ < 0) (hz : 0 < z)
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcomp : ∀ r R, 0 < r → r < z → z < R →
      ∃ p ∈ Icc (0 : ℝ) 1,
        c₁ * (r ^ γ₁ * (1 - p) + R ^ γ₁ * p) ≤ a₁ * z ^ γ₁ ∧
        a₁ * z ^ γ₁ ≤ C₁ * (r ^ γ₁ * (1 - p) + R ^ γ₁ * p) ∧
        c₂ * (r ^ γ₂ * (1 - p) + R ^ γ₂ * p) ≤ a₂ * z ^ γ₂ ∧
        a₂ * z ^ γ₂ ≤ C₂ * (r ^ γ₂ * (1 - p) + R ^ γ₂ * p)) :
    γ₁ = γ₂ := by
  have hinv : -γ₁ = -γ₂ := by
    refine unique_pos_root_of_twoPoint_comparison (neg_pos.mpr hγ₁) (neg_pos.mpr hγ₂)
      (inv_pos.mpr hz) hc₁ hC₁ hc₂ hC₂ ha₁ ha₂ fun r' R' hr' hr'z hzR' ↦ ?_
    have hR'_pos : 0 < R' := (inv_pos.mpr hz).trans hzR'
    have hr_pos : 0 < R'⁻¹ := inv_pos.mpr hR'_pos
    have hrz : R'⁻¹ < z := by
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hz) hzR'
    have hzR : z < r'⁻¹ := by
      simpa only [inv_inv] using inv_strictAnti₀ hr' hr'z
    obtain ⟨p, hp, hlow₁, hup₁, hlow₂, hup₂⟩ := hcomp R'⁻¹ r'⁻¹ hr_pos hrz hzR
    refine ⟨1 - p, ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩, ?_⟩
    have hrewrite : ∀ γ : ℝ,
        r' ^ (-γ) * (1 - (1 - p)) + R' ^ (-γ) * (1 - p) =
          R'⁻¹ ^ γ * (1 - p) + r'⁻¹ ^ γ * p := fun γ ↦ by
      rw [Real.inv_rpow hr'.le, Real.inv_rpow hR'_pos.le, Real.rpow_neg hr'.le,
        Real.rpow_neg hR'_pos.le]
      ring
    have hz_eq : ∀ γ : ℝ, z⁻¹ ^ (-γ) = z ^ γ := fun γ ↦ by
      rw [Real.inv_rpow hz.le, Real.rpow_neg hz.le, inv_inv]
    simpa only [hrewrite, hz_eq] using ⟨hlow₁, hup₁, hlow₂, hup₂⟩
  linarith

/-- Normalization uniqueness for proportional eigenfunctions: if `φ₂ = c • φ₁` and
`∫ φ₁ dμ = ∫ φ₂ dμ ≠ 0`, then `φ₁ = φ₂`. -/
theorem eq_of_proportional_of_integral_eq {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {φ₁ φ₂ : S → ℝ} {c : ℝ}
    (hprop : φ₂ = c • φ₁)
    (h1 : ∫ y, φ₁ y ∂μ ≠ 0)
    (heq : ∫ y, φ₁ y ∂μ = ∫ y, φ₂ y ∂μ) :
    φ₁ = φ₂ := by
  have h : ∫ y, φ₂ y ∂μ = c * ∫ y, φ₁ y ∂μ := by
    simpa only [hprop, Pi.smul_apply, smul_eq_mul] using integral_const_mul c φ₁
  have hmul : c * ∫ y, φ₁ y ∂μ = 1 * ∫ y, φ₁ y ∂μ := by
    rw [one_mul, ← h, ← heq]
  have hc : c = 1 := mul_right_cancel₀ h1 hmul
  simp [hprop, hc]

/-! ### 5. Constant-ratio closed forms and trivial-root witnesses -/

/-- Constant-ratio closed-form solution: if `L_y 1 = 0`, `D_y 1 = 0`, and `β(y) = r * α(y)`
for a constant `r : ℝ`, then `γ = 1 - r` and `φ ≡ 1` solve `M(γ) φ = 0` identically. -/
theorem tiltedBoundaryOp_of_ratio_eq_const {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ}
    (α : S → ℝ) (r : ℝ)
    (hL : Ly (fun _ ↦ 1) = 0) (hD : Dy (fun _ ↦ 1) = 0) :
    tiltedBoundaryOp Ly Dy α (fun y ↦ r * α y) (1 - r) (fun _ ↦ 1) = 0 := by
  ext y
  rw [tiltedBoundaryOp_const Ly Dy α (fun y ↦ r * α y) (1 - r) hL hD y, Pi.zero_apply]
  ring

/-- Constant-coefficient closed-form solution and sign characterization:
if `L_y 1 = 0`, `D_y 1 = 0`, and `α₀ ≠ 0`, then `γ = 1 - β₀ / α₀` and `φ ≡ 1` solve
`M(γ) φ = 0`, and `γ > 0` iff `(α₀ > 0 ∧ β₀ < α₀) ∨ (α₀ < 0 ∧ α₀ < β₀)`. -/
theorem tiltedBoundaryOp_constRatio {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ}
    {α₀ β₀ : ℝ} (hL : Ly (fun _ ↦ 1) = 0) (hD : Dy (fun _ ↦ 1) = 0) (hα₀ : α₀ ≠ 0) :
    tiltedBoundaryOp Ly Dy (fun _ ↦ α₀) (fun _ ↦ β₀) (1 - β₀ / α₀) (fun _ ↦ 1) = 0 ∧
      (0 < 1 - β₀ / α₀ ↔ (0 < α₀ ∧ β₀ < α₀) ∨ (α₀ < 0 ∧ α₀ < β₀)) := by
  constructor
  · have hβ : (fun _ : S ↦ β₀) = fun y ↦ (β₀ / α₀) * (fun _ : S ↦ α₀) y := by
      ext _; exact (div_mul_cancel₀ β₀ hα₀).symm
    rw [hβ]
    exact tiltedBoundaryOp_of_ratio_eq_const (fun _ ↦ α₀) (β₀ / α₀) hL hD
  · rw [sub_pos]
    rcases lt_or_gt_of_ne hα₀ with hneg | hpos
    · rw [div_lt_one_of_neg hneg]
      exact ⟨fun h ↦ Or.inr ⟨hneg, h⟩,
        fun h ↦ h.elim (fun ⟨h', _⟩ ↦ False.elim (lt_asymm hneg h')) And.right⟩
    · rw [div_lt_one hpos]
      exact ⟨fun h ↦ Or.inl ⟨hpos, h⟩,
        fun h ↦ h.elim And.right (fun ⟨h', _⟩ ↦ False.elim (lt_asymm hpos h'))⟩

/-- Trivial root at `γ = 0`: whenever `L_y 1 = 0`, the constant eigenfunction `φ ≡ 1` solves
`M(0) φ = 0` for arbitrary coefficients `α, β` and operator `D_y`, showing why `γ ≠ 0` is
necessary for uniqueness of roots. -/
theorem tiltedBoundaryOp_zero_const_one {S : Type*} {Ly Dy : (S → ℝ) → S → ℝ}
    (α β : S → ℝ) (hL : Ly (fun _ ↦ 1) = 0) :
    tiltedBoundaryOp Ly Dy α β 0 (fun _ ↦ 1) = 0 := by
  simp [hL]

/- Concrete nontrivial example on `ℝ` with `L_y = 0`, `D_y = 0`, `α ≡ 1`, `β ≡ 0`, and
`μ = Measure.dirac 0`: both the trivial root `γ = 0` and the nontrivial positive root `γ = 1`
solve `M(γ)(1) = 0`, while `λ(γ) = γ (γ - 1)` satisfies `deriv_principalEigenvalue_at_zero`. -/
example :
    let Ly : (ℝ → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let Dy : (ℝ → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0
    tiltedBoundaryOp Ly Dy α β 0 (fun _ ↦ 1) = 0 ∧
      tiltedBoundaryOp Ly Dy α β 1 (fun _ ↦ 1) = 0 ∧
      HasDerivAt (fun γ : ℝ ↦ γ * (γ - 1)) (∫ y, (β y - α y) ∂(Measure.dirac (0 : ℝ))) 0 := by
  refine ⟨tiltedBoundaryOp_zero_const_one (fun _ ↦ 1) (fun _ ↦ 0) rfl, ?_, ?_⟩
  · have h := (tiltedBoundaryOp_constRatio (S := ℝ) (Ly := fun _ _ ↦ 0) (Dy := fun _ _ ↦ 0)
      (α₀ := 1) (β₀ := 0) rfl rfl one_ne_zero).1
    simpa only [zero_div, sub_zero] using h
  · have hd : HasDerivAt (fun γ : ℝ ↦ γ * (γ - 1)) (-1) 0 := by
      simpa only [one_mul, mul_zero, zero_sub] using hasDerivAt_quad_coeff 1 0
    have hfh := deriv_principalEigenvalue_at_zero (μ := Measure.dirac (0 : ℝ))
      (Ly := fun _ _ ↦ 0) (Dy := fun _ _ ↦ 0) (α := fun _ ↦ 1) (β := fun _ ↦ 0)
      (lam := fun γ ↦ γ * (γ - 1)) (φ := fun _ _ ↦ 1) (dφ := fun _ ↦ 0) (dlam := -1)
      (by simp) rfl (fun γ y ↦ by simp [tiltedBoundaryOp_apply]) rfl (by ring) hd
      (fun _ ↦ hasDerivAt_const 0 0) (fun _ ↦ hasDerivAt_const 0 1)
      (fun _ ↦ continuousAt_const) (integrable_const 1) (integrable_const 0) (integrable_const 0)
    rwa [← hfh]

end PaperLib.PDE

end

end
