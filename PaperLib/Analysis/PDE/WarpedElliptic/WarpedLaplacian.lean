/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import PaperLib.Analysis.PDE.WarpedElliptic.Separation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Warped-Product Laplace–Beltrami Operator and Pseudo-Radial Separation

PDE infrastructure for the true $N$-dimensional warped-product Laplace–Beltrami operator on
$(I \times S, g)$ with metric $g = a(r)^2\, dr^2 + b(r)^2\, g_S$, the semilinear elliptic equation
$\Delta^g_{\mathrm{LB}} u = \varepsilon u |u|^{q-1}$, the exact if-and-only-if separation
equivalence for non-radial pseudo-radial (separable) solutions $u(r, \sigma) = h(r) w(\sigma)$, and
two-dimensional conformal and constant-curvature geometric classifications.

## Main definitions

- `PaperLib.PDE.IsWarpedMetricOn`, `PaperLib.PDE.warpedRatio`, `PaperLib.PDE.warpedRadialLBOp`,
  `PaperLib.PDE.warpedLaplacianLB`, `PaperLib.PDE.warpedLaplacian2D`,
  `PaperLib.PDE.paperWarpedRadialOp`, `PaperLib.PDE.paperWarpedLaplacian`,
  `PaperLib.PDE.IsPseudoRadialOn`, `PaperLib.PDE.IsRadialOn`,
  `PaperLib.PDE.IsNonRadialPseudoRadialOn`, `PaperLib.PDE.IsWarpedSemilinearSolOn`,
  `PaperLib.PDE.IsPseudoRadialSolOn`, `PaperLib.PDE.IsNonRadialPseudoRadialSolOn`,
  `PaperLib.PDE.IsSphereSemilinearSol`, `PaperLib.PDE.IsNonconstantSphereSemilinearSol`,
  `PaperLib.PDE.warpedRadialProfile`, `PaperLib.PDE.SatisfiesWarpedMetricConditionOn`,
  `PaperLib.PDE.SatisfiesWarpedMetricCondition2DOn`, `PaperLib.PDE.IsPeriodicMode`.

## Main results

- **Metric & operators**: `PaperLib.PDE.isWarpedMetricOn_iff_differentiableAt`,
  `PaperLib.PDE.deriv_warpedRatio_eq`, `PaperLib.PDE.warpedRadialLBOp_eq_factored`,
  `PaperLib.PDE.warpedRadialLBOp_eq_divergence`,
  `PaperLib.PDE.warpedLaplacianLB_eq_inv_a_sq_mul_of_ne_zero`,
  `PaperLib.PDE.warpedLaplacianLB_eq_inv_a_sq_mul`,
  `PaperLib.PDE.warpedLaplacianLB_two_eq_warpedLaplacian2D`,
  `PaperLib.PDE.warpedRadialLBOp_two_eq_mul_deriv`.
- **Higher-dimensional discrepancy**: `PaperLib.PDE.warpedRadialLBOp_sub_paperWarpedRadialOp`,
  `PaperLib.PDE.warpedLaplacianLB_sub_paperWarpedLaplacian`,
  `PaperLib.PDE.warpedRadialLBOp_two_eq_paperWarpedRadialOp`,
  `PaperLib.PDE.warpedRadialLBOp_eq_paperWarpedRadialOp_of_deriv_a_zero`,
  `PaperLib.PDE.warpedRadialLBOp_eq_paperWarpedRadialOp_iff_or`,
  `PaperLib.PDE.warpedRadialLBOp_eq_paperWarpedRadialOp_iff`,
  `PaperLib.PDE.warpedLaplacianLB_eq_paperWarpedLaplacian_iff_or`,
  `PaperLib.PDE.warpedLaplacianLB_two_eq_paperWarpedLaplacian`,
  `PaperLib.PDE.exists_warpedLaplacianLB_ne_paperWarpedLaplacian`.
- **Predicates & profiles**: `PaperLib.PDE.isNonRadialPseudoRadialOn_iff_exists`,
  `PaperLib.PDE.IsWarpedSemilinearSolOn.neg`,
  `PaperLib.PDE.isAngularODESol_iff_isSphereSemilinearSol`,
  `PaperLib.PDE.sq_mul_signedPow_warpedRadialProfile`,
  `PaperLib.PDE.inv_sq_mul_warpedRadialProfile`, `PaperLib.PDE.hasDerivAt_warpedRadialProfile`,
  `PaperLib.PDE.satisfiesWarpedMetricConditionOn_two_iff`,
  `PaperLib.PDE.isPeriodicMode_sin_mul`, `PaperLib.PDE.isPeriodicMode_cos_mul`.
- **Separation equivalence**: `PaperLib.PDE.separable_pde_eq_of_isWarpedSemilinearSolOn`,
  `PaperLib.PDE.isNonRadialPseudoRadialSolOn_warpedRadialProfile_mul`,
  `PaperLib.PDE.exists_warpedMetricCondition_and_sphereSol_of_nonRadial`,
  `PaperLib.PDE.unique_mu_of_satisfiesWarpedMetricConditionOn`,
  `PaperLib.PDE.unique_angular_profile_of_factorization`,
  `PaperLib.PDE.exists_nonRadialPseudoRadialSolOn_iff`,
  `PaperLib.PDE.exists_nonRadialPseudoRadialSolOn_two_iff`,
  `PaperLib.PDE.exists_nonRadialPseudoRadialSolOn_mode_iff`.
- **2D geometric classifications**:
  `PaperLib.PDE.satisfiesWarpedMetricCondition2DOn_conformalEuclidean_iff`,
  `PaperLib.PDE.satisfiesWarpedMetricCondition2DOn_conformalCylindrical_iff`,
  `PaperLib.PDE.satisfiesWarpedMetricCondition2DOn_geodesicPolar_iff`,
  `PaperLib.PDE.satisfiesWarpedMetricCondition2DOn_euclideanPlane_iff`,
  `PaperLib.PDE.satisfiesWarpedMetricCondition2DOn_roundSphere_iff`,
  `PaperLib.PDE.satisfiesWarpedMetricCondition2DOn_hyperbolicPlane_iff`.

## References

- J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018.
  DOI: `10.1007/978-3-319-91755-9`.
- A. L. Besse, *Einstein Manifolds*, Springer, 1987. DOI: `10.1007/978-3-540-74311-8`.
- E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, AMS, 2000.
  DOI: `10.1090/cln/005`.
- T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer, 1998.
  DOI: `10.1007/978-3-662-13006-3`.
- J. Cheeger and T. H. Colding, *Lower Bounds on Ricci Curvature and the Almost Rigidity of
  Warped Products*, Ann. of Math. 144 (1996), 189–237. DOI: `10.2307/2118589`.
-/

public section

namespace PaperLib.PDE

open Filter Set Topology

private lemma b_rpow_eq_mul_shift {x q : ℝ} (hx : 0 < x) (hq : q ≠ 1) :
    x ^ (2 / (1 - q)) = x * x ^ ((1 + q) / (1 - q)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [show 2 / (1 - q) = 1 + (1 + q) / (1 - q) by field_simp [h1q]; ring,
    Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_const_mul_c2 {c : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h1 : HasDerivAt f (deriv f t) t) (h2 : HasDerivAt (deriv f) (deriv (deriv f) t) t) :
    HasDerivAt (fun s ↦ c * f s) (deriv (fun s ↦ c * f s) t) t ∧
      HasDerivAt (deriv (fun s ↦ c * f s)) (deriv (deriv (fun s ↦ c * f s)) t) t := by
  have hd1 := h1.const_mul c
  have hdm : deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s :=
    funext fun _ ↦ deriv_const_mul_field c
  refine ⟨by rwa [← hd1.deriv] at hd1, ?_⟩
  rw [hdm]; have hd2 := h2.const_mul c; rwa [← hd2.deriv] at hd2

/-! ### 1. Metric, Ratio, True Laplace–Beltrami Operator, and Discrepancy Analysis -/

section MetricAndOperators

/-- Regularity and positivity condition for a warped-product metric `g = a(r)² dr² + b(r)² g_S` on
`I ⊆ ℝ`: both `a` and `b` are strictly positive and differentiable (via `HasDerivAt`) on `I`. -/
def IsWarpedMetricOn (I : Set ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ r ∈ I, 0 < a r ∧ 0 < b r ∧ HasDerivAt a (deriv a r) r ∧ HasDerivAt b (deriv b r) r
theorem isWarpedMetricOn_def (I : Set ℝ) (a b : ℝ → ℝ) :
    IsWarpedMetricOn I a b =
      (∀ r ∈ I, 0 < a r ∧ 0 < b r ∧ HasDerivAt a (deriv a r) r ∧ HasDerivAt b (deriv b r) r) := by
  rfl
@[grind =] theorem isWarpedMetricOn_iff {I : Set ℝ} {a b : ℝ → ℝ} :
    IsWarpedMetricOn I a b ↔
      ∀ r ∈ I, 0 < a r ∧ 0 < b r ∧ HasDerivAt a (deriv a r) r ∧ HasDerivAt b (deriv b r) r :=
  Iff.rfl
@[simp] theorem isWarpedMetricOn_empty (a b : ℝ → ℝ) : IsWarpedMetricOn ∅ a b := fun _ h ↦ h.elim

section
variable {I J : Set ℝ} {a b : ℝ → ℝ} {r : ℝ}
theorem IsWarpedMetricOn.mono (hJI : J ⊆ I) (h : IsWarpedMetricOn I a b) :
    IsWarpedMetricOn J a b := fun s hs ↦ h s (hJI hs)
theorem IsWarpedMetricOn.pos_a (h : IsWarpedMetricOn I a b) (hr : r ∈ I) : 0 < a r := (h r hr).1
theorem IsWarpedMetricOn.pos_b (h : IsWarpedMetricOn I a b) (hr : r ∈ I) : 0 < b r := (h r hr).2.1
theorem IsWarpedMetricOn.ne_zero_a (h : IsWarpedMetricOn I a b) (hr : r ∈ I) : a r ≠ 0 :=
  (h.pos_a hr).ne'
theorem IsWarpedMetricOn.ne_zero_b (h : IsWarpedMetricOn I a b) (hr : r ∈ I) : b r ≠ 0 :=
  (h.pos_b hr).ne'
theorem IsWarpedMetricOn.hasDerivAt_a (h : IsWarpedMetricOn I a b) (hr : r ∈ I) :
    HasDerivAt a (deriv a r) r := (h r hr).2.2.1
theorem IsWarpedMetricOn.hasDerivAt_b (h : IsWarpedMetricOn I a b) (hr : r ∈ I) :
    HasDerivAt b (deriv b r) r := (h r hr).2.2.2
theorem IsWarpedMetricOn.differentiableAt_a (h : IsWarpedMetricOn I a b) (hr : r ∈ I) :
    DifferentiableAt ℝ a r := (h.hasDerivAt_a hr).differentiableAt
theorem IsWarpedMetricOn.differentiableAt_b (h : IsWarpedMetricOn I a b) (hr : r ∈ I) :
    DifferentiableAt ℝ b r := (h.hasDerivAt_b hr).differentiableAt
theorem IsWarpedMetricOn.continuousOn_a (h : IsWarpedMetricOn I a b) : ContinuousOn a I :=
  fun _ hr ↦ (h.hasDerivAt_a hr).continuousAt.continuousWithinAt
theorem IsWarpedMetricOn.continuousOn_b (h : IsWarpedMetricOn I a b) : ContinuousOn b I :=
  fun _ hr ↦ (h.hasDerivAt_b hr).continuousAt.continuousWithinAt
end

/-- Metric ratio `c(r) = b(r) / a(r)` for a warped product `g = a(r)² dr² + b(r)² g_S`. -/
noncomputable def warpedRatio (a b : ℝ → ℝ) (r : ℝ) : ℝ := b r / a r
theorem warpedRatio_def (a b : ℝ → ℝ) : warpedRatio a b = fun r ↦ b r / a r := by rfl
@[grind =] theorem warpedRatio_apply (a b : ℝ → ℝ) (r : ℝ) :
    warpedRatio a b r = b r / a r := by rfl
theorem warpedRatio_pos {a b : ℝ → ℝ} {r : ℝ} (ha : 0 < a r) (hb : 0 < b r) :
    0 < warpedRatio a b r := div_pos hb ha

/-- Derivative of `warpedRatio a b` via the quotient rule. -/
theorem hasDerivAt_warpedRatio {a b : ℝ → ℝ} {a' b' r : ℝ} (ha_ne : a r ≠ 0)
    (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r) :
    HasDerivAt (warpedRatio a b) ((b' * a r - b r * a') / (a r) ^ 2) r := hb.div ha ha_ne

/-- Logarithmic-derivative formula for `c = b / a`:
`c'(r) = c(r) * (b'(r) / b(r) - a'(r) / a(r))` whenever `a(r), b(r) ≠ 0` and differentiable. -/
theorem deriv_warpedRatio_eq {a b : ℝ → ℝ} {r : ℝ} (ha_ne : a r ≠ 0) (hb_ne : b r ≠ 0)
    (ha_diff : DifferentiableAt ℝ a r) (hb_diff : DifferentiableAt ℝ b r) :
    deriv (warpedRatio a b) r = warpedRatio a b r * (deriv b r / b r - deriv a r / a r) := by
  have hd := hasDerivAt_warpedRatio ha_ne ha_diff.hasDerivAt hb_diff.hasDerivAt
  rw [hd.deriv, warpedRatio_apply]; field_simp [ha_ne, hb_ne]

theorem IsWarpedMetricOn.hasDerivAt_warpedRatio {I : Set ℝ} {a b : ℝ → ℝ}
    (h : IsWarpedMetricOn I a b) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (warpedRatio a b) (deriv (warpedRatio a b) r) r := by
  have hd := PDE.hasDerivAt_warpedRatio (h.ne_zero_a hr) (h.hasDerivAt_a hr) (h.hasDerivAt_b hr)
  rwa [← hd.deriv] at hd

/-- True `N`-dimensional radial Laplace–Beltrami operator multiplied by `b(r)²`:
`c(r)² h''(r) + c(r)² ((N - 1) b'(r) / b(r) - a'(r) / a(r)) h'(r)` where `c = b / a`. -/
noncomputable def warpedRadialLBOp (N : ℕ) (a b h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (warpedRatio a b r) ^ 2 * deriv (deriv h) r +
    (warpedRatio a b r) ^ 2 * (((N : ℝ) - 1) * deriv b r / b r - deriv a r / a r) * deriv h r
theorem warpedRadialLBOp_def (N : ℕ) (a b h : ℝ → ℝ) :
    warpedRadialLBOp N a b h = fun r ↦ (warpedRatio a b r) ^ 2 * deriv (deriv h) r +
      (warpedRatio a b r) ^ 2 * (((N : ℝ) - 1) * deriv b r / b r - deriv a r / a r) * deriv h r :=
  by rfl
@[grind =] theorem warpedRadialLBOp_apply (N : ℕ) (a b h : ℝ → ℝ) (r : ℝ) :
    warpedRadialLBOp N a b h r = (warpedRatio a b r) ^ 2 * deriv (deriv h) r +
      (warpedRatio a b r) ^ 2 * (((N : ℝ) - 1) * deriv b r / b r - deriv a r / a r) * deriv h r :=
  by rfl

/-- Factored form of `PaperLib.PDE.warpedRadialLBOp`. -/
theorem warpedRadialLBOp_eq_factored (N : ℕ) (a b h : ℝ → ℝ) (r : ℝ) :
    warpedRadialLBOp N a b h r = (warpedRatio a b r) ^ 2 *
      (deriv (deriv h) r + (((N : ℝ) - 1) * deriv b r / b r - deriv a r / a r) * deriv h r) := by
  rw [warpedRadialLBOp_apply]; ring

/-- Divergence-form identity for the true `N`-dimensional radial Laplace–Beltrami operator
(`1 ≤ N`): `b(r)² / (a(r) * b(r)^(N-1)) * d/dr ((b^(N-1) / a) * h') = warpedRadialLBOp N a b h r`.
-/
theorem warpedRadialLBOp_eq_divergence {N : ℕ} (hN : 1 ≤ N) {a b h : ℝ → ℝ} {r : ℝ}
    (ha_ne : a r ≠ 0) (hb_ne : b r ≠ 0) (ha : HasDerivAt a (deriv a r) r)
    (hb : HasDerivAt b (deriv b r) r) (hh' : HasDerivAt (deriv h) (deriv (deriv h) r) r) :
    (b r) ^ 2 / (a r * (b r) ^ (N - 1)) *
        deriv (fun s ↦ (b s) ^ (N - 1) / a s * deriv h s) r = warpedRadialLBOp N a b h r := by
  have hbpow : HasDerivAt (fun s ↦ (b s) ^ (N - 1))
      (((N - 1 : ℕ) : ℝ) * (b r) ^ (N - 1 - 1) * deriv b r) r :=
    ((hasDerivAt_pow (N - 1) (b r)).comp r hb).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun s ↦ (b s) ^ (N - 1) / a s)
      ((((N - 1 : ℕ) : ℝ) * (b r) ^ (N - 1 - 1) * deriv b r * a r -
        (b r) ^ (N - 1) * deriv a r) / (a r) ^ 2) r := hbpow.div ha ha_ne
  have hprod : HasDerivAt (fun s ↦ (b s) ^ (N - 1) / a s * deriv h s) _ r := hdiv.mul hh'
  rw [hprod.deriv, warpedRadialLBOp_apply, warpedRatio_apply]
  rcases Nat.eq_or_lt_of_le hN with rfl | hgt
  · simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, zero_sub, zero_div, mul_one,
      Nat.cast_one, sub_self]; field_simp [ha_ne, hb_ne]; ring
  · have hpow_b : (b r) ^ (N - 1) = (b r) ^ (N - 2) * b r := by
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
    have hbp_ne : (b r) ^ (N - 2) ≠ 0 := pow_ne_zero _ hb_ne
    rw [show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by rw [Nat.cast_sub hN, Nat.cast_one],
      show N - 1 - 1 = N - 2 by omega, hpow_b]
    field_simp [ha_ne, hb_ne, hbp_ne]; ring

theorem warpedRadialLBOp_mul_const (N : ℕ) (a b h : ℝ → ℝ) (α r : ℝ) :
    warpedRadialLBOp N a b (fun s ↦ h s * α) r = warpedRadialLBOp N a b h r * α := by
  have hd1 : deriv (fun s ↦ h s * α) = fun s ↦ deriv h s * α :=
    funext fun _ ↦ deriv_mul_const_field α
  have hd2 : deriv (deriv (fun s ↦ h s * α)) r = deriv (deriv h) r * α := by
    rw [hd1]; exact deriv_mul_const_field α
  rw [warpedRadialLBOp_apply, warpedRadialLBOp_apply, hd2, hd1]; ring

theorem warpedRadialLBOp_const_mul (N : ℕ) (a b h : ℝ → ℝ) (α r : ℝ) :
    warpedRadialLBOp N a b (fun s ↦ α * h s) r = α * warpedRadialLBOp N a b h r := by
  rw [show (fun s ↦ α * h s) = fun s ↦ h s * α from funext fun s ↦ mul_comm _ _,
    warpedRadialLBOp_mul_const]; ring

theorem warpedRadialLBOp_neg (N : ℕ) (a b h : ℝ → ℝ) (r : ℝ) :
    warpedRadialLBOp N a b (fun s ↦ -h s) r = -warpedRadialLBOp N a b h r := by
  rw [show (fun s ↦ -h s) = fun s ↦ (-1 : ℝ) * h s from funext fun s ↦ by ring,
    warpedRadialLBOp_const_mul]; ring

/-- True `N`-dimensional warped-product Laplace–Beltrami operator acting on `u : ℝ × S → ℝ` for
the metric `g = a(r)² dr² + b(r)² g_S` with cross-section Laplacian `lapSigma`. -/
noncomputable def warpedLaplacianLB {S : Type*} (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) : ℝ :=
  ((b p.1) ^ 2)⁻¹ *
    (warpedRadialLBOp N a b (fun s ↦ u (s, p.2)) p.1 + lapSigma (fun σ ↦ u (p.1, σ)) p.2)
theorem warpedLaplacianLB_def {S : Type*} (N : ℕ) (a b : ℝ → ℝ) (lapSigma : (S → ℝ) → (S → ℝ))
    (u : ℝ × S → ℝ) : warpedLaplacianLB N a b lapSigma u = fun p ↦ ((b p.1) ^ 2)⁻¹ *
      (warpedRadialLBOp N a b (fun s ↦ u (s, p.2)) p.1 + lapSigma (fun σ ↦ u (p.1, σ)) p.2) := by
  rfl
@[grind =] theorem warpedLaplacianLB_apply {S : Type*} (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) :
    warpedLaplacianLB N a b lapSigma u p = ((b p.1) ^ 2)⁻¹ *
      (warpedRadialLBOp N a b (fun s ↦ u (s, p.2)) p.1 + lapSigma (fun σ ↦ u (p.1, σ)) p.2) := by
  rfl

/-- Expanded `a(r)⁻²` coordinate formula for `PaperLib.PDE.warpedLaplacianLB`. -/
theorem warpedLaplacianLB_eq_inv_a_sq_mul {S : Type*} (N : ℕ) {a b : ℝ → ℝ}
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) (hb_ne : b p.1 ≠ 0) :
    warpedLaplacianLB N a b lapSigma u p =
      ((a p.1) ^ 2)⁻¹ * (deriv (deriv (fun s ↦ u (s, p.2))) p.1 +
        (((N : ℝ) - 1) * deriv b p.1 / b p.1 - deriv a p.1 / a p.1) *
          deriv (fun s ↦ u (s, p.2)) p.1) +
      ((b p.1) ^ 2)⁻¹ * lapSigma (fun σ ↦ u (p.1, σ)) p.2 := by
  rw [warpedLaplacianLB_apply, warpedRadialLBOp_apply, warpedRatio_apply]
  by_cases ha : a p.1 = 0
  · simp [ha]
  · field_simp [ha, hb_ne]

/-- Radial shorthand operator `c(r)² h''(r) + (N - 1) c(r) c'(r) h'(r)` where `c = b / a`.
Coincides with `PaperLib.PDE.warpedRadialLBOp` if and only if `N = 2` or `a'(r) = 0`. -/
noncomputable def paperWarpedRadialOp (N : ℕ) (a b h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (warpedRatio a b r) ^ 2 * deriv (deriv h) r +
    ((N : ℝ) - 1) * warpedRatio a b r * deriv (warpedRatio a b) r * deriv h r
theorem paperWarpedRadialOp_def (N : ℕ) (a b h : ℝ → ℝ) :
    paperWarpedRadialOp N a b h = fun r ↦ (warpedRatio a b r) ^ 2 * deriv (deriv h) r +
      ((N : ℝ) - 1) * warpedRatio a b r * deriv (warpedRatio a b) r * deriv h r := by rfl
@[grind =] theorem paperWarpedRadialOp_apply (N : ℕ) (a b h : ℝ → ℝ) (r : ℝ) :
    paperWarpedRadialOp N a b h r = (warpedRatio a b r) ^ 2 * deriv (deriv h) r +
      ((N : ℝ) - 1) * warpedRatio a b r * deriv (warpedRatio a b) r * deriv h r := by rfl

/-- Shorthand warped Laplacian `b(r)⁻² (c(r)² u_rr + (N - 1) c(r) c'(r) u_r + Δ_S u)`.
Differs from `PaperLib.PDE.warpedLaplacianLB` by `((N - 2) / a(r)³) a'(r) u_r` for `N ≥ 3` and `a' ≠
0`. -/
noncomputable def paperWarpedLaplacian {S : Type*} (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) : ℝ :=
  ((b p.1) ^ 2)⁻¹ *
    (paperWarpedRadialOp N a b (fun s ↦ u (s, p.2)) p.1 + lapSigma (fun σ ↦ u (p.1, σ)) p.2)
theorem paperWarpedLaplacian_def {S : Type*} (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) :
    paperWarpedLaplacian N a b lapSigma u = fun p ↦ ((b p.1) ^ 2)⁻¹ *
      (paperWarpedRadialOp N a b (fun s ↦ u (s, p.2)) p.1 + lapSigma (fun σ ↦ u (p.1, σ)) p.2) :=
  by rfl
@[grind =] theorem paperWarpedLaplacian_apply {S : Type*} (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) :
    paperWarpedLaplacian N a b lapSigma u p = ((b p.1) ^ 2)⁻¹ *
      (paperWarpedRadialOp N a b (fun s ↦ u (s, p.2)) p.1 + lapSigma (fun σ ↦ u (p.1, σ)) p.2) :=
  by rfl

/-- Exact discrepancy between the true radial Laplace–Beltrami operator and the shorthand
`(N - 1) c c'` operator: `(N - 2) c² (a' / a) h'`. -/
theorem warpedRadialLBOp_sub_paperWarpedRadialOp (N : ℕ) {a b h : ℝ → ℝ} {r : ℝ}
    (ha_ne : a r ≠ 0) (hb_ne : b r ≠ 0) (ha_diff : DifferentiableAt ℝ a r)
    (hb_diff : DifferentiableAt ℝ b r) :
    warpedRadialLBOp N a b h r - paperWarpedRadialOp N a b h r =
      ((N : ℝ) - 2) * (warpedRatio a b r) ^ 2 * (deriv a r / a r) * deriv h r := by
  rw [warpedRadialLBOp_apply, paperWarpedRadialOp_apply,
    deriv_warpedRatio_eq ha_ne hb_ne ha_diff hb_diff]; ring

/-- Exact discrepancy between `PaperLib.PDE.warpedLaplacianLB` and
`PaperLib.PDE.paperWarpedLaplacian`:
`((N - 2) / a³) a' u_r`. -/
theorem warpedLaplacianLB_sub_paperWarpedLaplacian {S : Type*} (N : ℕ) {a b : ℝ → ℝ}
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) (ha_ne : a p.1 ≠ 0)
    (hb_ne : b p.1 ≠ 0) (ha_diff : DifferentiableAt ℝ a p.1) (hb_diff : DifferentiableAt ℝ b p.1) :
    warpedLaplacianLB N a b lapSigma u p - paperWarpedLaplacian N a b lapSigma u p =
      ((N : ℝ) - 2) / (a p.1) ^ 3 * deriv a p.1 * deriv (fun s ↦ u (s, p.2)) p.1 := by
  have hsub := warpedRadialLBOp_sub_paperWarpedRadialOp N (h := fun s ↦ u (s, p.2))
    ha_ne hb_ne ha_diff hb_diff
  calc warpedLaplacianLB N a b lapSigma u p - paperWarpedLaplacian N a b lapSigma u p
    _ = ((b p.1) ^ 2)⁻¹ * (warpedRadialLBOp N a b (fun s ↦ u (s, p.2)) p.1 -
          paperWarpedRadialOp N a b (fun s ↦ u (s, p.2)) p.1) := by
        rw [warpedLaplacianLB_apply, paperWarpedLaplacian_apply]; ring
    _ = ((b p.1) ^ 2)⁻¹ * (((N : ℝ) - 2) * (b p.1 / a p.1) ^ 2 *
          (deriv a p.1 / a p.1) * deriv (fun s ↦ u (s, p.2)) p.1) := by rw [hsub, warpedRatio_apply]
    _ = ((N : ℝ) - 2) / (a p.1) ^ 3 * deriv a p.1 * deriv (fun s ↦ u (s, p.2)) p.1 := by
        field_simp [ha_ne, hb_ne]

/-- In dimension `N = 2`, `PaperLib.PDE.warpedRadialLBOp` coincides with
`PaperLib.PDE.paperWarpedRadialOp`. -/
theorem warpedRadialLBOp_two_eq_paperWarpedRadialOp {a b h : ℝ → ℝ} {r : ℝ} (ha_ne : a r ≠ 0)
    (hb_ne : b r ≠ 0) (ha_diff : DifferentiableAt ℝ a r) (hb_diff : DifferentiableAt ℝ b r) :
    warpedRadialLBOp 2 a b h r = paperWarpedRadialOp 2 a b h r := by
  have hsub := warpedRadialLBOp_sub_paperWarpedRadialOp 2 (h := h) ha_ne hb_ne ha_diff hb_diff
  rw [show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num, zero_mul, zero_mul, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- When `a'(r) = 0`, `PaperLib.PDE.warpedRadialLBOp` coincides with
`PaperLib.PDE.paperWarpedRadialOp` for all `N`.
-/
theorem warpedRadialLBOp_eq_paperWarpedRadialOp_of_deriv_a_zero (N : ℕ) {a b h : ℝ → ℝ} {r : ℝ}
    (ha_ne : a r ≠ 0) (hb_ne : b r ≠ 0) (ha_diff : DifferentiableAt ℝ a r)
    (hb_diff : DifferentiableAt ℝ b r) (ha' : deriv a r = 0) :
    warpedRadialLBOp N a b h r = paperWarpedRadialOp N a b h r := by
  have hsub := warpedRadialLBOp_sub_paperWarpedRadialOp N (h := h) ha_ne hb_ne ha_diff hb_diff
  rw [ha', zero_div, mul_zero, zero_mul] at hsub; exact sub_eq_zero.mp hsub

/-- Exact coincidence criterion: for `h'(r) ≠ 0`, `warpedRadialLBOp = paperWarpedRadialOp` at `r`
if and only if `N = 2` or `a'(r) = 0`. -/
theorem warpedRadialLBOp_eq_paperWarpedRadialOp_iff (N : ℕ) {a b h : ℝ → ℝ} {r : ℝ}
    (ha_ne : a r ≠ 0) (hb_ne : b r ≠ 0) (ha_diff : DifferentiableAt ℝ a r)
    (hb_diff : DifferentiableAt ℝ b r) (hh' : deriv h r ≠ 0) :
    warpedRadialLBOp N a b h r = paperWarpedRadialOp N a b h r ↔ N = 2 ∨ deriv a r = 0 := by
  rw [← sub_eq_zero, warpedRadialLBOp_sub_paperWarpedRadialOp N ha_ne hb_ne ha_diff hb_diff]
  have hc : (warpedRatio a b r) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hb_ne ha_ne)
  simp only [mul_eq_zero, hc, hh', or_false, div_eq_zero_iff, ha_ne, sub_eq_zero]
  exact ⟨fun h ↦ h.imp (by exact_mod_cast id) id,
    fun h ↦ h.imp (fun h2 ↦ by subst h2; norm_num) id⟩

/-- In dimension `N = 2`, `PaperLib.PDE.warpedLaplacianLB` coincides with
`PaperLib.PDE.paperWarpedLaplacian`. -/
theorem warpedLaplacianLB_two_eq_paperWarpedLaplacian {S : Type*} {a b : ℝ → ℝ}
    (lapSigma : (S → ℝ) → (S → ℝ)) (u : ℝ × S → ℝ) (p : ℝ × S) (ha_ne : a p.1 ≠ 0)
    (hb_ne : b p.1 ≠ 0) (ha_diff : DifferentiableAt ℝ a p.1) (hb_diff : DifferentiableAt ℝ b p.1) :
    warpedLaplacianLB 2 a b lapSigma u p = paperWarpedLaplacian 2 a b lapSigma u p := by
  have h := warpedLaplacianLB_sub_paperWarpedLaplacian 2 lapSigma u p ha_ne hb_ne ha_diff hb_diff
  rw [show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num, zero_div, zero_mul, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Concrete `N = 3` discrepancy witness: for `a(r) = r`, `b(r) = r²`, and `u(r, σ) = r` at
`r = 1`, the radial values are `3` vs `2` and the full operators differ by `1 ≠ 0`. -/
theorem exists_warpedLaplacianLB_ne_paperWarpedLaplacian {S : Type*} [Nonempty S]
    (lapSigma : (S → ℝ) → (S → ℝ)) :
    ∃ (a b : ℝ → ℝ) (u : ℝ × S → ℝ) (p : ℝ × S),
      IsWarpedMetricOn (Set.Ioi 0) a b ∧ p.1 ∈ Set.Ioi 0 ∧
        warpedRadialLBOp 3 a b (fun s ↦ u (s, p.2)) p.1 = 3 ∧
        paperWarpedRadialOp 3 a b (fun s ↦ u (s, p.2)) p.1 = 2 ∧
        warpedLaplacianLB 3 a b lapSigma u p - paperWarpedLaplacian 3 a b lapSigma u p = 1 ∧
        warpedLaplacianLB 3 a b lapSigma u p ≠ paperWarpedLaplacian 3 a b lapSigma u p := by
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  have hda : deriv (fun r : ℝ ↦ r) 1 = 1 := (hasDerivAt_id (1 : ℝ)).deriv
  have hdb : deriv (fun r : ℝ ↦ r ^ 2) 1 = 2 := by rw [(hasDerivAt_pow 2 (1 : ℝ)).deriv]; norm_num
  have hd2 : deriv (deriv (fun r : ℝ ↦ r)) 1 = 0 := by
    rw [show deriv (fun r : ℝ ↦ r) = fun _ ↦ (1 : ℝ) from funext fun r ↦ (hasDerivAt_id r).deriv,
      deriv_const]
  have hdiff : warpedLaplacianLB 3 (fun r ↦ r) (fun r ↦ r ^ 2) lapSigma (fun p ↦ p.1) (1, σ₀) -
      paperWarpedLaplacian 3 (fun r ↦ r) (fun r ↦ r ^ 2) lapSigma (fun p ↦ p.1) (1, σ₀) = 1 := by
    rw [warpedLaplacianLB_sub_paperWarpedLaplacian 3 (a := fun r ↦ r) (b := fun r ↦ r ^ 2) lapSigma
      (fun p ↦ p.1) (1, σ₀) one_ne_zero (by norm_num) differentiableAt_id (differentiableAt_pow 2),
      hda]; norm_num
  refine ⟨fun r ↦ r, fun r ↦ r ^ 2, fun p ↦ p.1, (1, σ₀), fun r hr ↦ ?_, zero_lt_one, ?_, ?_,
    hdiff, fun heq ↦ by rw [heq, sub_self] at hdiff; norm_num at hdiff⟩
  · have h1 := hasDerivAt_id r; have h2 := hasDerivAt_pow 2 r
    exact ⟨hr, sq_pos_of_pos hr, by rwa [← h1.deriv] at h1, by rwa [← h2.deriv] at h2⟩
  · rw [warpedRadialLBOp_apply, warpedRatio_apply, hda, hdb, hd2]; norm_num
  · have hev : warpedRatio (fun r : ℝ ↦ r) (fun r : ℝ ↦ r ^ 2) =ᶠ[𝓝 (1 : ℝ)] id := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with s hs
      rw [warpedRatio_apply, id_eq]; field_simp [hs]
    rw [paperWarpedRadialOp_apply, warpedRatio_apply, hev.deriv_eq, (hasDerivAt_id (1 : ℝ)).deriv,
      hda, hd2]; norm_num

/-- Explicit two-dimensional warped-product Laplace–Beltrami operator on `I × ℝ`:
`a(r)⁻² u_rr + (a(r) b(r))⁻¹ (b / a)' u_r + b(r)⁻² u_{θθ}`. -/
noncomputable def warpedLaplacian2D (a b : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((a p.1) ^ 2)⁻¹ * deriv (deriv (fun s ↦ u (s, p.2))) p.1 +
    (a p.1 * b p.1)⁻¹ * deriv (warpedRatio a b) p.1 * deriv (fun s ↦ u (s, p.2)) p.1 +
    ((b p.1) ^ 2)⁻¹ * deriv (deriv (fun θ ↦ u (p.1, θ))) p.2
theorem warpedLaplacian2D_def (a b : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    warpedLaplacian2D a b u = fun p ↦ ((a p.1) ^ 2)⁻¹ * deriv (deriv (fun s ↦ u (s, p.2))) p.1 +
      (a p.1 * b p.1)⁻¹ * deriv (warpedRatio a b) p.1 * deriv (fun s ↦ u (s, p.2)) p.1 +
      ((b p.1) ^ 2)⁻¹ * deriv (deriv (fun θ ↦ u (p.1, θ))) p.2 := by rfl
@[grind =] theorem warpedLaplacian2D_apply (a b : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    warpedLaplacian2D a b u p = ((a p.1) ^ 2)⁻¹ * deriv (deriv (fun s ↦ u (s, p.2))) p.1 +
      (a p.1 * b p.1)⁻¹ * deriv (warpedRatio a b) p.1 * deriv (fun s ↦ u (s, p.2)) p.1 +
      ((b p.1) ^ 2)⁻¹ * deriv (deriv (fun θ ↦ u (p.1, θ))) p.2 := by rfl

/-- In dimension `N = 2`, `PaperLib.PDE.warpedLaplacianLB` with `∂_θ²` equals
`PaperLib.PDE.warpedLaplacian2D`. -/
theorem warpedLaplacianLB_two_eq_warpedLaplacian2D {a b : ℝ → ℝ} (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (ha_ne : a p.1 ≠ 0) (hb_ne : b p.1 ≠ 0) (ha_diff : DifferentiableAt ℝ a p.1)
    (hb_diff : DifferentiableAt ℝ b p.1) :
    warpedLaplacianLB 2 a b (fun f θ ↦ deriv (deriv f) θ) u p = warpedLaplacian2D a b u p := by
  rw [warpedLaplacianLB_two_eq_paperWarpedLaplacian _ u p ha_ne hb_ne ha_diff hb_diff,
    paperWarpedLaplacian_apply, paperWarpedRadialOp_apply, warpedLaplacian2D_apply,
    warpedRatio_apply]; field_simp [ha_ne, hb_ne]; ring

/-- Two-dimensional divergence identity: `warpedRadialLBOp 2 a b h r = c(r) * (c * h')'(r)`. -/
theorem warpedRadialLBOp_two_eq_mul_deriv {a b h : ℝ → ℝ} {r : ℝ} (ha_ne : a r ≠ 0)
    (hb_ne : b r ≠ 0) (ha_diff : DifferentiableAt ℝ a r) (hb_diff : DifferentiableAt ℝ b r)
    (hh'_diff : DifferentiableAt ℝ (deriv h) r) :
    warpedRadialLBOp 2 a b h r =
      warpedRatio a b r * deriv (fun s ↦ warpedRatio a b s * deriv h s) r := by
  have hc : HasDerivAt (warpedRatio a b) (deriv (warpedRatio a b) r) r := by
    have hd := hasDerivAt_warpedRatio ha_ne ha_diff.hasDerivAt hb_diff.hasDerivAt
    rwa [← hd.deriv] at hd
  have hmul : HasDerivAt (fun s ↦ warpedRatio a b s * deriv h s) _ r := hc.mul hh'_diff.hasDerivAt
  rw [warpedRadialLBOp_two_eq_paperWarpedRadialOp ha_ne hb_ne ha_diff hb_diff,
    paperWarpedRadialOp_apply, hmul.deriv]; ring

end MetricAndOperators

/-! ### 2. Pseudo-Radial, Semilinear PDE, Compatibility, and Mode-`k` Predicates -/

section Predicates

/-- A function `u : ℝ × S → ℝ` is **pseudo-radial** (separable) on `I` with factors `(h, w)` if
`u (r, σ) = h r * w σ` for all `r ∈ I` and `σ : S`. -/
def IsPseudoRadialOn {S : Type*} (I : Set ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) : Prop :=
  ∀ r ∈ I, ∀ σ : S, u (r, σ) = h r * w σ
theorem isPseudoRadialOn_def {S : Type*} (I : Set ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) :
    IsPseudoRadialOn I u h w = (∀ r ∈ I, ∀ σ : S, u (r, σ) = h r * w σ) := by rfl
@[grind =] theorem isPseudoRadialOn_iff {S : Type*} {I : Set ℝ} {u : ℝ × S → ℝ} {h : ℝ → ℝ}
    {w : S → ℝ} : IsPseudoRadialOn I u h w ↔ ∀ r ∈ I, ∀ σ : S, u (r, σ) = h r * w σ := Iff.rfl
@[simp] theorem isPseudoRadialOn_empty {S : Type*} (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) :
    IsPseudoRadialOn ∅ u h w := fun _ hr ↦ hr.elim
theorem isPseudoRadialOn_mul {S : Type*} (I : Set ℝ) (h : ℝ → ℝ) (w : S → ℝ) :
    IsPseudoRadialOn I (fun p ↦ h p.1 * w p.2) h w := fun _ _ _ ↦ rfl
theorem IsPseudoRadialOn.mono {S : Type*} {I J : Set ℝ} (hJI : J ⊆ I) {u : ℝ × S → ℝ} {h : ℝ → ℝ}
    {w : S → ℝ} (hpr : IsPseudoRadialOn I u h w) : IsPseudoRadialOn J u h w :=
  fun r hr σ ↦ hpr r (hJI hr) σ

/-- A function `u : ℝ × S → ℝ` is **radial** on `I` if every slice `σ ↦ u (r, σ)` is constant. -/
def IsRadialOn {S : Type*} (I : Set ℝ) (u : ℝ × S → ℝ) : Prop :=
  ∀ r ∈ I, ∀ σ₁ σ₂ : S, u (r, σ₁) = u (r, σ₂)
theorem isRadialOn_def {S : Type*} (I : Set ℝ) (u : ℝ × S → ℝ) :
    IsRadialOn I u = (∀ r ∈ I, ∀ σ₁ σ₂ : S, u (r, σ₁) = u (r, σ₂)) := by rfl
@[grind =] theorem isRadialOn_iff {S : Type*} {I : Set ℝ} {u : ℝ × S → ℝ} :
    IsRadialOn I u ↔ ∀ r ∈ I, ∀ σ₁ σ₂ : S, u (r, σ₁) = u (r, σ₂) := Iff.rfl
@[simp] theorem isRadialOn_empty {S : Type*} (u : ℝ × S → ℝ) : IsRadialOn ∅ u := fun _ hr ↦ hr.elim
theorem IsRadialOn.mono {S : Type*} {I J : Set ℝ} (hJI : J ⊆ I) {u : ℝ × S → ℝ}
    (hr : IsRadialOn I u) : IsRadialOn J u := fun r hmem ↦ hr r (hJI hmem)

/-- A function `u : ℝ × S → ℝ` is **non-radial pseudo-radial** on `I` if it is pseudo-radial with
factors `(h, w)` and is not radial on `I`. -/
def IsNonRadialPseudoRadialOn {S : Type*} (I : Set ℝ) (u : ℝ × S → ℝ)
    (h : ℝ → ℝ) (w : S → ℝ) : Prop := IsPseudoRadialOn I u h w ∧ ¬ IsRadialOn I u
theorem isNonRadialPseudoRadialOn_def {S : Type*} (I : Set ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ)
    (w : S → ℝ) :
    IsNonRadialPseudoRadialOn I u h w = (IsPseudoRadialOn I u h w ∧ ¬ IsRadialOn I u) := by rfl
@[grind =] theorem isNonRadialPseudoRadialOn_iff {S : Type*} {I : Set ℝ} {u : ℝ × S → ℝ}
    {h : ℝ → ℝ} {w : S → ℝ} :
    IsNonRadialPseudoRadialOn I u h w ↔ IsPseudoRadialOn I u h w ∧ ¬ IsRadialOn I u := Iff.rfl

/-- Factor-level characterization: `u(r, σ) = h(r) w(σ)` is non-radial on `I` if and only if
`h` is not identically zero on `I` and `w` is nonconstant on `S`. -/
theorem isNonRadialPseudoRadialOn_iff_exists {S : Type*} {I : Set ℝ} {u : ℝ × S → ℝ}
    {h : ℝ → ℝ} {w : S → ℝ} :
    IsNonRadialPseudoRadialOn I u h w ↔
      IsPseudoRadialOn I u h w ∧ (∃ r ∈ I, h r ≠ 0) ∧ (∃ σ₁ σ₂ : S, w σ₁ ≠ w σ₂) := by
  constructor
  · rintro ⟨hpr, hnr⟩; rw [isRadialOn_iff] at hnr; push Not at hnr
    obtain ⟨r, hr, σ₁, σ₂, hne⟩ := hnr; rw [hpr r hr σ₁, hpr r hr σ₂] at hne
    exact ⟨hpr, ⟨r, hr, fun h0 ↦ hne (by simp [h0])⟩, ⟨σ₁, σ₂, fun hw ↦ hne (by rw [hw])⟩⟩
  · rintro ⟨hpr, ⟨r, hr, hhr⟩, ⟨σ₁, σ₂, hw⟩⟩
    refine ⟨hpr, fun hrad ↦ hw (mul_left_cancel₀ hhr ?_)⟩
    have heq := hrad r hr σ₁ σ₂; rwa [hpr r hr σ₁, hpr r hr σ₂] at heq

/-- Action of `PaperLib.PDE.warpedRadialLBOp` on a pseudo-radial function over an open set `I`. -/
theorem warpedRadialLBOp_of_isPseudoRadialOn {S : Type*} {I : Set ℝ} (hI : IsOpen I)
    (N : ℕ) (a b : ℝ → ℝ) {u : ℝ × S → ℝ} {h : ℝ → ℝ} {w : S → ℝ}
    (hpr : IsPseudoRadialOn I u h w) {r : ℝ} (hr : r ∈ I) (σ : S) :
    warpedRadialLBOp N a b (fun s ↦ u (s, σ)) r = warpedRadialLBOp N a b h r * w σ := by
  have hev : (fun s ↦ u (s, σ)) =ᶠ[𝓝 r] fun s ↦ h s * w σ :=
    Filter.mem_of_superset (hI.mem_nhds hr) fun s hs ↦ hpr s hs σ
  rw [warpedRadialLBOp_apply, hev.deriv.deriv_eq, hev.deriv.eq_of_nhds, ← warpedRadialLBOp_apply,
    warpedRadialLBOp_mul_const]

/-- Action of `PaperLib.PDE.warpedLaplacianLB` on a pseudo-radial function over an open set `I`. -/
theorem warpedLaplacianLB_of_isPseudoRadialOn {S : Type*} {I : Set ℝ} (hI : IsOpen I)
    (N : ℕ) (a b : ℝ → ℝ) (lapSigma : (S → ℝ) → (S → ℝ)) {u : ℝ × S → ℝ} {h : ℝ → ℝ} {w : S → ℝ}
    (hpr : IsPseudoRadialOn I u h w)
    (hlap : ∀ r ∈ I, ∀ σ : S, lapSigma (fun τ ↦ h r * w τ) σ = h r * lapSigma w σ)
    {r : ℝ} (hr : r ∈ I) (σ : S) :
    warpedLaplacianLB N a b lapSigma u (r, σ) =
      ((b r) ^ 2)⁻¹ * (warpedRadialLBOp N a b h r * w σ + h r * lapSigma w σ) := by
  rw [warpedLaplacianLB_apply, warpedRadialLBOp_of_isPseudoRadialOn hI N a b hpr hr σ,
    show (fun τ ↦ u (r, τ)) = fun τ ↦ h r * w τ from funext fun τ ↦ hpr r hr τ, hlap r hr σ]

/-- Classical solution predicate for `Δ^g_{LB} u = ε u |u|^{q-1}` on `I × S`, enforcing genuine
`HasDerivAt` first and second radial derivatives along every slice `s ↦ u (s, σ)`. -/
def IsWarpedSemilinearSolOn {S : Type*} (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) : Prop :=
  ∀ r ∈ I, ∀ σ : S,
    HasDerivAt (fun s ↦ u (s, σ)) (deriv (fun s ↦ u (s, σ)) r) r ∧
      HasDerivAt (deriv (fun s ↦ u (s, σ))) (deriv (deriv (fun s ↦ u (s, σ))) r) r ∧
      warpedLaplacianLB N a b lapSigma u (r, σ) = ε * ODE.signedPow q (u (r, σ))
theorem isWarpedSemilinearSolOn_def {S : Type*} (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) :
    IsWarpedSemilinearSolOn I N a b lapSigma ε q u =
      (∀ r ∈ I, ∀ σ : S,
        HasDerivAt (fun s ↦ u (s, σ)) (deriv (fun s ↦ u (s, σ)) r) r ∧
          HasDerivAt (deriv (fun s ↦ u (s, σ))) (deriv (deriv (fun s ↦ u (s, σ))) r) r ∧
          warpedLaplacianLB N a b lapSigma u (r, σ) = ε * ODE.signedPow q (u (r, σ))) := by rfl
@[grind =] theorem isWarpedSemilinearSolOn_iff {S : Type*} {I : Set ℝ} {N : ℕ} {a b : ℝ → ℝ}
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} {u : ℝ × S → ℝ} :
    IsWarpedSemilinearSolOn I N a b lapSigma ε q u ↔
      ∀ r ∈ I, ∀ σ : S,
        HasDerivAt (fun s ↦ u (s, σ)) (deriv (fun s ↦ u (s, σ)) r) r ∧
          HasDerivAt (deriv (fun s ↦ u (s, σ))) (deriv (deriv (fun s ↦ u (s, σ))) r) r ∧
          warpedLaplacianLB N a b lapSigma u (r, σ) = ε * ODE.signedPow q (u (r, σ)) := Iff.rfl
@[simp] theorem isWarpedSemilinearSolOn_empty {S : Type*} (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) :
    IsWarpedSemilinearSolOn ∅ N a b lapSigma ε q u := fun _ hr ↦ hr.elim
theorem IsWarpedSemilinearSolOn.mono {S : Type*} {I J : Set ℝ} (hJI : J ⊆ I) {N : ℕ} {a b : ℝ → ℝ}
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} {u : ℝ × S → ℝ}
    (hsol : IsWarpedSemilinearSolOn I N a b lapSigma ε q u) :
    IsWarpedSemilinearSolOn J N a b lapSigma ε q u := fun r hr ↦ hsol r (hJI hr)

/-- Oddness symmetry: if `u` solves `Δ^g_{LB} u = ε u |u|^{q-1}` and `lapSigma` commutes with
negation, then `-u` is also a classical solution. -/
theorem IsWarpedSemilinearSolOn.neg {S : Type*} {I : Set ℝ} {N : ℕ} {a b : ℝ → ℝ}
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} {u : ℝ × S → ℝ}
    (hsol : IsWarpedSemilinearSolOn I N a b lapSigma ε q u)
    (hlap_neg : ∀ (f : S → ℝ) (σ : S), lapSigma (fun τ ↦ -f τ) σ = -lapSigma f σ) :
    IsWarpedSemilinearSolOn I N a b lapSigma ε q (fun p ↦ -u p) := fun r hr σ ↦ by
  obtain ⟨hd1, hd2, hpde⟩ := hsol r hr σ
  have hdn : deriv (fun s ↦ -u (s, σ)) = fun s ↦ -deriv (fun t ↦ u (t, σ)) s :=
    funext fun _ ↦ deriv.fun_neg
  have h1 := hd1.neg; have h2 := hd2.neg
  refine ⟨by rwa [← h1.deriv] at h1, by rw [hdn]; rwa [← h2.deriv] at h2, ?_⟩
  rw [warpedLaplacianLB_apply, warpedRadialLBOp_neg, hlap_neg (fun τ ↦ u (r, τ)) σ,
    ODE.signedPow_neg]
  rw [warpedLaplacianLB_apply] at hpde; linarith

/-- Classical pseudo-radial (separable) solution predicate on `I × S`. -/
def IsPseudoRadialSolOn {S : Type*} (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) : Prop :=
  IsPseudoRadialOn I u h w ∧ IsWarpedSemilinearSolOn I N a b lapSigma ε q u
theorem isPseudoRadialSolOn_def {S : Type*} (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) :
    IsPseudoRadialSolOn I N a b lapSigma ε q u h w =
      (IsPseudoRadialOn I u h w ∧ IsWarpedSemilinearSolOn I N a b lapSigma ε q u) := by rfl
@[grind =] theorem isPseudoRadialSolOn_iff {S : Type*} {I : Set ℝ} {N : ℕ} {a b : ℝ → ℝ}
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} {u : ℝ × S → ℝ} {h : ℝ → ℝ} {w : S → ℝ} :
    IsPseudoRadialSolOn I N a b lapSigma ε q u h w ↔
      IsPseudoRadialOn I u h w ∧ IsWarpedSemilinearSolOn I N a b lapSigma ε q u := Iff.rfl

/-- Classical non-radial pseudo-radial solution predicate on `I × S`. -/
def IsNonRadialPseudoRadialSolOn {S : Type*} (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) : Prop :=
  IsNonRadialPseudoRadialOn I u h w ∧ IsWarpedSemilinearSolOn I N a b lapSigma ε q u
theorem isNonRadialPseudoRadialSolOn_def {S : Type*} (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ)
    (lapSigma : (S → ℝ) → (S → ℝ)) (ε q : ℝ) (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ) :
    IsNonRadialPseudoRadialSolOn I N a b lapSigma ε q u h w =
      (IsNonRadialPseudoRadialOn I u h w ∧ IsWarpedSemilinearSolOn I N a b lapSigma ε q u) := by rfl
@[grind =] theorem isNonRadialPseudoRadialSolOn_iff {S : Type*} {I : Set ℝ} {N : ℕ} {a b : ℝ → ℝ}
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} {u : ℝ × S → ℝ} {h : ℝ → ℝ} {w : S → ℝ} :
    IsNonRadialPseudoRadialSolOn I N a b lapSigma ε q u h w ↔
      IsNonRadialPseudoRadialOn I u h w ∧ IsWarpedSemilinearSolOn I N a b lapSigma ε q u := Iff.rfl

/-- Semilinear spherical equation `Δ_S w(σ) + μ w(σ) = ε w(σ) |w(σ)|^{q-1}` on `S`. -/
def IsSphereSemilinearSol {S : Type*} (lapSigma : (S → ℝ) → (S → ℝ)) (ε q μ : ℝ) (w : S → ℝ) :
    Prop := ∀ σ : S, lapSigma w σ + μ * w σ = ε * ODE.signedPow q (w σ)
theorem isSphereSemilinearSol_def {S : Type*} (lapSigma : (S → ℝ) → (S → ℝ)) (ε q μ : ℝ)
    (w : S → ℝ) : IsSphereSemilinearSol lapSigma ε q μ w =
      (∀ σ : S, lapSigma w σ + μ * w σ = ε * ODE.signedPow q (w σ)) := by rfl
@[grind =] theorem isSphereSemilinearSol_iff {S : Type*} {lapSigma : (S → ℝ) → (S → ℝ)}
    {ε q μ : ℝ} {w : S → ℝ} : IsSphereSemilinearSol lapSigma ε q μ w ↔
      ∀ σ : S, lapSigma w σ + μ * w σ = ε * ODE.signedPow q (w σ) := Iff.rfl

/-- Nonconstant solution predicate for `Δ_S w + μ w = ε w |w|^{q-1}` on `S`. -/
def IsNonconstantSphereSemilinearSol {S : Type*} (lapSigma : (S → ℝ) → (S → ℝ)) (ε q μ : ℝ)
    (w : S → ℝ) : Prop :=
  IsSphereSemilinearSol lapSigma ε q μ w ∧ ∃ σ₁ σ₂ : S, w σ₁ ≠ w σ₂
theorem isNonconstantSphereSemilinearSol_def {S : Type*} (lapSigma : (S → ℝ) → (S → ℝ))
    (ε q μ : ℝ) (w : S → ℝ) : IsNonconstantSphereSemilinearSol lapSigma ε q μ w =
      (IsSphereSemilinearSol lapSigma ε q μ w ∧ ∃ σ₁ σ₂ : S, w σ₁ ≠ w σ₂) := by rfl
@[grind =] theorem isNonconstantSphereSemilinearSol_iff {S : Type*}
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q μ : ℝ} {w : S → ℝ} :
    IsNonconstantSphereSemilinearSol lapSigma ε q μ w ↔
      IsSphereSemilinearSol lapSigma ε q μ w ∧ ∃ σ₁ σ₂ : S, w σ₁ ≠ w σ₂ := Iff.rfl

/-- Exact bridge between `ODE.IsAngularODESol` and `PaperLib.PDE.IsSphereSemilinearSol` for `∂_θ²`.
-/
theorem isAngularODESol_iff_isSphereSemilinearSol (μ ε q : ℝ) (w : ℝ → ℝ) :
    ODE.IsAngularODESol μ ε q w ↔
      (∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (deriv (deriv w) θ) θ) ∧
        IsSphereSemilinearSol (fun f θ ↦ deriv (deriv f) θ) ε q μ w := by
  constructor
  · intro hw
    refine ⟨fun θ ↦ ⟨hw.hasDerivAt θ, by rw [hw.deriv_deriv θ]; exact hw.hasDerivAt_deriv θ⟩,
      fun θ ↦ by dsimp only; rw [hw.deriv_deriv θ, ODE.planarForceQ_apply]; ring⟩
  · rintro ⟨hd, hsol⟩ θ
    have heq : deriv (deriv w) θ = ODE.planarForceQ μ ε q (w θ) := by
      rw [ODE.planarForceQ_apply]; have hθ := hsol θ; dsimp only at hθ; linarith
    exact ⟨(hd θ).1, heq ▸ (hd θ).2⟩

/-- Canonical radial scaling profile `h_0(r) = b(r) ^ (2 / (1 - q))`. -/
noncomputable def warpedRadialProfile (b : ℝ → ℝ) (q r : ℝ) : ℝ := (b r) ^ (2 / (1 - q))
theorem warpedRadialProfile_def (b : ℝ → ℝ) (q : ℝ) :
    warpedRadialProfile b q = fun r ↦ (b r) ^ (2 / (1 - q)) := by rfl
@[grind =] theorem warpedRadialProfile_apply (b : ℝ → ℝ) (q r : ℝ) :
    warpedRadialProfile b q r = (b r) ^ (2 / (1 - q)) := by rfl
theorem warpedRadialProfile_pos {b : ℝ → ℝ} {q r : ℝ} (hb : 0 < b r) :
    0 < warpedRadialProfile b q r := Real.rpow_pos_of_pos hb _

/-- Algebraic scaling identity: `b(r)² * signedPow q (b(r)^(2/(1-q))) = b(r)^(2/(1-q))`. -/
theorem sq_mul_signedPow_warpedRadialProfile {b : ℝ → ℝ} {q r : ℝ} (hb : 0 < b r) (hq : q ≠ 1) :
    (b r) ^ 2 * ODE.signedPow q (warpedRadialProfile b q r) = warpedRadialProfile b q r := by
  rw [warpedRadialProfile_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [ODE.signedPow_of_pos (Real.rpow_pos_of_pos hb _), ← Real.rpow_mul hb.le,
    ← Real.rpow_natCast (b r) 2, ← Real.rpow_add hb]
  congr 1; push_cast; field_simp [h1q]; ring

/-- Inverse-square scaling identity: `b(r)⁻² * b(r)^(2/(1-q)) = signedPow q (b(r)^(2/(1-q)))`. -/
theorem inv_sq_mul_warpedRadialProfile {b : ℝ → ℝ} {q r : ℝ} (hb : 0 < b r) (hq : q ≠ 1) :
    ((b r) ^ 2)⁻¹ * warpedRadialProfile b q r = ODE.signedPow q (warpedRadialProfile b q r) := by
  nth_rw 1 [← sq_mul_signedPow_warpedRadialProfile hb hq]
  exact inv_mul_cancel_left₀ (sq_pos_of_pos hb).ne' _

/-- First derivative of `PaperLib.PDE.warpedRadialProfile b q` at any point where `b r > 0` and `q ≠
1`. -/
theorem hasDerivAt_warpedRadialProfile {b : ℝ → ℝ} {q r b' : ℝ} (hb : 0 < b r) (hq : q ≠ 1)
    (hd : HasDerivAt b b' r) :
    HasDerivAt (warpedRadialProfile b q) (2 / (1 - q) * (b r) ^ ((1 + q) / (1 - q)) * b') r := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  refine ((Real.hasDerivAt_rpow_const (p := 2 / (1 - q)) (Or.inl hb.ne')).comp r hd).congr_deriv ?_
  rw [show 2 / (1 - q) - 1 = (1 + q) / (1 - q) by field_simp [h1q]; ring]

/-- True `N`-dimensional metric compatibility condition on `I`: `h₀ = b^(2/(1-q))` is twice
differentiable (`HasDerivAt`) and satisfies `L_{a,b,N}(h₀) = μ h₀`. -/
def SatisfiesWarpedMetricConditionOn (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ) (q μ : ℝ) : Prop :=
  ∀ r ∈ I,
    HasDerivAt (warpedRadialProfile b q) (deriv (warpedRadialProfile b q) r) r ∧
      HasDerivAt (deriv (warpedRadialProfile b q))
        (deriv (deriv (warpedRadialProfile b q)) r) r ∧
      warpedRadialLBOp N a b (warpedRadialProfile b q) r = μ * warpedRadialProfile b q r
theorem satisfiesWarpedMetricConditionOn_def (I : Set ℝ) (N : ℕ) (a b : ℝ → ℝ) (q μ : ℝ) :
    SatisfiesWarpedMetricConditionOn I N a b q μ =
      (∀ r ∈ I, HasDerivAt (warpedRadialProfile b q) (deriv (warpedRadialProfile b q) r) r ∧
        HasDerivAt (deriv (warpedRadialProfile b q))
          (deriv (deriv (warpedRadialProfile b q)) r) r ∧
        warpedRadialLBOp N a b (warpedRadialProfile b q) r = μ * warpedRadialProfile b q r) := by
  rfl
@[grind =] theorem satisfiesWarpedMetricConditionOn_iff {I : Set ℝ} {N : ℕ} {a b : ℝ → ℝ}
    {q μ : ℝ} : SatisfiesWarpedMetricConditionOn I N a b q μ ↔
      ∀ r ∈ I, HasDerivAt (warpedRadialProfile b q) (deriv (warpedRadialProfile b q) r) r ∧
        HasDerivAt (deriv (warpedRadialProfile b q))
          (deriv (deriv (warpedRadialProfile b q)) r) r ∧
        warpedRadialLBOp N a b (warpedRadialProfile b q) r = μ * warpedRadialProfile b q r :=
  Iff.rfl
@[simp] theorem satisfiesWarpedMetricConditionOn_empty (N : ℕ) (a b : ℝ → ℝ) (q μ : ℝ) :
    SatisfiesWarpedMetricConditionOn ∅ N a b q μ := fun _ hr ↦ hr.elim

/-- Two-dimensional divergence-form metric compatibility condition on `I`:
`(a(r)⁻¹ b(r)^(2/(1-q)) b'(r))' = μ (1 - q) / 2 * a(r) b(r)^((1+q)/(1-q))` via `HasDerivAt`. -/
def SatisfiesWarpedMetricCondition2DOn (I : Set ℝ) (a b : ℝ → ℝ) (q μ : ℝ) : Prop :=
  ∀ r ∈ I, HasDerivAt (fun s ↦ (a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s)
    (μ * (1 - q) / 2 * a r * (b r) ^ ((1 + q) / (1 - q))) r
theorem satisfiesWarpedMetricCondition2DOn_def (I : Set ℝ) (a b : ℝ → ℝ) (q μ : ℝ) :
    SatisfiesWarpedMetricCondition2DOn I a b q μ =
      (∀ r ∈ I, HasDerivAt (fun s ↦ (a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s)
        (μ * (1 - q) / 2 * a r * (b r) ^ ((1 + q) / (1 - q))) r) := by rfl
@[grind =] theorem satisfiesWarpedMetricCondition2DOn_iff {I : Set ℝ} {a b : ℝ → ℝ} {q μ : ℝ} :
    SatisfiesWarpedMetricCondition2DOn I a b q μ ↔
      ∀ r ∈ I, HasDerivAt (fun s ↦ (a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s)
        (μ * (1 - q) / 2 * a r * (b r) ^ ((1 + q) / (1 - q))) r := Iff.rfl
@[simp] theorem satisfiesWarpedMetricCondition2DOn_empty (a b : ℝ → ℝ) (q μ : ℝ) :
    SatisfiesWarpedMetricCondition2DOn ∅ a b q μ := fun _ hr ↦ hr.elim

/-- Exact equivalence between the `N = 2` radial Laplace–Beltrami metric condition and the
divergence-form ODE `(a⁻¹ b^(2/(1-q)) b')' = μ (1 - q) / 2 * a b^((1+q)/(1-q))` on any open set
`I` where `IsWarpedMetricOn I a b` and `q ≠ 1`. Requires no extra higher-order assumptions on `b`.
-/
theorem satisfiesWarpedMetricConditionOn_two_iff {I : Set ℝ} (hI : IsOpen I)
    {a b : ℝ → ℝ} (hg : IsWarpedMetricOn I a b) {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricConditionOn I 2 a b q μ ↔
      SatisfiesWarpedMetricCondition2DOn I a b q μ := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hflux : ∀ s ∈ I, warpedRatio a b s * deriv (warpedRadialProfile b q) s =
      2 / (1 - q) * ((a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s) := fun s hs ↦ by
    rw [(hasDerivAt_warpedRadialProfile (hg.pos_b hs) hq (hg.hasDerivAt_b hs)).deriv,
      warpedRatio_apply, b_rpow_eq_mul_shift (hg.pos_b hs) hq]; ring
  refine forall₂_congr fun r hr ↦ ?_
  have hc_ne : warpedRatio a b r ≠ 0 := (warpedRatio_pos (hg.pos_a hr) (hg.pos_b hr)).ne'
  have hc_hd := hg.hasDerivAt_warpedRatio hr
  have hh0_hd := hasDerivAt_warpedRadialProfile (hg.pos_b hr) hq (hg.hasDerivAt_b hr)
  constructor
  · rintro ⟨_, hh'_hd, hode⟩
    have hev : (fun s ↦ (a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s) =ᶠ[𝓝 r]
        fun s ↦ (1 - q) / 2 * (warpedRatio a b s * deriv (warpedRadialProfile b q) s) := by
      filter_upwards [hI.mem_nhds hr] with s hs; rw [hflux s hs]; field_simp [h1q]
    have hprod : HasDerivAt (fun s ↦ warpedRatio a b s * deriv (warpedRadialProfile b q) s) _ r :=
      hc_hd.mul hh'_hd
    have hval := warpedRadialLBOp_two_eq_mul_deriv (hg.ne_zero_a hr) (hg.ne_zero_b hr)
      (hg.differentiableAt_a hr) (hg.differentiableAt_b hr) hh'_hd.differentiableAt
    rw [hprod.deriv] at hval
    have hderiv_val : deriv (warpedRatio a b) r * deriv (warpedRadialProfile b q) r +
        warpedRatio a b r * deriv (deriv (warpedRadialProfile b q)) r =
        μ * a r * (b r) ^ ((1 + q) / (1 - q)) := by
      apply mul_left_cancel₀ hc_ne
      rw [← hval, hode, warpedRadialProfile_apply, b_rpow_eq_mul_shift (hg.pos_b hr) hq,
        warpedRatio_apply]; field_simp [hg.ne_zero_a hr]
    exact ((hprod.const_mul ((1 - q) / 2)).congr_of_eventuallyEq hev).congr_deriv
      (by rw [hderiv_val]; ring)
  · intro hF
    have hev_h' : deriv (warpedRadialProfile b q) =ᶠ[𝓝 r] fun s ↦
        (2 / (1 - q) * ((a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s)) / warpedRatio a b s := by
      filter_upwards [hI.mem_nhds hr] with s hs
      rw [← hflux s hs, mul_div_cancel_left₀ _ (warpedRatio_pos (hg.pos_a hs) (hg.pos_b hs)).ne']
    have hh'_raw := ((hF.const_mul (2 / (1 - q))).div hc_hd hc_ne).congr_of_eventuallyEq hev_h'
    have hh'_hd : HasDerivAt (deriv (warpedRadialProfile b q))
        (deriv (deriv (warpedRadialProfile b q)) r) r := by rwa [← hh'_raw.deriv] at hh'_raw
    have hprod_ev : (fun s ↦ warpedRatio a b s * deriv (warpedRadialProfile b q) s) =ᶠ[𝓝 r]
        fun s ↦ 2 / (1 - q) * ((a s)⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s) :=
      Filter.mem_of_superset (hI.mem_nhds hr) hflux
    refine ⟨by rwa [← hh0_hd.deriv] at hh0_hd, hh'_hd, ?_⟩
    rw [warpedRadialLBOp_two_eq_mul_deriv (hg.ne_zero_a hr) (hg.ne_zero_b hr)
      (hg.differentiableAt_a hr) (hg.differentiableAt_b hr) hh'_hd.differentiableAt,
      hprod_ev.deriv_eq, (hF.const_mul (2 / (1 - q))).deriv, warpedRatio_apply,
      warpedRadialProfile_apply, b_rpow_eq_mul_shift (hg.pos_b hr) hq]
    have ha_ne := hg.ne_zero_a hr; field_simp [h1q, ha_ne]

/-- Exact **mode-`k`** predicate for an angular profile `w : ℝ → ℝ`: `k ≥ 1` and `2π / k` is the
least positive period of `w`. -/
def IsPeriodicMode (k : ℕ) (w : ℝ → ℝ) : Prop :=
  0 < k ∧ Function.Periodic w (2 * Real.pi / k) ∧
    ∀ T : ℝ, 0 < T → Function.Periodic w T → 2 * Real.pi / k ≤ T
theorem isPeriodicMode_def (k : ℕ) (w : ℝ → ℝ) : IsPeriodicMode k w =
    (0 < k ∧ Function.Periodic w (2 * Real.pi / k) ∧
      ∀ T : ℝ, 0 < T → Function.Periodic w T → 2 * Real.pi / k ≤ T) := by rfl
@[grind =] theorem isPeriodicMode_iff {k : ℕ} {w : ℝ → ℝ} : IsPeriodicMode k w ↔
    0 < k ∧ Function.Periodic w (2 * Real.pi / k) ∧
      ∀ T : ℝ, 0 < T → Function.Periodic w T → 2 * Real.pi / k ≤ T := Iff.rfl
theorem IsPeriodicMode.pos {k : ℕ} {w : ℝ → ℝ} (h : IsPeriodicMode k w) : 0 < k := h.1
theorem IsPeriodicMode.periodic_div {k : ℕ} {w : ℝ → ℝ} (h : IsPeriodicMode k w) :
    Function.Periodic w (2 * Real.pi / k) := h.2.1
theorem IsPeriodicMode.le_of_periodic {k : ℕ} {w : ℝ → ℝ} (h : IsPeriodicMode k w) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic w T) : 2 * Real.pi / k ≤ T := h.2.2 T hT hper

/-- Every mode-`k` function is `2π`-periodic. -/
theorem IsPeriodicMode.periodic_two_pi {k : ℕ} {w : ℝ → ℝ} (h : IsPeriodicMode k w) :
    Function.Periodic w (2 * Real.pi) := by
  have hm := h.periodic_div.nat_mul k
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.pos.ne')] at hm

/-- Every mode-`k` function is nonconstant. -/
theorem IsPeriodicMode.exists_ne {k : ℕ} {w : ℝ → ℝ} (h : IsPeriodicMode k w) :
    ∃ θ₁ θ₂ : ℝ, w θ₁ ≠ w θ₂ := by
  by_contra hc; push Not at hc
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr h.pos
  have hle := h.le_of_periodic (div_pos Real.pi_pos hk_pos) fun _ ↦ hc _ _
  linarith [div_lt_div_of_pos_right (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi) hk_pos]

/-- Uniqueness of the mode index `k` for a given function `w`. -/
theorem IsPeriodicMode.eq_of_isPeriodicMode {k₁ k₂ : ℕ} {w : ℝ → ℝ}
    (h₁ : IsPeriodicMode k₁ w) (h₂ : IsPeriodicMode k₂ w) : k₁ = k₂ := by
  have hk₁ : (0 : ℝ) < k₁ := Nat.cast_pos.mpr h₁.pos
  have hk₂ : (0 : ℝ) < k₂ := Nat.cast_pos.mpr h₂.pos
  have heq : (2 * Real.pi) / k₁ = (2 * Real.pi) / k₂ := le_antisymm
    (h₁.le_of_periodic (div_pos (by linarith [Real.pi_pos]) hk₂) h₂.periodic_div)
    (h₂.le_of_periodic (div_pos (by linarith [Real.pi_pos]) hk₁) h₁.periodic_div)
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
    field_simp [hk₁.ne', hk₂.ne'] at heq; nlinarith [Real.pi_pos]
  exact_mod_cast hcast

/-- Scaling by a nonzero constant preserves `PaperLib.PDE.IsPeriodicMode`. -/
theorem IsPeriodicMode.const_mul {k : ℕ} {w : ℝ → ℝ} (h : IsPeriodicMode k w) {c : ℝ}
    (hc : c ≠ 0) : IsPeriodicMode k (fun θ ↦ c * w θ) :=
  ⟨h.pos, fun θ ↦ by dsimp only; rw [h.periodic_div θ],
    fun T hT hper ↦ h.le_of_periodic hT fun θ ↦ mul_left_cancel₀ hc (hper θ)⟩

/-- Pure harmonic `θ ↦ sin (k * θ + φ)` has exact mode `k` for every `k ≥ 1` and phase `φ`. -/
theorem isPeriodicMode_sin_mul {k : ℕ} (hk : 0 < k) (φ : ℝ) :
    IsPeriodicMode k (fun θ ↦ Real.sin (k * θ + φ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨hk, fun θ ↦ ?_, fun T hT hper ↦ ?_⟩
  · dsimp only
    rw [show (k : ℝ) * (θ + 2 * Real.pi / k) + φ = ((k : ℝ) * θ + φ) + 2 * Real.pi by
      field_simp [hk_pos.ne']; ring, Real.sin_add_two_pi]
  · by_contra hlt; push Not at hlt
    have hkT_pos : 0 < (k : ℝ) * T := mul_pos hk_pos hT
    have hkT_lt : (k : ℝ) * T < 2 * Real.pi := by
      calc (k : ℝ) * T < (k : ℝ) * (2 * Real.pi / k) := mul_lt_mul_of_pos_left hlt hk_pos
        _ = 2 * Real.pi := mul_div_cancel₀ _ hk_pos.ne'
    let θ₀ : ℝ := (Real.pi / 2 - φ) / k
    have harg0 : (k : ℝ) * θ₀ + φ = Real.pi / 2 := by
      dsimp only [θ₀]; rw [mul_div_cancel₀ _ hk_pos.ne']; ring
    have hval := hper θ₀; dsimp only at hval
    rw [show (k : ℝ) * (θ₀ + T) + φ = (k : ℝ) * T + Real.pi / 2 by linarith [harg0],
      harg0, Real.sin_add_pi_div_two, Real.sin_pi_div_two] at hval
    rcases le_or_gt ((k : ℝ) * T) Real.pi with hle | hgt
    · have hlt' := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hkT_pos.le, hle⟩ hkT_pos
      rw [Real.cos_zero] at hlt'; linarith
    · have h1 : 0 < 2 * Real.pi - (k : ℝ) * T := sub_pos.mpr hkT_lt
      have hlt' := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, by linarith⟩ h1
      rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt'; linarith

/-- Pure harmonic `θ ↦ cos (k * θ + φ)` has exact mode `k` for every `k ≥ 1` and phase `φ`. -/
theorem isPeriodicMode_cos_mul {k : ℕ} (hk : 0 < k) (φ : ℝ) :
    IsPeriodicMode k (fun θ ↦ Real.cos (k * θ + φ)) := by
  rw [show (fun θ : ℝ ↦ Real.cos (k * θ + φ)) = fun θ ↦ Real.sin (k * θ + (φ + Real.pi / 2)) from
    funext fun θ ↦ by
      rw [show (k : ℝ) * θ + (φ + Real.pi / 2) = (k * θ + φ) + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]]
  exact isPeriodicMode_sin_mul hk (φ + Real.pi / 2)

end Predicates

/-! ### 3. Pseudo-Radial Separation Equivalence -/

section SeparationEquivalence

/-- Pointwise separation identity for a pseudo-radial solution of `Δ^g_{LB} u = ε u |u|^{q-1}`
on an open set `I` where `b` does not vanish. -/
theorem separable_pde_eq_of_isWarpedSemilinearSolOn {S : Type*} {I : Set ℝ} (hI : IsOpen I)
    {N : ℕ} {a b : ℝ → ℝ} (hb_ne : ∀ r ∈ I, b r ≠ 0) {lapSigma : (S → ℝ) → (S → ℝ)}
    {ε q : ℝ} {u : ℝ × S → ℝ} {h : ℝ → ℝ} {w : S → ℝ} (hpr : IsPseudoRadialOn I u h w)
    (hsol : IsWarpedSemilinearSolOn I N a b lapSigma ε q u)
    (hlap : ∀ r ∈ I, ∀ σ : S, lapSigma (fun τ ↦ h r * w τ) σ = h r * lapSigma w σ)
    {r : ℝ} (hr : r ∈ I) (σ : S) :
    warpedRadialLBOp N a b h r * w σ + h r * lapSigma w σ =
      ε * (b r) ^ 2 * ODE.signedPow q (h r) * ODE.signedPow q (w σ) := by
  have hpde := (hsol r hr σ).2.2
  rw [warpedLaplacianLB_of_isPseudoRadialOn hI N a b lapSigma hpr hlap hr σ,
    hpr r hr σ, ODE.signedPow_mul] at hpde
  calc warpedRadialLBOp N a b h r * w σ + h r * lapSigma w σ
    _ = (b r) ^ 2 * (((b r) ^ 2)⁻¹ * (warpedRadialLBOp N a b h r * w σ + h r * lapSigma w σ)) :=
        (mul_inv_cancel_left₀ (pow_ne_zero 2 (hb_ne r hr)) _).symm
    _ = (b r) ^ 2 * (ε * (ODE.signedPow q (h r) * ODE.signedPow q (w σ))) := by rw [hpde]
    _ = ε * (b r) ^ 2 * ODE.signedPow q (h r) * ODE.signedPow q (w σ) := by ring

private lemma hasDerivAt_radial_of_isPseudoRadialSolOn {S : Type*} {I : Set ℝ} (hI : IsOpen I)
    {N : ℕ} {a b : ℝ → ℝ} {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} {u : ℝ × S → ℝ}
    {h : ℝ → ℝ} {w : S → ℝ} {σ₀ : S} (hw₀ : w σ₀ ≠ 0) (hpr : IsPseudoRadialOn I u h w)
    (hsol : IsWarpedSemilinearSolOn I N a b lapSigma ε q u) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt h (deriv h r) r ∧ HasDerivAt (deriv h) (deriv (deriv h) r) r := by
  have hev_fn : ∀ t ∈ I, h =ᶠ[𝓝 t] fun s ↦ (w σ₀)⁻¹ * u (s, σ₀) := fun t ht ↦ by
    filter_upwards [hI.mem_nhds ht] with s hs; rw [hpr s hs σ₀]; field_simp [hw₀]
  have hd1_raw := ((hsol r hr σ₀).1.const_mul (w σ₀)⁻¹).congr_of_eventuallyEq (hev_fn r hr)
  have hd1_ev : deriv h =ᶠ[𝓝 r] fun s ↦ (w σ₀)⁻¹ * deriv (fun t ↦ u (t, σ₀)) s := by
    filter_upwards [hI.mem_nhds hr] with s hs; rw [(hev_fn s hs).deriv_eq, deriv_const_mul_field]
  have hd2_raw := ((hsol r hr σ₀).2.1.const_mul (w σ₀)⁻¹).congr_of_eventuallyEq hd1_ev
  exact ⟨by rwa [← hd1_raw.deriv] at hd1_raw, by rwa [← hd2_raw.deriv] at hd2_raw⟩

private lemma exists_mu_lam_of_separable_pde {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {I₁ : Set ℝ} (hI₁_ne : I₁.Nonempty) {N : ℕ} {a b : ℝ → ℝ} (hb_pos : ∀ r ∈ I₁, 0 < b r)
    {lapSigma : (S → ℝ) → (S → ℝ)} {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) {h : ℝ → ℝ}
    (hh_ne : ∀ r ∈ I₁, h r ≠ 0) {w : S → ℝ} (hw_cont : Continuous w)
    (hw_nc : ∃ σ₁ σ₂ : S, w σ₁ ≠ w σ₂)
    (hsep : ∀ r ∈ I₁, ∀ σ : S, warpedRadialLBOp N a b h r * w σ + h r * lapSigma w σ =
      ε * (b r) ^ 2 * ODE.signedPow q (h r) * ODE.signedPow q (w σ)) :
    ∃ μ : ℝ, ∃ lam > 0, (∀ r ∈ I₁, (b r) ^ 2 * |h r| ^ (q - 1) = lam) ∧
      (∀ r ∈ I₁, warpedRadialLBOp N a b h r = μ * h r) ∧
      (∀ σ : S, lapSigma w σ + μ * w σ = (ε * lam) * ODE.signedPow q (w σ)) := by
  obtain ⟨r₀, hr₀⟩ := hI₁_ne
  let μ : ℝ := warpedRadialLBOp N a b h r₀ / h r₀
  let lam : ℝ := (b r₀) ^ 2 * |h r₀| ^ (q - 1)
  have hlam_pos : 0 < lam := mul_pos (sq_pos_of_pos (hb_pos r₀ hr₀))
    (Real.rpow_pos_of_pos (abs_pos.mpr (hh_ne r₀ hr₀)) _)
  have hdiv : ∀ r ∈ I₁, ∀ σ : S, (warpedRadialLBOp N a b h r / h r) * w σ + lapSigma w σ =
      ε * ((b r) ^ 2 * |h r| ^ (q - 1)) * ODE.signedPow q (w σ) := fun r hr σ ↦ by
    have hhr := hh_ne r hr; have h0 := hsep r hr σ; rw [ODE.signedPow_apply q (h r)] at h0
    calc (warpedRadialLBOp N a b h r / h r) * w σ + lapSigma w σ
      _ = (warpedRadialLBOp N a b h r * w σ + h r * lapSigma w σ) / h r := by field_simp [hhr]
      _ = (ε * (b r) ^ 2 * (h r * |h r| ^ (q - 1)) * ODE.signedPow q (w σ)) / h r := by rw [h0]
      _ = ε * ((b r) ^ 2 * |h r| ^ (q - 1)) * ODE.signedPow q (w σ) := by field_simp [hhr]
  have hw_nz : ∃ σ₀ : S, w σ₀ ≠ 0 := by
    obtain ⟨σ₁, σ₂, hne⟩ := hw_nc
    by_cases h1 : w σ₁ = 0; · exact ⟨σ₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨σ₁, h1⟩
  have hcoeff : ∀ r ∈ I₁,
      (b r) ^ 2 * |h r| ^ (q - 1) = lam ∧ warpedRadialLBOp N a b h r / h r = μ := fun r hr ↦ by
    have hdiff : ∀ σ : S, (warpedRadialLBOp N a b h r / h r - μ) * w σ =
        (ε * ((b r) ^ 2 * |h r| ^ (q - 1) - lam)) * (w σ * |w σ| ^ (q - 1)) := fun σ ↦ by
      have hr1 := hdiv r hr σ; have hr0 := hdiv r₀ hr₀ σ
      rw [ODE.signedPow_apply] at hr1 hr0; dsimp only [μ, lam]; linarith
    have hlam_eq : (b r) ^ 2 * |h r| ^ (q - 1) = lam := by
      by_contra hne
      have hd_ne : ε * ((b r) ^ 2 * |h r| ^ (q - 1) - lam) ≠ 0 :=
        mul_ne_zero hε (sub_ne_zero.mpr hne)
      refine not_signedPow_eq_const_mul_of_nonconstant hw_cont hw_nc hq
        ((warpedRadialLBOp N a b h r / h r - μ) / (ε * ((b r) ^ 2 * |h r| ^ (q - 1) - lam))) ?_
      intro σ; have hσ := hdiff σ; field_simp [hd_ne]; linarith
    obtain ⟨σ₀, hσ₀⟩ := hw_nz
    have h0 := hdiff σ₀; rw [hlam_eq, sub_self, mul_zero, zero_mul] at h0
    exact ⟨hlam_eq, sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hσ₀)⟩
  exact ⟨μ, lam, hlam_pos, fun r hr ↦ (hcoeff r hr).1,
    fun r hr ↦ (div_eq_iff (hh_ne r hr)).mp (hcoeff r hr).2,
    fun σ ↦ by have h0 := hdiv r₀ hr₀ σ; dsimp only [μ, lam] at h0 ⊢; linarith⟩

/-- Sufficiency (backward) direction of the pseudo-radial separation equivalence: if `a, b` satisfy
the metric compatibility condition for `μ` on open nonempty `I` (`b > 0`), `q ≠ 1`, and `w` is a
nonconstant solution of `Δ_S w + μ w = ε w |w|^{q-1}`, then `u(r, σ) = b(r)^(2/(1-q)) w(σ)` is a
classical non-radial pseudo-radial solution of `Δ^g_{LB} u = ε u |u|^{q-1}` on `I × S`. -/
theorem isNonRadialPseudoRadialSolOn_warpedRadialProfile_mul {S : Type*}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) {N : ℕ} {a b : ℝ → ℝ}
    (hb_pos : ∀ r ∈ I, 0 < b r) {lapSigma : (S → ℝ) → (S → ℝ)}
    (hlap : ∀ (c : ℝ) (f : S → ℝ) (σ : S), lapSigma (fun τ ↦ c * f τ) σ = c * lapSigma f σ)
    {ε q μ : ℝ} (hq : q ≠ 1) {w : S → ℝ}
    (hg_cond : SatisfiesWarpedMetricConditionOn I N a b q μ)
    (hw_cond : IsNonconstantSphereSemilinearSol lapSigma ε q μ w) :
    IsNonRadialPseudoRadialSolOn I N a b lapSigma ε q
      (fun p ↦ warpedRadialProfile b q p.1 * w p.2) (warpedRadialProfile b q) w := by
  have hpr := isPseudoRadialOn_mul I (warpedRadialProfile b q) w
  refine ⟨isNonRadialPseudoRadialOn_iff_exists.mpr ?_, fun r hr σ ↦ ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hI_ne
    exact ⟨hpr, ⟨r₀, hr₀, (warpedRadialProfile_pos (hb_pos r₀ hr₀)).ne'⟩, hw_cond.2⟩
  · obtain ⟨hd1, hd2, hrad⟩ := hg_cond r hr
    have hmul1 := hd1.mul_const (w σ)
    have hdmul : deriv (fun s ↦ warpedRadialProfile b q s * w σ) =
        fun s ↦ deriv (warpedRadialProfile b q) s * w σ :=
      funext fun _ ↦ deriv_mul_const_field (w σ)
    have hmul2 : HasDerivAt (deriv (fun s ↦ warpedRadialProfile b q s * w σ))
        (deriv (deriv (fun s ↦ warpedRadialProfile b q s * w σ)) r) r := by
      rw [hdmul]; have h := hd2.mul_const (w σ); rwa [← h.deriv] at h
    refine ⟨by rwa [← hmul1.deriv] at hmul1, hmul2, ?_⟩
    rw [warpedLaplacianLB_of_isPseudoRadialOn hI_open N a b lapSigma hpr
      (fun _ _ τ ↦ hlap _ w τ) hr σ, hrad,
      show lapSigma w σ = ε * ODE.signedPow q (w σ) - μ * w σ by linarith [hw_cond.1 σ]]
    have hring : ((b r) ^ 2)⁻¹ * (μ * warpedRadialProfile b q r * w σ +
          warpedRadialProfile b q r * (ε * ODE.signedPow q (w σ) - μ * w σ)) =
        ε * (((b r) ^ 2)⁻¹ * warpedRadialProfile b q r) * ODE.signedPow q (w σ) := by ring
    rw [hring, inv_sq_mul_warpedRadialProfile (hb_pos r hr) hq, mul_assoc, ← ODE.signedPow_mul]

/-- Necessity (forward) direction and canonical factorization of the pseudo-radial separation
equivalence: on an open preconnected set `I` with continuous `b > 0` and a preconnected space `S`
with continuous `w`, any classical non-radial pseudo-radial solution `u(r, σ) = h(r) w(σ)` of
`Δ^g_{LB} u = ε u |u|^{q-1}` (`ε ≠ 0`, `q ≠ 1`) has nonvanishing radial factor
`h(r) = s * C * b(r)^(2/(1-q))` (`s ∈ {-1, 1}`, `C > 0`), forces the metric compatibility
condition for some `μ : ℝ`, and yields `u(r, σ) = b(r)^(2/(1-q)) * w̃(σ)` where `w̃ = s * C * w`
is a continuous nonconstant solution of `Δ_S w̃ + μ w̃ = ε w̃ |w̃|^{q-1}`. -/
theorem exists_warpedMetricCondition_and_sphereSol_of_nonRadial
    {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {N : ℕ} {a b : ℝ → ℝ} (hb_pos : ∀ r ∈ I, 0 < b r)
    (hb_cont : ContinuousOn b I) {lapSigma : (S → ℝ) → (S → ℝ)}
    (hlap : ∀ (c : ℝ) (f : S → ℝ) (σ : S), lapSigma (fun τ ↦ c * f τ) σ = c * lapSigma f σ)
    {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) {u : ℝ × S → ℝ} {h : ℝ → ℝ} {w : S → ℝ}
    (hw_cont : Continuous w) (hsol : IsNonRadialPseudoRadialSolOn I N a b lapSigma ε q u h w) :
    ∃ (μ C s : ℝ), 0 < C ∧ (s = 1 ∨ s = -1) ∧
      SatisfiesWarpedMetricConditionOn I N a b q μ ∧ (∀ r ∈ I, h r ≠ 0) ∧
      (∀ r ∈ I, h r = (s * C) * warpedRadialProfile b q r) ∧
      IsNonconstantSphereSemilinearSol lapSigma ε q μ (fun σ ↦ (s * C) * w σ) ∧
      (∀ r ∈ I, ∀ σ : S, u (r, σ) = warpedRadialProfile b q r * ((s * C) * w σ)) := by
  obtain ⟨⟨hpr, hr_nontriv, hw_nc⟩, hpde⟩ :=
    (isNonRadialPseudoRadialOn_iff_exists.mp hsol.1), hsol.2
  have hw_nz : ∃ σ₀ : S, w σ₀ ≠ 0 := by
    obtain ⟨σ₁, σ₂, hne⟩ := hw_nc
    by_cases h1 : w σ₁ = 0; · exact ⟨σ₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨σ₁, h1⟩
  obtain ⟨σ₀, hσ₀⟩ := hw_nz
  have hh_deriv : ∀ r ∈ I,
      HasDerivAt h (deriv h r) r ∧ HasDerivAt (deriv h) (deriv (deriv h) r) r :=
    fun r hr ↦ hasDerivAt_radial_of_isPseudoRadialSolOn hI_open hσ₀ hpr hpde hr
  let I₁ : Set ℝ := {r : ℝ | r ∈ I ∧ h r ≠ 0}
  have hI₁_ne : I₁.Nonempty := by obtain ⟨r₀, hr₀, hhr₀⟩ := hr_nontriv; exact ⟨r₀, hr₀, hhr₀⟩
  obtain ⟨μ, lam, hlam_pos, heq1, heq2, hedpS⟩ :=
    exists_mu_lam_of_separable_pde hI₁_ne (fun r hr ↦ hb_pos r hr.1) hε hq (fun _ hr ↦ hr.2)
      hw_cont hw_nc fun r hr σ ↦ separable_pde_eq_of_isWarpedSemilinearSolOn hI_open
        (fun t ht ↦ (hb_pos t ht).ne') hpr hpde (fun t _ τ ↦ hlap (h t) w τ) hr.1 σ
  let C : ℝ := lam ^ (1 / (q - 1))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hlam_pos _
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have habs_h : ∀ r ∈ I, h r ≠ 0 → |h r| = C * (b r) ^ (2 / (1 - q)) := fun r hr hhr ↦ by
    have hbr := hb_pos r hr
    have hpow : |h r| ^ (q - 1) = lam * ((b r) ^ 2)⁻¹ := by
      have h1 := heq1 r ⟨hr, hhr⟩; field_simp [(sq_pos_of_pos hbr).ne']; linarith
    rw [← Real.rpow_rpow_inv (abs_nonneg (h r)) hq1, hpow,
      Real.mul_rpow hlam_pos.le (inv_nonneg.mpr (sq_nonneg (b r)))]
    congr 1
    · dsimp only [C]; rw [one_div]
    · rw [Real.inv_rpow (sq_nonneg (b r)), ← Real.rpow_neg (sq_nonneg (b r)),
        ← Real.rpow_natCast (b r) 2, ← Real.rpow_mul hbr.le]
      congr 1; push_cast; field_simp [hq1, h1q]; ring
  have hnz_sign : (∀ r ∈ I, h r ≠ 0) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ r ∈ I, h r = (s * C) * warpedRadialProfile b q r := by
    rcases eq_zero_or_nonvanishing_rpow_on_preconnected hI_conn hC_pos.le
        (fun r hr ↦ (hh_deriv r hr).1.continuousAt.continuousWithinAt) hb_cont hb_pos habs_h with
      hz | ⟨hnz, hpos | hneg⟩
    · obtain ⟨r₀, hr₀, hhr₀⟩ := hr_nontriv; exact False.elim (hhr₀ (hz r₀ hr₀))
    · exact ⟨hnz, 1, Or.inl rfl, fun r hr ↦ by rw [one_mul, warpedRadialProfile_apply, hpos r hr]⟩
    · exact ⟨hnz, -1, Or.inr rfl, fun r hr ↦ by rw [warpedRadialProfile_apply, hneg r hr]; ring⟩
  obtain ⟨hnz, s, hs, heq_h⟩ := hnz_sign
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hα_ne : s * C ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hC_pos.ne'
  refine ⟨μ, C, s, hC_pos, hs, fun r hr ↦ ?_, hnz, heq_h, ⟨fun σ ↦ ?_, ?_⟩,
    fun r hr σ ↦ by rw [hpr r hr σ, heq_h r hr]; ring⟩
  · have hev_fn : ∀ t ∈ I, warpedRadialProfile b q =ᶠ[𝓝 t] fun y ↦ (s * C)⁻¹ * h y := fun t ht ↦ by
      filter_upwards [hI_open.mem_nhds ht] with y hy; rw [heq_h y hy, inv_mul_cancel_left₀ hα_ne]
    have hd1_raw := ((hh_deriv r hr).1.const_mul (s * C)⁻¹).congr_of_eventuallyEq (hev_fn r hr)
    have hd1_ev : deriv (warpedRadialProfile b q) =ᶠ[𝓝 r] fun t ↦ (s * C)⁻¹ * deriv h t := by
      filter_upwards [hI_open.mem_nhds hr] with t ht
      rw [(hev_fn t ht).deriv_eq, deriv_const_mul_field]
    have hd2_raw := ((hh_deriv r hr).2.const_mul (s * C)⁻¹).congr_of_eventuallyEq hd1_ev
    refine ⟨by rwa [← hd1_raw.deriv] at hd1_raw, by rwa [← hd2_raw.deriv] at hd2_raw, ?_⟩
    have hev_h : h =ᶠ[𝓝 r] fun t ↦ (s * C) * warpedRadialProfile b q t :=
      Filter.mem_of_superset (hI_open.mem_nhds hr) heq_h
    have hop : warpedRadialLBOp N a b h r =
        (s * C) * warpedRadialLBOp N a b (warpedRadialProfile b q) r := by
      rw [warpedRadialLBOp_apply, hev_h.deriv.deriv_eq, hev_h.deriv.eq_of_nhds,
        ← warpedRadialLBOp_apply, warpedRadialLBOp_const_mul]
    have h2 := heq2 r ⟨hr, hnz r hr⟩
    rw [hop, heq_h r hr] at h2; exact mul_left_cancel₀ hα_ne (by linarith)
  · have hCpow : |s * C| ^ (q - 1) = lam := by
      rw [abs_mul, hs_abs, one_mul, abs_of_pos hC_pos]
      dsimp only [C]; rw [← Real.rpow_mul hlam_pos.le, one_div_mul_cancel hq1, Real.rpow_one]
    rw [hlap (s * C) w σ, ODE.signedPow_mul, ODE.signedPow_apply q (s * C), hCpow]
    linear_combination (s * C) * hedpS σ
  · obtain ⟨σ₁, σ₂, hne⟩ := hw_nc; exact ⟨σ₁, σ₂, fun h' ↦ hne (mul_left_cancel₀ hα_ne h')⟩

/-- Uniqueness of the separation eigenvalue `μ` on any nonempty `I` with `b > 0`. -/
theorem unique_mu_of_satisfiesWarpedMetricConditionOn {I : Set ℝ} (hI_ne : I.Nonempty)
    {N : ℕ} {a b : ℝ → ℝ} (hb_pos : ∀ r ∈ I, 0 < b r) {q μ₁ μ₂ : ℝ}
    (h₁ : SatisfiesWarpedMetricConditionOn I N a b q μ₁)
    (h₂ : SatisfiesWarpedMetricConditionOn I N a b q μ₂) : μ₁ = μ₂ := by
  obtain ⟨r₀, hr₀⟩ := hI_ne
  exact mul_right_cancel₀ (warpedRadialProfile_pos (hb_pos r₀ hr₀)).ne'
    ((h₁ r₀ hr₀).2.2.symm.trans (h₂ r₀ hr₀).2.2)

/-- Uniqueness of the canonical angular profile `w̃` in `u(r, σ) = b(r)^(2/(1-q)) w̃(σ)`. -/
theorem unique_angular_profile_of_factorization {S : Type*} {I : Set ℝ} (hI_ne : I.Nonempty)
    {b : ℝ → ℝ} (hb_pos : ∀ r ∈ I, 0 < b r) {q : ℝ} {u : ℝ × S → ℝ} {w₁ w₂ : S → ℝ}
    (h₁ : ∀ r ∈ I, ∀ σ : S, u (r, σ) = warpedRadialProfile b q r * w₁ σ)
    (h₂ : ∀ r ∈ I, ∀ σ : S, u (r, σ) = warpedRadialProfile b q r * w₂ σ) : w₁ = w₂ := by
  obtain ⟨r₀, hr₀⟩ := hI_ne
  exact funext fun σ ↦ mul_left_cancel₀ (warpedRadialProfile_pos (hb_pos r₀ hr₀)).ne'
    ((h₁ r₀ hr₀ σ).symm.trans (h₂ r₀ hr₀ σ))

/-- **Full if-and-only-if pseudo-radial separation equivalence** in arbitrary dimension `N`: on a
nonempty open preconnected set `I` with continuous `b > 0` and a preconnected space `S`, a
classical non-radial pseudo-radial solution `u(r, σ) = h(r) w(σ)` (`w` continuous) of
`Δ^g_{LB} u = ε u |u|^{q-1}` (`ε ≠ 0`, `q ≠ 1`) exists if and only if there exists `μ : ℝ` such
that `a, b` satisfy the `N`-dimensional metric compatibility condition on `I` and
`Δ_S w + μ w = ε w |w|^{q-1}` admits a continuous nonconstant solution on `S`. -/
theorem exists_nonRadialPseudoRadialSolOn_iff
    {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {N : ℕ} {a b : ℝ → ℝ} (hb_pos : ∀ r ∈ I, 0 < b r) (hb_cont : ContinuousOn b I)
    {lapSigma : (S → ℝ) → (S → ℝ)}
    (hlap : ∀ (c : ℝ) (f : S → ℝ) (σ : S), lapSigma (fun τ ↦ c * f τ) σ = c * lapSigma f σ)
    {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) :
    (∃ (u : ℝ × S → ℝ) (h : ℝ → ℝ) (w : S → ℝ),
      Continuous w ∧ IsNonRadialPseudoRadialSolOn I N a b lapSigma ε q u h w) ↔
      ∃ μ : ℝ, SatisfiesWarpedMetricConditionOn I N a b q μ ∧
        ∃ w : S → ℝ, Continuous w ∧ IsNonconstantSphereSemilinearSol lapSigma ε q μ w := by
  constructor
  · rintro ⟨u, h, w, hw_cont, hsol⟩
    obtain ⟨μ, C, s, _, _, hmetric, _, _, hsphere, _⟩ :=
      exists_warpedMetricCondition_and_sphereSol_of_nonRadial hI_open hI_conn hb_pos hb_cont
        hlap hε hq hw_cont hsol
    exact ⟨μ, hmetric, fun σ ↦ (s * C) * w σ, continuous_const.mul hw_cont, hsphere⟩
  · rintro ⟨μ, hmetric, w, hw_cont, hsphere⟩
    exact ⟨fun p ↦ warpedRadialProfile b q p.1 * w p.2, warpedRadialProfile b q, w, hw_cont,
      isNonRadialPseudoRadialSolOn_warpedRadialProfile_mul hI_open hI_ne hb_pos hlap hq hmetric
        hsphere⟩

private lemma lap_two_const_mul (c : ℝ) (f : ℝ → ℝ) (θ : ℝ) :
    deriv (deriv (fun τ ↦ c * f τ)) θ = c * deriv (deriv f) θ := by
  rw [show deriv (fun τ ↦ c * f τ) = fun τ ↦ c * deriv f τ from
    funext fun _ ↦ deriv_const_mul_field c]
  exact deriv_const_mul_field c

/-- **Two-dimensional (`N = 2`) specialization of the pseudo-radial separation equivalence**:
on a nonempty open preconnected set `I` with `IsWarpedMetricOn I a b` (`ε ≠ 0`, `q ≠ 1`), a
`2π`-periodic `C²` non-radial pseudo-radial solution of `Δ^g_{LB} u = ε u |u|^{q-1}` exists if and
only if there exists `μ : ℝ` satisfying the 2D divergence-form metric condition on `I` together
with a nonconstant `2π`-periodic classical solution of `ODE.IsAngularODESol μ ε q w`. -/
theorem exists_nonRadialPseudoRadialSolOn_two_iff
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {a b : ℝ → ℝ} (hg : IsWarpedMetricOn I a b) {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) :
    (∃ (u : ℝ × ℝ → ℝ) (h w : ℝ → ℝ), Function.Periodic w (2 * Real.pi) ∧
      (∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (deriv (deriv w) θ) θ) ∧
      IsNonRadialPseudoRadialSolOn I 2 a b (fun f θ ↦ deriv (deriv f) θ) ε q u h w) ↔
      ∃ μ : ℝ, SatisfiesWarpedMetricCondition2DOn I a b q μ ∧
        ∃ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) ∧
          (∃ θ₁ θ₂ : ℝ, w θ₁ ≠ w θ₂) ∧ ODE.IsAngularODESol μ ε q w := by
  constructor
  · rintro ⟨u, h, w, hw_per, hw_c2, hsol⟩
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw_c2 θ).1.continuousAt
    obtain ⟨μ, C, s, _, _, hmetric, _, _, hsphere, _⟩ :=
      exists_warpedMetricCondition_and_sphereSol_of_nonRadial hI_open hI_conn
        (fun _ hr ↦ hg.pos_b hr) hg.continuousOn_b lap_two_const_mul hε hq hw_cont hsol
    refine ⟨μ, (satisfiesWarpedMetricConditionOn_two_iff hI_open hg hq).mp hmetric,
      fun θ ↦ (s * C) * w θ, fun θ ↦ by dsimp only; rw [hw_per θ], hsphere.2, ?_⟩
    rw [isAngularODESol_iff_isSphereSemilinearSol]
    exact ⟨fun θ ↦ hasDerivAt_const_mul_c2 (hw_c2 θ).1 (hw_c2 θ).2, hsphere.1⟩
  · rintro ⟨μ, hmetric2D, w, hw_per, hw_nc, hw_ode⟩
    obtain ⟨hw_c2, hw_sph⟩ := (isAngularODESol_iff_isSphereSemilinearSol μ ε q w).mp hw_ode
    exact ⟨fun p ↦ warpedRadialProfile b q p.1 * w p.2, warpedRadialProfile b q, w, hw_per, hw_c2,
      isNonRadialPseudoRadialSolOn_warpedRadialProfile_mul hI_open hI_ne (fun _ hr ↦ hg.pos_b hr)
        lap_two_const_mul hq ((satisfiesWarpedMetricConditionOn_two_iff hI_open hg hq).mpr
          hmetric2D) ⟨hw_sph, hw_nc⟩⟩

/-- **Mode-`k` specialization of the two-dimensional separation equivalence**: preserves the exact
least positive period `2π / k`. -/
theorem exists_nonRadialPseudoRadialSolOn_mode_iff
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {a b : ℝ → ℝ} (hg : IsWarpedMetricOn I a b) {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) (k : ℕ) :
    (∃ (u : ℝ × ℝ → ℝ) (h w : ℝ → ℝ), IsPeriodicMode k w ∧
      (∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (deriv (deriv w) θ) θ) ∧
      IsNonRadialPseudoRadialSolOn I 2 a b (fun f θ ↦ deriv (deriv f) θ) ε q u h w) ↔
      ∃ μ : ℝ, SatisfiesWarpedMetricCondition2DOn I a b q μ ∧
        ∃ w : ℝ → ℝ, IsPeriodicMode k w ∧ ODE.IsAngularODESol μ ε q w := by
  constructor
  · rintro ⟨u, h, w, hw_mode, hw_c2, hsol⟩
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw_c2 θ).1.continuousAt
    obtain ⟨μ, C, s, hC_pos, hs, hmetric, _, _, hsphere, _⟩ :=
      exists_warpedMetricCondition_and_sphereSol_of_nonRadial hI_open hI_conn
        (fun _ hr ↦ hg.pos_b hr) hg.continuousOn_b lap_two_const_mul hε hq hw_cont hsol
    have hα_ne : s * C ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hC_pos.ne'
    refine ⟨μ, (satisfiesWarpedMetricConditionOn_two_iff hI_open hg hq).mp hmetric,
      fun θ ↦ (s * C) * w θ, hw_mode.const_mul hα_ne, ?_⟩
    rw [isAngularODESol_iff_isSphereSemilinearSol]
    exact ⟨fun θ ↦ hasDerivAt_const_mul_c2 (hw_c2 θ).1 (hw_c2 θ).2, hsphere.1⟩
  · rintro ⟨μ, hmetric2D, w, hw_mode, hw_ode⟩
    obtain ⟨hw_c2, hw_sph⟩ := (isAngularODESol_iff_isSphereSemilinearSol μ ε q w).mp hw_ode
    exact ⟨fun p ↦ warpedRadialProfile b q p.1 * w p.2, warpedRadialProfile b q, w, hw_mode, hw_c2,
      isNonRadialPseudoRadialSolOn_warpedRadialProfile_mul hI_open hI_ne (fun _ hr ↦ hg.pos_b hr)
        lap_two_const_mul hq ((satisfiesWarpedMetricConditionOn_two_iff hI_open hg hq).mpr
          hmetric2D) ⟨hw_sph, hw_mode.exists_ne⟩⟩

end SeparationEquivalence

/-! ### 4. Two-Dimensional Conformal and Constant-Curvature Metric Classifications -/

section GeometricClassifications

/-- **Conformal Euclidean metric** (`b(r) = r * a(r)` on open convex `I ⊆ (0, ∞)`): the 2D metric
condition is equivalent to `(r * a(r))^(2/(1-q))` being an `eulerCauchyMode μ M N` on `I`. -/
theorem satisfiesWarpedMetricCondition2DOn_conformalEuclidean_iff
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_pos : ∀ r ∈ I, 0 < r)
    {a : ℝ → ℝ} (ha : ∀ r ∈ I, 0 < a r ∧ HasDerivAt a (deriv a r) r) {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricCondition2DOn I a (fun r ↦ r * a r) q μ ↔
      ∃ M N : ℝ, ∀ r ∈ I, warpedRadialProfile (fun s ↦ s * a s) q r = eulerCauchyMode μ M N r := by
  have hg : IsWarpedMetricOn I a (fun r ↦ r * a r) := fun r hr ↦ by
    have hd : HasDerivAt (fun s ↦ s * a s) _ r := (hasDerivAt_id r).mul (ha r hr).2
    exact ⟨(ha r hr).1, mul_pos (hI_pos r hr) (ha r hr).1, (ha r hr).2, by rwa [← hd.deriv] at hd⟩
  rw [← satisfiesWarpedMetricConditionOn_two_iff hI_open hg hq,
    ← isEulerCauchySolOn_iff_exists_eulerCauchyMode hI_open hI_conv hI_pos,
    isEulerCauchySolOn_iff]
  refine forall₂_congr fun r hr ↦ ?_
  have hr_ne : r ≠ 0 := (hI_pos r hr).ne'
  have hc_ev : warpedRatio a (fun s ↦ s * a s) =ᶠ[𝓝 r] id := by
    filter_upwards [hI_open.mem_nhds hr] with s hs
    rw [warpedRatio_apply, id_eq, mul_div_cancel_right₀ s (ha s hs).1.ne']
  have hl_eq : warpedRadialLBOp 2 a (fun s ↦ s * a s)
      (warpedRadialProfile (fun s ↦ s * a s) q) r =
      r ^ 2 * deriv (deriv (warpedRadialProfile (fun s ↦ s * a s) q)) r +
        r * deriv (warpedRadialProfile (fun s ↦ s * a s) q) r := by
    rw [warpedRadialLBOp_two_eq_paperWarpedRadialOp (hg.ne_zero_a hr) (hg.ne_zero_b hr)
      (hg.differentiableAt_a hr) (hg.differentiableAt_b hr), paperWarpedRadialOp_apply,
      hc_ev.eq_of_nhds, hc_ev.deriv_eq, (hasDerivAt_id r).deriv, id_eq]; ring
  constructor
  · rintro ⟨hd1, hd2, hode⟩; rw [hl_eq] at hode
    have hval : deriv (deriv (warpedRadialProfile (fun s ↦ s * a s) q)) r =
        (μ * warpedRadialProfile (fun s ↦ s * a s) q r -
          r * deriv (warpedRadialProfile (fun s ↦ s * a s) q) r) / r ^ 2 := by
      field_simp [hr_ne]; linarith
    exact ⟨hd1, hval ▸ hd2⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨hd1, by rwa [← hd2.deriv] at hd2, ?_⟩
    rw [hl_eq, hd2.deriv]; field_simp [hr_ne]; ring

/-- **Conformal cylindrical metric** (`b = a` on open convex `I ⊆ ℝ`): the 2D metric condition is
equivalent to `a^(2/(1-q))` being a `constCoeffMode μ M N` on `I`. -/
theorem satisfiesWarpedMetricCondition2DOn_conformalCylindrical_iff
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a : ℝ → ℝ} (ha : ∀ r ∈ I, 0 < a r ∧ HasDerivAt a (deriv a r) r) {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricCondition2DOn I a a q μ ↔
      ∃ M N : ℝ, ∀ r ∈ I, warpedRadialProfile a q r = constCoeffMode μ M N r := by
  have hg : IsWarpedMetricOn I a a := fun r hr ↦
    ⟨(ha r hr).1, (ha r hr).1, (ha r hr).2, (ha r hr).2⟩
  rw [← satisfiesWarpedMetricConditionOn_two_iff hI_open hg hq,
    ← isConstCoeffSecondOrderSolOn_iff_exists_mode hI_open hI_conv,
    isConstCoeffSecondOrderSolOn_iff]
  refine forall₂_congr fun r hr ↦ ?_
  have hc_ev : warpedRatio a a =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hI_open.mem_nhds hr] with s hs; rw [warpedRatio_apply, div_self (ha s hs).1.ne']
  have hl_eq : warpedRadialLBOp 2 a a (warpedRadialProfile a q) r =
      deriv (deriv (warpedRadialProfile a q)) r := by
    rw [warpedRadialLBOp_two_eq_paperWarpedRadialOp (hg.ne_zero_a hr) (hg.ne_zero_b hr)
      (hg.differentiableAt_a hr) (hg.differentiableAt_b hr), paperWarpedRadialOp_apply,
      hc_ev.eq_of_nhds, hc_ev.deriv_eq, deriv_const]; ring
  exact ⟨fun ⟨hd1, hd2, hode⟩ ↦ ⟨hd1, (hl_eq ▸ hode) ▸ hd2⟩,
    fun ⟨hd1, hd2⟩ ↦ ⟨hd1, by rwa [← hd2.deriv] at hd2, by rw [hl_eq, hd2.deriv]⟩⟩

/-- **Geodesic polar metric** (`a ≡ 1`): for twice-differentiable `b > 0` on `I` and `q ≠ 1`,
the 2D metric condition simplifies to `2/(1-q) * (b')² + b * b'' = μ (1 - q) / 2`. -/
theorem satisfiesWarpedMetricCondition2DOn_geodesicPolar_iff {I : Set ℝ} {b : ℝ → ℝ}
    (hb_pos : ∀ r ∈ I, 0 < b r)
    (hb_c2 : ∀ r ∈ I, HasDerivAt b (deriv b r) r ∧ HasDerivAt (deriv b) (deriv (deriv b) r) r)
    {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricCondition2DOn I (fun _ ↦ 1) b q μ ↔
      ∀ r ∈ I, 2 / (1 - q) * (deriv b r) ^ 2 + b r * deriv (deriv b) r = μ * (1 - q) / 2 := by
  refine forall₂_congr fun r hr ↦ ?_
  have hbr := hb_pos r hr
  have hd_prod : HasDerivAt (fun s ↦ warpedRadialProfile b q s * deriv b s)
      ((b r) ^ ((1 + q) / (1 - q)) *
        (2 / (1 - q) * (deriv b r) ^ 2 + b r * deriv (deriv b) r)) r :=
    ((hasDerivAt_warpedRadialProfile hbr hq (hb_c2 r hr).1).mul (hb_c2 r hr).2).congr_deriv
      (by rw [warpedRadialProfile_apply, b_rpow_eq_mul_shift hbr hq]; ring)
  rw [show (fun s ↦ ((1 : ℝ))⁻¹ * (b s) ^ (2 / (1 - q)) * deriv b s) =
      fun s ↦ warpedRadialProfile b q s * deriv b s from
      funext fun s ↦ by simp [warpedRadialProfile_apply]]
  refine ⟨fun h ↦ mul_left_cancel₀ (Real.rpow_pos_of_pos hbr ((1 + q) / (1 - q))).ne' ?_,
    fun heq ↦ hd_prod.congr_deriv (by dsimp only; rw [heq]; ring)⟩
  have hu := hd_prod.unique h; dsimp only at hu; linarith

/-- **Euclidean plane** (`a ≡ 1`, `b(r) = r` on nonempty `I ⊆ (0, ∞)`): the 2D metric condition
holds if and only if `μ = 4 / (1 - q)²`. -/
theorem satisfiesWarpedMetricCondition2DOn_euclideanPlane_iff {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_pos : ∀ r ∈ I, 0 < r) {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricCondition2DOn I (fun _ ↦ 1) id q μ ↔ μ = 4 / (1 - q) ^ 2 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hd1_fn : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun s ↦ (hasDerivAt_id s).deriv
  have hc2 : ∀ r ∈ I, HasDerivAt (id : ℝ → ℝ) (deriv id r) r ∧
      HasDerivAt (deriv (id : ℝ → ℝ)) (deriv (deriv id) r) r := fun r _ ↦
    ⟨by rw [hd1_fn]; exact hasDerivAt_id r, by rw [hd1_fn, deriv_const]; exact hasDerivAt_const r 1⟩
  rw [satisfiesWarpedMetricCondition2DOn_geodesicPolar_iff (b := id) hI_pos hc2 hq]
  refine ⟨fun h ↦ ?_, fun hμ r _ ↦ by rw [hd1_fn, deriv_const, hμ]; field_simp [h1q]; ring⟩
  obtain ⟨r₀, hr₀⟩ := hI_ne; have h0 := h r₀ hr₀
  rw [hd1_fn, deriv_const] at h0; field_simp [h1q] at h0 ⊢; linarith

/-- **Round 2-sphere `𝕊²`** (`a ≡ 1`, `b(r) = sin r` on nonempty open `I ⊆ (0, π)`): the 2D
metric condition holds if and only if `q = 3` and `μ = 1`. -/
theorem satisfiesWarpedMetricCondition2DOn_roundSphere_iff {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ne : I.Nonempty) (hI_sub : ∀ r ∈ I, 0 < r ∧ r < Real.pi) {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricCondition2DOn I (fun _ ↦ 1) Real.sin q μ ↔ q = 3 ∧ μ = 1 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hb_pos : ∀ r ∈ I, 0 < Real.sin r := fun r hr ↦
    Real.sin_pos_of_pos_of_lt_pi (hI_sub r hr).1 (hI_sub r hr).2
  have hd_sin : deriv Real.sin = Real.cos := funext fun r ↦ (Real.hasDerivAt_sin r).deriv
  have hd_cos : deriv Real.cos = fun r ↦ -Real.sin r :=
    funext fun r ↦ (Real.hasDerivAt_cos r).deriv
  have hc2 : ∀ r ∈ I, HasDerivAt Real.sin (deriv Real.sin r) r ∧
      HasDerivAt (deriv Real.sin) (deriv (deriv Real.sin) r) r := fun r _ ↦
    ⟨by rw [hd_sin]; exact Real.hasDerivAt_sin r,
      by rw [hd_sin, hd_cos]; exact Real.hasDerivAt_cos r⟩
  rw [satisfiesWarpedMetricCondition2DOn_geodesicPolar_iff hb_pos hc2 hq]
  have hform : ∀ r : ℝ,
      2 / (1 - q) * (deriv Real.sin r) ^ 2 + Real.sin r * deriv (deriv Real.sin) r =
        2 / (1 - q) - (2 / (1 - q) + 1) * (Real.sin r) ^ 2 := fun r ↦ by
    rw [hd_sin, hd_cos]; linear_combination (2 / (1 - q)) * Real.cos_sq_add_sin_sq r
  refine ⟨fun h ↦ ?_, fun ⟨hq3, hμ1⟩ r _ ↦ by subst hq3 hμ1; rw [hform r]; norm_num⟩
  obtain ⟨r₀, hr₀⟩ := hI_ne
  have hcoeff : 2 / (1 - q) + 1 = 0 := by
    by_contra hne
    have hcos_zero : ∀ r ∈ I, Real.cos r = 0 := fun r hr ↦ by
      have hev : (fun s ↦ (Real.sin s) ^ 2) =ᶠ[𝓝 r]
          fun _ ↦ (2 / (1 - q) - μ * (1 - q) / 2) / (2 / (1 - q) + 1) := by
        filter_upwards [hI_open.mem_nhds hr] with s hs
        have hs0 := h s hs; rw [hform s] at hs0; exact (eq_div_iff hne).mpr (by linarith)
      have hd : HasDerivAt (fun s ↦ (Real.sin s) ^ 2) (2 * Real.sin r * Real.cos r) r :=
        ((hasDerivAt_pow 2 (Real.sin r)).comp r (Real.hasDerivAt_sin r)).congr_deriv (by ring)
      have h0 : 2 * Real.sin r * Real.cos r = 0 := by rw [← hd.deriv, hev.deriv_eq, deriv_const]
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero (hb_pos r hr).ne')
    have hev_c : Real.cos =ᶠ[𝓝 r₀] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (hI_open.mem_nhds hr₀) hcos_zero
    have hsin0 : -Real.sin r₀ = 0 := by
      rw [← (Real.hasDerivAt_cos r₀).deriv, hev_c.deriv_eq, deriv_const]
    linarith [hb_pos r₀ hr₀]
  have hq3 : q = 3 := by field_simp [h1q] at hcoeff; linarith
  have h0 := h r₀ hr₀
  rw [hform r₀, hcoeff, zero_mul, sub_zero, hq3] at h0; exact ⟨hq3, by linarith⟩

/-- **Hyperbolic plane `ℍ²`** (`a ≡ 1`, `b(r) = sinh r` on nonempty open `I ⊆ (0, ∞)`): the 2D
metric condition holds if and only if `q = 3` and `μ = 1`. -/
theorem satisfiesWarpedMetricCondition2DOn_hyperbolicPlane_iff {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ne : I.Nonempty) (hI_pos : ∀ r ∈ I, 0 < r) {q μ : ℝ} (hq : q ≠ 1) :
    SatisfiesWarpedMetricCondition2DOn I (fun _ ↦ 1) Real.sinh q μ ↔ q = 3 ∧ μ = 1 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hb_pos : ∀ r ∈ I, 0 < Real.sinh r := fun r hr ↦ Real.sinh_pos_iff.mpr (hI_pos r hr)
  have hd_sinh : deriv Real.sinh = Real.cosh := funext fun r ↦ (Real.hasDerivAt_sinh r).deriv
  have hd_cosh : deriv Real.cosh = Real.sinh := funext fun r ↦ (Real.hasDerivAt_cosh r).deriv
  have hc2 : ∀ r ∈ I, HasDerivAt Real.sinh (deriv Real.sinh r) r ∧
      HasDerivAt (deriv Real.sinh) (deriv (deriv Real.sinh) r) r := fun r _ ↦
    ⟨by rw [hd_sinh]; exact Real.hasDerivAt_sinh r,
      by rw [hd_sinh, hd_cosh]; exact Real.hasDerivAt_cosh r⟩
  rw [satisfiesWarpedMetricCondition2DOn_geodesicPolar_iff hb_pos hc2 hq]
  have hform : ∀ r : ℝ,
      2 / (1 - q) * (deriv Real.sinh r) ^ 2 + Real.sinh r * deriv (deriv Real.sinh) r =
        2 / (1 - q) + (2 / (1 - q) + 1) * (Real.sinh r) ^ 2 := fun r ↦ by
    rw [hd_sinh, hd_cosh]; linear_combination (2 / (1 - q)) * Real.cosh_sq_sub_sinh_sq r
  refine ⟨fun h ↦ ?_, fun ⟨hq3, hμ1⟩ r _ ↦ by subst hq3 hμ1; rw [hform r]; norm_num⟩
  obtain ⟨r₀, hr₀⟩ := hI_ne
  have hcoeff : 2 / (1 - q) + 1 = 0 := by
    by_contra hne
    have hev : (fun s ↦ (Real.sinh s) ^ 2) =ᶠ[𝓝 r₀]
        fun _ ↦ (μ * (1 - q) / 2 - 2 / (1 - q)) / (2 / (1 - q) + 1) := by
      filter_upwards [hI_open.mem_nhds hr₀] with s hs
      have hs0 := h s hs; rw [hform s] at hs0; exact (eq_div_iff hne).mpr (by linarith)
    have hd : HasDerivAt (fun s ↦ (Real.sinh s) ^ 2) (2 * Real.sinh r₀ * Real.cosh r₀) r₀ :=
      ((hasDerivAt_pow 2 (Real.sinh r₀)).comp r₀ (Real.hasDerivAt_sinh r₀)).congr_deriv (by ring)
    have h0 : 2 * Real.sinh r₀ * Real.cosh r₀ = 0 := by rw [← hd.deriv, hev.deriv_eq, deriv_const]
    linarith [mul_pos (mul_pos two_pos (hb_pos r₀ hr₀)) (Real.cosh_pos r₀)]
  have hq3 : q = 3 := by field_simp [h1q] at hcoeff; linarith
  have h0 := h r₀ hr₀
  rw [hform r₀, hcoeff, zero_mul, add_zero, hq3] at h0; exact ⟨hq3, by linarith⟩

end GeometricClassifications

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `PaperLib.PDE.IsWarpedMetricOn` on `(0, ∞)`. -/
private theorem exists_isWarpedMetricOn_witnesses :
    IsWarpedMetricOn (Set.Ioi 0) (fun _ ↦ 1) id ∧
      ¬ IsWarpedMetricOn (Set.Ioi 0) (fun _ ↦ 0) id := by
  refine ⟨fun r hr ↦ ⟨zero_lt_one, hr, ?_, ?_⟩, fun h ↦ by linarith [(h 1 zero_lt_one).1]⟩
  · have hd := hasDerivAt_const r (1 : ℝ); rwa [← hd.deriv] at hd
  · have hd := hasDerivAt_id r; rwa [← hd.deriv] at hd

/-- Positive and negative witnesses for `PaperLib.PDE.SatisfiesWarpedMetricConditionOn` and
`PaperLib.PDE.SatisfiesWarpedMetricCondition2DOn` on `(0, ∞)` (`q = 3`). -/
private theorem exists_satisfiesWarpedMetricConditionOn_witnesses :
    SatisfiesWarpedMetricConditionOn (Set.Ioi 0) 2 (fun _ ↦ 1) id 3 1 ∧
      ¬ SatisfiesWarpedMetricConditionOn (Set.Ioi 0) 2 (fun _ ↦ 1) id 3 0 ∧
      SatisfiesWarpedMetricCondition2DOn (Set.Ioi 0) (fun _ ↦ 1) id 3 1 ∧
      ¬ SatisfiesWarpedMetricCondition2DOn (Set.Ioi 0) (fun _ ↦ 1) id 3 0 := by
  have hg := exists_isWarpedMetricOn_witnesses.1
  have h2d_pos : SatisfiesWarpedMetricCondition2DOn (Set.Ioi 0) (fun _ ↦ 1) id 3 1 :=
    (satisfiesWarpedMetricCondition2DOn_euclideanPlane_iff ⟨1, zero_lt_one⟩ (fun _ h ↦ h)
      (by norm_num)).mpr (by norm_num)
  have h2d_neg : ¬ SatisfiesWarpedMetricCondition2DOn (Set.Ioi 0) (fun _ ↦ 1) id 3 0 := by
    rw [satisfiesWarpedMetricCondition2DOn_euclideanPlane_iff ⟨1, zero_lt_one⟩ (fun _ h ↦ h)
      (by norm_num)]; norm_num
  have hiff := fun μ ↦ satisfiesWarpedMetricConditionOn_two_iff isOpen_Ioi hg (q := 3) (μ := μ)
    (by norm_num)
  exact ⟨(hiff 1).mpr h2d_pos, fun h ↦ h2d_neg ((hiff 0).mp h), h2d_pos, h2d_neg⟩

/-- Positive and negative witnesses for `PaperLib.PDE.IsSphereSemilinearSol` and
`PaperLib.PDE.IsNonconstantSphereSemilinearSol` on `ℝ` with `lapSigma = ∂_θ²`. -/
private theorem exists_isSphereSemilinearSol_witnesses :
    IsNonconstantSphereSemilinearSol (fun f θ ↦ deriv (deriv f) θ) 1 1 2 Real.cos ∧
      ¬ IsSphereSemilinearSol (fun f θ ↦ deriv (deriv f) θ) 1 3 0 (fun _ : ℝ ↦ 1) := by
  refine ⟨⟨fun θ ↦ ?_, 0, Real.pi, by rw [Real.cos_zero, Real.cos_pi]; norm_num⟩, fun h ↦ ?_⟩
  · dsimp only
    have hd2 : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
    rw [show deriv Real.cos = fun t ↦ -Real.sin t from funext fun t ↦ (Real.hasDerivAt_cos t).deriv,
      hd2.deriv, ODE.signedPow_one_left]; ring
  · have h0 := h 0; dsimp only at h0
    rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
      deriv_const, ODE.signedPow_one_right] at h0; norm_num at h0

/-- Positive and negative witnesses for `PaperLib.PDE.IsWarpedSemilinearSolOn` and
`PaperLib.PDE.IsNonRadialPseudoRadialSolOn`:
1. The nonzero radial solution `u(r, θ) = r⁻¹` solves `Δ u = u |u|²` on `(0, ∞) × ℝ` with `∂_θ²`.
2. The non-radial separable solution `u(r, σ) = r⁻¹ * σ` solves `Δ^g_{LB} u = u |u|²` for
   `lapSigma w σ = w σ * (σ² - 1)`.
3. The constant function `u ≡ 1` fails `IsWarpedSemilinearSolOn` for `Δ u = u |u|²`. -/
private theorem exists_isWarpedSemilinearSolOn_witnesses :
    IsPseudoRadialSolOn (Set.Ioi 0) 2 (fun _ ↦ 1) id (fun f θ ↦ deriv (deriv f) θ) 1 3
        (fun p : ℝ × ℝ ↦ warpedRadialProfile id 3 p.1 * 1) (warpedRadialProfile id 3) (fun _ ↦ 1) ∧
      IsNonRadialPseudoRadialSolOn (Set.Ioi 0) 2 (fun _ ↦ 1) id
        (fun w σ ↦ w σ * (σ ^ 2 - 1)) 1 3
        (fun p : ℝ × ℝ ↦ warpedRadialProfile id 3 p.1 * p.2) (warpedRadialProfile id 3) id ∧
      ¬ IsWarpedSemilinearSolOn (Set.Ioi 0) 2 (fun _ ↦ 1) id
        (fun f θ ↦ deriv (deriv f) θ) 1 3 (fun _ : ℝ × ℝ ↦ 1) := by
  have hmc := exists_satisfiesWarpedMetricConditionOn_witnesses.1
  refine ⟨⟨fun _ _ _ ↦ rfl, fun r hr θ ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · obtain ⟨hd1, hd2, hrad⟩ := hmc r hr
    have h1 : (fun s ↦ warpedRadialProfile id 3 s * (1 : ℝ)) = warpedRadialProfile id 3 :=
      funext fun s ↦ mul_one _
    refine ⟨by rw [h1]; exact hd1, by rw [h1]; exact hd2, ?_⟩
    rw [warpedLaplacianLB_apply, h1, hrad]
    have hlap0 : deriv (deriv (fun _ : ℝ ↦ warpedRadialProfile id 3 r * 1)) θ = 0 := by
      rw [show deriv (fun _ : ℝ ↦ warpedRadialProfile id 3 r * 1) = fun _ ↦ 0 from
        funext fun _ ↦ deriv_const _ _, deriv_const]
    dsimp only
    rw [hlap0, add_zero, one_mul, mul_one,
      inv_sq_mul_warpedRadialProfile (b := id) hr (by norm_num), one_mul]
  · refine isNonRadialPseudoRadialSolOn_warpedRadialProfile_mul isOpen_Ioi ⟨1, zero_lt_one⟩
      (fun _ h ↦ h) (lapSigma := fun (w : ℝ → ℝ) (σ : ℝ) ↦ w σ * (σ ^ 2 - 1))
      (fun c f σ ↦ by ring) (by norm_num) (w := id) hmc ⟨fun σ ↦ ?_, 0, 1, zero_ne_one⟩
    simp only [id_eq, ODE.signedPow_apply, one_mul]
    rw [show |σ| ^ ((3 : ℝ) - 1) = σ ^ 2 by
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]; ring
  · have hpde := (h 1 zero_lt_one 0).2.2
    rw [warpedLaplacianLB_apply, warpedRadialLBOp_apply,
      show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
      deriv_const, ODE.signedPow_one_right] at hpde; norm_num at hpde

/-- Anti-vacuity witness for `PaperLib.PDE.IsWarpedSemilinearSolOn`: even when `ε = 0` (where
totalized `deriv` returns `0` at points of discontinuity), the discontinuous radial step function
`p ↦ if p.1 < 1 then 0 else 1` is rejected because `HasDerivAt` fails at `r = 1`. -/
private theorem not_isWarpedSemilinearSolOn_step :
    ¬ IsWarpedSemilinearSolOn (Set.Ioi 0) 2 (fun _ ↦ 1) id
      (fun f θ ↦ deriv (deriv f) θ) 0 3 (fun p : ℝ × ℝ ↦ if p.1 < 1 then 0 else 1) := by
  intro h
  have hcont : ContinuousAt (fun s : ℝ ↦ if s < 1 then (0 : ℝ) else 1) 1 :=
    (h 1 zero_lt_one 0).1.continuousAt
  have ht1 : Tendsto (fun s : ℝ ↦ if s < 1 then (0 : ℝ) else 1) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa only [lt_self_iff_false, ↓reduceIte] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have ht0 : Tendsto (fun s : ℝ ↦ if s < 1 then (0 : ℝ) else 1) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1); simp [hs]
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

/-- Positive and negative witnesses for `PaperLib.PDE.IsPeriodicMode`: `sin θ` has mode `1`,
`cos (2 θ)` has mode `2`, and constant `1` has no mode `k` at all. -/
private theorem exists_isPeriodicMode_witnesses :
    IsPeriodicMode 1 Real.sin ∧ IsPeriodicMode 2 (fun θ ↦ Real.cos (2 * θ)) ∧
      ∀ k : ℕ, ¬ IsPeriodicMode k (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨?_, ?_, fun _ hk ↦ let ⟨_, _, hne⟩ := hk.exists_ne; hne rfl⟩
  · simpa only [Nat.cast_one, one_mul, add_zero] using isPeriodicMode_sin_mul (k := 1) Nat.one_pos 0
  · simpa only [Nat.cast_ofNat, add_zero] using isPeriodicMode_cos_mul (k := 2) (by norm_num) 0

end Witnesses

end PaperLib.PDE
