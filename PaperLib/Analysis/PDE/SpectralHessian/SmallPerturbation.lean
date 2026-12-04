/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SpectralHessian.Witnesses
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Savin's Small-Perturbation Interior $C^{2,\alpha}$ Regularity Theorem

Canonical external PDE pillar for Ovidiu Savin's small-perturbation interior $C^{2,\alpha}$
regularity theorem (Theorem 1.3, *Small perturbation solutions for elliptic equations*, Comm.
Partial Differential Equations **32**, 2007, 557–578), specialized to autonomous equations
$F(D^2 u) = 0$:

* `PaperLib.PDE.savin_small_perturbation_c2alpha` (`megatheorem`): flat continuous viscosity
  solutions of an autonomous continuous degenerate-elliptic equation vanishing at $0$, uniformly
  elliptic and $C^2$ near $0$, satisfy an interior $C^{2,\alpha}$ bound on $B_{1/2}(0)$.
  Dimensions $n \in \{0, 1\}$ hold unconditionally under standard Lean axioms via
  `PaperLib.PDE.hasC2AlphaBound_zero_dim` and `PaperLib.PDE.hasC2AlphaBound_fin_one`; the
  sharpness of uniform ellipticity near $0$ in $n \ge 2$ is shown constructively in
  `PaperLib.PDE.linear00_not_contDiff_two_sol`.
* `PaperLib.PDE.exists_savin_rescaled_c2_bound` (`@[megatheorem_corollary]`): quadratic rescaling
  transfer around an arbitrary quadratic polynomial $P_{c,p,M_0,x_0}$ on any ball $B_r(x_0)$.

## Main results

* `PaperLib.PDE.savin_small_perturbation_c2alpha`
* `PaperLib.PDE.exists_savin_rescaled_c2_bound`

## References

* O. Savin, *Small perturbation solutions for elliptic equations*, Comm. Partial Differential
  Equations **32** (2007), 557–578, Theorem 1.3.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace PaperLib.PDE

section SmallPerturbation

variable {n : ℕ}

/-- Savin's small-perturbation interior $C^{2,\alpha}$ theorem (Savin 2007, Theorem 1.3): if
$F : \mathbb{R}^{n \times n} \to \mathbb{R}$ is continuous on symmetric matrices, degenerate
elliptic on symmetric matrices, satisfies $F(0) = 0$, is uniformly elliptic near $0$, and is $C^2$
on $\{M \in \mathrm{Sym}_n(\mathbb{R}) : \|M\|_F < \rho\}$ for some $\rho > 0$, then there exist
$c_1 > 0$ and $\alpha \in (0, 1)$ depending only on $(n, F)$ such that every continuous viscosity
solution of $F(D^2 u) = 0$ on $B_1(0)$ bounded by $|u| \le c_1$ satisfies an interior $C^{2,\alpha}$
bound of size $1$ on $B_{1/2}(0)$ (`\label{thm:shp-sp-savin}`). -/
megatheorem savin_small_perturbation_c2alpha {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_cont : ContinuousOn F {M | M.IsHermitian})
    (hF_ell : IsSymmDegenerateElliptic F) (hF0 : F 0 = 0)
    (hF_unif : IsUniformlyEllipticNearZero F)
    (hF_c2 : ∃ ρ > 0, ContDiffOn ℝ 2 F {M | M.IsHermitian ∧ matFrobNorm M < ρ}) :
    ∃ c₁ > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (Metric.ball 0 1) → IsMatrixViscositySolution F (Metric.ball 0 1) u →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |u x| ≤ c₁) →
      HasC2AlphaBound α (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) u 1

/-- Rescaled ball small-perturbation regularity around an arbitrary quadratic polynomial
$P_{c,p,M_0,x_0}$ (`\label{cor:shp-sp-rescaled-ball}`). -/
@[megatheorem_corollary]
theorem exists_savin_rescaled_c2_bound {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_cont : ContinuousOn F {M | M.IsHermitian})
    (hF_ell : IsSymmDegenerateElliptic F) (hF0 : F 0 = 0)
    (hF_unif : IsUniformlyEllipticNearZero F)
    (hF_c2 : ∃ ρ > 0, ContDiffOn ℝ 2 F {M | M.IsHermitian ∧ matFrobNorm M < ρ}) :
    ∃ c₁ > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ p : EuclideanSpace ℝ (Fin n)) (c r : ℝ)
      {M₀ : Matrix (Fin n) (Fin n) ℝ}, 0 < r → M₀.IsHermitian →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn u (Metric.ball x₀ r) →
        IsMatrixViscositySolution (fun N ↦ F (N - M₀)) (Metric.ball x₀ r) u →
        (∀ x ∈ Metric.ball x₀ r, |u x - matQuadPoly c p M₀ x₀ x| ≤ c₁ * r ^ 2) →
        ContDiffOn ℝ 2 u (Metric.ball x₀ (r / 2)) ∧
          ∀ x ∈ Metric.ball x₀ (r / 2),
            matFrobNorm (TauCeti.PDE.euclidHessian u x - M₀) ≤ 1 := by
  obtain ⟨c₁, hc₁, α, hα, hSavin⟩ :=
    savin_small_perturbation_c2alpha hF_cont hF_ell hF0 hF_unif hF_c2
  refine ⟨c₁, hc₁, α, hα, fun x₀ p c r {M₀} hr hM₀ u hu_cont hvisc hflat ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ := matQuadRescale u c p M₀ x₀ r
  have hmaps : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, x₀ + r • z ∈ Metric.ball x₀ r :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      simpa [Metric.mem_ball, dist_zero_right] using
        mul_lt_of_lt_one_right hr (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hw_cont : ContinuousOn w (Metric.ball 0 1) :=
    continuousOn_matQuadRescale hu_cont hmaps c p M₀
  have hw_visc : IsMatrixViscositySolution F (Metric.ball 0 1) w := by
    have hres := isMatrixViscositySolution_matQuadRescale hvisc c p hM₀ x₀ hr.ne' hmaps
    simpa [w, add_sub_cancel_left] using hres
  have hw_flat : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |w z| ≤ c₁ := fun z hz ↦ by
    have hz' := hmaps z hz
    dsimp only [w]
    rw [matQuadRescale_def, abs_mul, abs_of_nonneg (sq_nonneg _),
      show (r⁻¹) ^ 2 = (r ^ 2)⁻¹ from inv_pow r 2, inv_mul_eq_div]
    exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (hflat _ hz')
  have hw_c2a := hSavin w hw_cont hw_visc hw_flat
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ r⁻¹ • (x - x₀)
  have hg_cd : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hg_maps : ∀ x ∈ Metric.ball x₀ (r / 2),
      g x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := fun x hx ↦ by
    dsimp only [g]
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
    have hx' : ‖x - x₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    linarith
  have hu_eq : Set.EqOn u (fun x ↦ matQuadPoly c p M₀ x₀ x + r ^ 2 * w (g x))
      (Metric.ball x₀ (r / 2)) := fun x _ ↦ by
    dsimp [w, g]; rw [matQuadRescale_def, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne',
      one_pow, one_mul, smul_inv_smul₀ hr.ne', add_sub_cancel]; ring
  have hu_cd2 : ContDiffOn ℝ 2 u (Metric.ball x₀ (r / 2)) :=
    ContDiffOn.congr
      (ContDiffOn.add (contDiff_matQuadPoly 2 c p M₀ x₀).contDiffOn
        (contDiffOn_const.mul (hw_c2a.1.comp hg_cd.contDiffOn hg_maps)))
      hu_eq
  refine ⟨hu_cd2, fun x hx ↦ ?_⟩
  have hgx := hg_maps x hx
  have hhess := hessianMatrix_matQuadRescale Metric.isOpen_ball hu_cd2 c p hM₀ x₀ hr.ne'
    (by
      have heq : x₀ + r • g x = x := by simp [g, smul_inv_smul₀ hr.ne']
      rwa [heq])
  have heq : x₀ + r • g x = x := by simp [g, smul_inv_smul₀ hr.ne']
  rw [heq] at hhess
  rw [← hhess]
  exact (hw_c2a.2.1 (g x) hgx).2.2

end SmallPerturbation

end PaperLib.PDE
