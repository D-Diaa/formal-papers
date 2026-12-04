/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.IsotropicLandau.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Whole-Space Poisson Equation for Smooth Integrable Densities

For every dimension $d \ge 3$ and every density $\rho \in C^2(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$
(without compact support, boundedness, or derivative-decay hypotheses), this module proves (under
standard Lean axioms):

1. **Pointwise Newtonian convolution integrability**: for continuous $\rho \in L^1(\mathbb{R}^d)$
   and every $x \in \mathbb{R}^d$, $y \mapsto G_d(x - y)\rho(y)$ is integrable on $\mathbb{R}^d$
   (`integrable_newtonianKernel_sub_mul`, `convolutionExistsAt_newtonianKernel`,
   `newtonianConvPotential_add`).
2. **$C^2$ regularity and pointwise Poisson equation**: the Newtonian convolution potential
   $a_d[\rho] = G_d \star \rho$ belongs to $C^2(\mathbb{R}^d)$ and satisfies
   $-\Delta(G_d \star \rho)(x) = \rho(x)$ for every $x \in \mathbb{R}^d$
   (`contDiff_newtonianConvPotential`, `laplacian_newtonianConvPotential`,
   `neg_laplacian_newtonianConvPotential`).
3. **Divergence-to-nondivergence isotropic Landau identity**: for every
   $u \in C^2(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$,
   $\mathrm{div}(a_d[u]\nabla u - u\nabla a_d[u]) = a_d[u]\Delta u + u^2$ across $\mathbb{R}^d$
   (`isotropicLandauDivOp_newtonianConvPotential_eq`).

The proof splits $\rho = \chi\rho + (1 - \chi)\rho$ via a smooth radial bump $\chi$ around an
arbitrary point $x_0 \in \mathbb{R}^d$: the compactly supported near-field potential is handled by
`TauCeti.contDiff_newtonianKernel_convolution` and `TauCeti.laplacian_newtonianKernel_convolution`,
while near $x_0$ the far-field potential coincides with convolution against a smooth cutoff kernel
$K = (1 - \beta) G_d$ whose value, gradient, and Hessian are globally bounded on $\mathbb{R}^d$ and
harmonic outside the cutoff ball.

## Main results

* `PaperLib.Analysis.PDE.IsotropicLandau.integrable_newtonianKernel_sub_mul`
* `PaperLib.Analysis.PDE.IsotropicLandau.convolutionExistsAt_newtonianKernel`
* `PaperLib.Analysis.PDE.IsotropicLandau.newtonianConvPotential_add`
* `PaperLib.Analysis.PDE.IsotropicLandau.contDiff_newtonianConvPotential`
* `PaperLib.Analysis.PDE.IsotropicLandau.laplacian_newtonianConvPotential`
* `PaperLib.Analysis.PDE.IsotropicLandau.neg_laplacian_newtonianConvPotential`
* `PaperLib.Analysis.PDE.IsotropicLandau.isotropicLandauDivOp_newtonianConvPotential_eq`

## References

* M. Gualdani and N. Guillen, *Estimates for radial solutions of the homogeneous Landau equation
  with Coulomb potential*, Analysis & PDE 9(8) (2016), 1772–1809.
  DOI: `10.2140/apde.2016.9.1772`.
* C. Villani, *On a new class of weak solutions to the spatially homogeneous Boltzmann and Landau
  equations*, Archive for Rational Mechanics and Analysis 143(3) (1998), 273–307.
  DOI: `10.1007/s002050050106`.
* N. Fournier, *Uniqueness of bounded solutions for the homogeneous Landau equation with a Coulomb
  potential*, Communications in Mathematical Physics (2010). DOI: `10.1007/s00220-010-1113-9`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010. DOI: `10.1090/gsm/019`.
* E. H. Lieb and M. Loss, *Analysis*, Graduate Studies in Mathematics 14,
  American Mathematical Society, 2001. DOI: `10.1090/gsm/014`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.IsotropicLandau

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution ContDiff

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Pointwise Integrability and Linearity of the Newtonian Potential -/

section Integrability

private lemma measurable_newtonianKernel (d : ℕ) : Measurable (TauCeti.newtonianKernel d) := by
  have hG : TauCeti.newtonianKernel d = fun y : Euc d ↦
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹ * ‖y‖ ^ (2 - (d : ℝ)) :=
    funext (TauCeti.newtonianKernel_def d)
  rw [hG]
  fun_prop

private lemma norm_newtonianKernel_le {d : ℕ} (hd : 3 ≤ d) (z : Euc d) :
    ‖TauCeti.newtonianKernel d z‖ ≤
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹ * ‖z‖ ^ (2 - (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (TauCeti.volume_real_unitBall_pos d).le)
  rw [TauCeti.newtonianKernel_def, Real.norm_of_nonneg
    (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg z) _))]

/-- For `d ≥ 3` and any continuous integrable density `ρ : ℝ^d → ℝ`, the Newtonian convolution
integrand `y ↦ G_d(x - y) ρ(y)` is integrable on `ℝ^d` at every point `x`. -/
theorem integrable_newtonianKernel_sub_mul {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cont : Continuous ρ) (hρ_int : Integrable ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ y) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set C : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (TauCeti.volume_real_unitBall_pos d).le)
  have hmeas : AEStronglyMeasurable
      (fun y : Euc d ↦ TauCeti.newtonianKernel d (x - y) * ρ y) volume :=
    ((measurable_newtonianKernel d).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hρ_cont.continuousOn
  have hball : IntegrableOn
      (fun y : Euc d ↦ TauCeti.newtonianKernel d (x - y) * ρ y) (ball x 1) := by
    have hrpow : IntegrableOn (fun y : Euc d ↦ ‖x - y‖ ^ (2 - (d : ℝ))) (ball x 1) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball
        (by rw [finrank_euclideanSpace_fin]; linarith) x
    refine (hrpow.const_mul (C * M)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [norm_mul]
    calc ‖TauCeti.newtonianKernel d (x - y)‖ * ‖ρ y‖
        ≤ (C * ‖x - y‖ ^ (2 - (d : ℝ))) * M :=
          mul_le_mul (norm_newtonianKernel_le hd (x - y))
            (hM y (ball_subset_closedBall hy)) (norm_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      _ = C * M * ‖x - y‖ ^ (2 - (d : ℝ)) := by ring
  have hcompl : IntegrableOn
      (fun y : Euc d ↦ TauCeti.newtonianKernel d (x - y) * ρ y) (ball x 1)ᶜ := by
    refine (hρ_int.norm.const_mul C).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy1 : 1 ≤ ‖x - y‖ := by
      have hdist : 1 ≤ dist y x := not_lt.mp (by simpa only [mem_compl_iff, mem_ball] using hy)
      rwa [dist_comm, dist_eq_norm] at hdist
    have hrpow1 : ‖x - y‖ ^ (2 - (d : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hxy1 (by linarith)
    rw [norm_mul]
    calc ‖TauCeti.newtonianKernel d (x - y)‖ * ‖ρ y‖
        ≤ (C * ‖x - y‖ ^ (2 - (d : ℝ))) * ‖ρ y‖ :=
          mul_le_mul_of_nonneg_right (norm_newtonianKernel_le hd (x - y)) (norm_nonneg _)
      _ ≤ (C * 1) * ‖ρ y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow1 hC) (norm_nonneg _)
      _ = C * ‖ρ y‖ := by ring
  rw [← integrableOn_univ, ← union_compl_self (ball x 1)]
  exact hball.union hcompl

/-- For `d ≥ 3` and any continuous integrable density `ρ : ℝ^d → ℝ`, the Newtonian convolution
`G_d ⋆ ρ` exists at every point `x ∈ ℝ^d`. -/
theorem convolutionExistsAt_newtonianKernel {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cont : Continuous ρ) (hρ_int : Integrable ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ConvolutionExistsAt (TauCeti.newtonianKernel d) ρ x (lsmul ℝ ℝ) volume := by
  have hint := (integrable_newtonianKernel_sub_mul hd hρ_cont hρ_int x).comp_sub_left x
  simpa only [ConvolutionExistsAt, Function.comp_def, sub_sub_cancel, lsmul_apply,
    smul_eq_mul] using hint

/-- Pointwise additivity of `newtonianConvPotential` on continuous integrable densities in
dimension `d ≥ 3`. -/
theorem newtonianConvPotential_add {d : ℕ} (hd : 3 ≤ d)
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ₁_cont : Continuous ρ₁) (hρ₁_int : Integrable ρ₁)
    (hρ₂_cont : Continuous ρ₂) (hρ₂_int : Integrable ρ₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianConvPotential d (ρ₁ + ρ₂) x =
      newtonianConvPotential d ρ₁ x + newtonianConvPotential d ρ₂ x := by
  simp only [newtonianConvPotential_eq_integral, Pi.add_apply, mul_add]
  exact integral_add (integrable_newtonianKernel_sub_mul hd hρ₁_cont hρ₁_int x)
    (integrable_newtonianKernel_sub_mul hd hρ₂_cont hρ₂_int x)

end Integrability

/-! ### 2. Far-Field Cutoff Kernel and Bounded-$C^2$ Parametric Convolutions -/

section FarFieldKernel

private lemma norm_fderiv_fderiv_le_iteratedFDeriv_two {d : ℕ} (f : Euc d → ℝ) (z : Euc d) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun v ↦
    opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ ?_
  calc ‖fderiv ℝ (fderiv ℝ f) z v w‖
      = ‖iteratedFDeriv ℝ 2 f z ![v, w]‖ := by rw [iteratedFDeriv_two_apply]; rfl
    _ ≤ ‖iteratedFDeriv ℝ 2 f z‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
        (iteratedFDeriv ℝ 2 f z).le_opNorm ![v, w]
    _ = ‖iteratedFDeriv ℝ 2 f z‖ * ‖v‖ * ‖w‖ := by
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring

private lemma integrable_sub_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Euc d → F} {g : Euc d → ℝ} {M : ℝ}
    (hK_cont : Continuous K) (hKM : ∀ z, ‖K z‖ ≤ M) (hg : Integrable g) (x : Euc d) :
    Integrable (fun y ↦ g y • K (x - y)) := by
  refine (hg.norm.const_mul M).mono'
    (hg.aestronglyMeasurable.smul
      (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hKM (x - y)) (norm_nonneg (g y))

private lemma continuous_integral_sub_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Euc d → F} {g : Euc d → ℝ} {M : ℝ}
    (hK_cont : Continuous K) (hKM : ∀ z, ‖K z‖ ≤ M) (hg : Integrable g) :
    Continuous (fun x ↦ ∫ y, g y • K (x - y)) := by
  refine continuous_of_dominated
    (fun x ↦ hg.aestronglyMeasurable.smul
      (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ ?_) (hg.norm.const_mul M)
    (ae_of_all _ fun y ↦ continuous_const.smul (hK_cont.comp (continuous_id.sub continuous_const)))
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hKM (x - y)) (norm_nonneg (g y))

private lemma hasFDerivAt_integral_sub_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Euc d → F} {g : Euc d → ℝ} {M₀ M₁ : ℝ}
    (hK : ContDiff ℝ 1 K) (hK₀ : ∀ z, ‖K z‖ ≤ M₀) (hK₁ : ∀ z, ‖fderiv ℝ K z‖ ≤ M₁)
    (hg : Integrable g) (x₀ : Euc d) :
    HasFDerivAt (fun x ↦ ∫ y, g y • K (x - y))
      (∫ y, g y • fderiv ℝ K (x₀ - y)) x₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ g y • K (x - y)) (F' := fun x y ↦ g y • fderiv ℝ K (x - y))
    (s := univ) univ_mem
    (Eventually.of_forall fun x ↦ hg.aestronglyMeasurable.smul
      (hK.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable)
    (integrable_sub_smul hK.continuous hK₀ hg x₀)
    (hg.aestronglyMeasurable.smul
      ((hK.continuous_fderiv one_ne_zero).comp
        ((continuous_const (y := x₀)).sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y x _ ↦ ?_) (hg.norm.const_mul M₁) (ae_of_all _ fun y x _ ↦ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK₁ (x - y)) (norm_nonneg (g y))
  · have hsub : HasFDerivAt (fun z : Euc d ↦ K (z - y)) (fderiv ℝ K (x - y)) x := by
      simpa [Function.comp_def] using (hK.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
    exact hsub.const_smul (g y)

private lemma contDiff_two_and_laplacian_integral_sub_mul {d : ℕ}
    {K g : Euc d → ℝ} {M₀ M₁ M₂ : ℝ}
    (hK : ContDiff ℝ 2 K) (hK₀ : ∀ z, ‖K z‖ ≤ M₀) (hK₁ : ∀ z, ‖fderiv ℝ K z‖ ≤ M₁)
    (hK₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ M₂) (hg : Integrable g) :
    ContDiff ℝ 2 (fun x ↦ ∫ y, K (x - y) * g y) ∧
      ∀ x, Δ (fun z ↦ ∫ y, K (z - y) * g y) x = ∫ y, Δ K (x - y) * g y := by
  have heq : (fun x : Euc d ↦ ∫ y, K (x - y) * g y) = fun x ↦ ∫ y, g y • K (x - y) := by
    ext x
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, mul_comm]
  rw [heq]
  have hK' : ContDiff ℝ 1 (fderiv ℝ K) := hK.fderiv_right (m := (1 : ℕ)) (by norm_num)
  have hΦ₁ : ∀ x, HasFDerivAt (fun z ↦ ∫ y, g y • K (z - y))
      (∫ y, g y • fderiv ℝ K (x - y)) x :=
    hasFDerivAt_integral_sub_smul (hK.of_le (by norm_num)) hK₀ hK₁ hg
  have hfderiv₁ : fderiv ℝ (fun z ↦ ∫ y, g y • K (z - y)) =
      fun x ↦ ∫ y, g y • fderiv ℝ K (x - y) :=
    funext fun x ↦ (hΦ₁ x).fderiv
  have hΦ₂ : ∀ x, HasFDerivAt (fun z ↦ ∫ y, g y • fderiv ℝ K (z - y))
      (∫ y, g y • fderiv ℝ (fderiv ℝ K) (x - y)) x :=
    hasFDerivAt_integral_sub_smul hK' hK₁ hK₂ hg
  have hfderiv₂ : fderiv ℝ (fderiv ℝ (fun z ↦ ∫ y, g y • K (z - y))) =
      fun x ↦ ∫ y, g y • fderiv ℝ (fderiv ℝ K) (x - y) := by
    rw [hfderiv₁]
    exact funext fun x ↦ (hΦ₂ x).fderiv
  have hcont₂ : Continuous (fderiv ℝ (fderiv ℝ (fun z ↦ ∫ y, g y • K (z - y)))) := by
    rw [hfderiv₂]
    exact continuous_integral_sub_smul (hK'.continuous_fderiv one_ne_zero) hK₂ hg
  have hdiff2 : ContDiff ℝ 2 (fun z ↦ ∫ y, g y • K (z - y)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hΦ₁ x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr ⟨?_, hcont₂⟩⟩
    rw [hfderiv₁]
    exact fun x ↦ (hΦ₂ x).differentiableAt
  refine ⟨hdiff2, fun x ↦ ?_⟩
  have hint₂ := integrable_sub_smul (hK'.continuous_fderiv one_ne_zero) hK₂ hg x
  rw [TauCeti.laplacian_eq_traceL, hfderiv₂, ← TauCeti.traceL.integral_comp_comm hint₂]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL, mul_comm]

/-- Existence and global derivative bounds for a smooth cutoff Newtonian kernel
`K(z) = (1 - β(z)) G_d(z)` agreeing with `G_d` on `{z | 1 / 4 ≤ ‖z‖}` and harmonic on
`{z | 1 / 4 < ‖z‖}`. -/
private lemma exists_smooth_cutoff_newtonianKernel {d : ℕ} (hd : 3 ≤ d) :
    ∃ (K : Euc d → ℝ) (M₀ M₁ M₂ : ℝ),
      ContDiff ℝ 2 K ∧
      (∀ z, 1 / 4 ≤ ‖z‖ → K z = TauCeti.newtonianKernel d z) ∧
      (∀ z, 1 / 4 < ‖z‖ → Δ K z = 0) ∧
      (∀ z, ‖K z‖ ≤ M₀) ∧
      (∀ z, ‖fderiv ℝ K z‖ ≤ M₁) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ M₂) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : d ≠ 2 := by omega
  let β : ContDiffBump (0 : Euc d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let K : Euc d → ℝ := fun z ↦ (1 - β z) * TauCeti.newtonianKernel d z
  have hK_eq : ∀ z : Euc d, 1 / 4 ≤ ‖z‖ → K z = TauCeti.newtonianKernel d z := fun z hz ↦ by
    have hβ0 : β z = 0 := β.zero_of_le_dist (by simpa only [β, dist_zero_right] using hz)
    simp only [K, hβ0, sub_zero, one_mul]
  have hK_ev : ∀ z : Euc d, 1 / 4 < ‖z‖ → K =ᶠ[𝓝 z] TauCeti.newtonianKernel d := fun z hz ↦ by
    have hmem : (closedBall (0 : Euc d) (1 / 4))ᶜ ∈ 𝓝 z :=
      isClosed_closedBall.isOpen_compl.mem_nhds
        (by simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz)
    filter_upwards [hmem] with w hw
    have hw_lt : 1 / 4 < ‖w‖ := by
      simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hw
    exact hK_eq w hw_lt.le
  have hK_diff : ContDiff ℝ 2 K := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : Euc d) (1 / 8)
    · have hev0 : K =ᶠ[𝓝 z] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have hβ1 : β w = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hw)
        simp only [K, hβ1, sub_self, zero_mul, Pi.zero_apply]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0
    · have hz_ne : z ≠ 0 := by
        intro h0
        exact hz (by simp [h0])
      exact (contDiffAt_const.sub β.contDiffAt).mul (TauCeti.contDiffAt_newtonianKernel d hz_ne)
  have hK_lap : ∀ z : Euc d, 1 / 4 < ‖z‖ → Δ K z = 0 := fun z hz ↦ by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [(InnerProductSpace.laplacian_congr_nhds (hK_ev z hz)).eq_of_nhds]
    exact TauCeti.laplacian_newtonianKernel d hz_ne
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Euc d) 1).exists_bound_of_continuousOn
    hK_diff.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : Euc d) 1).exists_bound_of_continuousOn
    (hK_diff.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : Euc d) 1).exists_bound_of_continuousOn
    ((hK_diff.fderiv_right (m := (1 : ℕ)) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  let C₀ : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹
  let C₁ : ℝ := ((d : ℝ) * volume.real (ball (0 : Euc d) 1))⁻¹
  let C₂ : ℝ := ((d : ℝ) + 1) * ((d : ℝ) * volume.real (ball (0 : Euc d) 1))⁻¹
  have hC₀ : 0 ≤ C₀ := inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (TauCeti.volume_real_unitBall_pos d).le)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by linarith)
    (inv_nonneg.mpr (mul_nonneg (by linarith) (TauCeti.volume_real_unitBall_pos d).le))
  refine ⟨K, max B₀ C₀, max B₁ C₁, max B₂ C₂, hK_diff, hK_eq, hK_lap,
    fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ closedBall (0 : Euc d) 1
    · exact (hB₀ z hz).trans (le_max_left _ _)
    · have hz1 : 1 < ‖z‖ := not_le.mp (by simpa only [mem_closedBall_zero_iff] using hz)
      refine (le_of_eq (congrArg norm (hK_eq z (by linarith)))).trans ?_
      refine ((norm_newtonianKernel_le hd z).trans ?_).trans (le_max_right _ _)
      calc C₀ * ‖z‖ ^ (2 - (d : ℝ)) ≤ C₀ * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hz1.le (by linarith)) hC₀
        _ = C₀ := mul_one C₀
  · by_cases hz : z ∈ closedBall (0 : Euc d) 1
    · exact (hB₁ z hz).trans (le_max_left _ _)
    · have hz1 : 1 < ‖z‖ := not_le.mp (by simpa only [mem_closedBall_zero_iff] using hz)
      rw [(hK_ev z (by linarith)).fderiv_eq]
      refine ((TauCeti.norm_fderiv_newtonianKernel_le d hd2 zero_lt_one hz1.le).trans_eq
        ?_).trans (le_max_right _ _)
      simp only [C₁, Real.one_rpow, mul_one]
  · by_cases hz : z ∈ closedBall (0 : Euc d) 1
    · exact (hB₂ z hz).trans (le_max_left _ _)
    · have hz1 : 1 < ‖z‖ := not_le.mp (by simpa only [mem_closedBall_zero_iff] using hz)
      rw [((hK_ev z (by linarith)).fderiv (𝕜 := ℝ)).fderiv_eq]
      refine ((norm_fderiv_fderiv_le_iteratedFDeriv_two _ z).trans
        ((TauCeti.norm_iteratedFDeriv_two_newtonianKernel_le z).trans ?_)).trans
        (le_max_right _ _)
      calc C₂ * ‖z‖ ^ (-(d : ℝ)) ≤ C₂ * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hz1.le (by linarith)) hC₂
        _ = C₂ := mul_one C₂

end FarFieldKernel

/-! ### 3. Whole-Space $C^2$ Regularity, Poisson Equation, and Isotropic Landau Identity -/

section Poisson

private lemma contDiffAt_and_laplacian_newtonianConvPotential {d : ℕ} (hd : 3 ≤ d)
    {ρ : Euc d → ℝ} (hρ_diff : ContDiff ℝ 2 ρ) (hρ_int : Integrable ρ) (x₀ : Euc d) :
    ContDiffAt ℝ 2 (newtonianConvPotential d ρ) x₀ ∧
      Δ (newtonianConvPotential d ρ) x₀ = -ρ x₀ := by
  let χ : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ₁ : Euc d → ℝ := fun y ↦ χ y * ρ y
  let ρ₂ : Euc d → ℝ := fun y ↦ (1 - χ y) * ρ y
  have hρ₁_diff : ContDiff ℝ 2 ρ₁ := χ.contDiff.mul hρ_diff
  have hρ₁_supp : HasCompactSupport ρ₁ := χ.hasCompactSupport.mul_right
  have hρ₁_int : Integrable ρ₁ := hρ₁_diff.continuous.integrable_of_hasCompactSupport hρ₁_supp
  have hρ₁_x₀ : ρ₁ x₀ = ρ x₀ := by
    have hχ1 : χ x₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp only [ρ₁, hχ1, one_mul]
  have hρ₂_diff : ContDiff ℝ 2 ρ₂ := (contDiff_const.sub χ.contDiff).mul hρ_diff
  have hρ₂_int : Integrable ρ₂ := by
    refine hρ_int.norm.mono' hρ₂_diff.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have h1χ : 0 ≤ 1 - χ y := sub_nonneg.mpr χ.le_one
    have h1χ_le : 1 - χ y ≤ 1 := sub_le_self 1 χ.nonneg
    rw [norm_mul, Real.norm_of_nonneg h1χ]
    exact mul_le_of_le_one_left (norm_nonneg (ρ y)) h1χ_le
  have hρ₂_zero : ∀ y ∈ closedBall x₀ (1 / 2), ρ₂ y = 0 := fun y hy ↦ by
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall hy
    simp only [ρ₂, hχ1, sub_self, zero_mul]
  have hρ_sum : ρ = ρ₁ + ρ₂ := funext fun y ↦ by dsimp only [Pi.add_apply, ρ₁, ρ₂]; ring
  have hpot_sum : newtonianConvPotential d ρ =
      newtonianConvPotential d ρ₁ + newtonianConvPotential d ρ₂ := funext fun x ↦ by
    rw [hρ_sum, Pi.add_apply]
    exact newtonianConvPotential_add hd hρ₁_diff.continuous hρ₁_int hρ₂_diff.continuous hρ₂_int x
  have hpot₁_eq : newtonianConvPotential d ρ₁ = TauCeti.newtonianKernel d ⋆ ρ₁ :=
    funext (newtonianConvPotential_def d ρ₁)
  have hpot₁_diff : ContDiffAt ℝ 2 (newtonianConvPotential d ρ₁) x₀ := by
    rw [hpot₁_eq]
    exact (TauCeti.contDiff_newtonianKernel_convolution hρ₁_diff hρ₁_supp).contDiffAt
  have hpot₁_lap : Δ (newtonianConvPotential d ρ₁) x₀ = -ρ x₀ := by
    rw [hpot₁_eq,
      TauCeti.laplacian_newtonianKernel_convolution (by omega) (by omega) hρ₁_diff hρ₁_supp,
      Pi.neg_apply, hρ₁_x₀]
  obtain ⟨K, M₀, M₁, M₂, hK_diff, hK_eq, hK_lap, hK₀, hK₁, hK₂⟩ :=
    exists_smooth_cutoff_newtonianKernel hd
  obtain ⟨hΦ_diff, hΦ_lap⟩ :=
    contDiff_two_and_laplacian_integral_sub_mul hK_diff hK₀ hK₁ hK₂ hρ₂_int
  have hev₂ : newtonianConvPotential d ρ₂ =ᶠ[𝓝 x₀] fun x ↦ ∫ y, K (x - y) * ρ₂ y := by
    filter_upwards [ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [newtonianConvPotential_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall x₀ (1 / 2)
    · rw [hρ₂_zero y hy, mul_zero, mul_zero]
    · have hy_gt : 1 / 2 < ‖x₀ - y‖ := by
        have hd_gt : 1 / 2 < dist y x₀ := not_le.mp (by simpa only [mem_closedBall] using hy)
        rwa [dist_comm, dist_eq_norm] at hd_gt
      have hx_lt : ‖x - x₀‖ < 1 / 4 := by simpa only [mem_ball, dist_eq_norm] using hx
      have hxy_ge : 1 / 4 ≤ ‖x - y‖ := by
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub x₀ x y
        rw [norm_sub_rev x₀ x] at htri
        linarith
      rw [hK_eq (x - y) hxy_ge]
  have hpot₂_diff : ContDiffAt ℝ 2 (newtonianConvPotential d ρ₂) x₀ :=
    hΦ_diff.contDiffAt.congr_of_eventuallyEq hev₂
  have hpot₂_lap : Δ (newtonianConvPotential d ρ₂) x₀ = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hev₂).eq_of_nhds, hΦ_lap x₀]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall x₀ (1 / 2)
    · rw [hρ₂_zero y hy, mul_zero]; rfl
    · have hy_gt : 1 / 2 < ‖x₀ - y‖ := by
        have hd_gt : 1 / 2 < dist y x₀ := not_le.mp (by simpa only [mem_closedBall] using hy)
        rwa [dist_comm, dist_eq_norm] at hd_gt
      rw [hK_lap (x₀ - y) (by linarith), zero_mul]; rfl
  refine ⟨?_, ?_⟩
  · rw [hpot_sum]
    exact hpot₁_diff.add hpot₂_diff
  · rw [hpot_sum, hpot₁_diff.laplacian_add hpot₂_diff, hpot₁_lap, hpot₂_lap, add_zero]

/-- For `d ≥ 3` and any density `ρ ∈ C^2(ℝ^d) ∩ L^1(ℝ^d)` (with no support or derivative-decay
assumptions), the Newtonian convolution potential `newtonianConvPotential d ρ = G_d ⋆ ρ` is twice
continuously differentiable across `ℝ^d`. -/
theorem contDiff_newtonianConvPotential {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : ContDiff ℝ 2 ρ) (hρ_int : Integrable ρ) :
    ContDiff ℝ 2 (newtonianConvPotential d ρ) :=
  contDiff_iff_contDiffAt.mpr fun x₀ ↦
    (contDiffAt_and_laplacian_newtonianConvPotential hd hρ_diff hρ_int x₀).1

/-- Whole-space Poisson equation (`Δ` sign convention): for `d ≥ 3` and any density
`ρ ∈ C^2(ℝ^d) ∩ L^1(ℝ^d)`, `Δ(G_d ⋆ ρ)(x) = -ρ(x)` for every `x ∈ ℝ^d`. -/
theorem laplacian_newtonianConvPotential {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : ContDiff ℝ 2 ρ) (hρ_int : Integrable ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (newtonianConvPotential d ρ) x = -ρ x :=
  (contDiffAt_and_laplacian_newtonianConvPotential hd hρ_diff hρ_int x).2

/-- Whole-space Poisson equation (`-Δ` sign convention): for `d ≥ 3` and any density
`ρ ∈ C^2(ℝ^d) ∩ L^1(ℝ^d)`, `-Δ(G_d ⋆ ρ)(x) = ρ(x)` for every `x ∈ ℝ^d`. -/
theorem neg_laplacian_newtonianConvPotential {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : ContDiff ℝ 2 ρ) (hρ_int : Integrable ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    -Δ (newtonianConvPotential d ρ) x = ρ x := by
  rw [laplacian_newtonianConvPotential hd hρ_diff hρ_int x, neg_neg]

/-- For `d ≥ 3` and any `u ∈ C^2(ℝ^d) ∩ L^1(ℝ^d)`, the divergence-form isotropic Landau operator
`div(a_d[u] ∇u - u ∇a_d[u])` coincides pointwise on `ℝ^d` with the expanded nondivergence operator
`a_d[u] Δu + u²`. -/
theorem isotropicLandauDivOp_newtonianConvPotential_eq {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_diff : ContDiff ℝ 2 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicLandauDivOp d (newtonianConvPotential d u) u x =
      modifiedIsotropicLandauOp d 1 (newtonianConvPotential d u) u x :=
  isotropicLandauDivOp_eq_modifiedIsotropicLandauOp_one
    (contDiff_newtonianConvPotential hd hu_diff hu_int).contDiffAt hu_diff.contDiffAt
    (neg_laplacian_newtonianConvPotential hd hu_diff hu_int x)

end Poisson

end PaperLib.Analysis.PDE.IsotropicLandau

end
