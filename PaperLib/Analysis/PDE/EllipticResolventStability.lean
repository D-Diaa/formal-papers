/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EllipticSemigroup

import PaperLib.Analysis.Semigroups.Approximation
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Elliptic Dirichlet Resolvent Stability, Trotter–Kato Continuity, and Two-Phase Interfaces

Quantitative $L^2$-resolvent stability, strong resolvent convergence, and Trotter–Kato contraction
semigroup continuity under almost-everywhere coefficient convergence for symmetric uniformly
elliptic divergence-form operators $-\mathrm{div}(a \nabla \cdot)$ with homogeneous Dirichlet
boundary conditions, together with parameterized discontinuous two-phase hyperplane interface
coefficients and almost-everywhere continuity with respect to interface location on arbitrary
nonempty bounded open Euclidean domains. All results are proved under standard Lean axioms.

## Main declarations

* Quantitative $L^2$-resolvent stability & Trotter–Kato continuity:
  `PaperLib.EllipticPDE.norm_value_dirichletSol_sub_le`,
  `PaperLib.EllipticPDE.tendsto_dirichletSolutionOperator_of_tendsto_ae`,
  `PaperLib.EllipticPDE.tendstoUniformlyOn_ellipticDirichletSemigroup_of_tendsto_ae`.
* Parameterized discontinuous two-phase diffusion coefficient & interface stability:
  `PaperLib.EllipticPDE.twoPhaseCoeff`, `PaperLib.EllipticPDE.twoPhaseCoeff_apply`,
  `PaperLib.EllipticPDE.twoPhaseCoeff_isSymm`,
  `PaperLib.EllipticPDE.twoPhaseCoeff_uniformlyEllipticOn`,
  `PaperLib.EllipticPDE.twoPhaseCoeff_aestronglyMeasurable`,
  `PaperLib.EllipticPDE.memLp_energyIntegrand_twoPhaseCoeff`,
  `PaperLib.EllipticPDE.isCoercive_energyFormH1L0_twoPhaseCoeff`,
  `PaperLib.EllipticPDE.energyFormH1_twoPhaseCoeff_comm`,
  `PaperLib.EllipticPDE.tendsto_twoPhaseCoeff_ae`,
  `PaperLib.EllipticPDE.tendstoUniformlyOn_twoPhase_ellipticDirichletSemigroup`.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  `doi:10.1007/978-3-642-66282-9`.
* H. F. Trotter, *Approximation of semi-groups of operators*, Pacific J. Math. **8** (1958),
  887–919, `doi:10.2140/pjm.1958.8.887`.
* K. Ito and F. Kappel, *The Trotter–Kato theorem and approximation of PDEs*, Math. Comp. **67**
  (1998), 21–44, `doi:10.1090/s0025-5718-98-00915-6`.
* E. B. Davies, *Uniformly Elliptic Operators with Measurable Coefficients*, J. Funct. Anal.
  **132** (1995), 141–169, `doi:10.1006/jfan.1995.1103`.
-/

noncomputable section

namespace PaperLib.EllipticPDE

open Bornology Filter MeasureTheory Matrix Set TopologicalSpace
open _root_.EllipticPDE TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Quantitative $L^2$-resolvent stability and Trotter–Kato semigroup continuity -/

section ResolventStabilityAndTrotterKato

private lemma norm_matrixBilinearForm_le_norm_energyIntegrand {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c : ℝ) :
    ‖matrixBilinearForm A‖ ≤ ‖energyIntegrand A 0 c‖ := by
  refine matrixBilinearForm_opNorm_le_of_upper_bound A (norm_nonneg _) fun η ξ ↦ ?_
  have heq : η ⬝ᵥ (A *ᵥ ξ) = energyIntegrand A 0 c (0, ξ) (0, η) := by
    simp [energyIntegrand_apply, matrixBilinearForm_apply]
  have hle := (energyIntegrand A 0 c).le_opNorm₂ (0, ξ) (0, η)
  have hn : ∀ v : EuclideanSpace ℝ ι, ‖((0 : ℝ), v)‖ = ‖v‖ := fun v ↦ by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
  rw [heq, ← Real.norm_eq_abs]
  simpa only [hn, mul_comm ‖ξ‖ ‖η‖, mul_assoc] using hle

private lemma memLp_two_toEuclideanCLM_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam : ℝ}
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a₁ x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a₂ x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (g : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    MemLp (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x) (g x)) 2 (mu.restrict Omega) := by
  have hdiff : MemLp (fun x ↦ energyIntegrand (a₁ x - a₂ x) 0 0) ⊤ (mu.restrict Omega) := by
    refine (hcoeff₁.sub hcoeff₂).ae_eq (ae_of_all _ fun x ↦ ?_)
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_self] using
      (energyIntegrand_sub (a₁ x) (a₂ x) 0 0 lam lam).symm
  have hfun : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x) (g x)) =
      fun x ↦ ∑ i : ι, energyIntegrand (a₁ x - a₂ x) 0 0 (0, g x)
        (0, EuclideanSpace.basisFun ι ℝ i) • EuclideanSpace.basisFun ι ℝ i := by
    funext x
    have hrepr := ((EuclideanSpace.basisFun ι ℝ).sum_repr'
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x) (g x))).symm
    refine hrepr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Matrix.inner_toEuclideanCLM]; simp [energyIntegrand_apply, sub_mulVec]
  have haesm : AEStronglyMeasurable
      (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x) (g x)) (mu.restrict Omega) := by
    rw [hfun]; refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have h1 : Continuous (fun p :
        ((ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) ×
          EuclideanSpace ℝ ι ↦ p.1 (0, p.2)) :=
      continuous_fst.clm_apply (continuous_const.prodMk continuous_snd)
    exact ((h1.clm_apply continuous_const).smul continuous_const).comp_aestronglyMeasurable
      (hdiff.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g))
  have htop :
      eLpNormEssSup (fun y ↦ energyIntegrand (a₁ y - a₂ y) 0 0) (mu.restrict Omega) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hdiff.aestronglyMeasurable]; exact hdiff.eLpNorm_ne_top
  let C : ℝ := (eLpNormEssSup (fun y ↦ energyIntegrand (a₁ y - a₂ y) 0 0)
    (mu.restrict Omega)).toReal
  refine (Lp.memLp g).norm.const_mul C |>.mono' haesm ?_
  filter_upwards [ae_le_eLpNormEssSup (f := fun y ↦ energyIntegrand (a₁ y - a₂ y) 0 0)
    (μ := mu.restrict Omega)] with x hx
  refine (norm_toEuclideanCLM_apply_le (a₁ x - a₂ x) (g x)).trans ?_
  exact mul_le_mul_of_nonneg_right ((norm_matrixBilinearForm_le_norm_energyIntegrand _ 0).trans
    (ENNReal.toReal_mono htop hx)) (norm_nonneg _)

private lemma norm_value_sub_le_of_isWeakSolutionDirichlet
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam c₁ : ℝ}
    (hlam : 0 < lam) (hc₁ : 0 < c₁)
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a₁ x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a₂ x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (ha₂_lower : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      c₁ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a₂ x *ᵥ ξ))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u₁ u₂ : W1p0 mu Omega 2}
    (hu₁ : IsWeakSolutionDirichlet a₁ 0 (fun _ ↦ lam) f u₁)
    (hu₂ : IsWeakSolutionDirichlet a₂ 0 (fun _ ↦ lam) f u₂) :
    ‖W1p.value (u₂ : W1p mu Omega 2) - W1p.value (u₁ : W1p mu Omega 2)‖ ^ 2 ≤
      (lam * c₁)⁻¹ * ∫ x in Omega,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
          (W1p.gradient (u₁ : W1p mu Omega 2) x)‖ ^ 2 ∂mu := by
  let w : W1p0 mu Omega 2 := u₂ - u₁
  have hw_val : W1p.value (w : W1p mu Omega 2) =
      W1p.value (u₂ : W1p mu Omega 2) - W1p.value (u₁ : W1p mu Omega 2) := by
    rw [← W1p0.valueL_apply, map_sub, W1p0.valueL_apply, W1p0.valueL_apply]
  have hmem_diff := memLp_two_toEuclideanCLM_sub hcoeff₁ hcoeff₂
    (W1p.gradient (u₁ : W1p mu Omega 2))
  have hlow : c₁ * ‖W1p.gradient (w : W1p mu Omega 2)‖ ^ 2 +
      lam * ‖W1p.value (w : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 a₂ 0 (fun _ ↦ lam) (w : W1p mu Omega 2) (w : W1p mu Omega 2) := by
    have hint_grad : Integrable (fun x ↦ ‖W1p.gradient (w : W1p mu Omega 2) x‖ ^ 2)
        (mu.restrict Omega) :=
      (Lp.memLp (W1p.gradient (w : W1p mu Omega 2))).norm.integrable_sq
    have hint_low : Integrable (fun x ↦ c₁ * ‖W1p.gradient (w : W1p mu Omega 2) x‖ ^ 2 +
        lam * W1p.value (w : W1p mu Omega 2) x ^ 2) (mu.restrict Omega) :=
      (hint_grad.const_mul c₁).add
        ((Lp.memLp (W1p.value (w : W1p mu Omega 2))).integrable_sq.const_mul lam)
    have hmono := integral_mono_ae hint_low
      (integrable_energyIntegrand_jetField hcoeff₂ (w : W1p mu Omega 2) (w : W1p mu Omega 2))
      (ha₂_lower.mono fun x hx ↦ by
        have hxi := hx (W1p.gradient (w : W1p mu Omega 2) x)
        simp only [energyIntegrand_apply, matrixBilinearForm_apply, driftForm_apply,
          massForm_apply, jetField_apply, Pi.zero_apply, inner_zero_left, zero_mul]
        nlinarith only [hxi])
    rw [integral_add (hint_grad.const_mul c₁)
        ((Lp.memLp (W1p.value (w : W1p mu Omega 2))).integrable_sq.const_mul lam),
      integral_const_mul, integral_const_mul,
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      W1p.integral_value_sq_eq_norm_value_sq] at hmono
    rwa [energyFormH1_def]
  have heq_diff :
      energyFormH1 a₂ 0 (fun _ ↦ lam) (w : W1p mu Omega 2) (w : W1p mu Omega 2) =
        ∫ x in Omega, ⟪W1p.gradient (w : W1p mu Omega 2) x,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
            (W1p.gradient (u₁ : W1p mu Omega 2) x)⟫_ℝ ∂mu := by
    have hsplit : energyFormH1 a₂ 0 (fun _ ↦ lam) (w : W1p mu Omega 2) (w : W1p mu Omega 2) =
        energyFormH1 a₂ 0 (fun _ ↦ lam) (u₂ : W1p mu Omega 2) (w : W1p mu Omega 2) -
          energyFormH1 a₂ 0 (fun _ ↦ lam) (u₁ : W1p mu Omega 2) (w : W1p mu Omega 2) := by
      have hsub_op := map_sub (energyFormH1L0 hcoeff₂) u₂ u₁
      simpa only [energyFormH1L0_apply, sub_apply] using DFunLike.congr_fun hsub_op w
    have hsub_coeff := energyFormH1_sub hcoeff₁ hcoeff₂
      (u₁ : W1p mu Omega 2) (w : W1p mu Omega 2)
    rw [sub_self, sub_self] at hsub_coeff
    rw [hsplit, hu₂.energyFormH1_eq_dirichletForcing w, ← hu₁.energyFormH1_eq_dirichletForcing w,
      ← hsub_coeff, energyFormH1_zero_zero_eq_setIntegral]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [matrixBilinearForm_apply, Pi.sub_apply, ← Matrix.inner_toEuclideanCLM])
  have hcs : ∫ x in Omega, ⟪W1p.gradient (w : W1p mu Omega 2) x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
          (W1p.gradient (u₁ : W1p mu Omega 2) x)⟫_ℝ ∂mu ≤
      ‖W1p.gradient (w : W1p mu Omega 2)‖ * √(∫ x in Omega,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
          (W1p.gradient (u₁ : W1p mu Omega 2) x)‖ ^ 2 ∂mu) := by
    have hle_int := integral_mono_ae
      ((Lp.memLp (W1p.gradient (w : W1p mu Omega 2))).integrable_inner hmem_diff)
      ((Lp.memLp (W1p.gradient (w : W1p mu Omega 2))).norm.integrable_mul hmem_diff.norm)
      (ae_of_all _ fun x ↦ real_inner_le_norm _ _)
    have hholder : ∫ x in Omega, ‖W1p.gradient (w : W1p mu Omega 2) x‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
            (W1p.gradient (u₁ : W1p mu Omega 2) x)‖ ∂mu ≤
        √(∫ x in Omega, ‖W1p.gradient (w : W1p mu Omega 2) x‖ ^ 2 ∂mu) *
          √(∫ x in Omega, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
            (W1p.gradient (u₁ : W1p mu Omega 2) x)‖ ^ 2 ∂mu) := by
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
          (by simpa using Lp.memLp (W1p.gradient (w : W1p mu Omega 2)))
          (by simpa using hmem_diff)
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      Real.sqrt_sq (norm_nonneg _)] at hholder
    exact hle_int.trans hholder
  have hlow2 := hlow.trans_eq heq_diff
  let X : ℝ := ‖W1p.gradient (w : W1p mu Omega 2)‖
  let Y : ℝ := ‖W1p.value (w : W1p mu Omega 2)‖
  let D : ℝ := ∫ x in Omega, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
    (W1p.gradient (u₁ : W1p mu Omega 2) x)‖ ^ 2 ∂mu
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb : c₁ * X ^ 2 + lam * Y ^ 2 ≤ X * √D := hlow2.trans hcs
  have h4 : 4 * c₁ * lam * Y ^ 2 ≤ D := by
    nlinarith only [hcomb, sq_nonneg (2 * c₁ * X - √D), Real.sq_sqrt hD_nn, hc₁]
  rw [← hw_val]
  calc Y ^ 2 ≤ (4 * lam * c₁)⁻¹ * D := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith only [h4]
    _ ≤ (lam * c₁)⁻¹ * D :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hlam hc₁)
          (by nlinarith only [hlam, hc₁])) hD_nn

/-- **Quantitative $L^2$-resolvent stability.** For $\lambda > 0$, $c_1 > 0$, and two coercive
zero-drift problems $(a_1, 0, \lambda)$ and $(a_2, 0, \lambda)$ with
$c_1 \|\xi\|^2 \le \xi^\top a_2(x) \xi$ a.e. on $\Omega$, the weak Dirichlet solutions $u_1, u_2$
for forcing $f \in L^2(\Omega)$ satisfy
$$\|u_2 - u_1\|_{L^2(\Omega)}^2 \le (\lambda c_1)^{-1}
  \int_\Omega \|(a_1(x) - a_2(x)) \nabla u_1(x)\|^2 \, \mathrm{d}\mu(x).$$ -/
public theorem norm_value_dirichletSol_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam c₁ : ℝ}
    (hlam : 0 < lam) (hc₁ : 0 < c₁)
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a₁ x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (hcoercive₁ : IsCoercive (energyFormH1L0 hcoeff₁))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a₂ x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (ha₂_lower : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      c₁ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a₂ x *ᵥ ξ))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ‖W1p.value (weakSolutionDirichlet hcoeff₂ hcoercive₂ f : W1p mu Omega 2) -
        W1p.value (weakSolutionDirichlet hcoeff₁ hcoercive₁ f : W1p mu Omega 2)‖ ^ 2 ≤
      (lam * c₁)⁻¹ * ∫ x in Omega,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a₁ x - a₂ x)
          (W1p.gradient (weakSolutionDirichlet hcoeff₁ hcoercive₁ f : W1p mu Omega 2) x)‖ ^ 2
        ∂mu := by
  exact norm_value_sub_le_of_isWeakSolutionDirichlet hlam hc₁ hcoeff₁ hcoeff₂ ha₂_lower
    (isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff₁ hcoercive₁ f)
    (isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff₂ hcoercive₂ f)

/-- **Strong convergence of Dirichlet resolvents under a.e. coefficient convergence.** Along a
countably generated filter `l`, if `(a_i i)` satisfies uniform ellipticity lower bound `c₁ > 0`
and uniform bilinear upper bound `C₂` a.e. on `Omega`, and `a_i i x → a x` a.e. on `Omega`, then
`dirichletSolutionOperator (hcoeff_i i) (hcoercive_i i) f → dirichletSolutionOperator hcoeff
hcoercive f` in $L^2(\Omega)$ for every $f \in L^2(\Omega)$. -/
public theorem tendsto_dirichletSolutionOperator_of_tendsto_ae
    {ι_idx ι : Type*} {l : Filter ι_idx} [l.IsCountablyGenerated] [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a_i : ι_idx → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam c₁ C₂ : ℝ}
    (hlam : 0 < lam) (hc₁ : 0 < c₁)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hcoeff_i : ∀ i, MemLp (fun x ↦ energyIntegrand (a_i i x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x)) ⊤ (mu.restrict Omega))
    (hcoercive_i : ∀ i, IsCoercive (energyFormH1L0 (hcoeff_i i)))
    (ha_i_lower : ∀ i, ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      c₁ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a_i i x *ᵥ ξ))
    (ha_i_bound : ∀ i, ∀ᵐ x ∂(mu.restrict Omega), ‖matrixBilinearForm (a_i i x)‖ ≤ C₂)
    (htendsto : ∀ᵐ x ∂(mu.restrict Omega), Tendsto (fun i ↦ a_i i x) l (𝓝 (a x)))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    Tendsto (fun i ↦ dirichletSolutionOperator (hcoeff_i i) (hcoercive_i i) f) l
      (𝓝 (dirichletSolutionOperator hcoeff hcoercive f)) := by
  classical
  let u := weakSolutionDirichlet hcoeff hcoercive f
  let F : ι_idx → EuclideanSpace ℝ ι → ℝ := fun i x ↦
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a x - a_i i x) (W1p.gradient (u : W1p mu Omega 2) x)‖ ^ 2
  have ha_ess : eLpNormEssSup (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x))
      (mu.restrict Omega) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hcoeff.aestronglyMeasurable]; exact hcoeff.eLpNorm_ne_top
  let Ca : ℝ := (eLpNormEssSup (fun x ↦ energyIntegrand (a x)
    ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ lam) x))
    (mu.restrict Omega)).toReal
  let M : ℝ := Ca + |C₂|
  have hF_meas : ∀ᶠ i in l, AEStronglyMeasurable (F i) (mu.restrict Omega) :=
    Eventually.of_forall fun i ↦ ((memLp_two_toEuclideanCLM_sub hcoeff (hcoeff_i i)
      (W1p.gradient (u : W1p mu Omega 2))).aestronglyMeasurable.norm).pow 2
  have hF_bound : ∀ᶠ i in l, ∀ᵐ x ∂(mu.restrict Omega),
      ‖F i x‖ ≤ M ^ 2 * ‖W1p.gradient (u : W1p mu Omega 2) x‖ ^ 2 :=
    Eventually.of_forall fun i ↦ by
      filter_upwards [ae_le_eLpNormEssSup (f := fun y ↦ energyIntegrand (a y)
          ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) y) ((fun _ ↦ lam) y))
        (μ := mu.restrict Omega), ha_i_bound i] with x hx hxi
      have hAx := (norm_matrixBilinearForm_le_norm_energyIntegrand (a x) lam).trans
        (ENNReal.toReal_mono ha_ess hx)
      have hdiff_op : ‖matrixBilinearForm (a x - a_i i x)‖ ≤ M := by
        rw [matrixBilinearForm_sub]
        exact (norm_sub_le _ _).trans (add_le_add hAx (hxi.trans (le_abs_self C₂)))
      have hvec := (norm_toEuclideanCLM_apply_le (a x - a_i i x)
        (W1p.gradient (u : W1p mu Omega 2) x)).trans
        (mul_le_mul_of_nonneg_right hdiff_op (norm_nonneg _))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hvec 2).trans_eq (by ring)
  have hbound_int :=
    ((Lp.memLp (W1p.gradient (u : W1p mu Omega 2))).norm.integrable_sq).const_mul (M ^ 2)
  have hF_lim : ∀ᵐ x ∂(mu.restrict Omega), Tendsto (fun i ↦ F i x) l (𝓝 0) := by
    filter_upwards [htendsto] with x hx
    have hsub : Tendsto (fun i ↦ a x - a_i i x) l (𝓝 (0 : Matrix ι ι ℝ)) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := a x)).sub hx
    have hcont := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι)
      (W1p.gradient (u : W1p mu Omega 2) x)).continuous.comp Matrix.continuous_toEuclideanCLM)
    have hclm : Tendsto (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a x - a_i i x)
        (W1p.gradient (u : W1p mu Omega 2) x)) l (𝓝 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero,
        zero_apply] using (hcont.tendsto 0).comp hsub
    simpa only [F, norm_zero, sq, mul_zero] using (hclm.norm.pow 2)
  have hint_tend : Tendsto (fun i ↦ ∫ x in Omega, F i x ∂mu) l (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ M ^ 2 * ‖W1p.gradient (u : W1p mu Omega 2) x‖ ^ 2)
        hF_meas hF_bound hbound_int hF_lim
  have hnorm_sq : Tendsto (fun i ↦ ‖dirichletSolutionOperator (hcoeff_i i) (hcoercive_i i) f -
      dirichletSolutionOperator hcoeff hcoercive f‖ ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hint_tend.const_mul (lam * c₁)⁻¹)
      (fun i ↦ sq_nonneg _) (fun i ↦ ?_)
    rw [dirichletSolutionOperator_apply, dirichletSolutionOperator_apply]
    exact norm_value_dirichletSol_sub_le hlam hc₁ hcoeff hcoercive (hcoeff_i i) (hcoercive_i i)
      (ha_i_lower i) f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hnorm_sq).congr
    fun i ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Trotter–Kato semigroup continuity under a.e. coefficient convergence.** Along a countably
generated filter `l`, if symmetric zero-drift coefficients `(a_i i)` satisfy uniform ellipticity
bounds `c₁ > 0` and `C₂` a.e. on a nonempty bounded open domain `Omega ⊆ ℝ^{n+1}` and
`a_i i x → a x` a.e. on `Omega`, then for every $f \in L^2(\Omega)$ and $T \in \mathbb{R}$,
`S_i(t) f → S(t) f` in $L^2(\Omega)$ uniformly on $t \in [0, T]$. -/
public theorem tendstoUniformlyOn_ellipticDirichletSemigroup_of_tendsto_ae
    {ι_idx : Type*} {l : Filter ι_idx} [l.IsCountablyGenerated] {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    {a_i : ι_idx → EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤ (volume.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 a 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    (hcoeff_i : ∀ i, MemLp (fun x ↦ energyIntegrand (a_i i x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤ (volume.restrict Omega))
    (hcoercive_i : ∀ i, IsCoercive (energyFormH1L0 (hcoeff_i i)))
    (hsymm_i : ∀ i (u v : W1p0 volume Omega 2),
      energyFormH1 (a_i i) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (a_i i) 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    {c₁ C₂ : ℝ} (hc₁ : 0 < c₁)
    (ha_i_lower : ∀ i, ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      c₁ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a_i i x *ᵥ ξ))
    (ha_i_bound : ∀ i, ∀ᵐ x ∂(volume.restrict Omega), ‖matrixBilinearForm (a_i i x)‖ ≤ C₂)
    (htendsto : ∀ᵐ x ∂(volume.restrict Omega), Tendsto (fun i ↦ a_i i x) l (𝓝 (a x)))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (T : ℝ) :
    TendstoUniformlyOn
      (fun i t ↦ (ellipticDirichletSemigroup hOmega hne (hcoeff_i i) (hcoercive_i i)
        (hsymm_i i)).toStronglyContinuousSemigroup.realOperator t f)
      (fun t ↦ (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive
        hsymm).toStronglyContinuousSemigroup.realOperator t f)
      l (Icc 0 T) := by
  have hc1 := memLp_energyIntegrand_const_mass hcoeff 1
  have hco1 := isCoercive_energyFormH1L0_const_mass zero_le_one hcoeff hcoercive
  have hc1_i := fun i ↦ memLp_energyIntegrand_const_mass (hcoeff_i i) 1
  have hco1_i := fun i ↦ isCoercive_energyFormH1L0_const_mass zero_le_one (hcoeff_i i)
    (hcoercive_i i)
  refine StronglyContinuousSemigroup.tendstoUniformlyOn_realOperator_of_tendsto_resolvent
    (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).toStronglyContinuousSemigroup
    (T := fun i ↦ (ellipticDirichletSemigroup hOmega hne (hcoeff_i i) (hcoercive_i i)
      (hsymm_i i)).toStronglyContinuousSemigroup)
    (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).hasGrowthBound
    (fun i ↦ (ellipticDirichletSemigroup hOmega hne (hcoeff_i i) (hcoercive_i i)
      (hsymm_i i)).hasGrowthBound) (mu₀ := 1) zero_lt_one ?_ f T
  intro w
  have hres_S : LinearPMap.resolvent (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive
      hsymm).toStronglyContinuousSemigroup.generator 1 w = dirichletSolutionOperator hc1 hco1 w :=
    DFunLike.congr_fun (ellipticDirichletSemigroup_generator_resolvent_eq hOmega hne hcoeff
      hcoercive hsymm one_pos hc1 hco1) w
  have hres_Si : ∀ i, LinearPMap.resolvent (ellipticDirichletSemigroup hOmega hne (hcoeff_i i)
      (hcoercive_i i) (hsymm_i i)).toStronglyContinuousSemigroup.generator 1 w =
      dirichletSolutionOperator (hc1_i i) (hco1_i i) w := fun i ↦
    DFunLike.congr_fun (ellipticDirichletSemigroup_generator_resolvent_eq hOmega hne
      (hcoeff_i i) (hcoercive_i i) (hsymm_i i) one_pos (hc1_i i) (hco1_i i)) w
  simp_rw [hres_Si, hres_S]
  exact tendsto_dirichletSolutionOperator_of_tendsto_ae one_pos hc₁ hc1 hco1 hc1_i hco1_i
    ha_i_lower ha_i_bound htendsto w

end ResolventStabilityAndTrotterKato

/-! ### Parameterized discontinuous two-phase hyperplane interface coefficients -/

section TwoPhaseInterface

/-- Piecewise-constant isotropic two-phase diffusion coefficient on `EuclideanSpace ℝ ι` across
the affine hyperplane $\{x : \langle x, \nu \rangle = \theta\}$: equals $c_1 I$ for
$\langle x, \nu \rangle \le \theta$ and $c_2 I$ for $\langle x, \nu \rangle > \theta$. -/
@[expose] public def twoPhaseCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : ℝ) (ν : EuclideanSpace ℝ ι) (threshold : ℝ)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (if ⟪x, ν⟫_ℝ ≤ threshold then c₁ else c₂) • (1 : Matrix ι ι ℝ)

/-- Pointwise evaluation of `twoPhaseCoeff`. -/
@[simp, grind =]
public theorem twoPhaseCoeff_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : ℝ) (ν : EuclideanSpace ℝ ι) (threshold : ℝ) (x : EuclideanSpace ℝ ι) :
    twoPhaseCoeff c₁ c₂ ν threshold x =
      (if ⟪x, ν⟫_ℝ ≤ threshold then c₁ else c₂) • (1 : Matrix ι ι ℝ) := rfl

/-- Pointwise matrix symmetry of `twoPhaseCoeff`. -/
public theorem twoPhaseCoeff_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : ℝ) (ν : EuclideanSpace ℝ ι) (threshold : ℝ) (x : EuclideanSpace ℝ ι) :
    (twoPhaseCoeff c₁ c₂ ν threshold x).IsSymm := by
  rw [twoPhaseCoeff_apply]; exact Matrix.isSymm_one.smul _

/-- Uniform ellipticity of `twoPhaseCoeff c₁ c₂ ν threshold` with constants `(c₁, c₂)` on any
subset `s` whenever `0 < c₁ ≤ c₂`. -/
public theorem twoPhaseCoeff_uniformlyEllipticOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (ν : EuclideanSpace ℝ ι) (threshold : ℝ)
    (s : Set (EuclideanSpace ℝ ι)) :
    UniformlyEllipticOn s (twoPhaseCoeff c₁ c₂ ν threshold) c₁ c₂ := by
  refine uniformlyEllipticOn_smul_one s (fun x ↦ if ⟪x, ν⟫_ℝ ≤ threshold then c₁ else c₂)
    hc₁ hc₁₂ fun _ _ ↦ ?_
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Strong measurability of `twoPhaseCoeff c₁ c₂ ν threshold` with respect to any measure `mu` on
`EuclideanSpace ℝ ι`. -/
public theorem twoPhaseCoeff_aestronglyMeasurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : ℝ) (ν : EuclideanSpace ℝ ι) (threshold : ℝ)
    (mu : Measure (EuclideanSpace ℝ ι)) :
    AEStronglyMeasurable (twoPhaseCoeff c₁ c₂ ν threshold) mu := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ ι | ⟪x, ν⟫_ℝ ≤ threshold} :=
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hsc : Measurable (fun x : EuclideanSpace ℝ ι ↦
      if ⟪x, ν⟫_ℝ ≤ threshold then c₁ else c₂) :=
    Measurable.ite hs measurable_const measurable_const
  exact ((continuous_id (X := ℝ)).smul continuous_const).comp_aestronglyMeasurable
    hsc.aestronglyMeasurable

/-- Zero-drift, zero-mass $L^\infty(\Omega, \mu)$ energy-integrand witness for
`twoPhaseCoeff c₁ c₂ ν threshold` on any open set `Omega` when `0 < c₁ ≤ c₂`. -/
public theorem memLp_energyIntegrand_twoPhaseCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (ν : EuclideanSpace ℝ ι) (threshold : ℝ) (Omega : Opens (EuclideanSpace ℝ ι)) :
    MemLp (fun x ↦ energyIntegrand (twoPhaseCoeff c₁ c₂ ν threshold x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) := by
  exact memLp_energyIntegrand_of_uniformlyEllipticOn (c := 0)
    (twoPhaseCoeff_uniformlyEllipticOn hc₁ hc₁₂ ν threshold _)
    (twoPhaseCoeff_aestronglyMeasurable c₁ c₂ ν threshold _)
    aestronglyMeasurable_const (gamma := 0) fun _ _ ↦ by simp

/-- Coercivity of the zero-drift, zero-mass $H^1_0(\Omega)$ energy form of
`twoPhaseCoeff c₁ c₂ ν threshold` on any bounded open set `Omega ⊆ ℝ^{n+1}` when `0 < c₁ ≤ c₂`. -/
public theorem isCoercive_energyFormH1L0_twoPhaseCoeff {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (ν : EuclideanSpace ℝ (Fin (n + 1))) (threshold : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCoercive
      (energyFormH1L0
        (memLp_energyIntegrand_twoPhaseCoeff (mu := volume) hc₁ hc₁₂ ν threshold Omega)) := by
  exact isCoercive_energyFormH1L0_of_uniformlyEllipticOn (c := 0) hOmega
    (twoPhaseCoeff_uniformlyEllipticOn hc₁ hc₁₂ ν threshold _)
    (twoPhaseCoeff_aestronglyMeasurable c₁ c₂ ν threshold _)
    aestronglyMeasurable_const (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) _

/-- Symmetry of the zero-drift, zero-mass $H^1_0(\Omega, \mu)$ energy form of
`twoPhaseCoeff c₁ c₂ ν threshold` on any open set `Omega`. -/
public theorem energyFormH1_twoPhaseCoeff_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    (c₁ c₂ : ℝ) (ν : EuclideanSpace ℝ ι) (threshold : ℝ)
    (Omega : Opens (EuclideanSpace ℝ ι)) (u v : W1p0 mu Omega 2) :
    energyFormH1 (twoPhaseCoeff c₁ c₂ ν threshold) 0 0
        (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      energyFormH1 (twoPhaseCoeff c₁ c₂ ν threshold) 0 0
        (v : W1p mu Omega 2) (u : W1p mu Omega 2) := by
  exact energyFormH1_comm_of_isSymm_ae (c := 0)
    (ae_of_all _ (twoPhaseCoeff_isSymm c₁ c₂ ν threshold)) _ _

/-- **Almost-everywhere continuity of `twoPhaseCoeff` in the interface location `threshold`.** If
`ν ≠ 0` and `θ i → θ₀` along a filter `l`, then
`twoPhaseCoeff c₁ c₂ ν (θ i) x → twoPhaseCoeff c₁ c₂ ν θ₀ x` for `mu`-almost-every `x`. -/
public theorem tendsto_twoPhaseCoeff_ae {ι_idx ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {l : Filter ι_idx}
    (c₁ c₂ : ℝ) {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {θ : ι_idx → ℝ} {θ₀ : ℝ}
    (hθ : Tendsto θ l (𝓝 θ₀)) :
    ∀ᵐ x ∂mu,
      Tendsto (fun i ↦ twoPhaseCoeff c₁ c₂ ν (θ i) x) l
        (𝓝 (twoPhaseCoeff c₁ c₂ ν θ₀ x)) := by
  let pν : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪x, ν⟫_ℝ
      map_add' := fun x y ↦ inner_add_left x y ν
      map_smul' := fun r x ↦ inner_smul_left x ν r }
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker pν
  have hν_sq : ‖ν‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hν)
  have hK : K ≠ ⊤ := fun htop ↦ by
    have hmem : ν ∈ K := htop ▸ Submodule.mem_top
    have h0 : ⟪ν, ν⟫_ℝ = 0 := hmem
    rw [real_inner_self_eq_norm_sq] at h0
    exact hν_sq h0
  have hnull : mu {x : EuclideanSpace ℝ ι | ⟪x, ν⟫_ℝ = θ₀} = 0 := by
    let v₀ : EuclideanSpace ℝ ι := (θ₀ / ‖ν‖ ^ 2) • ν
    have hpv₀ : ⟪v₀, ν⟫_ℝ = θ₀ := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hν_sq]
    have hset : {x : EuclideanSpace ℝ ι | ⟪x, ν⟫_ℝ = θ₀} =
        (fun x ↦ x + -v₀) ⁻¹' (K : Set (EuclideanSpace ℝ ι)) := by
      ext x
      change ⟪x, ν⟫_ℝ = θ₀ ↔ ⟪x + -v₀, ν⟫_ℝ = 0
      rw [inner_add_left, inner_neg_left, hpv₀, ← sub_eq_add_neg, sub_eq_zero]
    rw [hset, measure_preimage_add_right]
    exact Measure.addHaar_submodule mu K hK
  have hae : ∀ᵐ x ∂mu, ⟪x, ν⟫_ℝ ≠ θ₀ := by
    rw [ae_iff]; simpa only [Classical.not_not] using hnull
  filter_upwards [hae] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hθ.eventually (Ioi_mem_nhds hlt)] with i (hi : ⟪x, ν⟫_ℝ < θ i)
    rw [twoPhaseCoeff_apply, twoPhaseCoeff_apply]; split_ifs <;> first | rfl | linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hθ.eventually (Iio_mem_nhds hgt)] with i (hi : θ i < ⟪x, ν⟫_ℝ)
    rw [twoPhaseCoeff_apply, twoPhaseCoeff_apply]; split_ifs <;> first | rfl | linarith

/-- **Trotter–Kato semigroup continuity for moving two-phase hyperplane interfaces.** For any
nonempty bounded open set `Omega ⊆ ℝ^{n+1}`, `0 < c₁ ≤ c₂`, `ν ≠ 0`, and `θ i → θ₀` along a
countably generated filter `l`, the elliptic Dirichlet contraction semigroups on `Omega` associated
with `twoPhaseCoeff c₁ c₂ ν (θ i)` converge strongly and uniformly on `[0, T]` to that of
`twoPhaseCoeff c₁ c₂ ν θ₀` for every $f \in L^2(\Omega)$ and $T \in \mathbb{R}$. -/
public theorem tendstoUniformlyOn_twoPhase_ellipticDirichletSemigroup
    {ι_idx : Type*} {l : Filter ι_idx} [l.IsCountablyGenerated] {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ν ≠ 0)
    {θ : ι_idx → ℝ} {θ₀ : ℝ} (hθ : Tendsto θ l (𝓝 θ₀))
    (hcoeff : MemLp (fun x ↦ energyIntegrand (twoPhaseCoeff c₁ c₂ ν θ₀ x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 (twoPhaseCoeff c₁ c₂ ν θ₀) 0 0
        (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (twoPhaseCoeff c₁ c₂ ν θ₀) 0 0
          (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    (hcoeff_i : ∀ i, MemLp (fun x ↦ energyIntegrand (twoPhaseCoeff c₁ c₂ ν (θ i) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcoercive_i : ∀ i, IsCoercive (energyFormH1L0 (hcoeff_i i)))
    (hsymm_i : ∀ i (u v : W1p0 volume Omega 2),
      energyFormH1 (twoPhaseCoeff c₁ c₂ ν (θ i)) 0 0
        (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (twoPhaseCoeff c₁ c₂ ν (θ i)) 0 0
          (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (T : ℝ) :
    TendstoUniformlyOn
      (fun i t ↦ (ellipticDirichletSemigroup hOmega hne (hcoeff_i i) (hcoercive_i i)
        (hsymm_i i)).toStronglyContinuousSemigroup.realOperator t f)
      (fun t ↦ (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive
        hsymm).toStronglyContinuousSemigroup.realOperator t f)
      l (Icc 0 T) := by
  refine tendstoUniformlyOn_ellipticDirichletSemigroup_of_tendsto_ae hOmega hne hcoeff hcoercive
    hsymm hcoeff_i hcoercive_i hsymm_i (C₂ := c₂) hc₁
    (fun i ↦ ae_of_all _ fun x ξ ↦ ?_) (fun i ↦ ae_of_all _ fun x ↦ ?_)
    (ae_restrict_of_ae (tendsto_twoPhaseCoeff_ae c₁ c₂ hν hθ)) f T
  · have hue := twoPhaseCoeff_uniformlyEllipticOn hc₁ hc₁₂ ν (θ i) Set.univ
    simpa [Matrix.toQuadraticForm'_apply] using
      ((uniformlyEllipticOn_iff.mp hue).2.2 (Set.mem_univ x)).1 ξ
  · have hue := twoPhaseCoeff_uniformlyEllipticOn hc₁ hc₁₂ ν (θ i) Set.univ
    exact matrixBilinearForm_opNorm_le_of_upper_bound _ hue.upper_nonneg
      (hue.upper_bound (Set.mem_univ x))

end TwoPhaseInterface

end PaperLib.EllipticPDE

end
