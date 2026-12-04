/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Geometry.PlanarCurve.RegularLevelSet
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Real-Analytic Inward Boundary Collar Charts

Constructs a real-analytic, positively oriented, unit-speed arclength parameterization
$(X, Y) : \mathbb{R} \to \mathbb{R}^2$ of $\partial\Omega$ and an injective inward boundary
collar chart $(L, \rho_0, X, Y, \chi)$ for any real-analytic bounded planar domain
$\Omega \subset \mathbb{R}^2$ with connected boundary $\partial\Omega$:

1. **Smooth-domain transfer and complex–Euclidean bridges**: `eucTwoEquivComplex`,
   `complexEquivProd`, and `IsAnalyticBoundedDomain2D.toIsSmoothBoundedDomain`.
2. **Real-analytic regular level-set boundary curve**: extracting the unique periodic
   Hamiltonian level curve of a smooth global defining function via
   `Geometry.exists_regularLevelSet_decomp`, reversing orientation so that $(-Y', X')$ points
   inward along $\nabla\rho$, and proving `AnalyticOnNhd ℝ` everywhere via
   `ODE.exists_analyticAt_autonomous_ode_cauchy`.
3. **Curvature, collar Jacobian, injectivity, and two-sided containment**: `collarCurvature`,
   `collarJacobian`, `collarCutoff`, nonvanishing determinant $-\,(1 - \rho \kappa(\theta))$,
   compactness proof of collar injectivity on $[-\rho_0, \rho_0] \times [0, L)$, and strict
   domain inclusion $\psi((0, \rho_0] \times [0, L)) \subseteq \Omega$ alongside
   $\psi([-\rho_0, 0) \times [0, L)) \subseteq (\overline{\Omega})^c$.

## Main declarations

* `PaperLib.SingularReactionDiffusion.collarCurvature`
* `PaperLib.SingularReactionDiffusion.collarJacobian`
* `PaperLib.SingularReactionDiffusion.collarCutoff`
* `PaperLib.SingularReactionDiffusion.IsAnalyticCollarExtension2D`
* `PaperLib.SingularReactionDiffusion.exists_analyticCollarExtension2D`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### 1. Public Collar Quantities and Extended Analytic Collar Predicate -/

/-- Signed planar curvature $\kappa(\theta) = X'(\theta) Y''(\theta) - Y'(\theta) X''(\theta)$
of a unit-speed planar boundary curve $\theta \mapsto (X(\theta), Y(\theta))$. -/
@[expose]
def collarCurvature (X Y : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv X θ * iteratedDeriv 2 Y θ - deriv Y θ * iteratedDeriv 2 X θ

/-- Collar Jacobian factor $J(\rho, \theta) = 1 - \rho \kappa(\theta)$ associated with the inward
normal boundary collar map $\psi(\rho, \theta) = (X(\theta) - \rho Y'(\theta),
Y(\theta) + \rho X'(\theta))$. -/
@[expose]
def collarJacobian (X Y : ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  1 - ρ * collarCurvature X Y θ

/-- Smooth planar collar cutoff $\chi(r) = \psi_{\mathrm{sm}}(2 - 3 r / \rho_0)$ satisfying
$0 \le \chi \le 1$, $\chi(r) = 1$ for $r \le \rho_0 / 3$, and $\chi(r) = 0$ for
$r \ge 2 \rho_0 / 3$. -/
@[expose]
def collarCutoff (ρ₀ r : ℝ) : ℝ :=
  Real.smoothTransition (2 - 3 * r / ρ₀)

lemma collarCurvature_def (X Y : ℝ → ℝ) (θ : ℝ) :
    collarCurvature X Y θ =
      deriv X θ * iteratedDeriv 2 Y θ - deriv Y θ * iteratedDeriv 2 X θ := rfl

lemma collarJacobian_def (X Y : ℝ → ℝ) (ρ θ : ℝ) :
    collarJacobian X Y ρ θ = 1 - ρ * collarCurvature X Y θ := rfl

lemma collarCutoff_def (ρ₀ r : ℝ) :
    collarCutoff ρ₀ r = Real.smoothTransition (2 - 3 * r / ρ₀) := rfl

@[simp]
lemma collarCurvature_const_left (c : ℝ) (Y : ℝ → ℝ) (θ : ℝ) :
    collarCurvature (fun _ ↦ c) Y θ = 0 := by
  simp [collarCurvature_def, iteratedDeriv_succ']

@[simp]
lemma collarCurvature_const_right (X : ℝ → ℝ) (c : ℝ) (θ : ℝ) :
    collarCurvature X (fun _ ↦ c) θ = 0 := by
  simp [collarCurvature_def, iteratedDeriv_succ']

@[simp]
lemma collarJacobian_zero (X Y : ℝ → ℝ) (θ : ℝ) :
    collarJacobian X Y 0 θ = 1 := by
  simp [collarJacobian_def]

@[simp]
lemma collarCutoff_zero (ρ₀ : ℝ) : collarCutoff ρ₀ 0 = 1 := by
  simp [collarCutoff_def, Real.smoothTransition.one_of_one_le]

@[fun_prop]
lemma contDiff_collarCutoff (ρ₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (collarCutoff ρ₀) := by
  have heq : collarCutoff ρ₀ = fun r ↦ Real.smoothTransition (2 - 3 * r / ρ₀) :=
    funext (collarCutoff_def ρ₀)
  rw [heq]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ρ₀))

/-- Extended real-analytic inward boundary collar predicate packaging `IsBoundaryCollarChart2D`
together with two-sided collar injectivity on $[-\rho_0, \rho_0] \times [0, L)$, positive lower
and upper bounds $1/2 \le J(\rho, \theta) \le 3/2$ on $[-\rho_0, \rho_0] \times \mathbb{R}$,
explicit formula for `collarCutoff`, exterior containment
$\psi([-\rho_0, 0) \times [0, L)) \subseteq (\overline{\Omega})^c$, and determinant
nonvanishing on $[-\rho_0, \rho_0] \times \mathbb{R}$. -/
@[expose]
def IsAnalyticCollarExtension2D (Ω : Set (ℝ × ℝ)) (L ρ₀ : ℝ) (X Y χ : ℝ → ℝ) : Prop :=
  IsBoundaryCollarChart2D Ω L ρ₀ X Y χ ∧
    χ = collarCutoff ρ₀ ∧
    (∀ ρ ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
      1 / 2 ≤ collarJacobian X Y ρ θ ∧ collarJacobian X Y ρ θ ≤ 3 / 2) ∧
    (∀ ρ ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
      LinearMap.det (fderiv ℝ (boundaryCollarMap2D X Y) (ρ, θ)).toLinearMap =
        -collarJacobian X Y ρ θ) ∧
    InjOn (boundaryCollarMap2D X Y) (Icc (-ρ₀) ρ₀ ×ˢ Ico 0 L) ∧
    boundaryCollarMap2D X Y '' (Ico (-ρ₀) 0 ×ˢ Ico 0 L) ⊆ (closure Ω)ᶜ

lemma isAnalyticCollarExtension2D_iff {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ} :
    IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ ↔
      IsBoundaryCollarChart2D Ω L ρ₀ X Y χ ∧ χ = collarCutoff ρ₀ ∧
        (∀ ρ ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
          1 / 2 ≤ collarJacobian X Y ρ θ ∧ collarJacobian X Y ρ θ ≤ 3 / 2) ∧
        (∀ ρ ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
          LinearMap.det (fderiv ℝ (boundaryCollarMap2D X Y) (ρ, θ)).toLinearMap =
            -collarJacobian X Y ρ θ) ∧
        InjOn (boundaryCollarMap2D X Y) (Icc (-ρ₀) ρ₀ ×ˢ Ico 0 L) ∧
        boundaryCollarMap2D X Y '' (Ico (-ρ₀) 0 ×ˢ Ico 0 L) ⊆ (closure Ω)ᶜ :=
  Iff.rfl

/-! ### 2. Complex, Planar Product, and Euclidean Isometries -/

private def eucTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
      invFun := fun z ↦ prodToEucTwo (z.re, z.im)
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; push_cast; ring
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul]
        ring
      left_inv := fun x ↦ by
        ext i
        dsimp only
        rw [prodToEucTwo_def]
        fin_cases i <;> simp
      right_inv := fun z ↦ by
        dsimp only
        rw [prodToEucTwo_def]
        apply Complex.ext <;> simp }
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq])
    (fun z ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only
      simp [prodToEucTwo_def, Real.norm_eq_abs, sq])

private lemma eucTwoEquivComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    eucTwoEquivComplex x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := rfl

private lemma equivRealProdCLM_eucTwoEquivComplex (x : EuclideanSpace ℝ (Fin 2)) :
    Complex.equivRealProdCLM (eucTwoEquivComplex x) = eucTwoToProd x := by
  rw [eucTwoToProd_def]
  ext <;> simp [eucTwoEquivComplex_apply]

private lemma eucTwoEquivComplex_symm_apply (z : ℂ) :
    eucTwoEquivComplex.symm z = prodToEucTwo (z.re, z.im) := rfl

private lemma complexEquivProd_eq_euc (p : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm p = eucTwoEquivComplex (prodToEucTwo p) := by
  rw [prodToEucTwo_def]
  apply Complex.ext <;> simp [eucTwoEquivComplex_apply]

private lemma inner_complex_eq_prod (u v : ℂ) :
    ⟪u, v⟫_ℝ = u.re * v.re + u.im * v.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma fderiv_comp_complex_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (z w : ℂ) :
    fderiv ℝ (g ∘ Complex.equivRealProdCLM) z w =
      w.re * planarPartialX g z.re z.im + w.im * planarPartialY g z.re z.im := by
  have hd : HasFDerivAt (g ∘ Complex.equivRealProdCLM)
      ((fderiv ℝ g (z.re, z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap) z :=
    ((hg.differentiable (by decide) (z.re, z.im)).hasFDerivAt).comp z
      Complex.equivRealProdCLM.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have h1 : (Complex.equivRealProdCLM.toContinuousLinearMap w : ℝ × ℝ) =
      w.re • ((1 : ℝ), (0 : ℝ)) + w.im • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  change fderiv ℝ g (z.re, z.im) (Complex.equivRealProdCLM.toContinuousLinearMap w) = _
  rw [h1, map_add, map_smul, map_smul]
  have hx : fderiv ℝ g (z.re, z.im) ((1 : ℝ), (0 : ℝ)) = planarPartialX g z.re z.im := by
    rw [planarPartialX_def]
    have hline : HasDerivAt (fun t : ℝ ↦ (t, z.im)) ((1 : ℝ), (0 : ℝ)) z.re :=
      (hasDerivAt_id z.re).prodMk (hasDerivAt_const z.re z.im)
    exact ((hg.differentiable (by decide) (z.re, z.im)).hasFDerivAt.comp_hasDerivAt
      z.re hline).deriv.symm
  have hy : fderiv ℝ g (z.re, z.im) ((0 : ℝ), (1 : ℝ)) = planarPartialY g z.re z.im := by
    rw [planarPartialY_def]
    have hline : HasDerivAt (fun t : ℝ ↦ (z.re, t)) ((0 : ℝ), (1 : ℝ)) z.im :=
      (hasDerivAt_const z.im z.re).prodMk (hasDerivAt_id z.im)
    exact ((hg.differentiable (by decide) (z.re, z.im)).hasFDerivAt.comp_hasDerivAt
      z.im hline).deriv.symm
  rw [hx, hy]
  simp [smul_eq_mul]

private lemma gradient_comp_complex_eq {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℂ) :
    gradient (g ∘ Complex.equivRealProdCLM) z =
      (planarPartialX g z.re z.im : ℂ) + (planarPartialY g z.re z.im : ℂ) * Complex.I := by
  have hgC : ContDiff ℝ (⊤ : ℕ∞) (g ∘ Complex.equivRealProdCLM) :=
    hg.comp Complex.equivRealProdCLM.contDiff
  have hgrad := (hgC.differentiable (by decide) z).hasGradientAt
  apply Complex.ext
  · have h1 : fderiv ℝ (g ∘ Complex.equivRealProdCLM) z (1 : ℂ) =
        ⟪gradient (g ∘ Complex.equivRealProdCLM) z, (1 : ℂ)⟫_ℝ := hgrad.fderiv_apply
    rw [fderiv_comp_complex_apply hg z 1, inner_complex_eq_prod] at h1
    simpa using h1.symm
  · have h2 : fderiv ℝ (g ∘ Complex.equivRealProdCLM) z Complex.I =
        ⟪gradient (g ∘ Complex.equivRealProdCLM) z, Complex.I⟫_ℝ := hgrad.fderiv_apply
    rw [fderiv_comp_complex_apply hg z Complex.I, inner_complex_eq_prod] at h2
    simpa using h2.symm

/-! ### 3. Transfer to Smooth Domains and Analyticity of Inverse Square Root -/

private lemma analyticBoundedDomain2D_to_smoothComplex {Ω : Set (ℝ × ℝ)}
    (hΩ : IsAnalyticBoundedDomain2D Ω) :
    _root_.TauCeti.PDE.IsSmoothBoundedDomain
      (eucTwoEquivComplex.symm '' (Complex.equivRealProdCLM.symm '' Ω)) := by
  have himg_eq : eucTwoEquivComplex.symm '' (Complex.equivRealProdCLM.symm '' Ω) =
      planarEucSet Ω := by
    ext x
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      change eucTwoToProd (eucTwoEquivComplex.symm (Complex.equivRealProdCLM.symm p)) ∈ Ω
      rwa [complexEquivProd_eq_euc, eucTwoEquivComplex.symm_apply_apply,
        eucTwoToProd_prodToEucTwo]
    · intro hx
      refine ⟨eucTwoEquivComplex x, ⟨eucTwoToProd x, hx, ?_⟩, ?_⟩
      · rw [complexEquivProd_eq_euc, prodToEucTwo_eucTwoToProd]
      · exact eucTwoEquivComplex.symm_apply_apply x
  rw [himg_eq]
  rcases isAnalyticBoundedDomain2D_iff.mp hΩ with ⟨_, hopen, hbdd, hcharts⟩
  refine _root_.TauCeti.PDE.isSmoothBoundedDomain_iff.mpr
    ⟨hopen.preimage eucTwoEquivProd.continuous, ?_, ?_⟩
  · have heq : planarEucSet Ω = eucTwoEquivProd.symm '' Ω := by
      ext x
      constructor
      · intro hx; exact ⟨eucTwoToProd x, hx, prodToEucTwo_eucTwoToProd x⟩
      · rintro ⟨p, hp, rfl⟩
        change eucTwoToProd (eucTwoEquivProd.symm p) ∈ Ω
        simpa [eucTwoEquivProd_symm_apply, eucTwoToProd_prodToEucTwo] using hp
    rw [heq]
    exact eucTwoEquivProd.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  · intro x₀ hx₀
    have hfr_eq : frontier (planarEucSet Ω) = eucTwoToProd ⁻¹' frontier Ω :=
      (eucTwoEquivProd.toHomeomorph.preimage_frontier Ω).symm
    rw [hfr_eq] at hx₀
    obtain ⟨V, φ, hV, hx₀V, _hφ_an, hφ_cd, hφ0, hgrad, hchart⟩ := hcharts (eucTwoToProd x₀) hx₀
    refine ⟨eucTwoToProd ⁻¹' V, φ ∘ eucTwoToProd, hV.preimage eucTwoEquivProd.continuous, hx₀V,
      hφ_cd.comp eucTwoEquivProd.contDiff, hφ0, ?_, ?_⟩
    · intro hg0
      let φC : ℂ → ℝ := φ ∘ Complex.equivRealProdCLM
      have hcomp : φ ∘ eucTwoToProd = φC ∘ eucTwoEquivComplex := by
        ext y
        dsimp [φC]
        rw [equivRealProdCLM_eucTwoEquivComplex]
      have hgradC : gradient φC (eucTwoEquivComplex x₀) = 0 := by
        have hlin : HasGradientAt (φ ∘ eucTwoToProd) (eucTwoEquivComplex.symm
            (gradient φC (eucTwoEquivComplex x₀))) x₀ := by
          have h1 := ((hφ_cd.comp Complex.equivRealProdCLM.contDiff).differentiable
            (by decide) (eucTwoEquivComplex x₀)).hasGradientAt
          refine hasGradientAt_iff_hasFDerivAt.mpr ?_
          have hf := (hasGradientAt_iff_hasFDerivAt.mp h1).comp x₀
            eucTwoEquivComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
          rw [hcomp]
          refine hf.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
            InnerProductSpace.toDual_apply_apply]
          rw [← eucTwoEquivComplex.inner_map_map, eucTwoEquivComplex.apply_symm_apply]
        rw [hlin.gradient] at hg0
        exact eucTwoEquivComplex.symm.injective (by simpa using hg0)
      rw [gradient_comp_complex_eq hφ_cd] at hgradC
      have hre := congrArg Complex.re hgradC
      have him := congrArg Complex.im hgradC
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.zero_re,
        Complex.add_im, Complex.mul_im, mul_one, zero_add, Complex.zero_im] at hre him
      have hx_re : (eucTwoEquivComplex x₀).re = (eucTwoToProd x₀).1 := by
        simp [eucTwoEquivComplex_apply, eucTwoToProd_def]
      have hx_im : (eucTwoEquivComplex x₀).im = (eucTwoToProd x₀).2 := by
        simp [eucTwoEquivComplex_apply, eucTwoToProd_def]
      rw [hx_re, hx_im] at hre him
      rcases hgrad with hx_ne | hy_ne
      · exact hx_ne hre
      · exact hy_ne him
    · ext x
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply]
      constructor
      · rintro ⟨hxV, hxΩ⟩
        have hm := (hchart ▸ ⟨hxV, hxΩ⟩ : eucTwoToProd x ∈ V ∩ {p | φ p < 0})
        exact ⟨hm.1, hm.2⟩
      · rintro ⟨hxV, hxφ⟩
        have hm := (hchart.symm ▸ ⟨hxV, hxφ⟩ : eucTwoToProd x ∈ V ∩ Ω)
        exact ⟨hm.1, hm.2⟩

private lemma analyticAt_inv_sqrt {c : ℝ} (hc : 0 < c) :
    AnalyticAt ℝ (fun t : ℝ ↦ (Real.sqrt t)⁻¹) c := by
  have hrpow : AnalyticAt ℝ (fun u : ℝ ↦ (1 + u) ^ (-(1 / 2 : ℝ))) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := -(1 / 2 : ℝ))).analyticAt
  have haff : AnalyticAt ℝ (fun t : ℝ ↦ (t - c) / c) c :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hc.ne'
  have h0 : (c - c) / c = 0 := by simp
  have hcomp : AnalyticAt ℝ
      (fun t : ℝ ↦ c ^ (-(1 / 2 : ℝ)) * (1 + (t - c) / c) ^ (-(1 / 2 : ℝ))) c :=
    analyticAt_const.mul (hrpow.comp_of_eq haff h0)
  refine hcomp.congr ?_
  filter_upwards [Ioi_mem_nhds hc] with t ht
  have htc : 0 < t / c := div_pos ht hc
  have h1eq : 1 + (t - c) / c = t / c := by field_simp [hc.ne']; ring
  rw [h1eq, Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt ht),
    ← Real.mul_rpow (le_of_lt hc) (le_of_lt htc)]
  congr 1
  field_simp [hc.ne']

/-! ### 4. Curvature and Jacobian Matrix Identities for Unit-Speed Boundary Curves -/

private lemma planarCollar_hasFDerivAt (X Y : ℝ → ℝ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (ρ θ : ℝ) :
    HasFDerivAt (boundaryCollarMap2D X Y)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦
            (-deriv Y θ * v.1 + (deriv X θ - ρ * iteratedDeriv 2 Y θ) * v.2,
             deriv X θ * v.1 + (deriv Y θ + ρ * iteratedDeriv 2 X θ) * v.2)
           map_add' := fun u v ↦ by ext <;> simp <;> ring
           map_smul' := fun c v ↦ by ext <;> simp [smul_eq_mul] <;> ring } :
          (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) (ρ, θ) := by
  have hX1 : HasDerivAt X (deriv X θ) θ := (hX.differentiable (by decide) θ).hasDerivAt
  have hY1 : HasDerivAt Y (deriv Y θ) θ := (hY.differentiable (by decide) θ).hasDerivAt
  have hdX_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv X) := hX.deriv'
  have hdY_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv Y) := hY.deriv'
  have hX2 : HasDerivAt (deriv X) (iteratedDeriv 2 X θ) θ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact (hdX_cd.differentiable (by decide) θ).hasDerivAt
  have hY2 : HasDerivAt (deriv Y) (iteratedDeriv 2 Y θ) θ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact (hdY_cd.differentiable (by decide) θ).hasDerivAt
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ X p.2 - p.1 * deriv Y p.2)
      (((-deriv Y θ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((deriv X θ - ρ * iteratedDeriv 2 Y θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ, θ) := by
    have h1 := hX1.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
      (hY2.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (h1.sub h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul]; ring
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.2 + p.1 * deriv X p.2)
      ((deriv X θ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((deriv Y θ + ρ * iteratedDeriv 2 X θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ, θ) := by
    have h1 := hY1.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
      (hX2.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (h1.add h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul]; ring
  refine (hfst.prodMk hsnd).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [smul_eq_mul]

private lemma unitSpeed_second_deriv_orth (X Y : ℝ → ℝ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (θ : ℝ) :
    deriv X θ * iteratedDeriv 2 X θ + deriv Y θ * iteratedDeriv 2 Y θ = 0 := by
  have hdX_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv X) := hX.deriv'
  have hdY_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv Y) := hY.deriv'
  have hX2 : HasDerivAt (deriv X) (iteratedDeriv 2 X θ) θ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact (hdX_cd.differentiable (by decide) θ).hasDerivAt
  have hY2 : HasDerivAt (deriv Y) (iteratedDeriv 2 Y θ) θ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact (hdY_cd.differentiable (by decide) θ).hasDerivAt
  have h0 := ((hX2.pow 2).add (hY2.pow 2)).unique
    ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hunit))
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at h0
  linarith

private lemma det_linearMap_prod2 (a b c d : ℝ) :
    LinearMap.det
      ({ toFun := fun v : ℝ × ℝ ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
         map_add' := fun u v ↦ by ext <;> simp <;> ring
         map_smul' := fun r v ↦ by ext <;> simp [smul_eq_mul] <;> ring } :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      a * d - b * c := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e.symm
  have hB0 : B 0 = ((1 : ℝ), (0 : ℝ)) := by
    change (Pi.basisFun ℝ (Fin 2) 0 0, Pi.basisFun ℝ (Fin 2) 0 1) = (1, 0)
    simp
  have hB1 : B 1 = ((0 : ℝ), (1 : ℝ)) := by
    change (Pi.basisFun ℝ (Fin 2) 1 0, Pi.basisFun ℝ (Fin 2) 1 1) = (0, 1)
    simp
  have hrep0 : ∀ p : ℝ × ℝ, B.repr p 0 = p.1 := fun p ↦ by
    simp only [B, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Pi.basisFun_repr]
    rfl
  have hrep1 : ∀ p : ℝ × ℝ, B.repr p 1 = p.2 := fun p ↦ by
    simp only [B, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Pi.basisFun_repr]
    rfl
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hB0, hB1, hrep0, hrep1, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma det_fderiv_collar (X Y : ℝ → ℝ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (ρ θ : ℝ) :
    LinearMap.det (fderiv ℝ (boundaryCollarMap2D X Y) (ρ, θ)).toLinearMap =
      -collarJacobian X Y ρ θ := by
  have hfd := (planarCollar_hasFDerivAt X Y hX hY ρ θ).fderiv
  rw [hfd]
  erw [det_linearMap_prod2]
  have h1 := hunit θ
  simp only [collarJacobian, collarCurvature]
  linear_combination -h1

/-! ### 5. Main Existence Theorem for Real-Analytic Inward Boundary Collars -/

/-- **Existence of a real-analytic inward boundary collar chart.** Every real-analytic bounded
planar domain $\Omega \subset \mathbb{R}^2$ with connected boundary $\partial\Omega$ admits a
global real-analytic, $L$-periodic, unit-speed boundary curve $(X, Y)$ oriented so that
$(-Y', X')$ is the inward unit normal, a collar width $\rho_0 > 0$ on which $\psi(\rho, \theta)$
has Jacobian determinant $-(1 - \rho \kappa(\theta)) \in [-3/2, -1/2]$, is injective on
$[-\rho_0, \rho_0] \times [0, L)$, maps $(0, \rho_0] \times [0, L)$ into $\Omega$ and
$[-\rho_0, 0) \times [0, L)$ into $(\overline{\Omega})^c$, and a smooth cutoff
$\chi = \mathrm{collarCutoff}(\rho_0)$. -/
theorem exists_analyticCollarExtension2D {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω)
    (hfr : IsConnected (frontier Ω)) :
    ∃ L ρ₀ : ℝ, ∃ X Y χ : ℝ → ℝ, IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ := by
  classical
  let ΩC : Set ℂ := Complex.equivRealProdCLM.symm '' Ω
  let ΩE : Set (EuclideanSpace ℝ (Fin 2)) := planarEucSet Ω
  have hΩ_sm : _root_.TauCeti.PDE.IsSmoothBoundedDomain ΩE := by
    have hsm := analyticBoundedDomain2D_to_smoothComplex hΩ
    have heq : eucTwoEquivComplex.symm '' ΩC = ΩE := by
      ext x; constructor
      · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
        change eucTwoToProd (eucTwoEquivComplex.symm (Complex.equivRealProdCLM.symm p)) ∈ Ω
        rwa [complexEquivProd_eq_euc, eucTwoEquivComplex.symm_apply_apply,
          eucTwoToProd_prodToEucTwo]
      · intro hx
        refine ⟨eucTwoEquivComplex x, ⟨eucTwoToProd x, hx, ?_⟩,
          eucTwoEquivComplex.symm_apply_apply x⟩
        rw [complexEquivProd_eq_euc, prodToEucTwo_eucTwoToProd]
    rwa [← heq]
  obtain ⟨ρ_euc, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_grad⟩ :=
    _root_.TauCeti.PDE.exists_globalSmoothDefiningFunction (by norm_num : 2 ≤ 2) hΩ_sm
  let ρC : ℂ → ℝ := ρ_euc ∘ eucTwoEquivComplex.symm
  let ρP : ℝ × ℝ → ℝ := ρ_euc ∘ prodToEucTwo
  have hρC_cd : ContDiff ℝ (⊤ : ℕ∞) ρC :=
    hρ_cd.comp eucTwoEquivComplex.symm.toContinuousLinearMap.contDiff
  have hρP_cd : ContDiff ℝ (⊤ : ℕ∞) ρP :=
    hρ_cd.comp eucTwoEquivProd.symm.contDiff
  have hΩC_open : IsOpen ΩC :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap Ω hΩ.2.1
  have hΩC_bdd : Bornology.IsBounded ΩC :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ.2.2.1
  have hfrC_eq : frontier ΩC = Complex.equivRealProdCLM.symm '' frontier Ω :=
    (Complex.equivRealProdCLM.symm.toHomeomorph.image_frontier Ω).symm
  have _hclC_eq : closure ΩC = Complex.equivRealProdCLM.symm '' closure Ω :=
    (Complex.equivRealProdCLM.symm.toHomeomorph.image_closure Ω).symm
  have hΩC_mem_euc : ∀ z : ℂ, z ∈ ΩC ↔ eucTwoEquivComplex.symm z ∈ ΩE := fun z ↦ by
    change z ∈ Complex.equivRealProdCLM.symm '' Ω ↔
      eucTwoToProd (eucTwoEquivComplex.symm z) ∈ Ω
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [complexEquivProd_eq_euc, eucTwoEquivComplex.symm_apply_apply,
        eucTwoToProd_prodToEucTwo]
    · intro hz
      refine ⟨(z.re, z.im), hz, Complex.ext rfl rfl⟩
  have hfrC_mem_euc : ∀ z : ℂ, z ∈ frontier ΩC ↔ eucTwoEquivComplex.symm z ∈ frontier ΩE := by
    have himg : eucTwoEquivComplex.symm '' ΩC = ΩE := by
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hΩC_mem_euc z).mp hz
      · intro hx
        refine ⟨eucTwoEquivComplex x, ?_, eucTwoEquivComplex.symm_apply_apply x⟩
        exact (hΩC_mem_euc (eucTwoEquivComplex x)).mpr (by simpa using hx)
    have hfr_img : frontier ΩE = eucTwoEquivComplex.symm '' frontier ΩC := by
      rw [← himg]
      exact (eucTwoEquivComplex.symm.toHomeomorph.image_frontier ΩC).symm
    intro z
    rw [hfr_img]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hzw⟩ ↦
      eucTwoEquivComplex.symm.injective hzw ▸ hw⟩
  have hclC_mem_euc : ∀ z : ℂ, z ∈ (closure ΩC)ᶜ ↔ eucTwoEquivComplex.symm z ∈ (closure ΩE)ᶜ := by
    have himg : eucTwoEquivComplex.symm '' ΩC = ΩE := by
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hΩC_mem_euc z).mp hz
      · intro hx
        refine ⟨eucTwoEquivComplex x, ?_, eucTwoEquivComplex.symm_apply_apply x⟩
        exact (hΩC_mem_euc (eucTwoEquivComplex x)).mpr (by simpa using hx)
    have hcl_img : closure ΩE = eucTwoEquivComplex.symm '' closure ΩC := by
      rw [← himg]
      exact (eucTwoEquivComplex.symm.toHomeomorph.image_closure ΩC).symm
    intro z
    rw [hcl_img]
    simp [eucTwoEquivComplex.symm.injective.mem_set_image]
  have hρC_grad_norm : ∀ z ∈ frontier ΩC, ‖gradient ρC z‖ = 1 := fun z hz ↦ by
    have heq : gradient ρC z = eucTwoEquivComplex (gradient ρ_euc (eucTwoEquivComplex.symm z)) := by
      have hg := (hρ_cd.differentiable (by decide) (eucTwoEquivComplex.symm z)).hasGradientAt
      have h1 : HasGradientAt ρC
          (eucTwoEquivComplex (gradient ρ_euc (eucTwoEquivComplex.symm z))) z := by
        refine hasGradientAt_iff_hasFDerivAt.mpr ?_
        have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hg).comp z
          eucTwoEquivComplex.symm.toContinuousLinearMap.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext w
        simp [← eucTwoEquivComplex.symm.inner_map_map]
      exact h1.gradient
    rw [heq, eucTwoEquivComplex.norm_map]
    exact (hρ_grad _ ((hfrC_mem_euc z).mp hz)).1
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hΩC_bdd.closure
  let R : ℝ := max R₀ 1
  have _hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hcl_sub_R : closure ΩC ⊆ ball (0 : ℂ) R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨η, hη_cd, hη_rng, hη_one, -, hη_supp⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_contDiff_cutoff
      (isOpen_ball (x := (0 : ℂ)) (ε := R + 1)) (closedBall_subset_ball (by linarith))
  let M : Set ℂ := ball (0 : ℂ) (R + 2)
  have hM_open : IsOpen M := isOpen_ball
  have hM_bdd : Bornology.IsBounded M := isBounded_ball
  let f_lvl : ℂ → ℝ := fun z ↦ η z * Real.exp (ρC z)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_lvl := hη_cd.mul hρC_cd.exp
  have hf_bdry : Set.EqOn f_lvl 0 (frontier M) := fun z hz ↦ by
    have hz_dist : dist z 0 = R + 2 := by
      have hsub : frontier (ball (0 : ℂ) (R + 2)) = sphere (0 : ℂ) (R + 2) :=
        frontier_ball (0 : ℂ) (by positivity)
      have hz' : z ∈ sphere (0 : ℂ) (R + 2) := hsub ▸ hz
      simpa [mem_sphere_iff_norm, dist_eq_norm] using hz'
    have hz_not_ball : z ∉ ball (0 : ℂ) (R + 1) := fun h ↦ by
      rw [mem_ball] at h; linarith
    have hz_not_supp : z ∉ tsupport η := fun h ↦ hz_not_ball (hη_supp h)
    simp [f_lvl, image_eq_zero_of_notMem_tsupport hz_not_supp]
  have hlevel_eq : M ∩ f_lvl ⁻¹' {1} = frontier ΩC := by
    ext z
    constructor
    · rintro ⟨_, hfz⟩
      have hfz' : η z * Real.exp (ρC z) = 1 := hfz
      have hη_le : η z ≤ 1 := (hη_rng (mem_range_self z)).2
      have hη_nn : 0 ≤ η z := (hη_rng (mem_range_self z)).1
      by_contra hnotfr
      by_cases hzin : z ∈ ΩC
      · have hpos : 0 < ρC z := hρ_pos _ ((hΩC_mem_euc z).mp hzin)
        have hexp : 1 < Real.exp (ρC z) := Real.one_lt_exp_iff.mpr hpos
        have hclz : z ∈ closure ΩC := subset_closure hzin
        have hη1 : η z = 1 := by
          have hz_cb : z ∈ closedBall (0 : ℂ) R := ball_subset_closedBall (hcl_sub_R hclz)
          exact interior_subset (hη_one hz_cb)
        rw [hη1, one_mul] at hfz'
        linarith
      · have hzout : z ∈ (closure ΩC)ᶜ := fun hcl ↦ hnotfr ⟨hcl, by rwa [hΩC_open.interior_eq]⟩
        have hneg : ρC z < 0 := hρ_neg _ ((hclC_mem_euc z).mp hzout)
        have hexp : Real.exp (ρC z) < 1 := Real.exp_lt_one_iff.mpr hneg
        have hmul : η z * Real.exp (ρC z) < 1 :=
          (mul_le_of_le_one_left (Real.exp_pos _).le hη_le).trans_lt hexp
        linarith
    · intro hz
      have hclz : z ∈ closure ΩC := frontier_subset_closure hz
      have hz_R : z ∈ ball (0 : ℂ) R := hcl_sub_R hclz
      refine ⟨ball_subset_ball (by linarith) hz_R, ?_⟩
      have hη1 : η z = 1 := interior_subset (hη_one (ball_subset_closedBall hz_R))
      have hρ0 : ρC z = 0 := hρ_zero _ ((hfrC_mem_euc z).mp hz)
      simp [f_lvl, hη1, hρ0]
  have hf_ev_exp : ∀ z ∈ frontier ΩC, f_lvl =ᶠ[𝓝 z] fun w ↦ Real.exp (ρC w) := fun z hz ↦ by
    have hz_int : z ∈ interior (η ⁻¹' {1}) :=
      hη_one (ball_subset_closedBall (hcl_sub_R (frontier_subset_closure hz)))
    filter_upwards [isOpen_interior.mem_nhds hz_int] with w hw
    have hw1 : η w = 1 := interior_subset hw
    simp [f_lvl, hw1]
  have hgrad_lvl_eq : ∀ z ∈ frontier ΩC, gradient f_lvl z = gradient ρC z := fun z hz ↦ by
    have hρ0 : ρC z = 0 := hρ_zero _ ((hfrC_mem_euc z).mp hz)
    have hexp_grad : HasGradientAt (fun w ↦ Real.exp (ρC w))
        (Real.exp (ρC z) • gradient ρC z) z :=
      (Real.hasDerivAt_exp (ρC z)).comp_hasGradientAt
        ((hρC_cd.differentiable (by decide) z).hasGradientAt)
    rw [(hexp_grad.congr_of_eventuallyEq (hf_ev_exp z hz)).gradient, hρ0, Real.exp_zero,
      one_smul]
  have hreg : ∀ z ∈ M, f_lvl z = 1 → gradient f_lvl z ≠ 0 := fun z hzM hfz ↦ by
    have hzfr : z ∈ frontier ΩC := hlevel_eq ▸ ⟨hzM, hfz⟩
    rw [hgrad_lvl_eq z hzfr]
    intro h0
    have hn := hρC_grad_norm z hzfr
    rw [h0, norm_zero] at hn
    norm_num at hn
  obtain ⟨nc, T_raw, γ_raw, hT_pos, hγ_reg, hγ_ham, hdisj, hunion⟩ :=
    Geometry.exists_regularLevelSet_decomp hM_open hM_bdd hf_cd.continuous.continuousOn
      (hf_cd.contDiffOn.of_le (by simp)) hf_bdry one_ne_zero hreg
  have hnc_eq : nc = 1 := by
    have hcard := (Geometry.numCurves_eq_natCard_connectedComponents hT_pos
      (fun i ↦ (hγ_reg i).1.continuous) hdisj (hunion.trans hlevel_eq)).2
    have hfrC_conn : IsConnected (frontier ΩC) := by
      rw [hfrC_eq]
      exact hfr.image _ Complex.equivRealProdCLM.symm.continuous.continuousOn
    have : ConnectedSpace ↥(frontier ΩC) := Subtype.connectedSpace hfrC_conn
    have hss : Subsingleton (ConnectedComponents ↥(frontier ΩC)) := inferInstance
    obtain ⟨z₀, hz₀⟩ := hfrC_conn.nonempty
    let c₀ : ConnectedComponents ↥(frontier ΩC) := ConnectedComponents.mk ⟨z₀, hz₀⟩
    have : Unique (ConnectedComponents ↥(frontier ΩC)) :=
      { default := c₀, uniq := fun x ↦ @Subsingleton.elim _ hss x c₀ }
    have hcard1 : Nat.card (ConnectedComponents ↥(frontier ΩC)) = 1 := Nat.card_unique
    exact hcard.trans hcard1
  subst hnc_eq
  let i₀ : Fin 1 := 0
  let L : ℝ := T_raw i₀
  have hL_pos : 0 < L := hT_pos i₀
  let γ : ℝ → ℂ := fun θ ↦ γ_raw i₀ (-θ)
  let X : ℝ → ℝ := fun θ ↦ (γ θ).re
  let Y : ℝ → ℝ := fun θ ↦ (γ θ).im
  have hγ_per : Function.Periodic γ L := fun θ ↦ by
    dsimp [γ, L]
    rw [neg_add]
    have hper := (hγ_reg i₀).2.1.sub_eq (-θ)
    simpa [sub_eq_add_neg, add_comm (-θ) (-T_raw i₀)] using hper
  have hX_per : Function.Periodic X L := fun θ ↦ congrArg Complex.re (hγ_per θ)
  have hY_per : Function.Periodic Y L := fun θ ↦ congrArg Complex.im (hγ_per θ)
  have hγ_fr : ∀ θ, γ θ ∈ frontier ΩC := fun θ ↦ by
    rw [← hlevel_eq]
    exact ⟨(hγ_ham i₀ (-θ)).1, (hγ_ham i₀ (-θ)).2.1⟩
  have hγ_hasDeriv : ∀ θ, HasDerivAt γ (-Complex.I * gradient ρC (γ θ)) θ := fun θ ↦ by
    have hd := ((hγ_ham i₀ (-θ)).2.2).scomp θ (hasDerivAt_neg θ)
    rw [neg_one_smul, Geometry.hamField_apply, hgrad_lvl_eq (γ θ) (hγ_fr θ)] at hd
    exact hd.congr_deriv (by ring)
  have hγ_inj : InjOn γ (Ico 0 L) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    by_cases h1 : θ₁ = 0
    · by_cases h2 : θ₂ = 0
      · exact h1.trans h2.symm
      · have hL2 : L - θ₂ ∈ Ico 0 L := ⟨by linarith [h₂.2], by
          have : 0 < θ₂ := lt_of_le_of_ne h₂.1 (Ne.symm h2)
          linarith⟩
        have h0eq : γ_raw i₀ 0 = γ_raw i₀ (L - θ₂) := by
          have := heq
          dsimp [γ] at this
          rw [h1, neg_zero] at this
          rw [this]
          have hper := ((hγ_reg i₀).2.1 (-θ₂)).symm
          change γ_raw i₀ (-θ₂) = γ_raw i₀ (-θ₂ + L) at hper
          rw [sub_eq_add_neg, add_comm L (-θ₂)]
          exact hper
        have h0L := (hγ_reg i₀).2.2 ⟨le_rfl, hL_pos⟩ hL2 h0eq
        exfalso; linarith [h₂.2]
    · by_cases h2 : θ₂ = 0
      · have hL1 : L - θ₁ ∈ Ico 0 L := ⟨by linarith [h₁.2], by
          have : 0 < θ₁ := lt_of_le_of_ne h₁.1 (Ne.symm h1)
          linarith⟩
        have h0eq : γ_raw i₀ (L - θ₁) = γ_raw i₀ 0 := by
          have := heq
          dsimp [γ] at this
          rw [h2, neg_zero] at this
          rw [← this]
          have hper := (hγ_reg i₀).2.1 (-θ₁)
          change γ_raw i₀ (-θ₁ + L) = γ_raw i₀ (-θ₁) at hper
          rw [sub_eq_add_neg, add_comm L (-θ₁)]
          exact hper
        have hL0 := (hγ_reg i₀).2.2 hL1 ⟨le_rfl, hL_pos⟩ h0eq
        exfalso; linarith [h₁.2]
      · have hL1 : L - θ₁ ∈ Ico 0 L := ⟨by linarith [h₁.2], by
          have : 0 < θ₁ := lt_of_le_of_ne h₁.1 (Ne.symm h1)
          linarith⟩
        have hL2 : L - θ₂ ∈ Ico 0 L := ⟨by linarith [h₂.2], by
          have : 0 < θ₂ := lt_of_le_of_ne h₂.1 (Ne.symm h2)
          linarith⟩
        have hpeq : γ_raw i₀ (L - θ₁) = γ_raw i₀ (L - θ₂) := by
          have hper1 := (hγ_reg i₀).2.1 (-θ₁)
          have hper2 := (hγ_reg i₀).2.1 (-θ₂)
          change γ_raw i₀ (-θ₁ + L) = γ_raw i₀ (-θ₁) at hper1
          change γ_raw i₀ (-θ₂ + L) = γ_raw i₀ (-θ₂) at hper2
          rw [show -θ₁ + L = L - θ₁ by ring] at hper1
          rw [show -θ₂ + L = L - θ₂ by ring] at hper2
          rw [hper1, hper2]
          exact heq
        have hsub := (hγ_reg i₀).2.2 hL1 hL2 hpeq
        linarith
  have hγ_img : γ '' Ico 0 L = frontier ΩC := by
    have hun : γ_raw i₀ '' Icc 0 L = frontier ΩC := by
      have hi := hunion.trans hlevel_eq
      rw [← hi]
      ext z; dsimp [L, i₀]; simp [Fin.exists_fin_succ]
    rw [← hun]
    ext z; constructor
    · rintro ⟨θ, hθ, rfl⟩
      by_cases h0 : θ = 0
      · exact ⟨0, ⟨le_rfl, hL_pos.le⟩, by simp [γ, h0]⟩
      · refine ⟨L - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
        have hper := (hγ_reg i₀).2.1 (-θ)
        change γ_raw i₀ (-θ + L) = γ_raw i₀ (-θ) at hper
        rwa [show -θ + L = L - θ by ring] at hper
    · rintro ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · exact ⟨0, ⟨le_rfl, hL_pos⟩, by simp [γ, ht0]⟩
      · by_cases htL : t = L
        · refine ⟨0, ⟨le_rfl, hL_pos⟩, ?_⟩
          have hper0 := (hγ_reg i₀).2.1 0
          change γ_raw i₀ (0 + L) = γ_raw i₀ 0 at hper0
          rw [zero_add] at hper0
          simpa [γ, htL] using hper0.symm
        · refine ⟨L - t, ⟨by linarith [ht.2], by
            have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            linarith⟩, ?_⟩
          dsimp [γ]
          have hper := (hγ_reg i₀).2.1 (-(L - t))
          change γ_raw i₀ (-(L - t) + L) = γ_raw i₀ (-(L - t)) at hper
          rw [show -(L - t) + L = t by ring] at hper
          exact hper.symm
  -- Real-analyticity of `γ` via autonomous Cauchy ODE theorem.
  have hγ_an : AnalyticOnNhd ℝ γ univ := by
    intro θ₀ _
    have hz₀_fr : γ θ₀ ∈ frontier ΩC := hγ_fr θ₀
    have hp₀_fr : Complex.equivRealProdCLM (γ θ₀) ∈ frontier Ω := by
      rw [hfrC_eq] at hz₀_fr
      obtain ⟨p, hp, hpz⟩ := hz₀_fr
      rw [← hpz, Complex.equivRealProdCLM.apply_symm_apply]
      exact hp
    obtain ⟨V, φ, hV, hp₀V, hφ_an, hφ_cd, _hφ0, hgrad_ne, hchart⟩ := hΩ.2.2.2 _ hp₀_fr
    let VC : Set ℂ := Complex.equivRealProdCLM ⁻¹' V
    let φC : ℂ → ℝ := φ ∘ Complex.equivRealProdCLM
    have hVC_open : IsOpen VC := hV.preimage Complex.equivRealProdCLM.continuous
    have hz₀_VC : γ θ₀ ∈ VC := hp₀V
    have hφC_an : AnalyticOnNhd ℝ φC VC := fun z hz ↦
      (hφ_an _ hz).comp (Complex.equivRealProdCLM.analyticAt z)
    have hgrad_an : AnalyticOnNhd ℝ (gradient φC) VC := fun z hz ↦ by
      have hfd := (hφC_an z hz).fderiv
      exact (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearMap.analyticAt _ |>.comp hfd
    have hnormSq_pos : 0 < (gradient φC (γ θ₀)).re ^ 2 + (gradient φC (γ θ₀)).im ^ 2 := by
      have hg_eq := gradient_comp_complex_eq hφ_cd (γ θ₀)
      have hne0 : gradient φC (γ θ₀) ≠ 0 := by
        intro h0
        rw [h0] at hg_eq
        have hre := congrArg Complex.re hg_eq
        have him := congrArg Complex.im hg_eq
        simp at hre him
        rcases hgrad_ne with h1 | h2
        · exact h1 hre.symm
        · exact h2 him.symm
      have hns : (gradient φC (γ θ₀)).re ^ 2 + (gradient φC (γ θ₀)).im ^ 2 =
          Complex.normSq (gradient φC (γ θ₀)) := by
        rw [Complex.normSq_apply]; ring
      rw [hns]
      exact Complex.normSq_pos.mpr hne0
    let P : ℂ → ℂ := fun z ↦ Complex.I *
      ((Real.sqrt ((gradient φC z).re ^ 2 + (gradient φC z).im ^ 2))⁻¹ • gradient φC z)
    have hP_an : AnalyticAt ℝ P (γ θ₀) := by
      have hsq_an : AnalyticAt ℝ (fun z ↦ (gradient φC z).re ^ 2 + (gradient φC z).im ^ 2)
          (γ θ₀) := by
        have hg := hgrad_an (γ θ₀) hz₀_VC
        exact ((Complex.reCLM.analyticAt _ |>.comp hg).pow 2).add
          ((Complex.imCLM.analyticAt _ |>.comp hg).pow 2)
      have hinv : AnalyticAt ℝ
          (fun z ↦ (Real.sqrt ((gradient φC z).re ^ 2 + (gradient φC z).im ^ 2))⁻¹) (γ θ₀) :=
        AnalyticAt.comp (g := fun t : ℝ ↦ (Real.sqrt t)⁻¹)
          (f := fun z ↦ (gradient φC z).re ^ 2 + (gradient φC z).im ^ 2)
          (analyticAt_inv_sqrt hnormSq_pos) hsq_an
      exact analyticAt_const.mul (hinv.smul (hgrad_an (γ θ₀) hz₀_VC))
    have hW_open : IsOpen (VC ∩ {z | gradient φC z ≠ 0}) :=
      hVC_open.inter (isOpen_compl_iff.mpr <| isClosed_eq
        ((hφ_cd.comp Complex.equivRealProdCLM.contDiff).gradient_right
          (m := 0) (by simp)).continuous continuous_const)
    have hz₀_W : γ θ₀ ∈ VC ∩ {z | gradient φC z ≠ 0} := by
      refine ⟨hz₀_VC, fun h0 ↦ ?_⟩
      rw [h0] at hnormSq_pos; simp at hnormSq_pos
    have hγ_ode : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt γ (P (γ θ)) θ := by
      have hcontγ : ContinuousAt γ θ₀ := (hγ_hasDeriv θ₀).continuousAt
      filter_upwards [hcontγ.eventually (hW_open.mem_nhds hz₀_W)] with θ hθW
      have hz_fr : γ θ ∈ frontier ΩC := hγ_fr θ
      have hx_fr : eucTwoEquivComplex.symm (γ θ) ∈ frontier ΩE := (hfrC_mem_euc _).mp hz_fr
      let VE : Set (EuclideanSpace ℝ (Fin 2)) := eucTwoToProd ⁻¹' V
      let φE : EuclideanSpace ℝ (Fin 2) → ℝ := φ ∘ eucTwoToProd
      have hx_VE : eucTwoEquivComplex.symm (γ θ) ∈ VE := by
        change eucTwoToProd (eucTwoEquivComplex.symm (γ θ)) ∈ V
        have h1 : Complex.equivRealProdCLM (γ θ) ∈ V := hθW.1
        rw [← equivRealProdCLM_eucTwoEquivComplex (eucTwoEquivComplex.symm (γ θ)),
          eucTwoEquivComplex.apply_symm_apply]
        exact h1
      have hVE_open : IsOpen VE := hV.preimage eucTwoEquivProd.continuous
      have hφE_cd : ContDiff ℝ (⊤ : ℕ∞) φE := hφ_cd.comp eucTwoEquivProd.contDiff
      have hchartE : VE ∩ ΩE = VE ∩ {x | φE x < 0} := by
        ext x
        change (eucTwoToProd x ∈ V ∧ eucTwoToProd x ∈ Ω) ↔
          (eucTwoToProd x ∈ V ∧ φ (eucTwoToProd x) < 0)
        constructor
        · rintro ⟨hv, ho⟩
          have hm : eucTwoToProd x ∈ V ∩ {p | φ p < 0} := hchart ▸ show eucTwoToProd x ∈ V ∩ Ω
            from ⟨hv, ho⟩
          exact ⟨hm.1, hm.2⟩
        · rintro ⟨hv, hp⟩
          have hm : eucTwoToProd x ∈ V ∩ Ω := hchart.symm ▸
            show eucTwoToProd x ∈ V ∩ {p | φ p < 0} from ⟨hv, hp⟩
          exact ⟨hm.1, hm.2⟩
      have hgradE_eq : gradient φE (eucTwoEquivComplex.symm (γ θ)) =
          eucTwoEquivComplex.symm (gradient φC (γ θ)) := by
        have hcomp : φE = φC ∘ eucTwoEquivComplex := by
          ext x
          dsimp [φE, φC]
          rw [equivRealProdCLM_eucTwoEquivComplex]
        have hg := ((hφ_cd.comp Complex.equivRealProdCLM.contDiff).differentiable
          (by decide) (γ θ)).hasGradientAt
        have h1 : HasGradientAt φE (eucTwoEquivComplex.symm (gradient φC (γ θ)))
            (eucTwoEquivComplex.symm (γ θ)) := by
          refine hasGradientAt_iff_hasFDerivAt.mpr ?_
          rw [hcomp]
          rw [← eucTwoEquivComplex.apply_symm_apply (γ θ)] at hg
          have hc := (hasGradientAt_iff_hasFDerivAt.mp hg).comp (eucTwoEquivComplex.symm (γ θ))
            eucTwoEquivComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
          refine hc.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
            InnerProductSpace.toDual_apply_apply, eucTwoEquivComplex.apply_symm_apply]
          rw [← eucTwoEquivComplex.inner_map_map, eucTwoEquivComplex.apply_symm_apply]
        exact h1.gradient
      have hgradE_ne : gradient φE (eucTwoEquivComplex.symm (γ θ)) ≠ 0 := by
        rw [hgradE_eq]
        exact fun h0 ↦ hθW.2 (eucTwoEquivComplex.symm.injective (by simpa using h0))
      have hinw1 : _root_.TauCeti.PDE.HasInwardUnitNormalAt ΩE
          (gradient ρ_euc (eucTwoEquivComplex.symm (γ θ))) (eucTwoEquivComplex.symm (γ θ)) :=
        ((hρ_grad _ hx_fr).2 _).mpr rfl
      have hinw2 := (_root_.TauCeti.PDE.hasInwardUnitNormalAt_iff_of_definingFunction
        (by norm_num : 2 ≤ 2) hΩ_sm.isOpen hVE_open hx_VE hx_fr hφE_cd hgradE_ne hchartE
        (gradient ρ_euc (eucTwoEquivComplex.symm (γ θ)))).mp hinw1
      have hρC_eq : gradient ρC (γ θ) =
          -(‖gradient φC (γ θ)‖⁻¹ • gradient φC (γ θ)) := by
        have h1 : gradient ρC (γ θ) =
            eucTwoEquivComplex (gradient ρ_euc (eucTwoEquivComplex.symm (γ θ))) := by
          have hg :=
            (hρ_cd.differentiable (by decide) (eucTwoEquivComplex.symm (γ θ))).hasGradientAt
          have h1' : HasGradientAt ρC
              (eucTwoEquivComplex (gradient ρ_euc (eucTwoEquivComplex.symm (γ θ)))) (γ θ) := by
            refine hasGradientAt_iff_hasFDerivAt.mpr ?_
            have hc := (hasGradientAt_iff_hasFDerivAt.mp hg).comp (γ θ)
              eucTwoEquivComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
            refine hc.congr_fderiv ?_
            ext w
            simp only [ContinuousLinearMap.comp_apply,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
              InnerProductSpace.toDual_apply_apply]
            rw [← eucTwoEquivComplex.symm.inner_map_map, eucTwoEquivComplex.symm_apply_apply]
          exact h1'.gradient
        rw [h1, hinw2, hgradE_eq, map_neg, map_smul, eucTwoEquivComplex.symm.norm_map,
          eucTwoEquivComplex.apply_symm_apply]
      have hP_eq : -Complex.I * gradient ρC (γ θ) = P (γ θ) := by
        rw [hρC_eq]
        have hsq : Real.sqrt ((gradient φC (γ θ)).re ^ 2 + (gradient φC (γ θ)).im ^ 2) =
            ‖gradient φC (γ θ)‖ := by
          have hns : (gradient φC (γ θ)).re ^ 2 + (gradient φC (γ θ)).im ^ 2 =
              Complex.normSq (gradient φC (γ θ)) := by
            rw [Complex.normSq_apply]; ring
          rw [hns, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
        simp only [P, hsq, Complex.real_smul]
        ring
      simpa [hP_eq] using hγ_hasDeriv θ
    obtain ⟨δ, hδ, Z, hZ0, hZ_an, hZ_ode⟩ :=
      ODE.exists_analyticAt_autonomous_ode_cauchy (t₀ := θ₀) hP_an
    have hZ_ode_ev : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt Z (P (Z θ)) θ :=
      Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hZ_ode
    have hev := ODE.eventuallyEq_of_hasDerivAt_autonomous_ode hZ0.symm hP_an hγ_ode hZ_ode_ev
    exact (hZ_an θ₀ ⟨by linarith, by linarith⟩).congr hev.symm
  have hX_an : AnalyticOnNhd ℝ X univ := fun θ _ ↦
    (Complex.reCLM.analyticAt _).comp (hγ_an θ (mem_univ θ))
  have hY_an : AnalyticOnNhd ℝ Y univ := fun θ _ ↦
    (Complex.imCLM.analyticAt _).comp (hγ_an θ (mem_univ θ))
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X := AnalyticOnNhd.contDiff hX_an
  have hY_cd : ContDiff ℝ (⊤ : ℕ∞) Y := AnalyticOnNhd.contDiff hY_an
  have hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1 := fun θ ↦ by
    have hdγ := hγ_hasDeriv θ
    have hdx : deriv X θ = (deriv γ θ).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hdγ).deriv.trans
        (congrArg Complex.re hdγ.deriv.symm)
    have hdy : deriv Y θ = (deriv γ θ).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hdγ).deriv.trans
        (congrArg Complex.im hdγ.deriv.symm)
    have hns : (deriv γ θ).re ^ 2 + (deriv γ θ).im ^ 2 = Complex.normSq (deriv γ θ) := by
      rw [Complex.normSq_apply]; ring
    rw [hdx, hdy, hns, ← Complex.sq_norm, hdγ.deriv, norm_mul, norm_neg,
      Complex.norm_I, one_mul, hρC_grad_norm (γ θ) (hγ_fr θ), one_pow]
  -- Curvature bound and Jacobian lower/upper bounds on `[-ρ₁, ρ₁]`.
  let κ : ℝ → ℝ := collarCurvature X Y
  have hκ_cont : Continuous κ := by
    have hdX : ContDiff ℝ (⊤ : ℕ∞) (deriv X) := hX_cd.deriv'
    have hdY : ContDiff ℝ (⊤ : ℕ∞) (deriv Y) := hY_cd.deriv'
    have hd2X : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 X) := by
      have heq : iteratedDeriv 2 X = deriv (deriv X) := funext fun θ ↦ by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
      rw [heq]; exact hdX.deriv'
    have hd2Y : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 Y) := by
      have heq : iteratedDeriv 2 Y = deriv (deriv Y) := funext fun θ ↦ by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
      rw [heq]; exact hdY.deriv'
    exact (hdX.continuous.mul hd2Y.continuous).sub (hdY.continuous.mul hd2X.continuous)
  have periodic_deriv : ∀ {f : ℝ → ℝ}, Function.Periodic f L → Function.Periodic (deriv f) L :=
    fun {f} hf t ↦ by
      have heq : (fun s ↦ f (s + L)) = f := funext hf
      calc deriv f (t + L)
          = deriv (fun s ↦ f (s + L)) t := (deriv_comp_add_const f L t).symm
        _ = deriv f t := by rw [heq]
  have hκ_per : Function.Periodic κ L := fun θ ↦ by
    have hdX_per : Function.Periodic (deriv X) L := periodic_deriv hX_per
    have hdY_per : Function.Periodic (deriv Y) L := periodic_deriv hY_per
    have hd2X_per : Function.Periodic (iteratedDeriv 2 X) L := fun t ↦ by
      simp only [iteratedDeriv_succ']
      exact periodic_deriv hdX_per t
    have hd2Y_per : Function.Periodic (iteratedDeriv 2 Y) L := fun t ↦ by
      simp only [iteratedDeriv_succ']
      exact periodic_deriv hdY_per t
    simp [κ, collarCurvature_def, hdX_per θ, hdY_per θ, hd2X_per θ, hd2Y_per θ]
  obtain ⟨Kκ₀, hKκ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ_cont.continuousOn
  let Kκ : ℝ := max Kκ₀ 1
  have hKκ_pos : 0 < Kκ := lt_of_lt_of_le zero_lt_one (le_max_right Kκ₀ 1)
  have hκ_bd : ∀ θ : ℝ, |κ θ| ≤ Kκ := fun θ ↦ by
    let θ' : ℝ := θ - (⌊θ / L⌋ : ℝ) * L
    have hθ'_mem : θ' ∈ Icc 0 L := by
      have h1 := Int.floor_le (θ / L)
      have h2 := Int.lt_floor_add_one (θ / L)
      rw [le_div_iff₀ hL_pos] at h1; rw [div_lt_iff₀ hL_pos] at h2
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
    have hκ_eq : κ θ = κ θ' := by
      have := hκ_per.int_mul (-⌊θ / L⌋) θ
      simpa [θ', sub_eq_add_neg, neg_mul] using this.symm
    rw [hκ_eq]
    exact (by simpa [Real.norm_eq_abs] using hKκ₀ θ' hθ'_mem : |κ θ'| ≤ Kκ₀).trans (le_max_left _ _)
  let ρ₁ : ℝ := 1 / (2 * Kκ)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  -- Normal derivative of `ρP ∘ ψ` equals `1` at `ρ = 0`, hence `≥ 1 / 2` on `[-ρ₂, ρ₂]`.
  let ψ : ℝ × ℝ → ℝ × ℝ := boundaryCollarMap2D X Y
  have hψ_per : ∀ ρ θ : ℝ, ψ (ρ, θ + L) = ψ (ρ, θ) := fun ρ θ ↦ by
    have hdX_per : Function.Periodic (deriv X) L := periodic_deriv hX_per
    have hdY_per : Function.Periodic (deriv Y) L := periodic_deriv hY_per
    simp [ψ, boundaryCollarMap2D_def, hX_per θ, hY_per θ, hdX_per θ, hdY_per θ]
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hdX_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv X) := hX_cd.deriv'
    have hdY_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv Y) := hY_cd.deriv'
    exact (hX_cd.comp contDiff_snd |>.sub (contDiff_fst.mul (hdY_cd.comp contDiff_snd))).prodMk
      (hY_cd.comp contDiff_snd |>.add (contDiff_fst.mul (hdX_cd.comp contDiff_snd)))
  let g_nor : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (ρP ∘ ψ) q (1, 0)
  have hg_cont : Continuous g_nor := by
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (ρP ∘ ψ) := hρP_cd.comp hψ_cd
    exact ((hcomp.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hg_at0 : ∀ θ : ℝ, g_nor (0, θ) = 1 := fun θ ↦ by
    have hcomp_deriv : HasDerivAt (fun r ↦ ρP (ψ (r, θ))) (g_nor (0, θ)) 0 := by
      have hf := ((hρP_cd.comp hψ_cd).differentiable (by decide) ((0 : ℝ), θ)).hasFDerivAt
      have hl : HasDerivAt (fun r : ℝ ↦ (r, θ)) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)
      exact hf.comp_hasDerivAt 0 hl
    have hψ_r : HasDerivAt (fun r ↦ ψ (r, θ)) (-deriv Y θ, deriv X θ) 0 := by
      have h1 : HasDerivAt (fun r ↦ X θ - r * deriv Y θ) (-deriv Y θ) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (X θ)).fun_sub
          ((hasDerivAt_id (0 : ℝ)).mul_const (deriv Y θ))
      have h2 : HasDerivAt (fun r ↦ Y θ + r * deriv X θ) (deriv X θ) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (Y θ)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (deriv X θ))
      exact h1.prodMk h2
    have hρP_at := (hρP_cd.differentiable (by decide) (ψ (0, θ))).hasFDerivAt
    have hψ0 : ψ (0, θ) = (X θ, Y θ) := by simp [ψ, boundaryCollarMap2D_def]
    have h2 : HasDerivAt (fun r ↦ ρP (ψ (r, θ)))
        (fderiv ℝ ρP (X θ, Y θ) (-deriv Y θ, deriv X θ)) 0 := by
      have h2' := hρP_at.comp_hasDerivAt 0 hψ_r
      rwa [hψ0] at h2'
    rw [hcomp_deriv.unique h2]
    have hρP_eq : ρP = ρC ∘ Complex.equivRealProdCLM.symm := funext fun p ↦ by
      simp [ρP, ρC, complexEquivProd_eq_euc, eucTwoEquivComplex.symm_apply_apply]
    have hfd_eq : fderiv ℝ ρP (X θ, Y θ) (-deriv Y θ, deriv X θ) =
        fderiv ℝ ρC (γ θ) (Complex.I * deriv γ θ) := by
      have hcl : HasFDerivAt ρP
          ((fderiv ℝ ρC (γ θ)).comp Complex.equivRealProdCLM.symm.toContinuousLinearMap)
          (X θ, Y θ) := by
        rw [hρP_eq]
        exact ((hρC_cd.differentiable (by decide) (γ θ)).hasFDerivAt).comp (X θ, Y θ)
          Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt
      rw [hcl.fderiv, ContinuousLinearMap.comp_apply]
      congr 1
      have hdx : deriv X θ = (deriv γ θ).re :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hγ_hasDeriv θ)).deriv.trans
          (congrArg Complex.re (hγ_hasDeriv θ).deriv.symm)
      have hdy : deriv Y θ = (deriv γ θ).im :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hγ_hasDeriv θ)).deriv.trans
          (congrArg Complex.im (hγ_hasDeriv θ).deriv.symm)
      apply Complex.ext <;> simp [hdx, hdy]
    rw [hfd_eq, (hγ_hasDeriv θ).deriv]
    have hmul : Complex.I * (-Complex.I * gradient ρC (γ θ)) = gradient ρC (γ θ) := by
      calc Complex.I * (-Complex.I * gradient ρC (γ θ))
          = -(Complex.I * Complex.I) * gradient ρC (γ θ) := by ring
        _ = gradient ρC (γ θ) := by rw [Complex.I_mul_I]; ring
    have hgrad_inner : fderiv ℝ ρC (γ θ) (gradient ρC (γ θ)) =
        ⟪gradient ρC (γ θ), gradient ρC (γ θ)⟫_ℝ :=
      ((hρC_cd.differentiable (by decide) (γ θ)).hasGradientAt).fderiv_apply
    rw [hmul, hgrad_inner, real_inner_self_eq_norm_sq, hρC_grad_norm (γ θ) (hγ_fr θ), one_pow]
  -- Obtain `ρ₂ ∈ (0, ρ₁]` where `1 / 2 ≤ g_nor (ρ, θ)` for all `|ρ| ≤ ρ₂` and all `θ`.
  have hex_nor : ∀ θ ∈ Icc 0 L, ∃ δ > 0, ∀ q ∈ ball ((0 : ℝ), θ) δ, 1 / 2 ≤ g_nor q := fun θ _ ↦ by
    have hmem : {q : ℝ × ℝ | (1 / 2 : ℝ) < g_nor q} ∈ 𝓝 ((0 : ℝ), θ) :=
      (isOpen_lt continuous_const hg_cont).mem_nhds
        (show (1 / 2 : ℝ) < g_nor (0, θ) by rw [hg_at0 θ]; norm_num)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨δ, hδ, fun q hq ↦ le_of_lt (hsub hq)⟩
  choose δn hδn_pos hδn_bd using fun θ : Icc 0 L ↦ hex_nor θ.1 θ.2
  obtain ⟨t_cov, ht_cov⟩ := (isCompact_Icc (a := 0) (b := L)).elim_finite_subcover
    (fun θ : Icc 0 L ↦ ball θ.1 (δn θ / 2)) (fun _ ↦ isOpen_ball)
    fun θ hθ ↦ mem_iUnion.mpr ⟨⟨θ, hθ⟩, mem_ball_self (half_pos (hδn_pos ⟨θ, hθ⟩))⟩
  let δn_min : ℝ := t_cov.sup' (by
      obtain ⟨θ₀, hθ₀⟩ := nonempty_Icc.mpr hL_pos.le
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov hθ₀)
      exact ⟨i, hi⟩)
    (fun i ↦ (δn i)⁻¹)
  let ρ₂ : ℝ := min ρ₁ ((4 * max δn_min 1)⁻¹)
  have hρ₂_pos : 0 < ρ₂ := by positivity
  have hg_per : ∀ ρ θ : ℝ, g_nor (ρ, θ + L) = g_nor (ρ, θ) := fun ρ θ ↦ by
    have hcomp_eq : (fun q : ℝ × ℝ ↦ (ρP ∘ ψ) (q.1, q.2 + L)) = (ρP ∘ ψ) := by
      ext q; simp [hψ_per q.1 q.2]
    have hf1 := ((hρP_cd.comp hψ_cd).differentiable (by decide) (ρ, θ + L)).hasFDerivAt
    have hshift : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, q.2 + L))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (ρ, θ) := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ρ, θ))
      have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (ρ, θ))).add_const L
      refine (hfst.prodMk hsnd).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      ext <;> simp
    have hf2 := hf1.comp (ρ, θ) hshift
    have hf3 : HasFDerivAt (ρP ∘ ψ) (fderiv ℝ (ρP ∘ ψ) (ρ, θ + L)) (ρ, θ) :=
      hf2.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ (congrFun hcomp_eq q).symm)
    change fderiv ℝ (ρP ∘ ψ) (ρ, θ + L) (1, 0) = fderiv ℝ (ρP ∘ ψ) (ρ, θ) (1, 0)
    rw [hf3.fderiv]
  have hgnor_ge : ∀ ρ ∈ Icc (-ρ₂) ρ₂, ∀ θ : ℝ, 1 / 2 ≤ g_nor (ρ, θ) := by
    intro ρ hρ θ
    let θ' : ℝ := θ - (⌊θ / L⌋ : ℝ) * L
    have hθ'_mem : θ' ∈ Icc 0 L := by
      have h1 := Int.floor_le (θ / L)
      have h2 := Int.lt_floor_add_one (θ / L)
      rw [le_div_iff₀ hL_pos] at h1; rw [div_lt_iff₀ hL_pos] at h2
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
    have hg_eq : g_nor (ρ, θ) = g_nor (ρ, θ') := by
      have hp_int := (Function.Periodic.int_mul (f := fun t ↦ g_nor (ρ, t))
        (fun t ↦ hg_per ρ t) (-⌊θ / L⌋) θ)
      simpa [θ', sub_eq_add_neg, neg_mul] using hp_int.symm
    rw [hg_eq]
    obtain ⟨i, hi_mem, hi_ball⟩ := mem_iUnion₂.mp (ht_cov hθ'_mem)
    have hρ_abs : |ρ| < δn i / 2 := by
      have h1 : |ρ| ≤ ρ₂ := abs_le.mpr hρ
      have h2 : ρ₂ ≤ (4 * max δn_min 1)⁻¹ := min_le_right _ _
      have h3 : (δn i)⁻¹ ≤ max δn_min 1 :=
        (Finset.le_sup' (fun j ↦ (δn j)⁻¹) hi_mem).trans (le_max_left _ _)
      have hpos_i : 0 < δn i := hδn_pos i
      have hinv_le : (max δn_min 1)⁻¹ ≤ δn i :=
        (inv_anti₀ (inv_pos.mpr hpos_i) h3).trans_eq (inv_inv (δn i))
      have h4 : (4 * max δn_min 1)⁻¹ ≤ δn i / 4 := by
        calc (4 * max δn_min 1)⁻¹
            = (4 : ℝ)⁻¹ * (max δn_min 1)⁻¹ := by ring
          _ ≤ (4 : ℝ)⁻¹ * δn i := by gcongr
          _ = δn i / 4 := by ring
      linarith [h1.trans (h2.trans h4), hpos_i]
    refine hδn_bd i (ρ, θ') ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    rw [mem_ball] at hi_ball
    exact ⟨by simpa [Real.dist_eq] using hρ_abs.trans (half_lt_self (hδn_pos i)),
      hi_ball.trans (half_lt_self (hδn_pos i))⟩
  -- Local injectivity of `ψ` near every point `(0, θ)` via `ContDiffAt.toOpenPartialHomeomorph`.
  have hloc_inj : ∀ θ : ℝ, ∃ r > 0, InjOn ψ (ball ((0 : ℝ), θ) r) := fun θ ↦ by
    let a : ℝ := -deriv Y θ
    let b : ℝ := deriv X θ
    let c : ℝ := deriv X θ
    let d : ℝ := deriv Y θ
    have hdet : a * d - b * c = -1 := by
      have hu := hunit θ
      dsimp [a, b, c, d]; linarith
    let e_lin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
          invFun := fun w ↦ (-(d * w.1 - b * w.2), -(-c * w.1 + a * w.2))
          map_add' := fun u v ↦ by ext <;> simp <;> ring
          map_smul' := fun r v ↦ by ext <;> simp [smul_eq_mul] <;> ring
          left_inv := fun v ↦ by
            ext <;> dsimp <;>
              first | linear_combination -v.1 * hdet | linear_combination -v.2 * hdet
          right_inv := fun w ↦ by
            ext <;> dsimp <;>
              first | linear_combination -w.1 * hdet | linear_combination -w.2 * hdet }
    have hfd0 : HasFDerivAt ψ (e_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, θ) := by
      convert planarCollar_hasFDerivAt X Y hX_cd hY_cd 0 θ using 1
      apply ContinuousLinearMap.ext; intro v
      ext <;> simp [e_lin, a, b, c, d]
    let φh := (hψ_cd.contDiffAt (x := (0, θ))).toOpenPartialHomeomorph ψ hfd0 (by simp)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      (φh.open_source.mem_nhds
        ((hψ_cd.contDiffAt (x := (0, θ))).mem_toOpenPartialHomeomorph_source hfd0 (by simp)))
    exact ⟨r, hr, φh.injOn.mono hsub⟩
  -- Compactness yields `ρ₀ ∈ (0, ρ₂]` with global collar injectivity on `[-ρ₀, ρ₀] × [0, L)`.
  have hex_ρ₀ : ∃ ρ₀ ∈ Ioc 0 ρ₂, InjOn ψ (Icc (-ρ₀) ρ₀ ×ˢ Ico 0 L) := by
    by_contra hno
    push Not at hno
    have hbad : ∀ n : ℕ, ∃ p q : ℝ × ℝ,
        p ∈ Icc (-(ρ₂ / ((n : ℝ) + 1))) (ρ₂ / ((n : ℝ) + 1)) ×ˢ Ico 0 L ∧
        q ∈ Icc (-(ρ₂ / ((n : ℝ) + 1))) (ρ₂ / ((n : ℝ) + 1)) ×ˢ Ico 0 L ∧
        ψ p = ψ q ∧ p ≠ q := fun n ↦ by
      have hr : ρ₂ / ((n : ℝ) + 1) ∈ Ioc 0 ρ₂ :=
        ⟨by positivity, div_le_self hρ₂_pos.le (by linarith)⟩
      have hni := hno (ρ₂ / ((n : ℝ) + 1)) hr
      rw [InjOn] at hni
      push Not at hni
      rcases hni with ⟨p, hp, q, hq, hpq, hne⟩
      exact ⟨p, q, hp, hq, hpq, hne⟩
    choose p q hp_mem hq_mem hψ_pq hpq_ne using hbad
    let K_box : Set (ℝ × ℝ) := Icc (-ρ₂) ρ₂ ×ˢ Icc 0 L
    have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    have hp_K : ∀ n, p n ∈ K_box := fun n ↦
      ⟨⟨by have := (hp_mem n).1.1
           have hle := div_le_self hρ₂_pos.le (by linarith : (1 : ℝ) ≤ n + 1)
           linarith,
        (hp_mem n).1.2.trans (div_le_self hρ₂_pos.le (by linarith))⟩,
       Ico_subset_Icc_self (hp_mem n).2⟩
    have hq_K : ∀ n, q n ∈ K_box := fun n ↦
      ⟨⟨by have := (hq_mem n).1.1
           have hle := div_le_self hρ₂_pos.le (by linarith : (1 : ℝ) ≤ n + 1)
           linarith,
        (hq_mem n).1.2.trans (div_le_self hρ₂_pos.le (by linarith))⟩,
       Ico_subset_Icc_self (hq_mem n).2⟩
    obtain ⟨p₀, hp₀_K, φ₁, hφ₁_mono, hp_tend⟩ := hK_cpt.tendsto_subseq hp_K
    obtain ⟨q₀, hq₀_K, φ₂, hφ₂_mono, hq_tend⟩ := hK_cpt.tendsto_subseq (fun k ↦ hq_K (φ₁ k))
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hp_tend' : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 p₀) :=
      hp_tend.comp hφ₂_mono.tendsto_atTop
    have hp₁_0 : p₀.1 = 0 := by
      have h0 : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 p₀.1) :=
        continuous_fst.continuousAt.tendsto.comp hp_tend'
      refine tendsto_nhds_unique h0
        (squeeze_zero_norm (a := fun k : ℕ ↦ ρ₂ / ((φ k : ℝ) + 1)) ?_ ?_)
      · intro k; rw [Real.norm_eq_abs, abs_le]
        have hle := (hp_mem (φ k)).1
        exact ⟨hle.1, hle.2⟩
      · have hnat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp
            (hφ₁_mono.comp hφ₂_mono).tendsto_atTop).atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.div_atTop hnat
    have hq₁_0 : q₀.1 = 0 := by
      have h0 : Tendsto (fun k ↦ (q (φ k)).1) atTop (𝓝 q₀.1) :=
        continuous_fst.continuousAt.tendsto.comp hq_tend
      refine tendsto_nhds_unique h0
        (squeeze_zero_norm (a := fun k : ℕ ↦ ρ₂ / ((φ k : ℝ) + 1)) ?_ ?_)
      · intro k; rw [Real.norm_eq_abs, abs_le]
        have hle := (hq_mem (φ k)).1
        exact ⟨hle.1, hle.2⟩
      · have hnat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp
            (hφ₁_mono.comp hφ₂_mono).tendsto_atTop).atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.div_atTop hnat
    have hψ_lim : ψ p₀ = ψ q₀ :=
      tendsto_nhds_unique (hψ_cd.continuous.continuousAt.tendsto.comp hp_tend')
        ((hψ_cd.continuous.continuousAt.tendsto.comp hq_tend).congr fun k ↦ (hψ_pq (φ k)).symm)
    have hγ_lim : γ p₀.2 = γ q₀.2 := by
      have hp₀_p : p₀ = (0, p₀.2) := Prod.ext hp₁_0 rfl
      have hq₀_p : q₀ = (0, q₀.2) := Prod.ext hq₁_0 rfl
      have h1 : ψ p₀ = (X p₀.2, Y p₀.2) := by
        rw [hp₀_p]; simp [ψ, boundaryCollarMap2D_def]
      have h2 : ψ q₀ = (X q₀.2, Y q₀.2) := by
        rw [hq₀_p]; simp [ψ, boundaryCollarMap2D_def]
      rw [h1, h2] at hψ_lim
      exact Complex.ext (congrArg Prod.fst hψ_lim) (congrArg Prod.snd hψ_lim)
    by_cases hpL : p₀.2 = L
    · by_cases hqL : q₀.2 = L
      · obtain ⟨r, hr, hinj⟩ := hloc_inj L
        have hp₀_eq : p₀ = (0, L) := Prod.ext hp₁_0 hpL
        have hq₀_eq : q₀ = (0, L) := Prod.ext hq₁_0 hqL
        obtain ⟨k, hpk, hqk⟩ := ((hp_tend'.eventually (Metric.ball_mem_nhds p₀ hr)).and
          (hq_tend.eventually (Metric.ball_mem_nhds q₀ hr))).exists
        rw [hp₀_eq] at hpk; rw [hq₀_eq] at hqk
        exact hpq_ne (φ k) (hinj hpk hqk (hψ_pq (φ k)))
      · have hq_ico : q₀.2 ∈ Ico 0 L := ⟨hq₀_K.2.1, lt_of_le_of_ne hq₀_K.2.2 hqL⟩
        have hγ0 : γ 0 = γ q₀.2 := by
          have hp := hγ_per 0
          rw [zero_add, ← hpL] at hp
          exact hp.symm.trans hγ_lim
        have hq0 : q₀.2 = 0 := (hγ_inj ⟨le_rfl, hL_pos⟩ hq_ico hγ0).symm
        obtain ⟨r, hr, hinj⟩ := hloc_inj 0
        have hp_shift : Tendsto (fun k ↦ ((p (φ k)).1, (p (φ k)).2 - L)) atTop (𝓝 (0, 0)) := by
          have ht : Continuous (fun z : ℝ × ℝ ↦ (z.1, z.2 - L)) :=
            continuous_fst.prodMk (continuous_snd.sub continuous_const)
          have hcomp : Tendsto (fun k ↦ ((p (φ k)).1, (p (φ k)).2 - L)) atTop
              (𝓝 (p₀.1, p₀.2 - L)) := ht.continuousAt.tendsto.comp hp_tend'
          rwa [hp₁_0, hpL, sub_self] at hcomp
        have hq₀_eq : q₀ = (0, 0) := Prod.ext hq₁_0 hq0
        obtain ⟨k, hpk, hqk⟩ := ((hp_shift.eventually (Metric.ball_mem_nhds (0, 0) hr)).and
          (hq_tend.eventually (Metric.ball_mem_nhds q₀ hr))).exists
        rw [hq₀_eq] at hqk
        have hψ_shift : ψ ((p (φ k)).1, (p (φ k)).2 - L) = ψ (q (φ k)) := by
          have h1 := hψ_per (p (φ k)).1 ((p (φ k)).2 - L)
          rw [sub_add_cancel] at h1
          exact h1.symm.trans (hψ_pq (φ k))
        have hpk_eq := hinj hpk hqk hψ_shift
        have h2 := congrArg Prod.snd hpk_eq
        change (p (φ k)).2 - L = (q (φ k)).2 at h2
        have hp2_lt : (p (φ k)).2 < L := (hp_mem (φ k)).2.2
        have hq2_nn : 0 ≤ (q (φ k)).2 := (hq_mem (φ k)).2.1
        linarith
    · have hp_ico : p₀.2 ∈ Ico 0 L := ⟨hp₀_K.2.1, lt_of_le_of_ne hp₀_K.2.2 hpL⟩
      by_cases hqL : q₀.2 = L
      · have hγ0 : γ p₀.2 = γ 0 := by
          have hq := hγ_per 0
          rw [zero_add, ← hqL] at hq
          exact hγ_lim.trans hq
        have hp0 : p₀.2 = 0 := hγ_inj hp_ico ⟨le_rfl, hL_pos⟩ hγ0
        obtain ⟨r, hr, hinj⟩ := hloc_inj 0
        have hq_shift : Tendsto (fun k ↦ ((q (φ k)).1, (q (φ k)).2 - L)) atTop (𝓝 (0, 0)) := by
          have ht : Continuous (fun z : ℝ × ℝ ↦ (z.1, z.2 - L)) :=
            continuous_fst.prodMk (continuous_snd.sub continuous_const)
          have hcomp : Tendsto (fun k ↦ ((q (φ k)).1, (q (φ k)).2 - L)) atTop
              (𝓝 (q₀.1, q₀.2 - L)) := ht.continuousAt.tendsto.comp hq_tend
          rwa [hq₁_0, hqL, sub_self] at hcomp
        have hp₀_eq : p₀ = (0, 0) := Prod.ext hp₁_0 hp0
        obtain ⟨k, hpk, hqk⟩ := ((hp_tend'.eventually (Metric.ball_mem_nhds p₀ hr)).and
          (hq_shift.eventually (Metric.ball_mem_nhds (0, 0) hr))).exists
        rw [hp₀_eq] at hpk
        have hψ_shift : ψ (p (φ k)) = ψ ((q (φ k)).1, (q (φ k)).2 - L) := by
          have hp_eq := hψ_per (q (φ k)).1 ((q (φ k)).2 - L)
          rw [sub_add_cancel] at hp_eq
          exact (hψ_pq (φ k)).trans hp_eq
        have hpk_eq := hinj hpk hqk hψ_shift
        have h2 := congrArg Prod.snd hpk_eq
        change (p (φ k)).2 = (q (φ k)).2 - L at h2
        have hq2_lt : (q (φ k)).2 < L := (hq_mem (φ k)).2.2
        have hp2_nn : 0 ≤ (p (φ k)).2 := (hp_mem (φ k)).2.1
        linarith
      · have hq_ico : q₀.2 ∈ Ico 0 L := ⟨hq₀_K.2.1, lt_of_le_of_ne hq₀_K.2.2 hqL⟩
        have hpq_2 : p₀.2 = q₀.2 := hγ_inj hp_ico hq_ico hγ_lim
        obtain ⟨r, hr, hinj⟩ := hloc_inj p₀.2
        have hpq_eq0 : q₀ = p₀ := Prod.ext (hq₁_0.trans hp₁_0.symm) hpq_2.symm
        obtain ⟨k, hpk, hqk⟩ := ((hp_tend'.eventually (Metric.ball_mem_nhds p₀ hr)).and
          (hq_tend.eventually (Metric.ball_mem_nhds q₀ hr))).exists
        rw [hpq_eq0] at hqk
        have hp₀_eq : p₀ = (0, p₀.2) := Prod.ext hp₁_0 rfl
        rw [hp₀_eq] at hpk hqk
        exact hpq_ne (φ k) (hinj hpk hqk (hψ_pq (φ k)))
  obtain ⟨ρ₀, ⟨hρ₀_pos, hρ₀_le⟩, hψ_inj⟩ := hex_ρ₀
  have hJ_bd : ∀ ρ ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
      1 / 2 ≤ collarJacobian X Y ρ θ ∧ collarJacobian X Y ρ θ ≤ 3 / 2 := fun ρ hρ θ ↦ by
    have hρ1 : |ρ| ≤ ρ₁ := (abs_le.mpr hρ).trans (hρ₀_le.trans (min_le_left _ _))
    have hmul : |ρ * κ θ| ≤ 1 / 2 := by
      calc |ρ * κ θ| = |ρ| * |κ θ| := abs_mul ρ (κ θ)
        _ ≤ ρ₁ * Kκ := mul_le_mul hρ1 (hκ_bd θ) (abs_nonneg _) hρ₁_pos.le
        _ = 1 / 2 := by dsimp [ρ₁]; field_simp [hKκ_pos.ne']
    have hab := abs_le.mp hmul
    simp only [collarJacobian]
    exact ⟨by linarith [hab.2], by linarith [hab.1]⟩
  have hρP_eq_0 : ∀ θ : ℝ, ρP (ψ (0, θ)) = 0 := fun θ ↦ by
    have hz_fr : γ θ ∈ frontier ΩC := hγ_fr θ
    have hx_fr : prodToEucTwo (X θ, Y θ) ∈ frontier ΩE := by
      simpa [eucTwoEquivComplex_symm_apply] using (hfrC_mem_euc (γ θ)).mp hz_fr
    simpa [ρP, ψ, boundaryCollarMap2D_def] using hρ_zero _ hx_fr
  have hderiv_ρP : ∀ r ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
      HasDerivAt (fun s ↦ ρP (ψ (s, θ))) (g_nor (r, θ)) r := fun r _ θ ↦ by
    have hf := ((hρP_cd.comp hψ_cd).differentiable (by decide) (r, θ)).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ ↦ (s, θ)) ((1 : ℝ), (0 : ℝ)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
    exact hf.comp_hasDerivAt r hl
  have hψ_in : ψ '' (Ioc 0 ρ₀ ×ˢ Ico 0 L) ⊆ Ω := by
    rintro _ ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρ_le⟩, _⟩, rfl⟩
    have hsub : Icc 0 ρ ⊆ Icc (-ρ₂) ρ₂ := fun s hs ↦
      ⟨by linarith [hs.1, hρ₂_pos], hs.2.trans (hρ_le.trans hρ₀_le)⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ρP (ψ (s, θ)))
      (fun s ↦ g_nor (s, θ)) hρ0
      (fun s hs ↦ (hderiv_ρP s
        ⟨by linarith [hs.1, hρ₀_pos], hs.2.trans hρ_le⟩ θ).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv_ρP s ⟨by linarith [hs.1, hρ₀_pos], hs.2.le.trans hρ_le⟩ θ)
    have hc_ge : 1 / 2 ≤ g_nor (c, θ) := hgnor_ge c (hsub (Ioo_subset_Icc_self hc)) θ
    have hpos_val : 0 < ρP (ψ (ρ, θ)) := by
      rw [hρP_eq_0 θ, sub_zero, sub_zero] at hslope
      rw [eq_div_iff hρ0.ne'] at hslope
      nlinarith
    dsimp [ρP] at hpos_val
    have hx_not_fr : prodToEucTwo (ψ (ρ, θ)) ∉ frontier ΩE := fun hxfr ↦ by
      linarith [hρ_zero _ hxfr]
    have hx_not_out : prodToEucTwo (ψ (ρ, θ)) ∉ (closure ΩE)ᶜ := fun hxout ↦ by
      linarith [hρ_neg _ hxout]
    have hx_cl : prodToEucTwo (ψ (ρ, θ)) ∈ closure ΩE := by
      by_contra hnot; exact hx_not_out hnot
    have hx_int : prodToEucTwo (ψ (ρ, θ)) ∈ interior ΩE :=
      mem_interior_iff_mem_nhds.mpr <| by
        by_contra hnot
        exact hx_not_fr ⟨hx_cl, fun h ↦ hnot (mem_interior_iff_mem_nhds.mp h)⟩
    have hx_E : prodToEucTwo (ψ (ρ, θ)) ∈ ΩE := interior_subset hx_int
    have hx_E' : eucTwoToProd (prodToEucTwo (ψ (ρ, θ))) ∈ Ω := hx_E
    simpa only [eucTwoToProd_prodToEucTwo] using hx_E'
  have hψ_out : ψ '' (Ico (-ρ₀) 0 ×ˢ Ico 0 L) ⊆ (closure Ω)ᶜ := by
    rintro _ ⟨⟨ρ, θ⟩, ⟨⟨hρ_lo, hρ0⟩, _⟩, rfl⟩
    have hsub : Icc ρ 0 ⊆ Icc (-ρ₂) ρ₂ := fun s hs ↦
      ⟨by linarith [hs.1, hρ_lo, hρ₀_le], by linarith [hs.2, hρ₂_pos]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ρP (ψ (s, θ)))
      (fun s ↦ g_nor (s, θ)) hρ0
      (fun s hs ↦ (hderiv_ρP s
        ⟨hρ_lo.trans hs.1, hs.2.trans hρ₀_pos.le⟩ θ).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv_ρP s ⟨hρ_lo.trans hs.1.le, hs.2.le.trans hρ₀_pos.le⟩ θ)
    have hc_ge : 1 / 2 ≤ g_nor (c, θ) := hgnor_ge c (hsub (Ioo_subset_Icc_self hc)) θ
    have hneg_val : ρP (ψ (ρ, θ)) < 0 := by
      rw [hρP_eq_0 θ] at hslope
      rw [eq_div_iff (sub_ne_zero.mpr hρ0.ne')] at hslope
      nlinarith
    dsimp [ρP] at hneg_val
    have hx_outE : prodToEucTwo (ψ (ρ, θ)) ∈ (closure ΩE)ᶜ := fun hxcl ↦ by
      by_cases hxΩ : prodToEucTwo (ψ (ρ, θ)) ∈ ΩE
      · linarith [hρ_pos _ hxΩ]
      · have hxfr : prodToEucTwo (ψ (ρ, θ)) ∈ frontier ΩE :=
          ⟨hxcl, by rwa [hΩ_sm.isOpen.interior_eq]⟩
        linarith [hρ_zero _ hxfr]
    have hcl_eq : closure ΩE = prodToEucTwo '' closure Ω := by
      have heq : ΩE = prodToEucTwo '' Ω := by
        ext x; constructor
        · intro hx; exact ⟨eucTwoToProd x, hx, prodToEucTwo_eucTwoToProd x⟩
        · rintro ⟨p, hp, rfl⟩
          change eucTwoToProd (prodToEucTwo p) ∈ Ω
          simpa [eucTwoToProd_prodToEucTwo] using hp
      rw [heq]
      exact (eucTwoEquivProd.symm.toHomeomorph.image_closure Ω).symm
    rw [hcl_eq] at hx_outE
    intro hcl
    exact hx_outE ⟨ψ (ρ, θ), hcl, rfl⟩
  let χ : ℝ → ℝ := collarCutoff ρ₀
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ρ₀))
  have hχ_rng : ∀ r : ℝ, 0 ≤ χ r ∧ χ r ≤ 1 := fun r ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_one : ∀ r : ℝ, r ≤ ρ₀ / 3 → χ r = 1 := fun r hr ↦ by
    apply Real.smoothTransition.one_of_one_le
    have : 3 * r / ρ₀ ≤ 1 := (div_le_one hρ₀_pos).mpr (by linarith)
    linarith
  have hχ_zero : ∀ r : ℝ, 2 * ρ₀ / 3 ≤ r → χ r = 0 := fun r hr ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    have : 2 ≤ 3 * r / ρ₀ := (le_div_iff₀ hρ₀_pos).mpr (by linarith)
    linarith
  have hXY_inj : InjOn (fun θ ↦ (X θ, Y θ)) (Ico 0 L) := fun θ₁ h₁ θ₂ h₂ heq ↦
    hγ_inj h₁ h₂ (Complex.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
  have hXY_img : (fun θ ↦ (X θ, Y θ)) '' Ico 0 L = frontier Ω := by
    have himgC := hγ_img
    rw [hfrC_eq] at himgC
    ext p; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hmem : γ θ ∈ Complex.equivRealProdCLM.symm '' frontier Ω := himgC ▸ ⟨θ, hθ, rfl⟩
      rcases hmem with ⟨q, hq, hqp⟩
      have hqp' : q = (X θ, Y θ) := by
        simpa [Complex.equivRealProdCLM.apply_symm_apply, X, Y] using
          congrArg Complex.equivRealProdCLM hqp
      simpa [← hqp'] using hq
    · intro hp
      have hmem : Complex.equivRealProdCLM.symm p ∈ γ '' Ico 0 L := himgC.symm ▸ ⟨p, hp, rfl⟩
      rcases hmem with ⟨θ, hθ, hθp⟩
      refine ⟨θ, hθ, ?_⟩
      have h1 : (X θ, Y θ) = p := by
        simpa [Complex.equivRealProdCLM.apply_symm_apply, X, Y] using
          congrArg Complex.equivRealProdCLM hθp
      exact h1
  have hdet_full : ∀ ρ ∈ Icc (-ρ₀) ρ₀, ∀ θ : ℝ,
      LinearMap.det (fderiv ℝ ψ (ρ, θ)).toLinearMap = -collarJacobian X Y ρ θ := fun ρ _ θ ↦
    det_fderiv_collar X Y hX_cd hY_cd hunit ρ θ
  have hdet_ne : ∀ ρ ∈ Icc 0 ρ₀, ∀ θ : ℝ,
      LinearMap.det (fderiv ℝ ψ (ρ, θ)).toLinearMap ≠ 0 := fun ρ hρ θ ↦ by
    rw [hdet_full ρ ⟨by linarith [hρ.1, hρ₀_pos], hρ.2⟩ θ]
    linarith [(hJ_bd ρ ⟨by linarith [hρ.1, hρ₀_pos], hρ.2⟩ θ).1]
  have hψ_inj_pos : InjOn ψ (Ioc 0 ρ₀ ×ˢ Ico 0 L) :=
    hψ_inj.mono (Set.prod_mono
      (fun (x : ℝ) (hx : x ∈ Ioc 0 ρ₀) ↦ show x ∈ Icc (-ρ₀) ρ₀ from
        ⟨by linarith [hx.1, hρ₀_pos], hx.2⟩)
      Subset.rfl)
  refine ⟨L, ρ₀, X, Y, χ, ?_, rfl, hJ_bd, hdet_full, hψ_inj, hψ_out⟩
  exact ⟨hL_pos, hρ₀_pos, hX_an, hY_an, hX_cd, hY_cd, hχ_cd, hX_per, hY_per, hunit,
    hXY_inj, hXY_img, hψ_inj_pos, hψ_in, hdet_ne, hχ_rng, hχ_one, hχ_zero⟩

end PaperLib.SingularReactionDiffusion

end

