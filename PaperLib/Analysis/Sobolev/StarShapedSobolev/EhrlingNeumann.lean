/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Showalter--Ehrling Compactness and Winkler's Screened Neumann $L^3$ Estimate

This module develops three analytical pillars (under standard Lean axioms) in
`PaperLib.StarShapedSobolev`:

1. **Showalter's abstract Ehrling compactness lemma** in both the normed/Banach form
   ($\|Kx\|_Y \le \varepsilon \|x\|_X + C \|J(Kx)\|_Z$ and its squared variant) and the
   positively $1$-homogeneous sequentially zero-detecting functional form
   ($\|Kx\|_Y^2 \le \eta \|x\|_X^2 + C q(Kx)^2$), together with a non-injective sharpness
   counterexample.
2. **Concrete $W^{1,2}(\Omega) \hookrightarrow\hookrightarrow L^2(\Omega) \hookrightarrow
   L^{2/3}(\Omega)$ Ehrling inequality** on every bounded Lipschitz domain
   $\Omega \subset \mathbb{R}^n$ ($n \ge 1$), transferring `TauCeti` Lipschitz Rellich--Kondrachov
   compactness through `euclideanSplitEquiv` to obtain the Sobolev $W^{1,2}$--$L^2$--$L^{2/3}$
   Ehrling inequality, and combining it with general finite-measure Hölder $L^r$--$L^{pr}$ and
   $L^{2/3}$--$L^{4/3}$ inequalities to control $\int_\Omega V^2$ by
   $\eta \int_\Omega (V^2 + \|\nabla V\|^2) + c(\eta) |\Omega|^{3/2}
   (\int_\Omega |V|^{4/3})^{3/2}$ for all $V \in C^1(\mathbb{R}^n)$.
3. **Unconditional nonnegativity and Winkler's screened Neumann $L^3$ estimate** for classical
   solutions of $-\Delta \varphi + \delta \varphi = \gamma f$ in $\Omega$ with homogeneous
   Neumann condition $\langle \nabla \varphi, \nu \rangle = 0$ on $\partial\Omega$ ($\delta, \gamma
   > 0$, $f \ge 0$), proving $\varphi \ge 0$ on $\overline{\Omega}$ via the $C^1(\mathbb{R})$ test
   function $\psi(s) = -(\min(s, 0))^2$, establishing the $L^2$ stability and $\varphi^{3/2}$
   gradient estimates, and deriving the uniform $L^3$ bound
   $\int_\Omega \varphi^3 \le \frac{2\gamma^3}{3\delta^2}\int_\Omega f^3 +
   \tilde{c}(\Omega, \delta, \gamma)\bigl(\int_\Omega f^2\bigr)^{3/2}$ together with a
   $\delta = 0$ nonnegativity sharpness counterexample.

## Main definitions

* `winklerNeumannL3Const` (in `PaperLib.StarShapedSobolev`): explicit algebraic combination
  $2 c_{\mathrm{Ehr}} |\Omega|^{3/2} \gamma^3 / \delta^3$ appearing in Winkler's screened Neumann
  $L^3$ estimate, together with its unfolding and positivity API (`winklerNeumannL3Const_def`,
  `winklerNeumannL3Const_apply`, `winklerNeumannL3Const_pos`).

## Main results

* `exists_ehrling_norm_le`, `exists_ehrling_sq_le`, `exists_ehrling_sq_le_of_functional`
  (in `PaperLib.StarShapedSobolev`): Showalter's abstract Ehrling compactness lemmas in normed and
  positively $1$-homogeneous functional forms.
* `not_exists_ehrling_of_zero_map` (in `PaperLib.StarShapedSobolev`): non-injective sharpness
  counterexample for abstract Ehrling compactness.
* `IsSmoothNeumannDomain.isBoundedLipschitzDomain`,
  `isCompactOperator_w1p_valueL_of_isBoundedLipschitzDomain`,
  `integral_abs_rpow_le_holder`, `integral_rpow_two_thirds_le_holder`,
  `integral_rpow_two_thirds_le_holder_of_memLp`,
  `exists_ehrling_w12_l2_l23_of_isBoundedLipschitzDomain`,
  `exists_ehrling_w12_l2_l43_of_isBoundedLipschitzDomain`, `exists_ehrling_w12_l2_l43_of_nonneg`
  (in `PaperLib.StarShapedSobolev`): smooth-to-Lipschitz domain bridge, Euclidean
  $W^{1,2} \to L^2$ Rellich compactness, finite-measure Hölder $L^r$--$L^{pr}$ and
  $L^{2/3}$--$L^{4/3}$ inequalities, and concrete $W^{1,2}$--$L^2$--$L^{2/3}$ / $L^{4/3}$ Ehrling
  inequalities.
* `continuous_laplacian_of_contDiff`, `nonneg_of_isClassicalScreenedNeumannSolution`,
  `integral_gaussGreen_test_eq_zero`,
  `integral_sq_le_of_isClassicalScreenedNeumannSolution_gaussGreen`,
  `contDiff_posPart_rpow_three_halves`, `gradient_posPart_rpow_three_halves`,
  `norm_sq_gradient_posPart_rpow_three_halves`,
  `integral_grad_rpow_three_halves_sq_le_of_isClassicalScreenedNeumannSolution`,
  `exists_winkler_neumann_l3_const`, `IsSmoothNeumannDomain.exists_winkler_neumann_l3_const`
  (in `PaperLib.StarShapedSobolev`): continuity of the Laplacian, nonnegativity principle,
  Gauss--Green integration by parts, $L^2$ stability, $\varphi^{3/2}$ regularity and gradient
  estimate, and Winkler's screened Neumann $L^3$ estimate.
* `not_nonneg_of_isClassicalScreenedNeumannSolution_at_zero` (in `PaperLib.StarShapedSobolev`):
  $\delta = 0$ nonnegativity sharpness counterexample.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, New York, 2010, DOI `10.1007/978-0-387-70914-7`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics,
  Vol. 19, American Mathematical Society, Providence, RI, 2010, DOI `10.1090/gsm/019`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, Berlin--Heidelberg, 2001, DOI `10.1007/978-3-642-61798-0`.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Classics in Applied Mathematics,
  Vol. 69, SIAM, Philadelphia, PA, 2011, DOI `10.1137/1.9781611972030`.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics,
  Vol. 181, American Mathematical Society, Providence, RI, 2017, DOI `10.1090/gsm/181`.
* T. Runst and W. Sickel, *Sobolev Spaces of Fractional Order, Nemytskij Operators, and Nonlinear
  Partial Differential Equations*, De Gruyter, Berlin, 1996, DOI `10.1515/9783110812411`.
* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller--Segel
  model*, J. Differential Equations **248** (2010), no. 12, 2889--2905,
  DOI `10.1016/j.jde.2010.02.008`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

namespace PaperLib.StarShapedSobolev

open TauCeti TauCeti.PDE

/-! ### Section 1: Showalter's Abstract Ehrling Compactness Lemma -/

section ShowalterEhrling

/-- **Showalter's abstract Ehrling compactness lemma (normed form)**: if $K : X \to Y$ is a
compact continuous linear operator and $J : Y \to Z$ is an injective continuous linear map, then
for every $\varepsilon > 0$ there exists $C > 0$ such that
$\|K x\|_Y \le \varepsilon \|x\|_X + C \|J(K x)\|_Z$ for all $x \in X$. -/
theorem exists_ehrling_norm_le {X Y Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : X →L[ℝ] Y} (hK : IsCompactOperator K)
    {J : Y →L[ℝ] Z} (hJ : Function.Injective J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖K x‖ ≤ ε * ‖x‖ + C * ‖J (K x)‖ := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    hK.exists_norm_le_mul_norm_add_mul_norm (i := K.toLinearMap) hJ hε
  refine ⟨C₀ + 1, by linarith, fun x ↦ ?_⟩
  have hx : ‖K x‖ ≤ ε * ‖x‖ + C₀ * ‖J (K x)‖ := hbound x
  nlinarith [norm_nonneg (J (K x))]

/-- **Showalter's abstract Ehrling compactness lemma (positively $1$-homogeneous functional
form)**: if $K : X \to Y$ is a compact continuous linear operator and $q : Y \to [0, \infty)$ is
positively $1$-homogeneous and sequentially zero-detecting ($u_k \to y$ and $q(u_k) \to 0$ imply
$y = 0$), then for every $\eta > 0$ there exists $C > 0$ such that
$\|K x\|_Y^2 \le \eta \|x\|_X^2 + C\,q(K x)^2$ for all $x \in X$. -/
theorem exists_ehrling_sq_le_of_functional {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : X →L[ℝ] Y} (hK : IsCompactOperator K)
    {q : Y → ℝ} (hq_nn : ∀ y, 0 ≤ q y)
    (hq_hom : ∀ (c : ℝ) (y : Y), 0 < c → q (c • y) = c * q y)
    (hq_zero : ∀ (u : ℕ → Y) (y : Y),
      Tendsto u atTop (𝓝 y) → Tendsto (fun k ↦ q (u k)) atTop (𝓝 0) → y = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖K x‖ ^ 2 ≤ η * ‖x‖ ^ 2 + C * q (K x) ^ 2 := by
  by_contra! hcon
  have hstep : ∀ k : ℕ, ∃ x : X, ‖x‖ ≤ Real.sqrt η⁻¹ ∧ ‖K x‖ = 1 ∧
      q (K x) ≤ Real.sqrt (((k : ℝ) + 1)⁻¹) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨u, hu⟩ := hcon ((k : ℝ) + 1) hk_pos
    have hKu_sq_pos : 0 < ‖K u‖ ^ 2 :=
      lt_of_le_of_lt (add_nonneg (mul_nonneg hη.le (sq_nonneg _))
        (mul_nonneg hk_pos.le (sq_nonneg _))) hu
    have hKu_pos : 0 < ‖K u‖ := by nlinarith [norm_nonneg (K u)]
    let c : ℝ := ‖K u‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hKu_pos
    refine ⟨c • u, ?_, ?_, ?_⟩
    · have hsq : ‖c • u‖ ^ 2 ≤ η⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
        have h1 : η * ‖u‖ ^ 2 ≤ ‖K u‖ ^ 2 := by
          nlinarith [mul_nonneg hk_pos.le (sq_nonneg (q (K u)))]
        have h2 : c ^ 2 * (η * ‖u‖ ^ 2) ≤ c ^ 2 * ‖K u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
        have h3 : c ^ 2 * ‖K u‖ ^ 2 = 1 := by
          dsimp [c]; rw [← mul_pow, inv_mul_cancel₀ hKu_pos.ne', one_pow]
        have h4 : η * (c ^ 2 * ‖u‖ ^ 2) ≤ 1 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hη.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul, mul_one] at h5
      exact Real.le_sqrt_of_sq_le hsq
    · rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact inv_mul_cancel₀ hKu_pos.ne'
    · have hq_sq : q (K (c • u)) ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by
        rw [map_smul, hq_hom c (K u) hc_pos, mul_pow]
        have h1 : ((k : ℝ) + 1) * q (K u) ^ 2 ≤ ‖K u‖ ^ 2 := by
          nlinarith [mul_nonneg hη.le (sq_nonneg ‖u‖)]
        have h2 : c ^ 2 * (((k : ℝ) + 1) * q (K u) ^ 2) ≤ c ^ 2 * ‖K u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
        have h3 : c ^ 2 * ‖K u‖ ^ 2 = 1 := by
          dsimp [c]; rw [← mul_pow, inv_mul_cancel₀ hKu_pos.ne', one_pow]
        have h4 : ((k : ℝ) + 1) * (c ^ 2 * q (K u) ^ 2) ≤ 1 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hk_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul, mul_one] at h5
      exact Real.le_sqrt_of_sq_le hq_sq
  choose v hv_norm hv_Kv hv_q using hstep
  obtain ⟨y, ψ, hψ, hy⟩ := hK.exists_subseq_tendsto hv_norm
  have hinv_zero : Tendsto (fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
  have hq_lim : Tendsto (fun j ↦ q (K (v (ψ j)))) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ hq_nn (K (v (ψ j)))) (fun j ↦ hv_q (ψ j))
      (hinv_zero.comp hψ.tendsto_atTop)
  have hy0 : y = 0 := hq_zero (fun j ↦ K (v (ψ j))) y hy hq_lim
  have hnorm1 : Tendsto (fun j ↦ ‖K (v (ψ j))‖) atTop (𝓝 1) := by
    simpa only [hv_Kv] using tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)
  have h10 : (1 : ℝ) = ‖y‖ := tendsto_nhds_unique hnorm1 hy.norm
  rw [hy0, norm_zero] at h10
  norm_num at h10

/-- **Showalter's abstract Ehrling compactness lemma (squared normed form)**: if $K : X \to Y$ is
a compact continuous linear operator and $J : Y \to Z$ is an injective continuous linear map, then
for every $\eta > 0$ there exists $C > 0$ such that
$\|K x\|_Y^2 \le \eta \|x\|_X^2 + C \|J(K x)\|_Z^2$ for all $x \in X$. -/
theorem exists_ehrling_sq_le {X Y Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : X →L[ℝ] Y} (hK : IsCompactOperator K)
    {J : Y →L[ℝ] Z} (hJ : Function.Injective J)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖K x‖ ^ 2 ≤ η * ‖x‖ ^ 2 + C * ‖J (K x)‖ ^ 2 := by
  refine exists_ehrling_sq_le_of_functional hK (q := fun y ↦ ‖J y‖) (fun y ↦ norm_nonneg _)
    (fun c y hc ↦ by rw [map_smul, norm_smul, Real.norm_of_nonneg hc.le])
    (fun u y hu hqu ↦ ?_) hη
  have hJu : Tendsto (fun k ↦ J (u k)) atTop (𝓝 (J y)) := (J.continuous.tendsto y).comp hu
  have hJ0 : ‖J y‖ = 0 := tendsto_nhds_unique hJu.norm hqu
  exact hJ (by rw [norm_eq_zero.mp hJ0, map_zero])

/- Positive witness for `exists_ehrling_norm_le`: on $\mathbb{R}$ with $K = J = \mathrm{id}$,
$K$ is compact, $J$ is injective, $K(1) \ne 0$, and the Ehrling inequality holds with $C = 1$. -/
example :
    IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) ∧
      Function.Injective (ContinuousLinearMap.id ℝ ℝ) ∧
      (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) ≠ 0 ∧
      ∀ x : ℝ, ‖(ContinuousLinearMap.id ℝ ℝ) x‖ ≤
        (1 / 2 : ℝ) * ‖x‖ +
          1 * ‖(ContinuousLinearMap.id ℝ ℝ) ((ContinuousLinearMap.id ℝ ℝ) x)‖ :=
  ⟨(isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := ℝ)).mpr inferInstance,
    Function.injective_id, one_ne_zero, fun x ↦ by
      simp only [ContinuousLinearMap.id_apply, Real.norm_eq_abs]
      linarith [abs_nonneg x]⟩

/-- Sharpness counterexample for Showalter's Ehrling lemma: dropping injectivity of $J$ allows
$J = 0$ on $\mathbb{R}$ with compact $K = \mathrm{id}$, for which no constant $C$ satisfies
$\|K x\| \le \frac{1}{2} \|x\| + C \|J(K x)\|$ for all $x \in \mathbb{R}$. -/
theorem not_exists_ehrling_of_zero_map :
    IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) ∧
      ¬ ∃ C : ℝ, ∀ x : ℝ, ‖(ContinuousLinearMap.id ℝ ℝ) x‖ ≤
        (1 / 2 : ℝ) * ‖x‖ + C * ‖(0 : ℝ →L[ℝ] ℝ) ((ContinuousLinearMap.id ℝ ℝ) x)‖ := by
  refine ⟨(isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := ℝ)).mpr inferInstance, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hC (1 : ℝ)
  simp at h1
  norm_num at h1

end ShowalterEhrling

/-! ### Section 2: Concrete $W^{1,2}$--$L^2$--$L^{4/3}$ Ehrling Inequality on Lipschitz Domains -/

section SobolevEhrling

/-- Every smooth $C^{2,\theta}$ Neumann domain `IsSmoothNeumannDomain θ D` has a bounded
Lipschitz interior set `D.interiorSet`. -/
theorem IsSmoothNeumannDomain.isBoundedLipschitzDomain {n : ℕ} {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : IsBoundedLipschitzDomain D.interiorSet := by
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  exact isBoundedLipschitzDomain_iff.mpr ⟨hD.isBounded, r₀, M, hck.hasLipschitzBoundary⟩

/-- **Euclidean $W^{1,2}(\Omega) \hookrightarrow\hookrightarrow L^2(\Omega)$ Rellich--Kondrachov
compactness**: on every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^n$ ($n > 0$), the
canonical value map `TauCeti.W1p.valueL : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict Ω)` is a
compact operator. -/
theorem isCompactOperator_w1p_valueL_of_isBoundedLipschitzDomain {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  obtain ⟨L, hLD, hbdd'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn
  let e := (euclideanSplitEquiv hn).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨euclideanSplitEquiv hn '' (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (euclideanSplitEquiv hn).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hpre : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) =
      e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (euclideanSplitEquiv hn).toEquiv.image_eq_preimage_symm _
  have hpre_e : (Ω : Set (EuclideanSpace ℝ (Fin n))) =
      e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) :=
    ((euclideanSplitEquiv hn).injective.preimage_image _).symm
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) := by
    rw [hpre_e]
    exact e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  let pullL : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 :=
    W1p.compAffineIsometryEquivL (p := 2) e.symm hpre
  let valL' : W1p volume Ω' 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) :=
    W1p.valueL (mu := volume) (Omega := Ω') (p := 2)
  let backL : Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))))
      →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
  have hK' : IsCompactOperator valL' :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (Ω := Ω') (p := 2) hLD hbdd'
  have hfac : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) = backL.comp (valL'.comp pullL) := by
    ext1 u
    refine Lp.ext ?_
    have hcomp_ae := Lp.coeFn_compMeasurePreserving (valL' (pullL u)) hmp
    have hval_ae := W1p.value_compAffineIsometryEquivL_ae (p := 2) e.symm hpre u
    filter_upwards [hcomp_ae, hmp.quasiMeasurePreserving.ae hval_ae] with x hx1 hx2
    rw [W1p.valueL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (Lp.compMeasurePreserving e hmp (valL' (pullL u))) x
    rw [hx1, Function.comp_apply]
    dsimp only [valL']
    rw [W1p.valueL_apply, hx2]
    change (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) (e.symm (e x))
    rw [e.symm_apply_apply]
  rw [hfac]
  exact (hK'.comp_clm pullL).clm_comp backL

private lemma abs_rpow_two_thirds_sub_le (a b : ℝ) :
    |(|a| ^ (2 / 3 : ℝ) - |b| ^ (2 / 3 : ℝ))| ≤ |a - b| ^ (2 / 3 : ℝ) := by
  have hsub : ∀ u v : ℝ, |u| ^ (2 / 3 : ℝ) - |v| ^ (2 / 3 : ℝ) ≤ |u - v| ^ (2 / 3 : ℝ) := by
    intro u v
    have htri : |u| ≤ |v| + |u - v| := by
      have := abs_add_le v (u - v)
      simpa [add_sub_cancel] using this
    have hmono : |u| ^ (2 / 3 : ℝ) ≤ (|v| + |u - v|) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg u) htri (by norm_num)
    have hadd : (|v| + |u - v|) ^ (2 / 3 : ℝ) ≤ |v| ^ (2 / 3 : ℝ) + |u - v| ^ (2 / 3 : ℝ) := by
      have hnn := NNReal.rpow_add_le_add_rpow (⟨|v|, abs_nonneg v⟩ : ℝ≥0)
        ⟨|u - v|, abs_nonneg (u - v)⟩ (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) ≤ 1)
      exact_mod_cast hnn
    linarith
  rw [abs_le]
  refine ⟨?_, hsub a b⟩
  have hba := hsub b a
  rw [abs_sub_comm] at hba
  linarith

/-- **Finite-measure Hölder $L^r$--$L^{pr}$ bridge**: on any finite measure space $(\alpha, \mu)$
and for any conjugate exponents $(p, q)$ and $r \ge 0$, every function $V : \alpha \to \mathbb{R}$
with $|V|^{pr} \in L^1(\mu)$ satisfies
$\int |V|^r\,d\mu \le \mu(\alpha)^{1/q}\bigl(\int |V|^{pr}\,d\mu\bigr)^{1/p}$. -/
theorem integral_abs_rpow_le_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q r : ℝ} (hpq : Real.HolderConjugate p q) (hr : 0 ≤ r)
    {V : α → ℝ} (hV : Integrable (fun x ↦ |V x| ^ (p * r)) μ) :
    ∫ x, |V x| ^ r ∂μ ≤
      (μ.real univ) ^ (1 / q) * (∫ x, |V x| ^ (p * r) ∂μ) ^ (1 / p) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [mul_zero, Real.rpow_zero, integral_const, smul_eq_mul, mul_one]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hμ0 | hμ_pos
    · rw [← hμ0, Real.zero_rpow (one_div_ne_zero hpq.symm.pos.ne'),
        Real.zero_rpow (one_div_ne_zero hpq.pos.ne'), mul_zero]
    · rw [← Real.rpow_add hμ_pos, add_comm, one_div, one_div, hpq.inv_add_inv_eq_one,
        Real.rpow_one]
  · have hp_pos : 0 < p := hpq.pos
    have hg_eq : (fun x ↦ |V x| ^ r) = fun x ↦ (|V x| ^ (p * r)) ^ (1 / p) := by
      funext x
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div, mul_div_cancel_left₀ _ hp_pos.ne']
    have hmeas : AEStronglyMeasurable (fun x ↦ |V x| ^ r) μ := by
      rw [hg_eq]
      exact (hV.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
    have hmem_g : MemLp (fun x ↦ |V x| ^ r) (ENNReal.ofReal p) μ := by
      rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top]
      refine hV.congr (ae_of_all μ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal hp_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_comm p r]
    have hmem_one : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal q) μ := memLp_const 1
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all μ fun x ↦ Real.rpow_nonneg (abs_nonneg (V x)) _)
      (ae_of_all μ fun _ ↦ zero_le_one) hmem_g hmem_one
    have hlhs : ∫ x, |V x| ^ r * (1 : ℝ) ∂μ = ∫ x, |V x| ^ r ∂μ := by simp only [mul_one]
    have hrhs1 : ∫ x, (|V x| ^ r) ^ p ∂μ = ∫ x, |V x| ^ (p * r) ∂μ := by
      refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      dsimp only
      rw [← Real.rpow_mul (abs_nonneg _), mul_comm r p]
    have hrhs2 : ∫ _ : α, (1 : ℝ) ^ q ∂μ = μ.real univ := by simp [Real.one_rpow]
    rw [hlhs, hrhs1, hrhs2, mul_comm] at hhold
    exact hhold

private lemma memLp_abs_rpow_two_thirds_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ |f x| ^ (2 / 3 : ℝ)) (ENNReal.ofReal 3) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| ^ (2 / 3 : ℝ)) μ :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const (2 / 3 : ℝ)).aestronglyMeasurable
  have h3_ne0 : ENNReal.ofReal (3 : ℝ) ≠ 0 := by simp
  have h3_netop : ENNReal.ofReal (3 : ℝ) ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff hmeas h3_ne0 h3_netop]
  have hint2 : Integrable (fun x ↦ ‖f x‖ ^ (2 : ℝ)) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    simpa [Real.rpow_two] using h
  refine hint2.congr (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs]
  norm_num

private lemma integral_abs_rpow_two_thirds_le_holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, |f x| ^ (2 / 3 : ℝ) ∂μ ≤
      (μ.real univ) ^ (2 / 3 : ℝ) * (∫ x, f x ^ 2 ∂μ) ^ (1 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) := by constructor <;> norm_num
  have hint : Integrable (fun x ↦ |f x| ^ ((3 : ℝ) * (2 / 3 : ℝ))) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    refine h.congr (ae_of_all μ fun x ↦ ?_)
    dsimp only
    rw [show (3 : ℝ) * (2 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
  have hhold := integral_abs_rpow_le_holder hpq (by norm_num : (0 : ℝ) ≤ 2 / 3) hint
  have hsq : ∫ x, |f x| ^ ((3 : ℝ) * (2 / 3 : ℝ)) ∂μ = ∫ x, f x ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    dsimp only
    rw [show (3 : ℝ) * (2 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hsq, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hhold
  exact hhold

private lemma integrable_abs_rpow_two_thirds_of_memLp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ |f x| ^ (2 / 3 : ℝ)) μ := by
  have h1 := memLp_abs_rpow_two_thirds_three hf
  exact h1.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))

/-- **Concrete $W^{1,2}(\Omega) \hookrightarrow\hookrightarrow L^2(\Omega) \hookrightarrow
L^{2/3}(\Omega)$ Ehrling inequality**: on every bounded Lipschitz open domain
$\Omega \subseteq \mathbb{R}^n$ ($n > 0$) and for every $\eta > 0$, there exists $c > 0$ such
that every $u \in W^{1,2}(\Omega)$ satisfies
$\|u\|_{L^2(\Omega)}^2 \le \eta \|u\|_{W^{1,2}(\Omega)}^2 +
c \bigl(\int_\Omega |u|^{2/3}\,dx\bigr)^3$. -/
theorem exists_ehrling_w12_l2_l23_of_isBoundedLipschitzDomain {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : W1p volume Ω 2,
      ‖W1p.value u‖ ^ 2 ≤ η * ‖u‖ ^ 2 +
        c * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |(W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ)) ^ 3 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  let q : Lp ℝ 2 μ → ℝ := fun f ↦ (∫ x, |(f : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) ^
    (3 / 2 : ℝ)
  have hq_nn : ∀ y : Lp ℝ 2 μ, 0 ≤ q y := fun y ↦
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hq_hom : ∀ (c : ℝ) (y : Lp ℝ 2 μ), 0 < c → q (c • y) = c * q y := by
    intro c y hc
    have hint : ∫ x, |((c • y : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ =
        c ^ (2 / 3 : ℝ) *
          ∫ x, |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c y] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
        Real.mul_rpow hc.le (abs_nonneg _)]
    dsimp only [q]
    rw [hint, Real.mul_rpow (Real.rpow_nonneg hc.le _)
      (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hc.le]
    norm_num
  have hq_zero : ∀ (u : ℕ → Lp ℝ 2 μ) (y : Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 y) → Tendsto (fun k ↦ q (u k)) atTop (𝓝 0) → y = 0 := by
    intro u y hu hqu
    have hI_diff : ∀ k : ℕ,
        |(∫ x, |(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) -
          (∫ x, |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ)| ≤
          (μ.real univ) ^ (2 / 3 : ℝ) * ‖u k - y‖ ^ (2 / 3 : ℝ) := by
      intro k
      have hi1 := integrable_abs_rpow_two_thirds_of_memLp_two (Lp.memLp (u k))
      have hi2 := integrable_abs_rpow_two_thirds_of_memLp_two (Lp.memLp y)
      have hi3 := integrable_abs_rpow_two_thirds_of_memLp_two (Lp.memLp (u k - y))
      have hsub : (∫ x, |(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) -
          (∫ x, |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) =
          ∫ x, (|(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) -
            |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ)) ∂μ :=
        (integral_sub hi1 hi2).symm
      rw [hsub]
      calc |∫ x, (|(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) -
              |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ)) ∂μ|
        _ ≤ ∫ x, |(|(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) -
              |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ))| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, |((u k - y : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ := by
            refine integral_mono_ae (hi1.sub hi2).abs hi3 ?_
            filter_upwards [Lp.coeFn_sub (u k) y] with x hx
            rw [hx, Pi.sub_apply]
            exact abs_rpow_two_thirds_sub_le _ _
        _ ≤ (μ.real univ) ^ (2 / 3 : ℝ) *
              (∫ x, ((u k - y : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) x ^ 2 ∂μ) ^
                (1 / 3 : ℝ) :=
            integral_abs_rpow_two_thirds_le_holder (Lp.memLp (u k - y))
        _ = (μ.real univ) ^ (2 / 3 : ℝ) * ‖u k - y‖ ^ (2 / 3 : ℝ) := by
            have hsq : ∫ x, ((u k - y : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) x ^ 2 ∂μ =
                ‖u k - y‖ ^ 2 := by
              rw [← Lp.integral_norm_sq_eq_norm_sq (u k - y)]
              exact integral_congr_ae (ae_of_all μ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
            rw [hsq, ← Real.rpow_natCast ‖u k - y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            norm_num
    have hnorm0 : Tendsto (fun k ↦ ‖u k - y‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu
    have hrhs0 : Tendsto (fun k ↦ (μ.real univ) ^ (2 / 3 : ℝ) * ‖u k - y‖ ^ (2 / 3 : ℝ))
        atTop (𝓝 0) := by
      have hp : Tendsto (fun k ↦ ‖u k - y‖ ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3) |>.tendsto 0).comp hnorm0
      simpa using hp.const_mul ((μ.real univ) ^ (2 / 3 : ℝ))
    have hI_lim : Tendsto
        (fun k ↦ ∫ x, |(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) atTop
        (𝓝 (∫ x, |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hI_diff hrhs0
    have hI_zero : Tendsto
        (fun k ↦ ∫ x, |(u k : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (q (u k)) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3) |>.tendsto 0).comp hqu
      refine h1.congr fun k ↦ ?_
      dsimp only [q]
      rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      norm_num
    have hIy0 : ∫ x, |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ = 0 :=
      tendsto_nhds_unique hI_lim hI_zero
    have hae0 : (fun x ↦ |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (integrable_abs_rpow_two_thirds_of_memLp_two (Lp.memLp y))).mp hIy0
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    filter_upwards [hae0] with x hx
    have h1 : |(y : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) = 0 := hx
    rw [Real.rpow_eq_zero (abs_nonneg _) (by norm_num)] at h1
    exact abs_eq_zero.mp h1
  obtain ⟨c, hc, hbound⟩ := exists_ehrling_sq_le_of_functional
    (isCompactOperator_w1p_valueL_of_isBoundedLipschitzDomain hn hΩ) hq_nn hq_hom hq_zero hη
  refine ⟨c, hc, fun u ↦ ?_⟩
  have hu := hbound u
  rw [W1p.valueL_apply] at hu
  have hq_sq : q (W1p.value u) ^ 2 =
      (∫ x, |(W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ) ^ 3 := by
    dsimp only [q]
    have hnn : 0 ≤ ∫ x, |(W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) ∂μ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, ← Real.rpow_natCast _ 3]
    norm_num
  simpa only [hq_sq, μ] using hu

/-- **Hölder $L^{2/3}$--$L^{4/3}$ bridge**: on any finite measure space $(\alpha, \mu)$ and any
function $V : \alpha \to \mathbb{R}$ with $|V|^{4/3} \in L^1(\mu)$,
$\int |V|^{2/3}\,d\mu \le \sqrt{\mu(\alpha)}\,\sqrt{\int |V|^{4/3}\,d\mu}$. -/
theorem integral_rpow_two_thirds_le_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {V : α → ℝ}
    (hV : Integrable (fun x ↦ |V x| ^ (4 / 3 : ℝ)) μ) :
    ∫ x, |V x| ^ (2 / 3 : ℝ) ∂μ ≤
      Real.sqrt (μ.real univ) * Real.sqrt (∫ x, |V x| ^ (4 / 3 : ℝ) ∂μ) := by
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  have hV' : Integrable (fun x ↦ |V x| ^ ((2 : ℝ) * (2 / 3 : ℝ))) μ := by
    simpa only [show (2 : ℝ) * (2 / 3 : ℝ) = 4 / 3 by norm_num] using hV
  have hhold := integral_abs_rpow_le_holder hpq (by norm_num : (0 : ℝ) ≤ 2 / 3) hV'
  simpa only [show (2 : ℝ) * (2 / 3 : ℝ) = 4 / 3 by norm_num, Real.sqrt_eq_rpow] using hhold

/-- **Hölder $L^{2/3}$--$L^{4/3}$ bridge for $L^{4/3}$ functions**: specialization of
`integral_rpow_two_thirds_le_holder` to any `MemLp V (ENNReal.ofReal (4 / 3)) μ` function on a
finite measure space $(\alpha, \mu)$. -/
theorem integral_rpow_two_thirds_le_holder_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {V : α → ℝ}
    (hV : MemLp V (ENNReal.ofReal (4 / 3 : ℝ)) μ) :
    ∫ x, |V x| ^ (2 / 3 : ℝ) ∂μ ≤
      Real.sqrt (μ.real univ) * Real.sqrt (∫ x, |V x| ^ (4 / 3 : ℝ) ∂μ) := by
  have hp0 : ENNReal.ofReal (4 / 3 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hint : Integrable (fun x ↦ |V x| ^ (4 / 3 : ℝ)) μ := by
    have h := (integrable_norm_rpow_iff hV.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).mpr hV
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3), Real.norm_eq_abs] using h
  exact integral_rpow_two_thirds_le_holder hint

/-- **Concrete $W^{1,2}$--$L^2$--$L^{4/3}$ Ehrling inequality on bounded Lipschitz domains**: for
every $n > 0$, every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^n$, and every
$\eta > 0$, there exists $c > 0$ such that for all $V \in C^1(\mathbb{R}^n)$,
$\int_\Omega V^2 \le \eta \int_\Omega V^2 + \eta \int_\Omega \|\nabla V\|^2 +
c |\Omega|^{3/2} \bigl(\int_\Omega |V|^{4/3}\bigr)^{3/2}$. -/
theorem exists_ehrling_w12_l2_l43_of_isBoundedLipschitzDomain {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ V : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 V →
      ∫ x in Ω, V x ^ 2 ≤
        η * (∫ x in Ω, V x ^ 2) + η * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
          c * (volume.real Ω) ^ (3 / 2 : ℝ) *
            (∫ x in Ω, |V x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  obtain ⟨c, hc, hbound⟩ := exists_ehrling_w12_l2_l23_of_isBoundedLipschitzDomain (Ω := U) hn hΩ hη
  refine ⟨c, hc, fun V hV ↦ ?_⟩
  obtain ⟨u, huv, hug⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := U) (p := 2) isOpen_univ hV.contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)
  have hval_sq : ‖W1p.value u‖ ^ 2 = ∫ x in Ω, V x ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq u]
    exact integral_congr_ae (huv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgrad_sq : ‖W1p.gradient u‖ ^ 2 = ∫ x in Ω, ‖gradient V x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
    exact integral_congr_ae (hug.mono fun x hx ↦ by dsimp only; rw [hx])
  have h23_eq : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        |(W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (2 / 3 : ℝ) =
      ∫ x in Ω, |V x| ^ (2 / 3 : ℝ) :=
    integral_congr_ae (huv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hu_bound := hbound u
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval_sq, hgrad_sq, h23_eq] at hu_bound
  have hint43 : Integrable (fun x ↦ |V x| ^ (4 / 3 : ℝ)) (volume.restrict Ω) :=
    (((hV.continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn).integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have hhold : ∫ x in Ω, |V x| ^ (2 / 3 : ℝ) ≤
      Real.sqrt (volume.real Ω) * Real.sqrt (∫ x in Ω, |V x| ^ (4 / 3 : ℝ)) := by
    simpa only [Measure.real_def, Measure.restrict_apply_univ] using
      integral_rpow_two_thirds_le_holder (μ := volume.restrict Ω) hint43
  have hI_nn : 0 ≤ ∫ x in Ω, |V x| ^ (2 / 3 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hJ_nn : 0 ≤ ∫ x in Ω, |V x| ^ (4 / 3 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hcube : (∫ x in Ω, |V x| ^ (2 / 3 : ℝ)) ^ 3 ≤
      (volume.real Ω) ^ (3 / 2 : ℝ) * (∫ x in Ω, |V x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    calc (∫ x in Ω, |V x| ^ (2 / 3 : ℝ)) ^ 3
      _ ≤ (Real.sqrt (volume.real Ω) * Real.sqrt (∫ x in Ω, |V x| ^ (4 / 3 : ℝ))) ^ 3 :=
          pow_le_pow_left₀ hI_nn hhold 3
      _ = (Real.sqrt (volume.real Ω)) ^ 3 * (Real.sqrt (∫ x in Ω, |V x| ^ (4 / 3 : ℝ))) ^ 3 :=
          mul_pow _ _ 3
      _ = (volume.real Ω) ^ (3 / 2 : ℝ) * (∫ x in Ω, |V x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
            ← Real.rpow_natCast _ 3, ← Real.rpow_mul measureReal_nonneg,
            ← Real.rpow_mul hJ_nn]
          norm_num
  have hc_mul := mul_le_mul_of_nonneg_left hcube hc.le
  linarith

/-- Nonnegative specialization of `exists_ehrling_w12_l2_l43_of_isBoundedLipschitzDomain`, dropping
the absolute value on $V \ge 0$. -/
theorem exists_ehrling_w12_l2_l43_of_nonneg {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ V : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 V →
      (∀ x ∈ Ω, 0 ≤ V x) →
      ∫ x in Ω, V x ^ 2 ≤
        η * (∫ x in Ω, V x ^ 2) + η * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
          c * (volume.real Ω) ^ (3 / 2 : ℝ) *
            (∫ x in Ω, V x ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_ehrling_w12_l2_l43_of_isBoundedLipschitzDomain hn hΩ hη
  refine ⟨c, hc, fun V hV hV_nn ↦ ?_⟩
  have hcongr : ∫ x in Ω, |V x| ^ (4 / 3 : ℝ) = ∫ x in Ω, V x ^ (4 / 3 : ℝ) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by rw [abs_of_nonneg (hV_nn x hx)]
  rw [← hcongr]
  exact hbound V hV

end SobolevEhrling

/-! ### Section 3: Nonnegativity Principle and Winkler's Screened Neumann $L^3$ Estimate -/

section WinklerNeumannL3

private lemma integrableOn_of_continuousOn_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure Ω)) : IntegrableOn φ Ω volume :=
  (hφ.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- The Laplacian `Δ v` of any $C^2$ scalar field $v : \mathbb{R}^n \to \mathbb{R}$ is
continuous. -/
theorem continuous_laplacian_of_contDiff {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (Δ v) := by
  have hfun : Δ v = fderivDivergence (gradient v) :=
    funext fun x ↦ (fderivDivergence_gradient_eq_laplacian hv x).symm
  rw [hfun, fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp (contDiff_gradient (k := 1) hv)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

private lemma gradient_comp_scalar {n : ℕ} {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Differentiable ℝ φ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ g (φ y)) x = g' (φ x) • gradient φ x := by
  have hcomp : HasFDerivAt (fun y ↦ g (φ y)) (g' (φ x) • fderiv ℝ φ x) x :=
    (hg (φ x)).comp_hasFDerivAt x (hφ x).hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [map_smul, toDual_gradient, toDual_gradient, hcomp.fderiv]

private lemma hasDerivAt_neg_min_zero_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(min t 0) ^ 2) (-2 * min s 0) s := by
  have hne : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun r : ℝ ↦ -(min r 0) ^ 2) (-2 * min t 0) t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : (fun r : ℝ ↦ -(min r 0) ^ 2) =ᶠ[𝓝 t] fun r : ℝ ↦ -r ^ 2 :=
        eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦ by
          dsimp only; rw [min_eq_left (le_of_lt hr)]
      have hd : HasDerivAt (fun r : ℝ ↦ -r ^ 2) (-2 * t) t := by
        simpa [mul_comm] using (hasDerivAt_pow 2 t).fun_neg
      rw [min_eq_left hlt.le]
      exact hd.congr_of_eventuallyEq hev
    · have hev : (fun r : ℝ ↦ -(min r 0) ^ 2) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ by
          dsimp only; rw [min_eq_right (le_of_lt hr)]; simp
      rw [min_eq_right hgt.le, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  rcases ne_or_eq s 0 with hs | rfl
  · exact hne s hs
  · refine hasDerivAt_of_hasDerivAt_of_ne hne ?_ ?_
    · exact ((continuous_id.min continuous_const).pow 2).neg.continuousAt
    · exact (continuous_const.mul (continuous_id.min continuous_const)).continuousAt

private lemma contDiff_neg_min_zero_sq : ContDiff ℝ 1 (fun t : ℝ ↦ -(min t 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_neg_min_zero_sq s).differentiableAt, ?_⟩
  have hd : deriv (fun t : ℝ ↦ -(min t 0) ^ 2) = fun s ↦ -2 * min s 0 :=
    funext fun s ↦ (hasDerivAt_neg_min_zero_sq s).deriv
  rw [hd]
  exact continuous_const.mul (continuous_id.min continuous_const)

private lemma eq_zero_on_open_of_integral_eq_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn h (closure Ω))
    (hnn : ∀ x ∈ Ω, 0 ≤ h x) (hint0 : ∫ x in Ω, h x = 0) :
    ∀ x ∈ Ω, h x = 0 := by
  have hint : IntegrableOn h Ω volume := integrableOn_of_continuousOn_closure hbdd hcont
  have hae0 : h =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall hnn))
      hint.integrable).mp hint0
  intro x hx
  by_contra hne
  have hca : ContinuousAt h x := (hcont.mono subset_closure).continuousAt (hopen.mem_nhds hx)
  have hmem : Ω ∩ {y | h y ≠ 0} ∈ 𝓝 x :=
    inter_mem (hopen.mem_nhds hx) (hca.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hmem
  have hpos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
  have hzero : volume (Ω ∩ {y | h y ≠ 0}) = 0 := by
    have h1 : (volume.restrict Ω) {y | h y ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae0
    rwa [Measure.restrict_apply' hopen.measurableSet, inter_comm] at h1
  exact hpos.ne' (measure_mono_null hU_sub hzero)

/-- **Unconditional nonnegativity principle for classical screened Neumann solutions**: on any
bounded open `GaussGreenBundle` domain satisfying `IsGaussGreenBoundaryDomain`, if $\delta > 0$,
$\gamma \ge 0$, $f \ge 0$ on $\Omega$, and $-\Delta \varphi + \delta \varphi = \gamma f$ in
$\Omega$ with $\langle \nabla \varphi, \nu \rangle = 0$ on $\partial\Omega$, then
$\varphi(x) \ge 0$ for all $x \in \overline{\Omega}$. -/
theorem nonneg_of_isClassicalScreenedNeumannSolution {n : ℕ} {D : GaussGreenBundle n}
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ)
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_nn : ∀ x ∈ D.interiorSet, 0 ≤ f x)
    (hφ : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * f x) φ) :
    ∀ x ∈ closure D.interiorSet, 0 ≤ φ x := by
  obtain ⟨hφ2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hφ
  obtain ⟨_, hbd_eq, _, _, _, _, _, hdiv_thm⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have hψφ : ContDiff ℝ 1 (fun y ↦ -(min (φ y) 0) ^ 2) := contDiff_neg_min_zero_sq.comp hφ1
  have hgrad1 : ContDiff ℝ 1 (gradient φ) := contDiff_gradient (k := 1) hφ2
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (-(min (φ y) 0) ^ 2) • gradient φ y
  obtain ⟨hint_div, _, hgreen⟩ := hdiv_thm F (hψφ.smul hgrad1)
  have hbnd0 : ∫ x in frontier D.interiorSet,
      ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hbd_eq]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      dsimp only [F]
      rw [real_inner_smul_left, hbc x hx, mul_zero]
  have hdiv0 : ∫ x in D.interiorSet, fderivDivergence F x = 0 := hgreen.trans hbnd0
  have hpt : ∀ x ∈ D.interiorSet,
      δ * (-(min (φ x) 0) ^ 3) ≤ fderivDivergence F x := by
    intro x hx
    have hgrad_ψ : gradient (fun y ↦ -(min (φ y) 0) ^ 2) x =
        (-2 * min (φ x) 0) • gradient φ x :=
      gradient_comp_scalar hasDerivAt_neg_min_zero_sq (hφ1.differentiable one_ne_zero) x
    have hdiv_x : fderivDivergence F x =
        (-2 * min (φ x) 0) * ‖gradient φ x‖ ^ 2 + (-(min (φ x) 0) ^ 2) * Δ φ x := by
      dsimp only [F]
      rw [fderivDivergence_smul_eq hψφ hgrad1 x, hgrad_ψ, real_inner_smul_left,
        real_inner_self_eq_norm_sq, fderivDivergence_gradient_eq_laplacian hφ2 x]
    have hlap_x : Δ φ x = δ * φ x - γ * f x := by linarith [hpde x hx]
    have hmin_cub : -(min (φ x) 0) ^ 2 * φ x = -(min (φ x) 0) ^ 3 := by
      rcases le_total (φ x) 0 with hle | hge
      · rw [min_eq_left hle]; ring
      · rw [min_eq_right hge]; ring
    have h1 : 0 ≤ (-2 * min (φ x) 0) * ‖gradient φ x‖ ^ 2 :=
      mul_nonneg (by linarith [min_le_right (φ x) 0]) (sq_nonneg _)
    have h2 : 0 ≤ γ * (min (φ x) 0) ^ 2 * f x :=
      mul_nonneg (mul_nonneg hγ (sq_nonneg _)) (hf_nn x hx)
    rw [hdiv_x, hlap_x]
    have halg : (-(min (φ x) 0) ^ 2) * (δ * φ x - γ * f x) =
        δ * (-(min (φ x) 0) ^ 2 * φ x) + γ * (min (φ x) 0) ^ 2 * f x := by ring
    rw [halg, hmin_cub]
    linarith
  have hneg_cub_nn : ∀ x ∈ D.interiorSet, 0 ≤ δ * (-(min (φ x) 0) ^ 3) := fun x _ ↦ by
    have hm : min (φ x) 0 ≤ 0 := min_le_right (φ x) 0
    have hcub : (min (φ x) 0) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (min (φ x) 0)]
    exact mul_nonneg hδ.le (neg_nonneg.mpr hcub)
  have hcont_cub : Continuous fun x ↦ δ * (-(min (φ x) 0) ^ 3) :=
    continuous_const.mul (((hφ2.continuous.min continuous_const).pow 3).neg)
  have hint_cub : IntegrableOn (fun x ↦ δ * (-(min (φ x) 0) ^ 3)) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd hcont_cub.continuousOn
  have hle0 : ∫ x in D.interiorSet, δ * (-(min (φ x) 0) ^ 3) ≤ 0 :=
    (setIntegral_mono_on hint_cub hint_div hopen.measurableSet hpt).trans_eq hdiv0
  have heq0 : ∫ x in D.interiorSet, δ * (-(min (φ x) 0) ^ 3) = 0 :=
    le_antisymm hle0 (setIntegral_nonneg hopen.measurableSet hneg_cub_nn)
  have hvan : ∀ x ∈ D.interiorSet, δ * (-(min (φ x) 0) ^ 3) = 0 :=
    eq_zero_on_open_of_integral_eq_zero hopen hbdd hcont_cub.continuousOn hneg_cub_nn heq0
  have hφ_int : ∀ x ∈ D.interiorSet, 0 ≤ φ x := by
    intro x hx
    have h1 := hvan x hx
    have h2 : min (φ x) 0 = 0 := by
      have h3 : (min (φ x) 0) ^ 3 = 0 := by nlinarith
      exact eq_zero_of_pow_eq_zero h3
    linarith [min_le_left (φ x) 0]
  have hsub : D.interiorSet ⊆ φ ⁻¹' Ici 0 := fun x hx ↦ hφ_int x hx
  exact (closure_minimal hsub (isClosed_Ici.preimage hφ2.continuous))

/-- **Gauss--Green integration by parts under homogeneous Neumann boundary conditions**: on any
bounded open `GaussGreenBundle` domain satisfying `IsGaussGreenBoundaryDomain`, every
$\psi \in C^1(\mathbb{R}^n)$ and $\varphi \in C^2(\mathbb{R}^n)$ with
$\langle \nabla \varphi, \nu \rangle = 0$ on $\partial\Omega$ satisfy
$\int_\Omega \langle \nabla \psi, \nabla \varphi \rangle\,dx + \int_\Omega \psi\,\Delta \varphi\,dx
= 0$. -/
theorem integral_gaussGreen_test_eq_zero {n : ℕ} {D : GaussGreenBundle n}
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 2 φ)
    (hbc : ∀ x ∈ D.boundarySet, ⟪gradient φ x, D.outwardNormal x⟫_ℝ = 0) :
    (∫ x in D.interiorSet, ⟪gradient ψ x, gradient φ x⟫_ℝ) +
      ∫ x in D.interiorSet, ψ x * Δ φ x = 0 := by
  obtain ⟨_, hbd_eq, _, _, _, _, _, hdiv_thm⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hgrad1 : ContDiff ℝ 1 (gradient φ) := contDiff_gradient (k := 1) hφ
  obtain ⟨_, _, hgreen⟩ := hdiv_thm (fun y ↦ ψ y • gradient φ y) (hψ.smul hgrad1)
  have hbnd0 : ∫ x in frontier D.interiorSet,
      ⟪ψ x • gradient φ x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hbd_eq]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [real_inner_smul_left, hbc x hx, mul_zero]
  have hint_g : IntegrableOn (fun x ↦ ⟪gradient ψ x, gradient φ x⟫_ℝ) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd
      ((contDiff_gradient (k := 0) hψ).continuous.inner (𝕜 := ℝ) hgrad1.continuous).continuousOn
  have hint_l : IntegrableOn (fun x ↦ ψ x * Δ φ x) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd
      (hψ.continuous.mul (continuous_laplacian_of_contDiff hφ)).continuousOn
  rw [← integral_add hint_g hint_l]
  refine (setIntegral_congr_fun hopen.measurableSet fun x _ ↦ ?_).trans (hgreen.trans hbnd0)
  rw [fderivDivergence_smul_eq hψ hgrad1 x, fderivDivergence_gradient_eq_laplacian hφ x]

/-- **Gauss--Green $L^2(\Omega)$ stability for classical screened Neumann solutions**: on any
bounded open `GaussGreenBundle` domain satisfying `IsGaussGreenBoundaryDomain`, if $\delta > 0$,
$f^2 \in L^1(\Omega)$, and $-\Delta \varphi + \delta \varphi = \gamma f$ in $\Omega$ with
$\langle \nabla \varphi, \nu \rangle = 0$ on $\partial\Omega$, then
$\int_\Omega \varphi^2 \le \frac{\gamma^2}{\delta^2} \int_\Omega f^2$. -/
theorem integral_sq_le_of_isClassicalScreenedNeumannSolution_gaussGreen {n : ℕ}
    {D : GaussGreenBundle n} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {δ γ : ℝ} (hδ : 0 < δ) {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D.interiorSet volume)
    (hφ : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * f x) φ) :
    ∫ x in D.interiorSet, φ x ^ 2 ≤ (γ ^ 2 / δ ^ 2) * ∫ x in D.interiorSet, f x ^ 2 := by
  obtain ⟨hφ2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have hgreen := integral_gaussGreen_test_eq_zero hopen hbdd hgg hφ1 hφ2 hbc
  have hint_lap : IntegrableOn (fun x ↦ φ x * Δ φ x) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd
      (hφ1.continuous.mul (continuous_laplacian_of_contDiff hφ2)).continuousOn
  have hint_φ2 : IntegrableOn (fun x ↦ φ x ^ 2) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd (hφ2.continuous.pow 2).continuousOn
  have hgrad_eq : ∫ x in D.interiorSet, ⟪gradient φ x, gradient φ x⟫_ℝ =
      ∫ x in D.interiorSet, ‖gradient φ x‖ ^ 2 :=
    setIntegral_congr_fun hopen.measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _
  have henergy : (∫ x in D.interiorSet, ‖gradient φ x‖ ^ 2) +
      δ * ∫ x in D.interiorSet, φ x ^ 2 = ∫ x in D.interiorSet, φ x * (γ * f x) := by
    calc (∫ x in D.interiorSet, ‖gradient φ x‖ ^ 2) + δ * ∫ x in D.interiorSet, φ x ^ 2
      _ = (∫ x in D.interiorSet, -(φ x * Δ φ x)) + ∫ x in D.interiorSet, δ * φ x ^ 2 := by
          rw [integral_neg, integral_const_mul]; linarith [hgreen, hgrad_eq]
      _ = ∫ x in D.interiorSet, (-(φ x * Δ φ x) + δ * φ x ^ 2) :=
          (integral_add hint_lap.neg (hint_φ2.const_mul δ)).symm
      _ = ∫ x in D.interiorSet, φ x * (-Δ φ x + δ * φ x) :=
          setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ by ring
      _ = ∫ x in D.interiorSet, φ x * (γ * f x) :=
          setIntegral_congr_fun hopen.measurableSet fun x hx ↦ by rw [hpde x hx]
  have hint_rhs_prod : IntegrableOn (fun x ↦ φ x * (γ * f x)) D.interiorSet volume := by
    have hcont : IntegrableOn (fun x ↦ φ x * (-Δ φ x + δ * φ x)) D.interiorSet volume :=
      integrableOn_of_continuousOn_closure hbdd
        (hφ2.continuous.mul ((continuous_laplacian_of_contDiff hφ2).neg.add
          (continuous_const.mul hφ2.continuous))).continuousOn
    exact hcont.congr_fun (fun x hx ↦ by dsimp only; rw [hpde x hx]) hopen.measurableSet
  have hyoung : ∀ x ∈ D.interiorSet,
      φ x * (γ * f x) ≤ (γ ^ 2 / (2 * δ)) * f x ^ 2 + (δ / 2) * φ x ^ 2 := fun x _ ↦ by
    have hnn : 0 ≤ (δ * φ x - γ * f x) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (γ ^ 2 / (2 * δ)) * f x ^ 2 + (δ / 2) * φ x ^ 2 - φ x * (γ * f x) =
        (δ * φ x - γ * f x) ^ 2 / (2 * δ) := by field_simp; ring
    linarith
  have hmono : ∫ x in D.interiorSet, φ x * (γ * f x) ≤
      (γ ^ 2 / (2 * δ)) * (∫ x in D.interiorSet, f x ^ 2) +
        (δ / 2) * ∫ x in D.interiorSet, φ x ^ 2 := by
    calc ∫ x in D.interiorSet, φ x * (γ * f x)
      _ ≤ ∫ x in D.interiorSet, ((γ ^ 2 / (2 * δ)) * f x ^ 2 + (δ / 2) * φ x ^ 2) :=
          setIntegral_mono_on hint_rhs_prod
            ((hf2.const_mul (γ ^ 2 / (2 * δ))).fun_add (hint_φ2.const_mul (δ / 2)))
            hopen.measurableSet hyoung
      _ = (γ ^ 2 / (2 * δ)) * (∫ x in D.interiorSet, f x ^ 2) +
            (δ / 2) * ∫ x in D.interiorSet, φ x ^ 2 := by
          rw [integral_add (hf2.const_mul _) (hint_φ2.const_mul _),
            integral_const_mul, integral_const_mul]
  have hgrad_nn : 0 ≤ ∫ x in D.interiorSet, ‖gradient φ x‖ ^ 2 :=
    setIntegral_nonneg hopen.measurableSet fun _ _ ↦ sq_nonneg _
  have hhalf : (δ / 2) * ∫ x in D.interiorSet, φ x ^ 2 ≤
      (γ ^ 2 / (2 * δ)) * ∫ x in D.interiorSet, f x ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 / δ)
  calc ∫ x in D.interiorSet, φ x ^ 2
    _ = (2 / δ) * ((δ / 2) * ∫ x in D.interiorSet, φ x ^ 2) := by field_simp
    _ ≤ (2 / δ) * ((γ ^ 2 / (2 * δ)) * ∫ x in D.interiorSet, f x ^ 2) := hmul
    _ = (γ ^ 2 / δ ^ 2) * ∫ x in D.interiorSet, f x ^ 2 := by field_simp

private lemma hasDerivAt_posPart_rpow_three_halves (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * Real.sqrt (max s 0)) s := by
  have hne : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun r : ℝ ↦ (max r 0) ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * Real.sqrt (max t 0)) t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : (fun r : ℝ ↦ (max r 0) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦ by
          dsimp only; rw [max_eq_right (le_of_lt hr), Real.zero_rpow (by norm_num)]
      rw [max_eq_right hlt.le, Real.sqrt_zero, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun r : ℝ ↦ (max r 0) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun r : ℝ ↦ r ^ (3 / 2 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ by
          dsimp only; rw [max_eq_left (le_of_lt hr)]
      have hd := Real.hasDerivAt_rpow_const (x := t) (p := 3 / 2) (Or.inl hgt.ne')
      have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow] at hd
      rw [max_eq_left hgt.le]
      exact hd.congr_of_eventuallyEq hev
  rcases ne_or_eq s 0 with hs | rfl
  · exact hne s hs
  · refine hasDerivAt_of_hasDerivAt_of_ne hne ?_ ?_
    · exact ((continuous_id.max continuous_const).rpow_const
        fun _ ↦ Or.inr (by norm_num)).continuousAt
    · exact (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_id.max continuous_const))).continuousAt

/-- Regularity of the positive $3/2$-power: for every $C^1(\mathbb{R}^n)$ scalar function $\varphi$,
the composition $x \mapsto (\max(\varphi(x), 0))^{3/2}$ belongs to $C^1(\mathbb{R}^n)$ even across
the zero set of $\varphi$. -/
theorem contDiff_posPart_rpow_three_halves {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun x ↦ (max (φ x) 0) ^ (3 / 2 : ℝ)) := by
  have h1d : ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ (3 / 2 : ℝ)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_posPart_rpow_three_halves s).differentiableAt, ?_⟩
    have hd : deriv (fun t : ℝ ↦ (max t 0) ^ (3 / 2 : ℝ)) =
        fun s ↦ (3 / 2 : ℝ) * Real.sqrt (max s 0) :=
      funext fun s ↦ (hasDerivAt_posPart_rpow_three_halves s).deriv
    rw [hd]
    exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
  exact h1d.comp hφ

/-- Pointwise gradient formula for $(\max(\varphi, 0))^{3/2}$:
$\nabla((\max(\varphi, 0))^{3/2})(x) = \frac{3}{2}\sqrt{\max(\varphi(x), 0)}\,\nabla\varphi(x)$. -/
theorem gradient_posPart_rpow_three_halves {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ (max (φ y) 0) ^ (3 / 2 : ℝ)) x =
      ((3 / 2 : ℝ) * Real.sqrt (max (φ x) 0)) • gradient φ x :=
  gradient_comp_scalar hasDerivAt_posPart_rpow_three_halves (hφ.differentiable one_ne_zero) x

/-- Pointwise squared gradient norm of $(\max(\varphi, 0))^{3/2}$:
$\|\nabla((\max(\varphi, 0))^{3/2})(x)\|^2 =
\frac{9}{4}\max(\varphi(x), 0)\,\|\nabla\varphi(x)\|^2$. -/
theorem norm_sq_gradient_posPart_rpow_three_halves {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun y ↦ (max (φ y) 0) ^ (3 / 2 : ℝ)) x‖ ^ 2 =
      (9 / 4 : ℝ) * max (φ x) 0 * ‖gradient φ x‖ ^ 2 := by
  rw [gradient_posPart_rpow_three_halves hφ x, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, mul_pow, Real.sq_sqrt (le_max_right (φ x) 0)]
  ring

/-- **Winkler's $\varphi^{3/2}$ gradient estimate**: for any classical screened Neumann solution
$-\Delta \varphi + \delta \varphi = \gamma f$ on a bounded open Gauss--Green domain ($\delta > 0$,
$\gamma \ge 0$, $f \ge 0$, $f^3 \in L^1(\Omega)$),
$\int_\Omega \|\nabla((\max(\varphi, 0))^{3/2})\|^2 \le \frac{2\gamma^3}{3\delta^2} \int_\Omega
f^3$. -/
theorem integral_grad_rpow_three_halves_sq_le_of_isClassicalScreenedNeumannSolution {n : ℕ}
    {D : GaussGreenBundle n} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ)
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_nn : ∀ x ∈ D.interiorSet, 0 ≤ f x)
    (hf3 : IntegrableOn (fun x ↦ f x ^ 3) D.interiorSet volume)
    (hφ : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * f x) φ) :
    ∫ x in D.interiorSet, ‖gradient (fun y ↦ (max (φ y) 0) ^ (3 / 2 : ℝ)) x‖ ^ 2 ≤
      (2 * γ ^ 3 / (3 * δ ^ 2)) * ∫ x in D.interiorSet, f x ^ 3 := by
  have hφ_nn := nonneg_of_isClassicalScreenedNeumannSolution hopen hbdd hgg hδ hγ hf_nn hφ
  obtain ⟨hφ2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have hgreen := integral_gaussGreen_test_eq_zero hopen hbdd hgg (hφ1.pow 2) hφ2 hbc
  have hint_lap : IntegrableOn (fun x ↦ φ x ^ 2 * Δ φ x) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd
      ((hφ1.continuous.pow 2).mul (continuous_laplacian_of_contDiff hφ2)).continuousOn
  have hint_φ3 : IntegrableOn (fun x ↦ φ x ^ 3) D.interiorSet volume :=
    integrableOn_of_continuousOn_closure hbdd (hφ2.continuous.pow 3).continuousOn
  have hg_eq : ∫ x in D.interiorSet, ⟪gradient (fun y ↦ φ y ^ 2) x, gradient φ x⟫_ℝ =
      ∫ x in D.interiorSet, 2 * φ x * ‖gradient φ x‖ ^ 2 :=
    setIntegral_congr_fun hopen.measurableSet fun x _ ↦ by
      have hgsq : gradient (fun y ↦ φ y ^ 2) x = (2 * φ x) • gradient φ x :=
        gradient_comp_scalar (fun s ↦ by simpa using hasDerivAt_pow 2 s)
          (hφ1.differentiable one_ne_zero) x
      rw [hgsq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have htest : (∫ x in D.interiorSet, 2 * φ x * ‖gradient φ x‖ ^ 2) +
      δ * ∫ x in D.interiorSet, φ x ^ 3 = ∫ x in D.interiorSet, γ * φ x ^ 2 * f x := by
    calc (∫ x in D.interiorSet, 2 * φ x * ‖gradient φ x‖ ^ 2) +
          δ * ∫ x in D.interiorSet, φ x ^ 3
      _ = (∫ x in D.interiorSet, -(φ x ^ 2 * Δ φ x)) + ∫ x in D.interiorSet, δ * φ x ^ 3 := by
          rw [integral_neg, integral_const_mul]; linarith [hgreen, hg_eq]
      _ = ∫ x in D.interiorSet, (-(φ x ^ 2 * Δ φ x) + δ * φ x ^ 3) :=
          (integral_add hint_lap.neg (hint_φ3.const_mul δ)).symm
      _ = ∫ x in D.interiorSet, φ x ^ 2 * (-Δ φ x + δ * φ x) :=
          setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ by ring
      _ = ∫ x in D.interiorSet, γ * φ x ^ 2 * f x :=
          setIntegral_congr_fun hopen.measurableSet fun x hx ↦ by rw [hpde x hx]; ring
  have hint_prod : IntegrableOn (fun x ↦ γ * φ x ^ 2 * f x) D.interiorSet volume := by
    have hcont : IntegrableOn (fun x ↦ φ x ^ 2 * (-Δ φ x + δ * φ x)) D.interiorSet volume :=
      integrableOn_of_continuousOn_closure hbdd
        ((hφ2.continuous.pow 2).mul ((continuous_laplacian_of_contDiff hφ2).neg.add
          (continuous_const.mul hφ2.continuous))).continuousOn
    exact hcont.congr_fun (fun x hx ↦ by dsimp only; rw [hpde x hx]; ring) hopen.measurableSet
  have hyoung : ∀ x ∈ D.interiorSet,
      γ * φ x ^ 2 * f x ≤ (δ / 2) * φ x ^ 3 + (16 * γ ^ 3 / (27 * δ ^ 2)) * f x ^ 3 := by
    intro x hx
    have ha : 0 ≤ φ x := hφ_nn x (subset_closure hx)
    have hb : 0 ≤ f x := hf_nn x hx
    have hnn : 0 ≤ (3 * δ * φ x - 4 * γ * f x) ^ 2 * (6 * δ * φ x + 4 * γ * f x) /
        (108 * δ ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
    have hid : (δ / 2) * φ x ^ 3 + (16 * γ ^ 3 / (27 * δ ^ 2)) * f x ^ 3 - γ * φ x ^ 2 * f x =
        (3 * δ * φ x - 4 * γ * f x) ^ 2 * (6 * δ * φ x + 4 * γ * f x) / (108 * δ ^ 2) := by
      field_simp; ring
    linarith
  have hmono : ∫ x in D.interiorSet, γ * φ x ^ 2 * f x ≤
      (δ / 2) * (∫ x in D.interiorSet, φ x ^ 3) +
        (16 * γ ^ 3 / (27 * δ ^ 2)) * ∫ x in D.interiorSet, f x ^ 3 := by
    calc ∫ x in D.interiorSet, γ * φ x ^ 2 * f x
      _ ≤ ∫ x in D.interiorSet, ((δ / 2) * φ x ^ 3 + (16 * γ ^ 3 / (27 * δ ^ 2)) * f x ^ 3) :=
          setIntegral_mono_on hint_prod
            ((hint_φ3.const_mul (δ / 2)).fun_add (hf3.const_mul (16 * γ ^ 3 / (27 * δ ^ 2))))
            hopen.measurableSet hyoung
      _ = (δ / 2) * (∫ x in D.interiorSet, φ x ^ 3) +
            (16 * γ ^ 3 / (27 * δ ^ 2)) * ∫ x in D.interiorSet, f x ^ 3 := by
          rw [integral_add (hint_φ3.const_mul _) (hf3.const_mul _),
            integral_const_mul, integral_const_mul]
  have hφ3_nn : 0 ≤ ∫ x in D.interiorSet, φ x ^ 3 :=
    setIntegral_nonneg hopen.measurableSet fun x hx ↦ pow_nonneg (hφ_nn x (subset_closure hx)) 3
  have h2_le : ∫ x in D.interiorSet, 2 * φ x * ‖gradient φ x‖ ^ 2 ≤
      (16 * γ ^ 3 / (27 * δ ^ 2)) * ∫ x in D.interiorSet, f x ^ 3 := by nlinarith
  have hrew : ∫ x in D.interiorSet, ‖gradient (fun y ↦ (max (φ y) 0) ^ (3 / 2 : ℝ)) x‖ ^ 2 =
      (9 / 8 : ℝ) * ∫ x in D.interiorSet, 2 * φ x * ‖gradient φ x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    rw [norm_sq_gradient_posPart_rpow_three_halves hφ1 x,
      max_eq_left (hφ_nn x (subset_closure hx))]
    ring
  rw [hrew]
  calc (9 / 8 : ℝ) * ∫ x in D.interiorSet, 2 * φ x * ‖gradient φ x‖ ^ 2
    _ ≤ (9 / 8 : ℝ) * ((16 * γ ^ 3 / (27 * δ ^ 2)) * ∫ x in D.interiorSet, f x ^ 3) :=
        mul_le_mul_of_nonneg_left h2_le (by norm_num)
    _ = (2 * γ ^ 3 / (3 * δ ^ 2)) * ∫ x in D.interiorSet, f x ^ 3 := by ring

/-- Explicit algebraic combination $\tilde{c} = 2 c_{\mathrm{Ehr}} |\Omega|^{3/2} \gamma^3 /
\delta^3$ appearing in Winkler's screened Neumann $L^3$ estimate. -/
def winklerNeumannL3Const (cEhrling vol δ γ : ℝ) : ℝ :=
  2 * cEhrling * vol ^ (3 / 2 : ℝ) * (γ ^ 3 / δ ^ 3)

/-- Definitional unfolding of `winklerNeumannL3Const`. -/
theorem winklerNeumannL3Const_def (cEhrling vol δ γ : ℝ) :
    winklerNeumannL3Const cEhrling vol δ γ =
      2 * cEhrling * vol ^ (3 / 2 : ℝ) * (γ ^ 3 / δ ^ 3) := by rfl

/-- Evaluation formula for `winklerNeumannL3Const`. -/
@[grind =] theorem winklerNeumannL3Const_apply (cEhrling vol δ γ : ℝ) :
    winklerNeumannL3Const cEhrling vol δ γ =
      2 * cEhrling * vol ^ (3 / 2 : ℝ) * (γ ^ 3 / δ ^ 3) := by rfl

/-- Positivity of `winklerNeumannL3Const` when all parameters are strictly positive. -/
theorem winklerNeumannL3Const_pos {cEhrling vol δ γ : ℝ} (hc : 0 < cEhrling) (hvol : 0 < vol)
    (hδ : 0 < δ) (hγ : 0 < γ) : 0 < winklerNeumannL3Const cEhrling vol δ γ := by
  rw [winklerNeumannL3Const_apply]
  have _h1 : 0 < vol ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hvol _
  positivity

/-- **Winkler's screened Neumann $L^3$ estimate on bounded Lipschitz Gauss--Green domains**:
for every $n > 0$, every bounded Lipschitz domain $D$ satisfying `IsGaussGreenBoundaryDomain`,
and every $\delta, \gamma > 0$, there exists a constant $\tilde{c} > 0$, independent of $f$ and
$\varphi$, such that every classical solution of $-\Delta \varphi + \delta \varphi = \gamma f$
with homogeneous Neumann boundary condition and $f \ge 0$, $f^2, f^3 \in L^1(\Omega)$ satisfies
$\int_\Omega \varphi^3 \le \frac{2\gamma^3}{3\delta^2}\int_\Omega f^3 +
\tilde{c}\bigl(\int_\Omega f^2\bigr)^{3/2}$. -/
theorem exists_winkler_neumann_l3_const {n : ℕ} (hn : 0 < n) {D : GaussGreenBundle n}
    (hLip : IsBoundedLipschitzDomain D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ cTilde : ℝ, 0 < cTilde ∧
      ∀ (f φ : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ x ∈ D.interiorSet, 0 ≤ f x) →
        IntegrableOn (fun x ↦ f x ^ 2) D.interiorSet volume →
        IntegrableOn (fun x ↦ f x ^ 3) D.interiorSet volume →
        IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * f x) φ →
        ∫ x in D.interiorSet, φ x ^ 3 ≤
          (2 * γ ^ 3 / (3 * δ ^ 2)) * (∫ x in D.interiorSet, f x ^ 3) +
            cTilde * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) := by
  have hopen : IsOpen D.interiorSet := hLip.isOpen
  have hbdd : Bornology.IsBounded D.interiorSet := (isBoundedLipschitzDomain_iff.mp hLip).1
  obtain ⟨c, hc, hehr⟩ :=
    exists_ehrling_w12_l2_l43_of_isBoundedLipschitzDomain hn hLip (by norm_num : (0 : ℝ) < 1 / 2)
  let c₀ : ℝ := winklerNeumannL3Const c (volume.real D.interiorSet) δ γ
  refine ⟨max c₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun f φ hf_nn hf2 hf3 hφ ↦ ?_⟩
  have hφ_nn := nonneg_of_isClassicalScreenedNeumannSolution hopen hbdd hgg hδ hγ.le hf_nn hφ
  have hφ1 : ContDiff ℝ 1 φ := (isClassicalScreenedNeumannSolution_iff.mp hφ).1.of_le (by norm_num)
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (max (φ x) 0) ^ (3 / 2 : ℝ)
  have hV_c1 : ContDiff ℝ 1 V := contDiff_posPart_rpow_three_halves hφ1
  have hV_ehr := hehr V hV_c1
  have hV2_eq : ∫ x in D.interiorSet, V x ^ 2 = ∫ x in D.interiorSet, φ x ^ 3 := by
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    have hnn : 0 ≤ φ x := hφ_nn x (subset_closure hx)
    dsimp only [V]
    rw [max_eq_left hnn, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, ← Real.rpow_natCast _ 3]
    norm_num
  have hV43_eq : ∫ x in D.interiorSet, |V x| ^ (4 / 3 : ℝ) = ∫ x in D.interiorSet, φ x ^ 2 := by
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    have hnn : 0 ≤ φ x := hφ_nn x (subset_closure hx)
    dsimp only [V]
    rw [max_eq_left hnn, abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
      ← Real.rpow_natCast _ 2]
    norm_num
  rw [hV2_eq, hV43_eq] at hV_ehr
  have _hstep1 : ∫ x in D.interiorSet, φ x ^ 3 ≤
      (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2) +
        2 * c * (volume.real D.interiorSet) ^ (3 / 2 : ℝ) *
          (∫ x in D.interiorSet, φ x ^ 2) ^ (3 / 2 : ℝ) := by linarith
  have hgrad_le :=
    integral_grad_rpow_three_halves_sq_le_of_isClassicalScreenedNeumannSolution hopen hbdd hgg
      hδ hγ.le hf_nn hf3 hφ
  have hl2_le :=
    integral_sq_le_of_isClassicalScreenedNeumannSolution_gaussGreen hopen hbdd hgg hδ hf2 hφ
  have hφ2_nn : 0 ≤ ∫ x in D.interiorSet, φ x ^ 2 :=
    setIntegral_nonneg hopen.measurableSet fun _ _ ↦ sq_nonneg _
  have hf2_nn : 0 ≤ ∫ x in D.interiorSet, f x ^ 2 :=
    setIntegral_nonneg hopen.measurableSet fun _ _ ↦ sq_nonneg _
  have hrpow_le : (∫ x in D.interiorSet, φ x ^ 2) ^ (3 / 2 : ℝ) ≤
      (γ ^ 3 / δ ^ 3) * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) := by
    calc (∫ x in D.interiorSet, φ x ^ 2) ^ (3 / 2 : ℝ)
      _ ≤ ((γ ^ 2 / δ ^ 2) * ∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hφ2_nn hl2_le (by norm_num)
      _ = (γ ^ 2 / δ ^ 2) ^ (3 / 2 : ℝ) * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by positivity) hf2_nn
      _ = (γ ^ 3 / δ ^ 3) * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) := by
          congr 1
          rw [Real.div_rpow (sq_nonneg γ) (sq_nonneg δ),
            ← Real.rpow_natCast γ 2, ← Real.rpow_natCast δ 2,
            ← Real.rpow_mul hγ.le, ← Real.rpow_mul hδ.le,
            ← Real.rpow_natCast γ 3, ← Real.rpow_natCast δ 3]
          norm_num
  have hcoeff_nn : 0 ≤ 2 * c * (volume.real D.interiorSet) ^ (3 / 2 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg measureReal_nonneg _)
  have hterm2 : 2 * c * (volume.real D.interiorSet) ^ (3 / 2 : ℝ) *
      (∫ x in D.interiorSet, φ x ^ 2) ^ (3 / 2 : ℝ) ≤
      max c₀ 1 * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) := by
    calc 2 * c * (volume.real D.interiorSet) ^ (3 / 2 : ℝ) *
          (∫ x in D.interiorSet, φ x ^ 2) ^ (3 / 2 : ℝ)
      _ ≤ 2 * c * (volume.real D.interiorSet) ^ (3 / 2 : ℝ) *
            ((γ ^ 3 / δ ^ 3) * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le hcoeff_nn
      _ = c₀ * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) := by
          dsimp only [c₀]; rw [winklerNeumannL3Const_apply]; ring
      _ ≤ max c₀ 1 * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left c₀ 1) (Real.rpow_nonneg hf2_nn _)
  linarith

/-- **Winkler's screened Neumann $L^3$ estimate on smooth $C^{2,\theta}$ Neumann domains**:
specialization of `exists_winkler_neumann_l3_const` to any `IsSmoothNeumannDomain θ D` and
nonnegative continuous sources $f \in C^0(\overline{\Omega})$. -/
theorem IsSmoothNeumannDomain.exists_winkler_neumann_l3_const {n : ℕ} {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ cTilde : ℝ, 0 < cTilde ∧
      ∀ (f φ : EuclideanSpace ℝ (Fin n) → ℝ),
        ContinuousOn f (closure D.interiorSet) →
        (∀ x ∈ D.interiorSet, 0 ≤ f x) →
        IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * f x) φ →
        ∫ x in D.interiorSet, φ x ^ 3 ≤
          (2 * γ ^ 3 / (3 * δ ^ 2)) * (∫ x in D.interiorSet, f x ^ 3) +
            cTilde * (∫ x in D.interiorSet, f x ^ 2) ^ (3 / 2 : ℝ) := by
  have hn : 0 < n := by have := hD.two_le_dim; omega
  obtain ⟨cTilde, hcTilde, hbound⟩ :=
    PaperLib.StarShapedSobolev.exists_winkler_neumann_l3_const hn
      (IsSmoothNeumannDomain.isBoundedLipschitzDomain hD) hD.isGaussGreen hδ hγ
  refine ⟨cTilde, hcTilde, fun f φ hf_cont hf_nn hφ ↦ ?_⟩
  exact hbound f φ hf_nn
    (integrableOn_of_continuousOn_closure hD.isBounded (hf_cont.pow 2))
    (integrableOn_of_continuousOn_closure hD.isBounded (hf_cont.pow 3)) hφ

private lemma isClassicalScreenedNeumannSolution_const {n : ℕ} (D : GaussGreenBundle n)
    {δ c₀ g₀ : ℝ} (h : δ * c₀ = g₀) :
    IsClassicalScreenedNeumannSolution D δ (fun _ ↦ g₀) (fun _ ↦ c₀) := by
  have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) = fun _ ↦ 0 := by
    funext x
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    simp
  rw [isClassicalScreenedNeumannSolution_iff]
  refine ⟨contDiff_const, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [← fderivDivergence_gradient_eq_laplacian contDiff_const x, hgrad0, fderivDivergence_apply]
    simp [h]
  · rw [hgrad0]; simp

/- Positive witness on `unitBallNeumannDomain n` ($n \ge 2$): for every $\delta, \gamma > 0$,
the constant function $\varphi \equiv \gamma / \delta$ solves the screened Neumann problem with
source $f \equiv 1$ and satisfies $\int_{B(0, 1)} \varphi^3 > 0$. -/
example {n : ℕ} (hn : 2 ≤ n) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IsSmoothNeumannDomain (1 / 2) (unitBallNeumannDomain n) ∧
      IsClassicalScreenedNeumannSolution (unitBallNeumannDomain n) δ
        (fun _ ↦ γ * (1 : ℝ)) (fun _ ↦ γ / δ) ∧
      0 < ∫ _ in (unitBallNeumannDomain n).interiorSet, (γ / δ) ^ 3 := by
  refine ⟨isSmoothNeumannDomain_unitBallNeumannDomain hn (by norm_num) (by norm_num),
    isClassicalScreenedNeumannSolution_const _ (by rw [mul_one, mul_div_cancel₀ γ hδ.ne']), ?_⟩
  rw [unitBallNeumannDomain_interiorSet, setIntegral_const, smul_eq_mul]
  have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  positivity

/-- Sharpness counterexample for the nonnegativity principle at $\delta = 0$: on
`unitBallNeumannDomain n` ($n \ge 2$) with nonnegative source $f \equiv 0$, the negative constant
$\varphi \equiv -1$ solves the unscreened Neumann problem ($\delta = 0$) yet violates
$\varphi(0) \ge 0$. -/
theorem not_nonneg_of_isClassicalScreenedNeumannSolution_at_zero {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsSmoothNeumannDomain (1 / 2) (unitBallNeumannDomain n) ∧
      IsClassicalScreenedNeumannSolution (unitBallNeumannDomain n) 0
        (fun _ ↦ γ * (0 : ℝ)) φ ∧
      φ 0 < 0 :=
  ⟨fun _ ↦ -1, isSmoothNeumannDomain_unitBallNeumannDomain hn (by norm_num) (by norm_num),
    isClassicalScreenedNeumannSolution_const _ (by ring), by norm_num⟩

end WinklerNeumannL3

end PaperLib.StarShapedSobolev

end
