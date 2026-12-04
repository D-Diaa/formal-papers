/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary-Trace Poincaré Inequality and the First $p$-Robin Eigenvalue

Under standard Lean axioms, this module develops coercivity and principal eigenvalue theory for the
$p$-Laplacian with Robin boundary conditions on bounded Lipschitz domains
$\Omega \subseteq \mathbb{R}^N$ across $1 \le p < \infty$:
- $L^p$ norm-power integral identities for value, weak gradient, and Euclidean frontier trace, and
  lifting of $C^1(\mathbb{R}^N)$ functions into $W^{1,p}(\Omega)$ with classical gradient and
  boundary trace agreement.
- Boundary-trace uniqueness ($\nabla u = 0$ and $\gamma_p(u) = 0$ imply $u = 0$) and the
  boundary-trace Poincaré inequality $\|u\|_{W^{1,p}} \le C (\|\gamma_p(u)\|_{L^p(\partial\Omega)}
  + \|\nabla u\|_{L^p(\Omega)})$ on nonempty preconnected bounded Lipschitz domains via Peetre's
  compact-error estimate.
- The $p$-Robin Rayleigh numerator $\mathcal{R}_{p, \beta}(u)$ and variational principal eigenvalue
  $\lambda_{1, p}(\Omega, \beta)$, their homogeneity, modulus invariance, variational inequality,
  monotonicity in $\beta$, coercive lower bound, and strict positivity $\lambda_{1, p}(\Omega,
  \beta) > 0$ for $\beta > 0$.
- Smooth strictly positive near-minimizers $\psi \in C^\infty(\mathbb{R}^N)$ bounded strictly away
  from zero on $\overline{\Omega}$ with $\int_\Omega |\psi|^p = 1$ and Rayleigh energy below
  $\lambda_{1, p}(\Omega, \beta) + \varepsilon$, plus a concrete unit-ball dichotomy witness in
  $\mathbb{R}^3$.

## Main declarations

* `Sobolev.one_le_dim_of_isBoundedLipschitzDomain`,
  `Sobolev.integral_abs_value_rpow_eq_norm_rpow`,
  `Sobolev.integral_norm_gradient_rpow_eq_norm_rpow`,
  `Sobolev.integral_abs_euclideanFrontierTraceL_rpow_eq_norm_rpow`,
  `Sobolev.integral_abs_value_rpow_eq_zero_iff`, `Sobolev.integral_abs_value_rpow_pos_iff`,
  `Sobolev.exists_w1p_of_contDiff_of_isBoundedLipschitzDomain`.
* `Sobolev.eq_zero_of_gradient_eq_zero_of_euclideanFrontierTraceL_eq_zero`,
  `Sobolev.exists_norm_w1p_le_euclideanFrontierTraceL_add_gradient`.
* `Sobolev.robinRayleighNumerator`, `Sobolev.robinRayleighNumerator_eq_norm_rpow`,
  `Sobolev.robinRayleighNumerator_smul`, `Sobolev.robinRayleighNumerator_abs`,
  `Sobolev.robinRayleighNumerator_const`, `Sobolev.robinRayleighNumerator_nonneg`,
  `Sobolev.continuous_robinRayleighNumerator`, `Sobolev.firstRobinEigenvalue`.
* `Sobolev.firstRobinEigenvalue_nonneg`, `Sobolev.firstRobinEigenvalue_le_div`,
  `Sobolev.firstRobinEigenvalue_mul_integral_le`,
  `Sobolev.firstRobinEigenvalue_le_mul_surface_div_volume`,
  `Sobolev.firstRobinEigenvalue_zero_right`, `Sobolev.firstRobinEigenvalue_mono_right`,
  `Sobolev.exists_mul_norm_rpow_le_robinRayleighNumerator`, `Sobolev.firstRobinEigenvalue_pos`.
* `Sobolev.exists_smooth_pos_robinRayleigh_lt`, `Sobolev.firstRobinEigenvalue_unitBall_three`.
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Dimension Extraction, $L^p$ Norm-Power Bridges, and $C^1$ Sobolev Lifting -/

section NormPowerAndLifting

/-- Every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ lives in ambient dimension
$N \ge 1$. -/
theorem one_le_dim_of_isBoundedLipschitzDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω) : 1 ≤ N := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, _⟩
  exact hd

private theorem one_le_of_fact_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] : 1 ≤ p :=
  ENNReal.one_le_ofReal.mp Fact.out

private theorem pos_of_fact_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] : 0 < p :=
  zero_lt_one.trans_le one_le_of_fact_ofReal

private theorem integral_norm_rpow_eq_lp_norm_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp E (ENNReal.ofReal p) μ) :
    (∫ x, ‖f x‖ ^ p ∂μ) = ‖f‖ ^ p := by
  have hp0 : 0 < p := pos_of_fact_ofReal (p := p)
  have h := Lp.integral_norm_rpow_eq_norm_rpow
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top f
  rwa [ENNReal.toReal_ofReal hp0.le] at h

/-- For $1 \le p < \infty$ and $u \in W^{1,p}(\Omega)$, the interior integral of $|u|^p$ equals
$\|u\|_{L^p(\Omega)}^p$. -/
theorem integral_abs_value_rpow_eq_norm_rpow {N : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) =
      ‖TauCeti.W1p.value u‖ ^ p := by
  simpa only [Real.norm_eq_abs] using
    integral_norm_rpow_eq_lp_norm_rpow (p := p) (TauCeti.W1p.value u)

/-- For $1 \le p < \infty$ and $u \in W^{1,p}(\Omega)$, the interior integral of $\|\nabla u\|^p$
equals $\|\nabla u\|_{L^p(\Omega)}^p$. -/
theorem integral_norm_gradient_rpow_eq_norm_rpow {N : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖TauCeti.W1p.gradient u x‖ ^ p) =
      ‖TauCeti.W1p.gradient u‖ ^ p :=
  integral_norm_rpow_eq_lp_norm_rpow (p := p) (TauCeti.W1p.gradient u)

/-- For $1 \le p < \infty$ and $u \in W^{1,p}(\Omega)$ on a bounded Lipschitz domain $\Omega$, the
boundary surface integral of $|\gamma_p(u)|^p$ equals $\|\gamma_p(u)\|_{L^p(\partial\Omega)}^p$. -/
theorem integral_abs_euclideanFrontierTraceL_rpow_eq_norm_rpow {N : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (_hN : 1 ≤ N)
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    (∫ x, |euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u x| ^ p
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) =
      ‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u‖ ^ p := by
  simpa only [Real.norm_eq_abs] using
    integral_norm_rpow_eq_lp_norm_rpow (p := p)
      (euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u)

/-- For $1 \le p < \infty$, $\int_\Omega |u|^p = 0$ if and only if `TauCeti.W1p.value u = 0`. -/
theorem integral_abs_value_rpow_eq_zero_iff {N : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) = 0 ↔
      TauCeti.W1p.value u = 0 := by
  rw [integral_abs_value_rpow_eq_norm_rpow,
    Real.rpow_eq_zero (norm_nonneg _) (pos_of_fact_ofReal (p := p)).ne', norm_eq_zero]

/-- For $1 \le p < \infty$, $\int_\Omega |u|^p > 0$ if and only if `TauCeti.W1p.value u ≠ 0`. -/
theorem integral_abs_value_rpow_pos_iff {N : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) ↔
      TauCeti.W1p.value u ≠ 0 := by
  rw [integral_abs_value_rpow_eq_norm_rpow]
  exact ⟨fun h h0 ↦ by simp [h0, (pos_of_fact_ofReal (p := p)).ne'] at h,
    fun h ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr h) p⟩

/-- Every $C^1(\mathbb{R}^N)$ function restricts on a bounded Lipschitz domain $\Omega$ to an
element of $W^{1,p}(\Omega)$ whose value, weak gradient, and boundary trace agree almost everywhere
with $f$, $\nabla f$, and $f|_{\partial\Omega}$, respectively. -/
theorem exists_w1p_of_contDiff_of_isBoundedLipschitzDomain {N : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ v : TauCeti.W1p volume Ω (ENNReal.ofReal p),
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] ∇ f ∧
      euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ v =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f := by
  obtain ⟨v, hv, hg⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := ENNReal.ofReal p) isOpen_univ hf.contDiffOn
      (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure subset_closure (subset_univ _)
  exact ⟨v, hv, hg,
    euclideanFrontierTraceLpL_ae_eq_of_continuousOn ENNReal.ofReal_ne_top Ω hΩ
      hf.continuous.continuousOn hv⟩

end NormPowerAndLifting

/-! ### 2. Boundary-Trace Uniqueness and Boundary-Trace Poincaré Inequality -/

section BoundaryTracePoincare

/-- On a nonempty preconnected bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^N$, any
Sobolev function $u \in W^{1,p}(\Omega)$ with vanishing weak gradient and vanishing frontier trace
is identically zero. -/
theorem eq_zero_of_gradient_eq_zero_of_euclideanFrontierTraceL_eq_zero {N : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : TauCeti.W1p volume Ω (ENNReal.ofReal p)} (hgrad : TauCeti.W1p.gradient u = 0)
    (htr : euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u = 0) :
    u = 0 := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _instFinInt : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have hu_const : u = TauCeti.W1p.const c := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    rw [TauCeti.W1p.value_const]
    filter_upwards [hc, Lp.coeFn_const (ENNReal.ofReal p) ν c] with x hx1 hx2
    rw [hx1, hx2, Function.const_apply]
  rw [hu_const] at htr
  have hc_ae : (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) =ᵐ[σ] (0 : EuclideanSpace ℝ (Fin N) → ℝ) :=
    (euclideanFrontierTraceLpL_const_ae ENNReal.ofReal_ne_top Ω hΩ c).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp htr)
  have hc0 : c = 0 := by
    by_contra hne_c
    have hnull : σ univ = 0 := by simpa [hne_c] using ae_iff.mp hc_ae
    have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hΩ hne
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      ← TauCeti.PDE.euclideanSurfaceMeasure_univ] at hpos
    exact hpos.ne' hnull
  rw [hu_const, hc0]
  exact TauCeti.W1p.ext_value
    (by rw [TauCeti.W1p.value_const, map_zero, ← TauCeti.W1p.valueL_apply, map_zero])

/-- **Boundary-trace Poincaré inequality**: on a nonempty preconnected bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^N$ and for $1 \le p < \infty$, there exists $C > 0$ such that
$\|u\|_{W^{1,p}(\Omega)} \le C (\|\gamma_p(u)\|_{L^p(\partial\Omega)} + \|\nabla u\|_{L^p(\Omega)})$
for all $u \in W^{1,p}(\Omega)$. -/
theorem exists_norm_w1p_le_euclideanFrontierTraceL_add_gradient {N : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume Ω (ENNReal.ofReal p),
      ‖u‖ ≤ C *
        (‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u‖ +
          ‖TauCeti.W1p.gradient u‖) := by
  let q := ENNReal.ofReal p
  let T := (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := q)).prod
    (euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ)
  let K := TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := q)
  have hK : IsCompactOperator K := isCompactOperator_valueL_of_isBoundedLipschitzDomain hΩ
  have hbound : ∀ u : TauCeti.W1p volume Ω q, ‖u‖ ≤ (1 : ℝ) * ‖T u‖ + ‖K u‖ := fun u ↦ by
    have hg_le : ‖TauCeti.W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, TauCeti.W1p.gradientL_apply] using
        norm_fst_le (TauCeti.W1p.gradient u,
          euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u)
    calc ‖u‖ ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient u
      _ ≤ ‖K u‖ + ‖T u‖ := add_le_add (by simp [K]) hg_le
      _ = 1 * ‖T u‖ + ‖K u‖ := by ring
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (TauCeti.W1p volume Ω q)) := by
    rw [disjoint_top, Submodule.eq_bot_iff]
    intro u hu
    have hu' : T u = 0 := hu
    have hfst : TauCeti.W1p.gradient u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, TauCeti.W1p.gradientL_apply, Prod.fst_zero]
        using congrArg Prod.fst hu'
    have hsnd : euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, Prod.snd_zero] using congrArg Prod.snd hu'
    exact eq_zero_of_gradient_eq_zero_of_euclideanFrontierTraceL_eq_zero Ω hΩ hne hconn hfst hsnd
  obtain ⟨c, hc_pos, hc_le⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun u ↦ ?_⟩
  have hTu : ‖T u‖ ≤
      ‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u‖ + ‖TauCeti.W1p.gradient u‖ := by
    have hTu_eq : T u =
        (TauCeti.W1p.gradient u, euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u) := by
      simp [T]
    rw [hTu_eq, Prod.norm_def]
    exact max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  exact (le_inv_mul_iff₀ hc_pos).mpr ((hc_le u Submodule.mem_top).trans hTu)

end BoundaryTracePoincare

/-! ### 3. Robin Rayleigh Numerator and Principal $p$-Robin Eigenvalue -/

section Definitions

/-- The $p$-Robin Rayleigh numerator
$\mathcal{R}_{p, \beta}(u) = \int_\Omega \|\nabla u\|^p\,\mathrm{d}x + \beta \int_{\partial\Omega}
|\gamma_p(u)|^p\,\mathrm{d}\sigma$ on $W^{1,p}(\Omega)$. -/
def robinRayleighNumerator {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖TauCeti.W1p.gradient u x‖ ^ p) +
    β * ∫ x, |euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u x| ^ p
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))

/-- Defining equation for `Sobolev.robinRayleighNumerator`. -/
theorem robinRayleighNumerator_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    robinRayleighNumerator Ω hΩ p β u =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖TauCeti.W1p.gradient u x‖ ^ p) +
        β * ∫ x, |euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u x| ^ p
            ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  rfl

/-- Representation of `Sobolev.robinRayleighNumerator` in terms of $L^p$ norms of the weak gradient
and Euclidean frontier trace. -/
theorem robinRayleighNumerator_eq_norm_rpow {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    robinRayleighNumerator Ω hΩ p β u =
      ‖TauCeti.W1p.gradient u‖ ^ p +
        β * ‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u‖ ^ p := by
  rw [robinRayleighNumerator_def, integral_norm_gradient_rpow_eq_norm_rpow,
    integral_abs_euclideanFrontierTraceL_rpow_eq_norm_rpow Ω hΩ
      (one_le_dim_of_isBoundedLipschitzDomain hΩ) u]

/-- `robinRayleighNumerator` vanishes at $0$. -/
@[simp]
theorem robinRayleighNumerator_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    robinRayleighNumerator Ω hΩ p β 0 = 0 := by
  rw [robinRayleighNumerator_eq_norm_rpow, ← TauCeti.W1p.gradientL_apply, map_zero, map_zero]
  simp only [norm_zero, Real.zero_rpow (pos_of_fact_ofReal (p := p)).ne', mul_zero, add_zero]

/-- `robinRayleighNumerator` is even: $\mathcal{R}_{p, \beta}(-u) = \mathcal{R}_{p, \beta}(u)$. -/
@[simp]
theorem robinRayleighNumerator_neg {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    robinRayleighNumerator Ω hΩ p β (-u) = robinRayleighNumerator Ω hΩ p β u := by
  rw [robinRayleighNumerator_eq_norm_rpow, robinRayleighNumerator_eq_norm_rpow,
    TauCeti.W1p.gradient_neg, map_neg, norm_neg, norm_neg]

/-- Positive $p$-homogeneity: $\mathcal{R}_{p, \beta}(c \cdot u) = |c|^p \mathcal{R}_{p, \beta}(u)$
for all $c \in \mathbb{R}$. -/
theorem robinRayleighNumerator_smul {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (c : ℝ)
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    robinRayleighNumerator Ω hΩ p β (c • u) =
      |c| ^ p * robinRayleighNumerator Ω hΩ p β u := by
  rw [robinRayleighNumerator_eq_norm_rpow, robinRayleighNumerator_eq_norm_rpow,
    ← TauCeti.W1p.gradientL_apply, map_smul, map_smul, TauCeti.W1p.gradientL_apply,
    norm_smul, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _),
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  ring

/-- Modulus invariance: $\mathcal{R}_{p, \beta}(|u|) = \mathcal{R}_{p, \beta}(u)$ for every
$u \in W^{1,p}(\Omega)$. -/
theorem robinRayleighNumerator_abs {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    robinRayleighNumerator Ω hΩ p β (TauCeti.W1p.abs ENNReal.ofReal_ne_top u) =
      robinRayleighNumerator Ω hΩ p β u := by
  rw [robinRayleighNumerator_def, robinRayleighNumerator_def]
  have hgrad :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ‖TauCeti.W1p.gradient (TauCeti.W1p.abs ENNReal.ofReal_ne_top u) x‖ ^ p) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖TauCeti.W1p.gradient u x‖ ^ p :=
    integral_congr_ae
      ((TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofReal_ne_top u).mono fun x hx ↦
        congrArg (· ^ p) hx)
  have htr :
      (∫ x, |euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ
          (TauCeti.W1p.abs ENNReal.ofReal_ne_top u) x| ^ p
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) =
      ∫ x, |euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u x| ^ p
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    refine integral_congr_ae ?_
    filter_upwards [euclideanFrontierTraceLpL_abs_ae ENNReal.ofReal_ne_top Ω hΩ u] with x hx
    rw [hx, abs_abs]
  rw [hgrad, htr]

/-- On a constant Sobolev function `TauCeti.W1p.const c`, the Rayleigh numerator evaluates to
$\beta |c|^p \sigma(\partial\Omega)$. -/
theorem robinRayleighNumerator_const {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (c : ℝ) :
    robinRayleighNumerator Ω hΩ p β (TauCeti.W1p.const c) =
      β * |c| ^ p *
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).real univ := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _instFinSurf : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  rw [robinRayleighNumerator_eq_norm_rpow, TauCeti.W1p.gradient_const, norm_zero,
    Real.zero_rpow (pos_of_fact_ofReal (p := p)).ne', zero_add,
    ← integral_abs_euclideanFrontierTraceL_rpow_eq_norm_rpow Ω hΩ
      (one_le_dim_of_isBoundedLipschitzDomain hΩ) (TauCeti.W1p.const c)]
  have hae : (fun x ↦
      |euclideanFrontierTraceLpL (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top Ω hΩ
        (TauCeti.W1p.const c) x| ^ p) =ᵐ[σ]
      fun _ ↦ |c| ^ p :=
    (euclideanFrontierTraceLpL_const_ae (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top Ω hΩ c).mono
      fun _ hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm (σ.real univ), mul_assoc]

/-- Nonnegativity of `robinRayleighNumerator` when $\beta \ge 0$. -/
theorem robinRayleighNumerator_nonneg {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hβ : 0 ≤ β)
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    0 ≤ robinRayleighNumerator Ω hΩ p β u := by
  rw [robinRayleighNumerator_eq_norm_rpow]; positivity

/-- Continuity of `robinRayleighNumerator` on $W^{1,p}(\Omega)$. -/
theorem continuous_robinRayleighNumerator {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Continuous (robinRayleighNumerator Ω hΩ p β) := by
  have hp0 : 0 ≤ p := (pos_of_fact_ofReal (p := p)).le
  let q := ENNReal.ofReal p
  have heq : robinRayleighNumerator Ω hΩ p β = fun u ↦
      ‖TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := q) u‖ ^ p +
        β * ‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u‖ ^ p :=
    funext fun u ↦ by simp [robinRayleighNumerator_eq_norm_rpow]
  rw [heq]
  exact ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := q)).continuous.norm.rpow_const
    fun _ ↦ Or.inr hp0).add (continuous_const.mul
      ((euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ).continuous.norm.rpow_const
        fun _ ↦ Or.inr hp0))

/-- The principal variational $p$-Robin eigenvalue
$\lambda_{1, p}(\Omega, \beta) = \inf \{ \mathcal{R}_{p, \beta}(u) / \int_\Omega |u|^p \mid
u \in W^{1,p}(\Omega),\, \int_\Omega |u|^p \neq 0 \}$. -/
def firstRobinEigenvalue {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : ℝ :=
  sInf {q : ℝ | ∃ u : TauCeti.W1p volume Ω (ENNReal.ofReal p),
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) ≠ 0 ∧
    q = robinRayleighNumerator Ω hΩ p β u /
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p}

/-- Defining equation for `Sobolev.firstRobinEigenvalue`. -/
theorem firstRobinEigenvalue_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    firstRobinEigenvalue Ω hΩ p β =
      sInf {q : ℝ | ∃ u : TauCeti.W1p volume Ω (ENNReal.ofReal p),
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) ≠ 0 ∧
        q = robinRayleighNumerator Ω hΩ p β u /
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p} := by
  rfl

end Definitions

/-! ### 4. Variational Inequalities, Monotonicity, and Strict Positivity -/

section EigenvalueProperties

private def robinQuotientSet {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : Set ℝ :=
  {q : ℝ | ∃ u : TauCeti.W1p volume Ω (ENNReal.ofReal p),
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) ≠ 0 ∧
    q = robinRayleighNumerator Ω hΩ p β u /
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p}

private theorem bddBelow_robinQuotientSet {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hβ : 0 ≤ β) :
    BddBelow (robinQuotientSet Ω hΩ p β) :=
  ⟨0, fun _ ⟨u, _, hq⟩ ↦ hq ▸ div_nonneg (robinRayleighNumerator_nonneg Ω hΩ p hβ u)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)⟩

private theorem volume_real_pos_of_nonempty {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero volume hne)
    (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top.ne

private theorem integral_abs_value_const_one {N : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))] :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value
        (TauCeti.W1p.const 1 : TauCeti.W1p volume Ω (ENNReal.ofReal p)) x| ^ p) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hae : (fun x ↦ |TauCeti.W1p.value
      (TauCeti.W1p.const 1 : TauCeti.W1p volume Ω (ENNReal.ofReal p)) x| ^ p) =ᵐ[ν]
      fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]
    filter_upwards [Lp.coeFn_const (ENNReal.ofReal p) ν (1 : ℝ)] with _ hx
    rw [hx, Function.const_apply, abs_one, Real.one_rpow]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]

private theorem nonempty_robinQuotientSet {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p β : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    (robinQuotientSet Ω hΩ p β).Nonempty := by
  have _instFinInt : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
  refine ⟨_, TauCeti.W1p.const 1, ?_, rfl⟩
  rw [integral_abs_value_const_one (p := p) Ω]
  exact (volume_real_pos_of_nonempty Ω hΩ hne).ne'

/-- When $\beta \ge 0$, the first $p$-Robin eigenvalue is nonnegative. -/
theorem firstRobinEigenvalue_nonneg {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hβ : 0 ≤ β) :
    0 ≤ firstRobinEigenvalue Ω hΩ p β :=
  Real.sInf_nonneg fun _ ⟨u, _, hq⟩ ↦
    hq ▸ div_nonneg (robinRayleighNumerator_nonneg Ω hΩ p hβ u)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Upper bound on `firstRobinEigenvalue` by the Rayleigh quotient of any nonzero $u \in W^{1,p}$
when $\beta \ge 0$. -/
theorem firstRobinEigenvalue_le_div {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hβ : 0 ≤ β)
    {u : TauCeti.W1p volume Ω (ENNReal.ofReal p)}
    (hu : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) ≠ 0) :
    firstRobinEigenvalue Ω hΩ p β ≤
      robinRayleighNumerator Ω hΩ p β u /
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p :=
  csInf_le (bddBelow_robinQuotientSet Ω hΩ p hβ) ⟨u, hu, rfl⟩

/-- **Variational Robin Poincaré inequality**: when $\beta \ge 0$, every $u \in W^{1,p}(\Omega)$
satisfies $\lambda_{1, p}(\Omega, \beta) \int_\Omega |u|^p \le \mathcal{R}_{p, \beta}(u)$. -/
theorem firstRobinEigenvalue_mul_integral_le {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hβ : 0 ≤ β)
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    firstRobinEigenvalue Ω hΩ p β *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p) ≤
      robinRayleighNumerator Ω hΩ p β u := by
  set I := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p
  rcases eq_or_ne I 0 with hI0 | hI
  · rw [hI0, mul_zero]; exact robinRayleighNumerator_nonneg Ω hΩ p hβ u
  · have hI_pos : 0 < I := lt_of_le_of_ne
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Ne.symm hI)
    exact (le_div_iff₀ hI_pos).mp (firstRobinEigenvalue_le_div Ω hΩ p hβ hI)

/-- Testing against the constant function $1$ bounds $\lambda_{1, p}(\Omega, \beta)$ above by
$\beta \sigma(\partial\Omega) / |\Omega|$ on any nonempty bounded Lipschitz domain with
$\beta \ge 0$. -/
theorem firstRobinEigenvalue_le_mul_surface_div_volume {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hβ : 0 ≤ β)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    firstRobinEigenvalue Ω hΩ p β ≤
      β * (TauCeti.PDE.euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin N)))).real univ /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  have _instFinInt : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
  have hvol := integral_abs_value_const_one (p := p) Ω
  have hle := firstRobinEigenvalue_le_div Ω hΩ p hβ
    (u := TauCeti.W1p.const 1) (hvol ▸ (volume_real_pos_of_nonempty Ω hΩ hne).ne')
  rwa [hvol, robinRayleighNumerator_const, abs_one, Real.one_rpow, mul_one] at hle

/-- At $\beta = 0$ (Neumann boundary parameter), the first variational eigenvalue on a nonempty
bounded Lipschitz domain equals $0$. -/
theorem firstRobinEigenvalue_zero_right {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    firstRobinEigenvalue Ω hΩ p 0 = 0 :=
  le_antisymm (by simpa using firstRobinEigenvalue_le_mul_surface_div_volume Ω hΩ p le_rfl hne)
    (firstRobinEigenvalue_nonneg Ω hΩ p le_rfl)

/-- Monotonicity in the boundary parameter: $0 \le \beta_1 \le \beta_2$ implies
$\lambda_{1, p}(\Omega, \beta_1) \le \lambda_{1, p}(\Omega, \beta_2)$ on any nonempty bounded
Lipschitz domain. -/
theorem firstRobinEigenvalue_mono_right {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) {β₁ β₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    firstRobinEigenvalue Ω hΩ p β₁ ≤ firstRobinEigenvalue Ω hΩ p β₂ := by
  refine le_csInf (nonempty_robinQuotientSet Ω hΩ p β₂ hne) ?_
  rintro q ⟨u, hu, rfl⟩
  have hI_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Ne.symm hu)
  refine (firstRobinEigenvalue_le_div Ω hΩ p hβ₁ hu).trans
    (div_le_div_of_nonneg_right ?_ hI_pos.le)
  rw [robinRayleighNumerator_eq_norm_rpow, robinRayleighNumerator_eq_norm_rpow]
  gcongr

/-- **Coercivity of the $p$-Robin Rayleigh numerator**: on a nonempty preconnected bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ with $1 \le p < \infty$ and $\beta > 0$, there
exists $c_0 > 0$ such that $c_0 \|u\|_{W^{1,p}(\Omega)}^p \le \mathcal{R}_{p, \beta}(u)$ for all
$u \in W^{1,p}(\Omega)$. -/
theorem exists_mul_norm_rpow_le_robinRayleighNumerator {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hβ : 0 < β) (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u : TauCeti.W1p volume Ω (ENNReal.ofReal p),
      c₀ * ‖u‖ ^ p ≤ robinRayleighNumerator Ω hΩ p β u := by
  have hp0 : 0 < p := pos_of_fact_ofReal (p := p)
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_w1p_le_euclideanFrontierTraceL_add_gradient (p := p) Ω hΩ hne hconn
  let m : ℝ := min 1 β
  have hm_pos : 0 < m := lt_min zero_lt_one hβ
  have h2C_pos : 0 < (2 * C) ^ p := Real.rpow_pos_of_pos (by positivity) p
  refine ⟨m / (2 * C) ^ p, div_pos hm_pos h2C_pos, fun u ↦ ?_⟩
  let a := ‖TauCeti.W1p.gradient u‖
  let b := ‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u‖
  have hu_le : ‖u‖ ≤ 2 * C * max a b := by
    have hsum : b + a ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    calc ‖u‖ ≤ C * (b + a) := hC u
      _ ≤ C * (2 * max a b) := mul_le_mul_of_nonneg_left hsum hC_pos.le
      _ = 2 * C * max a b := by ring
  have hmax_rpow : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (by positivity)
  have hu_rpow : ‖u‖ ^ p ≤ (2 * C) ^ p * (a ^ p + b ^ p) :=
    (Real.rpow_le_rpow (norm_nonneg u) hu_le hp0.le).trans
      ((Real.mul_rpow (by positivity) ((norm_nonneg _).trans (le_max_left a b))).trans_le
        (mul_le_mul_of_nonneg_left hmax_rpow h2C_pos.le))
  have hm_rayleigh : m * (a ^ p + b ^ p) ≤ robinRayleighNumerator Ω hΩ p β u := by
    rw [robinRayleighNumerator_eq_norm_rpow, mul_add]
    exact add_le_add
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_left 1 β) (Real.rpow_nonneg (norm_nonneg _) p))
      (mul_le_mul_of_nonneg_right (min_le_right 1 β) (Real.rpow_nonneg (norm_nonneg _) p))
  rw [div_mul_eq_mul_div, div_le_iff₀ h2C_pos]
  calc m * ‖u‖ ^ p ≤ m * ((2 * C) ^ p * (a ^ p + b ^ p)) :=
        mul_le_mul_of_nonneg_left hu_rpow hm_pos.le
    _ = (m * (a ^ p + b ^ p)) * (2 * C) ^ p := by ring
    _ ≤ robinRayleighNumerator Ω hΩ p β u * (2 * C) ^ p :=
        mul_le_mul_of_nonneg_right hm_rayleigh h2C_pos.le

/-- **Strict positivity of the first $p$-Robin eigenvalue**: on a nonempty preconnected bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ with $1 \le p < \infty$ and $\beta > 0$, one has
$0 < \lambda_{1, p}(\Omega, \beta)$. -/
theorem firstRobinEigenvalue_pos {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hβ : 0 < β) (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    0 < firstRobinEigenvalue Ω hΩ p β := by
  have hp0 : 0 < p := pos_of_fact_ofReal (p := p)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    exists_mul_norm_rpow_le_robinRayleighNumerator (p := p) Ω hΩ hβ hne hconn
  refine lt_of_lt_of_le hc₀_pos (le_csInf (nonempty_robinQuotientSet Ω hΩ p β hne) ?_)
  rintro q ⟨u, hu, rfl⟩
  have hI_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |TauCeti.W1p.value u x| ^ p :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Ne.symm hu)
  rw [le_div_iff₀ hI_pos, integral_abs_value_rpow_eq_norm_rpow]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (TauCeti.W1p.norm_value_le u) hp0.le) hc₀_pos.le).trans
    (hc₀ u)

end EigenvalueProperties

/-! ### 5. Smooth Strictly Positive Near-Minimizers and Unit-Ball Witness -/

section SmoothNearMinimizers

private theorem contDiff_sqrt_sq_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun x ↦ Real.sqrt (φ x ^ 2 + δ ^ 2)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    ((hφ.contDiffAt.pow 2).add contDiffAt_const).sqrt (by positivity)

private theorem norm_fderiv_sqrt_sq_add_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ‖fderiv ℝ (fun y ↦ Real.sqrt (φ y ^ 2 + δ ^ 2)) x‖ ≤ ‖fderiv ℝ φ x‖ := by
  have hpos : 0 < φ x * φ x + δ * δ := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (φ x * φ x + δ * δ) := Real.sqrt_pos.mpr hpos
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y ↦ φ y * φ y + δ * δ)
      ((φ x • fderiv ℝ φ x + φ x • fderiv ℝ φ x) + 0) x :=
    (h1.mul h1).add (hasFDerivAt_const (δ * δ) x)
  simp_rw [sq]
  rw [(hsum.sqrt hpos.ne').fderiv, add_zero, ← add_smul, smul_smul, norm_smul, Real.norm_eq_abs]
  have hratio : |(1 / (2 * Real.sqrt (φ x * φ x + δ * δ))) * (φ x + φ x)| ≤ 1 := by
    have hsimp : (1 / (2 * Real.sqrt (φ x * φ x + δ * δ))) * (φ x + φ x) =
        φ x / Real.sqrt (φ x * φ x + δ * δ) := by field_simp [hsqrt_pos.ne']; ring
    rw [hsimp, abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos, ← Real.sqrt_sq_eq_abs, sq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg δ))
  exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans_eq (one_mul _)

private theorem tendsto_integral_rpow_sqrt_sq_add {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {φ : α → ℝ} (hφ_cont : Continuous φ) {B : ℝ} (hB0 : 0 ≤ B) (hφ_bdd : ∀ x, |φ x| ≤ B)
    {p : ℝ} (hp0 : 0 < p) :
    Tendsto
      (fun n : ℕ ↦ ∫ x, |Real.sqrt (φ x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)| ^ p ∂μ)
      atTop (𝓝 (∫ x, |φ x| ^ p ∂μ)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_le : ∀ n, δ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hδ_nonneg : ∀ n, 0 ≤ δ n := fun n ↦ by positivity
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (B + 1) ^ p) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun n ↦
      ((((hφ_cont.pow 2).add continuous_const).sqrt).abs.rpow_const
        fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ hp0.le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B + 1)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : φ x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hB0]; exact hφ_bdd x)
    have h2 : (δ n) ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (hδ_nonneg n), abs_one]; exact hδ_le n)
    nlinarith
  · refine Eventually.of_forall fun x ↦ ?_
    have ht_δ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_in : Tendsto (fun n ↦ φ x ^ 2 + (δ n) ^ 2) atTop (𝓝 (φ x ^ 2)) := by
      simpa using tendsto_const_nhds.add (ht_δ.pow 2)
    have ht1 := (Real.continuous_sqrt.tendsto (φ x ^ 2)).comp ht_in
    rw [Real.sqrt_sq_eq_abs] at ht1
    change Tendsto (fun n ↦ Real.sqrt (φ x ^ 2 + (δ n) ^ 2)) atTop (𝓝 |φ x|) at ht1
    have ht2 := ht1.abs
    rw [abs_abs] at ht2
    exact ht2.rpow_const (Or.inr hp0.le)

/-- **Smooth strictly positive near-minimizers of the $p$-Robin Rayleigh quotient**: for every
nonempty bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^N$, $1 \le p < \infty$,
$\beta \ge 0$, and $\varepsilon > 0$, there exists $\psi \in C^\infty(\mathbb{R}^N)$ bounded
between constants $0 < m \le M$ on $\overline{\Omega}$ such that $\int_\Omega |\psi|^p = 1$ and
$\int_\Omega \|D\psi\|^p + \beta \int_{\partial\Omega} |\psi|^p\,\mathrm{d}\sigma <
\lambda_{1, p}(\Omega, \beta) + \varepsilon$. -/
theorem exists_smooth_pos_robinRayleigh_lt {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p β : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hβ : 0 ≤ β) (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ψ ∧
      (∃ m M : ℝ, 0 < m ∧
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))), m ≤ ψ x ∧ ψ x ≤ M) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |ψ x| ^ p) = 1 ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖fderiv ℝ ψ x‖ ^ p) +
        β * (∫ x, |ψ x| ^ p
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) <
        firstRobinEigenvalue Ω hΩ p β + ε := by
  have hp0 : 0 < p := pos_of_fact_ofReal (p := p)
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let q := ENNReal.ofReal p
  let lam := firstRobinEigenvalue Ω hΩ p β
  have _instFinInt : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
  have _instFinSurf : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  obtain ⟨_, ⟨u, hu_int_ne, rfl⟩, hu_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_robinQuotientSet Ω hΩ p β hne)
      (lt_add_of_pos_right lam (by positivity : 0 < ε / 3))
  have hu_norm_ne : ‖TauCeti.W1p.value u‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((integral_abs_value_rpow_eq_zero_iff Ω u).not.mp hu_int_ne)
  have hu_norm_pos : 0 < ‖TauCeti.W1p.value u‖ := lt_of_le_of_ne (norm_nonneg _) hu_norm_ne.symm
  let u₀ := ‖TauCeti.W1p.value u‖⁻¹ • u
  have hu₀_val : ‖TauCeti.W1p.value u₀‖ ^ p = 1 := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm_pos), inv_mul_cancel₀ hu_norm_ne,
      Real.one_rpow]
  have hu₀_ray : robinRayleighNumerator Ω hΩ p β u₀ < lam + ε / 3 := by
    rw [robinRayleighNumerator_smul, abs_of_pos (inv_pos.mpr hu_norm_pos),
      Real.inv_rpow (norm_nonneg _), inv_mul_eq_div, ← integral_abs_value_rpow_eq_norm_rpow]
    exact hu_lt
  let valPow : TauCeti.W1p volume Ω q → ℝ :=
    fun w ↦ ‖TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := q) w‖ ^ p
  have hvalPow_cont : Continuous valPow :=
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := q)).continuous.norm.rpow_const
      fun _ ↦ Or.inr hp0.le
  let U : Set (TauCeti.W1p volume Ω q) :=
    {w | (1 : ℝ) / 2 < valPow w} ∩
      {w | robinRayleighNumerator Ω hΩ p β w < (lam + 2 * ε / 3) * valPow w}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hvalPow_cont).inter
      (isOpen_lt (continuous_robinRayleighNumerator Ω hΩ p β)
        (hvalPow_cont.const_mul (lam + 2 * ε / 3)))
  have hu₀_mem : u₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq, valPow, TauCeti.W1p.valueL_apply, hu₀_val]; norm_num
    · simp only [mem_ofPred_eq, valPow, TauCeti.W1p.valueL_apply, hu₀_val, mul_one]; linarith
  obtain ⟨φ, hφ_mem⟩ :=
    (denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain ENNReal.ofReal_ne_top
      Ω hΩ).exists_mem_open hU_open ⟨u₀, hu₀_mem⟩
  let wφ := TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ q φ)
  have hwφ_val : (∫ x in (Ω : Set _), |φ x| ^ p) = ‖TauCeti.W1p.value wφ‖ ^ p := by
    rw [← integral_abs_value_rpow_eq_norm_rpow]
    exact integral_congr_ae ((TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae
      (mu := volume) (p := q) (le_top : Ω ≤ ⊤) φ).symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hwφ_grad : (∫ x in (Ω : Set _), ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ p) =
      ‖TauCeti.W1p.gradient wφ‖ ^ p := by
    rw [← integral_norm_gradient_rpow_eq_norm_rpow]
    have hg_ae : TauCeti.W1p.gradient wφ =ᵐ[ν] ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) := by
      refine (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      have h := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) q φ
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      exact h.filter_mono (ae_mono Measure.restrict_le_self)
    exact integral_congr_ae (hg_ae.symm.mono fun x hx ↦ by
      dsimp only; rw [← hx, TauCeti.norm_gradient_eq_norm_fderiv])
  have hwφ_tr : (∫ x, |φ x| ^ p ∂σ) =
      ‖euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ wφ‖ ^ p := by
    rw [← integral_abs_euclideanFrontierTraceL_rpow_eq_norm_rpow Ω hΩ
      (one_le_dim_of_isBoundedLipschitzDomain hΩ) wφ]
    exact integral_congr_ae ((euclideanFrontierTraceLpL_ae_eq_of_continuousOn ENNReal.ofReal_ne_top
      Ω hΩ φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
        (le_top : Ω ≤ ⊤) φ)).symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  obtain ⟨B₀, hB₀⟩ := φ.hasCompactSupport.bddAbove_image φ.continuous.abs.continuousOn
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right B₀ 0
  have hφ_bdd : ∀ x, |φ x| ≤ B := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : _ → ℝ)
    · exact (hB₀ (mem_image_of_mem _ hx)).trans (le_max_left B₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hB0
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ Real.sqrt (φ x ^ 2 + (δ n) ^ 2)
  have hI_tendsto := tendsto_integral_rpow_sqrt_sq_add ν φ.continuous hB0 hφ_bdd hp0
  have hS_tendsto := tendsto_integral_rpow_sqrt_sq_add σ φ.continuous hB0 hφ_bdd hp0
  set Gφ := ∫ x in (Ω : Set _), ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ p
  have hφ_val_gt : (1 : ℝ) / 2 < ∫ x, |φ x| ^ p ∂ν := by
    rw [hwφ_val]; simpa only [mem_ofPred_eq, valPow, TauCeti.W1p.valueL_apply] using hφ_mem.1
  have hlim_lt : Gφ + β * (∫ x, |φ x| ^ p ∂σ) < (lam + ε) * (∫ x, |φ x| ^ p ∂ν) := by
    have h2 : Gφ + β * (∫ x, |φ x| ^ p ∂σ) < (lam + 2 * ε / 3) * (∫ x, |φ x| ^ p ∂ν) := by
      rw [hwφ_grad, hwφ_tr, ← robinRayleighNumerator_eq_norm_rpow, hwφ_val]
      simpa only [mem_ofPred_eq, valPow, TauCeti.W1p.valueL_apply] using hφ_mem.2
    nlinarith
  have hev1 : ∀ᶠ n in atTop, (1 : ℝ) / 2 < ∫ x, |g n x| ^ p ∂ν :=
    hI_tendsto.eventually (lt_mem_nhds hφ_val_gt)
  have hev2 : ∀ᶠ n in atTop,
      (Gφ + β * ∫ x, |g n x| ^ p ∂σ) - (lam + ε) * ∫ x, |g n x| ^ p ∂ν < 0 :=
    ((tendsto_const_nhds.add (hS_tendsto.const_mul β)).sub
      (hI_tendsto.const_mul (lam + ε))).eventually (gt_mem_nhds (sub_neg.mpr hlim_lt))
  obtain ⟨n, hn1, hn2_sub⟩ := (hev1.and hev2).exists
  have hn2 : Gφ + β * ∫ x, |g n x| ^ p ∂σ < (lam + ε) * ∫ x, |g n x| ^ p ∂ν :=
    sub_neg.mp hn2_sub
  set In := ∫ x, |g n x| ^ p ∂ν
  have hIn_pos : 0 < In := by linarith
  have hδn_pos : 0 < δ n := by positivity
  let c : ℝ := (In ^ (1 / p))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hIn_pos (1 / p))
  have hcp : c ^ p = In⁻¹ := by
    rw [Real.inv_rpow (Real.rpow_nonneg hIn_pos.le _), ← Real.rpow_mul hIn_pos.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ c * g n x
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (contDiff_sqrt_sq_add_sq φ.contDiff hδn_pos)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hψ_smooth.continuous.continuousOn
  refine ⟨ψ, hψ_smooth, ⟨c * δ n, M, mul_pos hc_pos hδn_pos, fun x hx ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [← Real.sqrt_sq hδn_pos.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (φ x)))
  · exact hM (mem_image_of_mem ψ hx)
  · have hae : (fun x ↦ |ψ x| ^ p) = fun x ↦ c ^ p * |g n x| ^ p := funext fun x ↦ by
      dsimp only [ψ]; rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
    rw [hae, integral_const_mul, hcp, inv_mul_cancel₀ hIn_pos.ne']
  · have hfderiv_le : (∫ x in (Ω : Set _), ‖fderiv ℝ ψ x‖ ^ p) ≤ c ^ p * Gφ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) ?_ ?_
      · have hcont_fd : Continuous
            (fun x ↦ c ^ p * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p) :=
          ((((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.rpow_const
            fun _ ↦ Or.inr hp0.le).const_mul (c ^ p))
        exact memLp_one_iff_integrable.mp
          (hcont_fd.continuousOn.memLp_restrict_of_subset_isCompact
            hK Ω.isOpen.measurableSet subset_closure 1)
      · refine Eventually.of_forall fun x ↦ ?_
        have hg_diff : DifferentiableAt ℝ (g n) x :=
          ((contDiff_sqrt_sq_add_sq φ.contDiff hδn_pos).differentiable (by simp)).differentiableAt
        dsimp only
        rw [show fderiv ℝ ψ x = c • fderiv ℝ (g n) x from fderiv_const_smul hg_diff c,
          norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
          Real.mul_rpow hc_pos.le (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _)
            (norm_fderiv_sqrt_sq_add_sq_le φ.contDiff hδn_pos x) hp0.le) (by positivity)
    have hsurf_eq : (∫ x, |ψ x| ^ p ∂σ) = c ^ p * ∫ x, |g n x| ^ p ∂σ := by
      have hae : (fun x ↦ |ψ x| ^ p) = fun x ↦ c ^ p * |g n x| ^ p := funext fun x ↦ by
        dsimp only [ψ]; rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
      rw [hae, integral_const_mul]
    calc (∫ x in (Ω : Set _), ‖fderiv ℝ ψ x‖ ^ p) + β * (∫ x, |ψ x| ^ p ∂σ)
        ≤ c ^ p * Gφ + β * (c ^ p * ∫ x, |g n x| ^ p ∂σ) :=
          add_le_add hfderiv_le (mul_le_mul_of_nonneg_left hsurf_eq.le hβ)
      _ = c ^ p * (Gφ + β * ∫ x, |g n x| ^ p ∂σ) := by ring
      _ < c ^ p * ((lam + ε) * In) :=
          mul_lt_mul_of_pos_left hn2 (Real.rpow_pos_of_pos hc_pos p)
      _ = lam + ε := by rw [hcp, mul_comm (lam + ε) In, inv_mul_cancel_left₀ hIn_pos.ne']

local instance instFactTwoRobin : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

/-- Concrete intended-domain non-vacuity and sharpness witness on the open unit ball
$B(0, 1) \subset \mathbb{R}^3$ with $p = 2$: the first Robin eigenvalue at $\beta = 1$ is strictly
positive, whereas at $\beta = 0$ it vanishes. -/
theorem firstRobinEigenvalue_unitBall_three :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (k := 1) (γ := 0)
        (by omega) le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    0 < firstRobinEigenvalue Ω hΩ 2 1 ∧ firstRobinEigenvalue Ω hΩ 2 0 = 0 := by
  intro Ω hΩ
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  exact ⟨firstRobinEigenvalue_pos Ω hΩ zero_lt_one hne (convex_ball 0 1).isPreconnected,
    firstRobinEigenvalue_zero_right Ω hΩ 2 hne⟩

end SmoothNearMinimizers

end Sobolev
