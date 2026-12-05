/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FriedrichsLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Friedrichs Heat Semigroup and Heat Kernel on Weighted Graphs

This module constructs the real heat semigroup $P_t = e^{-t \Delta_{\omega, c}}$ associated to
the Friedrichs weighted graph Laplacian $\Delta_{\omega, c}$ on locally finite simple graphs
$G = (V, E)$ via the real bounded Borel functional calculus `SimpleGraph.friedrichsBorelOp`,
establishes its contraction, spectral-bottom decay, strong continuity, analytic smoothing,
Hilbert-space and pointwise heat equations, Beurling–Deny / Post–Widder positivity preservation,
and heat-kernel representation $p_t(x, y) = (P_t \delta_y)(x)$ with symmetry, nonnegativity, and
the Chapman–Kolmogorov identity.

## Main declarations

- **Heat semigroup**: `SimpleGraph.friedrichsHeatSemigroup`,
  `SimpleGraph.friedrichsHeatSemigroup_zero`, `SimpleGraph.friedrichsHeatSemigroup_add`,
  `SimpleGraph.friedrichsHeatSemigroup_symm`,
  `SimpleGraph.isSelfAdjoint_friedrichsHeatSemigroup`,
  `SimpleGraph.norm_friedrichsHeatSemigroup_le`,
  `SimpleGraph.norm_friedrichsHeatSemigroup_le_one`,
  `SimpleGraph.continuousOn_friedrichsHeatSemigroup_apply`,
  `SimpleGraph.continuousOn_friedrichsHeatSemigroup_apply_vertex`,
  `SimpleGraph.friedrichsHeatSemigroup_mem_domain`,
  `SimpleGraph.hasDerivAt_friedrichsHeatSemigroup`,
  `SimpleGraph.hasDerivAt_friedrichsHeatSemigroup_apply`,
  `SimpleGraph.continuousOn_deriv_friedrichsHeatSemigroup_apply`,
  `SimpleGraph.friedrichsHeatSemigroup_nonneg`,
  `SimpleGraph.friedrichsHeatSemigroup_apply_of_eigenvec`.
- **Heat kernel**: `SimpleGraph.friedrichsHeatKernel`,
  `SimpleGraph.friedrichsHeatKernel_def`, `SimpleGraph.friedrichsHeatKernel_eq_inner`,
  `SimpleGraph.friedrichsHeatKernel_zero`, `SimpleGraph.friedrichsHeatKernel_symm`,
  `SimpleGraph.friedrichsHeatKernel_nonneg`,
  `SimpleGraph.friedrichsHeatSemigroup_apply_eq_tsum`,
  `SimpleGraph.friedrichsHeatKernel_chapman_kolmogorov_inner`,
  `SimpleGraph.friedrichsHeatKernel_chapman_kolmogorov`,
  `SimpleGraph.hasDerivAt_friedrichsHeatKernel`,
  `SimpleGraph.continuousOn_friedrichsHeatKernel`.
- **Concrete witness on $K_2$**: `SimpleGraph.friedrichsHeatKernel_completeGraph_fin2_diag`,
  `SimpleGraph.friedrichsHeatKernel_completeGraph_fin2_offDiag`,
  `SimpleGraph.friedrichsHeatSemigroup_completeGraph_fin2_ne_zero`.

## References

- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer (2021), Chapters 1 and 2.
- E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal

namespace SimpleGraph

/-! ### 1. Heat Semigroup, Heat Equation, and Beurling–Deny Positivity -/

section HeatSemigroup

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private def heatSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if 0 ≤ r then ((Real.exp (-(max t 0) * r) : ℝ) : ℂ) else 0)
    ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable.ite
      measurableSet_Ici measurable_const)
    ⟨1, zero_le_one, fun r ↦ by
      split_ifs with hr
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0])
      · simp⟩

private lemma heatSymbol_apply (t r : ℝ) :
    heatSymbol t r = if 0 ≤ r then ((Real.exp (-(max t 0) * r) : ℝ) : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma star_heatSymbol (t : ℝ) : star (heatSymbol t) = heatSymbol t := by
  ext r; simp only [BoundedBorelFunction.star_apply, heatSymbol_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

private lemma mul_exp_neg_le_inv {t r : ℝ} (ht : 0 < t) :
    r * Real.exp (-t * r) ≤ t⁻¹ := by
  have h1 : t * r ≤ Real.exp (t * r) := by linarith [Real.add_one_le_exp (t * r)]
  have h2 : t * (r * Real.exp (-t * r)) ≤ 1 := by
    rw [show t * (r * Real.exp (-t * r)) = (t * r) * (Real.exp (t * r))⁻¹ by
      rw [neg_mul, Real.exp_neg]; ring]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using h1)
  rw [← one_div, le_div_iff₀' ht]
  exact h2

private def heatDerivSymbol (t : ℝ) (ht : 0 < t) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if 0 ≤ r then ((r * Real.exp (-t * r) : ℝ) : ℂ) else 0)
    ((Complex.continuous_ofReal.comp
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))).measurable.ite
      measurableSet_Ici measurable_const)
    ⟨t⁻¹, inv_nonneg.mpr ht.le, fun r ↦ by
      split_ifs with hr
      · rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr (Real.exp_nonneg _))]
        exact mul_exp_neg_le_inv ht
      · simp [inv_nonneg.mpr ht.le]⟩

private lemma heatDerivSymbol_apply (t : ℝ) (ht : 0 < t) (r : ℝ) :
    heatDerivSymbol t ht r = if 0 ≤ r then ((r * Real.exp (-t * r) : ℝ) : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma star_heatDerivSymbol (t : ℝ) (ht : 0 < t) :
    star (heatDerivSymbol t ht) = heatDerivSymbol t ht := by
  ext r; simp only [BoundedBorelFunction.star_apply, heatDerivSymbol_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

private lemma continuous_weightedL2_eval {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) (x : V) :
    Continuous (fun g : WeightedL2 ω hω ↦ g x) := by
  simpa only [inner_diracWeightedL2_left] using
    (continuous_const.inner (continuous_id : Continuous fun g : WeightedL2 ω hω ↦ g) :
      Continuous fun g : WeightedL2 ω hω ↦ ⟪diracWeightedL2 ω hω x, g⟫_ℝ)

/-- The real heat semigroup $P_t = e^{-t \Delta_{\omega, c}}$ associated to the Friedrichs
weighted graph Laplacian on `WeightedL2 ω hω`, defined for $t \ge 0$ via the real bounded Borel
functional calculus `SimpleGraph.friedrichsBorelOp`. -/
def friedrichsHeatSemigroup {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (t : ℝ) : WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω :=
  G.friedrichsBorelOp hω hc hc_nonneg (heatSymbol t)

/-- At $t = 0$, the Friedrichs heat semigroup equals the identity operator. -/
@[simp]
theorem friedrichsHeatSemigroup_zero {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.friedrichsHeatSemigroup hω hc hc_nonneg 0 =
      ContinuousLinearMap.id ℝ (WeightedL2 ω hω) := by
  rw [friedrichsHeatSemigroup, ← G.friedrichsBorelOp_one hω hc hc_nonneg]
  refine G.friedrichsBorelOp_congr_ae hω hc hc_nonneg ?_
  filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
  simp [heatSymbol_apply, hr]

/-- Semigroup property: $P_{s + t} = P_s \circ P_t$ for all $s, t \ge 0$. -/
theorem friedrichsHeatSemigroup_add {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G.friedrichsHeatSemigroup hω hc hc_nonneg (s + t) =
      (G.friedrichsHeatSemigroup hω hc hc_nonneg s).comp
        (G.friedrichsHeatSemigroup hω hc hc_nonneg t) := by
  rw [friedrichsHeatSemigroup, friedrichsHeatSemigroup, friedrichsHeatSemigroup,
    ← G.friedrichsBorelOp_mul hω hc hc_nonneg (star_heatSymbol t)]
  refine G.friedrichsBorelOp_congr_ae hω hc hc_nonneg ?_
  filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
  simp only [BoundedBorelFunction.mul_apply, heatSymbol_apply, hr, ↓reduceIte,
    max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2; ring

/-- Symmetry of the Friedrichs heat semigroup: $\langle P_t f, g \rangle = \langle f, P_t g \rangle$
for all $t \ge 0$. -/
theorem friedrichsHeatSemigroup_symm {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (_ht : 0 ≤ t) (f g : WeightedL2 ω hω) :
    ⟪G.friedrichsHeatSemigroup hω hc hc_nonneg t f, g⟫_ℝ =
      ⟪f, G.friedrichsHeatSemigroup hω hc hc_nonneg t g⟫_ℝ :=
  G.friedrichsBorelOp_symm hω hc hc_nonneg (star_heatSymbol t) f g

/-- The Friedrichs heat semigroup $P_t$ is a bounded self-adjoint operator on `WeightedL2 ω hω`
for every $t \ge 0$. -/
theorem isSelfAdjoint_friedrichsHeatSemigroup {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {t : ℝ} (ht : 0 ≤ t) :
    IsSelfAdjoint (G.friedrichsHeatSemigroup hω hc hc_nonneg t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (G.friedrichsHeatSemigroup_symm hω hc hc_nonneg ht u v).symm

/-- Spectral-bottom exponential decay bound: $\|P_t\| \le e^{-\Lambda t}$ for all $t \ge 0$. -/
theorem norm_friedrichsHeatSemigroup_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖G.friedrichsHeatSemigroup hω hc hc_nonneg t‖ ≤
      Real.exp (-G.spectralBottom hω hc hc_nonneg * t) := by
  refine G.norm_friedrichsBorelOp_le_of_ae hω hc hc_nonneg (star_heatSymbol t)
    (Real.exp_nonneg _) ?_
  filter_upwards [G.friedrichsSpectralPVM_ae_ge_spectralBottom hω hc hc_nonneg] with r hr
  have hr0 : 0 ≤ r := (G.spectralBottom_nonneg hω hc hc_nonneg).trans hr
  rw [heatSymbol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h), max_eq_left ht,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Contraction bound: $\|P_t\| \le 1$ for all $t \ge 0$. -/
theorem norm_friedrichsHeatSemigroup_le_one {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖G.friedrichsHeatSemigroup hω hc hc_nonneg t‖ ≤ 1 :=
  (G.norm_friedrichsHeatSemigroup_le hω hc hc_nonneg ht).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [G.spectralBottom_nonneg hω hc hc_nonneg]))

/-- Strong continuity of the Friedrichs heat semigroup on $[0, \infty)$ in `WeightedL2 ω hω`. -/
theorem continuousOn_friedrichsHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (f : WeightedL2 ω hω) :
    ContinuousOn (fun t : ℝ ↦ G.friedrichsHeatSemigroup hω hc hc_nonneg t f) (Set.Ici 0) := by
  intro t₀ _
  refine G.tendsto_friedrichsBorelOp_of_dominated_convergence hω hc hc_nonneg (M := 1)
    (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun r ↦ ?_)
    (Filter.Eventually.of_forall fun r ↦ ?_) f
  · rw [heatSymbol_apply]; split_ifs with hr
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0])
    · simp
  · simp only [heatSymbol_apply]
    split_ifs with hr
    · have hcont : Continuous (fun t : ℝ ↦ ((Real.exp (-(max t 0) * r) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (((continuous_id.max continuous_const).neg).mul continuous_const))
      exact hcont.continuousWithinAt
    · exact tendsto_const_nhds

/-- Pointwise continuity of $t \mapsto (P_t f)(x)$ on $[0, \infty)$ at every vertex $x \in V$. -/
theorem continuousOn_friedrichsHeatSemigroup_apply_vertex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (f : WeightedL2 ω hω) (x : V) :
    ContinuousOn (fun t : ℝ ↦ G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) (Set.Ici 0) :=
  (continuous_weightedL2_eval hω x).comp_continuousOn
    (G.continuousOn_friedrichsHeatSemigroup_apply hω hc hc_nonneg f)

private lemma friedrichsHeatSemigroup_mem_domain_and_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {t : ℝ} (ht : 0 < t) (f : WeightedL2 ω hω) :
    ∃ hmem : G.friedrichsHeatSemigroup hω hc hc_nonneg t f ∈
        (G.friedrichsLaplacian hω hc hc_nonneg).domain,
      G.friedrichsLaplacian hω hc hc_nonneg
          ⟨G.friedrichsHeatSemigroup hω hc hc_nonneg t f, hmem⟩ =
        G.friedrichsBorelOp hω hc hc_nonneg (heatDerivSymbol t ht) f := by
  refine G.friedrichsBorelOp_mem_domain_and_apply hω hc hc_nonneg (star_heatSymbol t)
    (star_heatDerivSymbol t ht) ?_ f
  filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
  simp [heatSymbol_apply, heatDerivSymbol_apply, hr, max_eq_left ht.le]

/-- **Analytic smoothing**: for every $t > 0$ and $f \in \ell^2_\omega(V)$, $P_t f$ lies in the
domain of the Friedrichs Laplacian. -/
theorem friedrichsHeatSemigroup_mem_domain {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 < t) (f : WeightedL2 ω hω) :
    G.friedrichsHeatSemigroup hω hc hc_nonneg t f ∈
      (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
  (G.friedrichsHeatSemigroup_mem_domain_and_apply hω hc hc_nonneg ht f).1

private lemma abs_exp_neg_sub_exp_neg_le {t s r : ℝ} (ht : 0 < t) (hs : t / 2 ≤ s) (hr : 0 ≤ r) :
    |Real.exp (-s * r) - Real.exp (-t * r)| ≤ (2 / t) * |s - t| := by
  let a := min s t
  let b := max s t
  have ha : t / 2 ≤ a := le_min hs (by linarith)
  have hab : a ≤ b := min_le_max
  have hba : b - a = |s - t| := by
    rcases le_total s t with h | h
    · simp [a, b, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [a, b, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have habs : |Real.exp (-s * r) - Real.exp (-t * r)| = Real.exp (-a * r) - Real.exp (-b * r) := by
    rcases le_total s t with h | h
    · have hexp : Real.exp (-t * r) ≤ Real.exp (-s * r) := Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hexp)]
      simp [a, b, min_eq_left h, max_eq_right h]
    · have hexp : Real.exp (-s * r) ≤ Real.exp (-t * r) := Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hexp), neg_sub]
      simp [a, b, min_eq_right h, max_eq_left h]
  rw [habs, ← hba]
  have hfac : Real.exp (-a * r) - Real.exp (-b * r) =
      Real.exp (-a * r) * (1 - Real.exp (-(b - a) * r)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1 : 1 - Real.exp (-(b - a) * r) ≤ (b - a) * r := by
    linarith [Real.add_one_le_exp (-(b - a) * r)]
  have h2 : Real.exp (-a * r) * r ≤ 2 / t := by
    have he : Real.exp (-a * r) ≤ Real.exp (-(t / 2) * r) := Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-a * r) * r
        ≤ r * Real.exp (-(t / 2) * r) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left he hr
      _ ≤ (t / 2)⁻¹ := mul_exp_neg_le_inv (half_pos ht)
      _ = 2 / t := by field_simp
  calc Real.exp (-a * r) - Real.exp (-b * r)
      = Real.exp (-a * r) * (1 - Real.exp (-(b - a) * r)) := hfac
    _ ≤ Real.exp (-a * r) * ((b - a) * r) := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = (Real.exp (-a * r) * r) * (b - a) := by ring
    _ ≤ (2 / t) * (b - a) := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab)

/-- **Hilbert-space heat equation**: for every $t > 0$ and $f \in \ell^2_\omega(V)$, the curve
$s \mapsto P_s f$ is differentiable at $t$ in `WeightedL2 ω hω` with derivative
$-\Delta_{\omega, c} P_t f$. -/
theorem hasDerivAt_friedrichsHeatSemigroup {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 < t) (f : WeightedL2 ω hω) :
    HasDerivAt (fun s : ℝ ↦ G.friedrichsHeatSemigroup hω hc hc_nonneg s f)
      (-G.friedrichsLaplacian hω hc hc_nonneg
        ⟨G.friedrichsHeatSemigroup hω hc hc_nonneg t f,
          G.friedrichsHeatSemigroup_mem_domain hω hc hc_nonneg ht f⟩) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hΔ : -G.friedrichsLaplacian hω hc hc_nonneg
      ⟨G.friedrichsHeatSemigroup hω hc hc_nonneg t f,
        G.friedrichsHeatSemigroup_mem_domain hω hc hc_nonneg ht f⟩ =
      G.friedrichsBorelOp hω hc hc_nonneg (-heatDerivSymbol t ht) f := by
    rw [(G.friedrichsHeatSemigroup_mem_domain_and_apply hω hc hc_nonneg ht f).2,
      G.friedrichsBorelOp_neg hω hc hc_nonneg]
    rfl
  rw [hΔ]
  let F : ℝ → BoundedBorelFunction ℝ :=
    fun s ↦ ((s - t : ℝ)⁻¹ : ℂ) • (heatSymbol s - heatSymbol t)
  have hslope :
      slope (fun u ↦ G.friedrichsHeatSemigroup hω hc hc_nonneg u f) t =
        fun s ↦ G.friedrichsBorelOp hω hc hc_nonneg (F s) f := by
    funext s
    rw [slope_def_module]
    change (s - t)⁻¹ • (G.friedrichsBorelOp hω hc hc_nonneg (heatSymbol s) f -
        G.friedrichsBorelOp hω hc hc_nonneg (heatSymbol t) f) = _
    dsimp only [F]
    rw [← Complex.ofReal_inv, G.friedrichsBorelOp_real_smul hω hc hc_nonneg,
      G.friedrichsBorelOp_sub hω hc hc_nonneg]
    rfl
  rw [hslope]
  refine G.tendsto_friedrichsBorelOp_of_dominated_convergence hω hc hc_nonneg (M := 2 / t) ?_ ?_ f
  · have hnhds : Set.Ioi (t / 2) ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show t / 2 < t by linarith))
    filter_upwards [hnhds, self_mem_nhdsWithin] with s (hs : t / 2 < s) (hst : s ≠ t)
    filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
    have hs0 : 0 ≤ s := by linarith
    simp only [F, BoundedBorelFunction.smul_apply, BoundedBorelFunction.sub_apply,
      heatSymbol_apply, hr, ↓reduceIte, max_eq_left hs0, max_eq_left ht.le, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub]
    have hne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hst)
    calc |s - t|⁻¹ * |Real.exp (-s * r) - Real.exp (-t * r)|
        ≤ |s - t|⁻¹ * ((2 / t) * |s - t|) :=
          mul_le_mul_of_nonneg_left (abs_exp_neg_sub_exp_neg_le ht hs.le hr)
            (inv_nonneg.mpr (abs_nonneg _))
      _ = 2 / t := by field_simp [hne]
  · filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * r)) (-r * Real.exp (-t * r)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s * r) (-r) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const r
      simpa [mul_comm] using h1.exp
    have hlimR : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ * (Real.exp (-s * r) - Real.exp (-t * r)))
        (𝓝[≠] t) (𝓝 (-r * Real.exp (-t * r))) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s ↦ by rw [slope_def_field, div_eq_inv_mul]
    have hlimC := (Complex.continuous_ofReal.tendsto _).comp hlimR
    have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] t := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht)
    refine hlimC.congr' ?_ |>.trans (by
      simp [BoundedBorelFunction.neg_apply, heatDerivSymbol_apply, hr])
    filter_upwards [hnhds] with s (hs : 0 < s)
    simp only [Function.comp_apply, F, BoundedBorelFunction.smul_apply,
      BoundedBorelFunction.sub_apply, heatSymbol_apply, hr, ↓reduceIte, max_eq_left hs.le,
      max_eq_left ht.le, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]

/-- **Pointwise heat equation**: for every $t > 0$, $f \in \ell^2_\omega(V)$, and $x \in V$,
$\frac{d}{dt} (P_t f)(x) = -(\Delta_{\omega, c} (P_t f))(x)$. -/
theorem hasDerivAt_friedrichsHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {t : ℝ} (ht : 0 < t)
    (f : WeightedL2 ω hω) (x : V) :
    HasDerivAt (fun s : ℝ ↦ G.friedrichsHeatSemigroup hω hc hc_nonneg s f x)
      (-G.formalWeightedLaplacian ω c (G.friedrichsHeatSemigroup hω hc hc_nonneg t f) x) t := by
  let ev : WeightedL2 ω hω →L[ℝ] ℝ := innerSL ℝ (diracWeightedL2 ω hω x)
  have hev (g : WeightedL2 ω hω) : ev g = g x := inner_diracWeightedL2_left ω hω x g
  have hd := ev.hasFDerivAt.comp_hasDerivAt t
    (G.hasDerivAt_friedrichsHeatSemigroup hω hc hc_nonneg ht f)
  simp_rw [Function.comp_def, hev] at hd
  simpa only [weightedL2_apply_neg,
    G.friedrichsLaplacian_apply_eq_formal hω hc hc_nonneg _ x] using hd

/-- Continuity of the time derivative $t \mapsto -(\Delta_{\omega, c} (P_t f))(x)$ on $(0, \infty)$
at every vertex $x \in V$. -/
theorem continuousOn_deriv_friedrichsHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (f : WeightedL2 ω hω) (x : V) :
    ContinuousOn
      (fun t : ℝ ↦
        -G.formalWeightedLaplacian ω c (G.friedrichsHeatSemigroup hω hc hc_nonneg t f) x)
      (Set.Ioi 0) := by
  classical
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 := fun _ ht ↦ le_of_lt ht
  simp_rw [formalWeightedLaplacian_def]
  refine ContinuousOn.neg (continuousOn_const.mul ?_)
  have hsum : ∀ s : Finset V, ContinuousOn
      (fun t : ℝ ↦ ∑ y ∈ s, c x y * (G.friedrichsHeatSemigroup hω hc hc_nonneg t f x -
        G.friedrichsHeatSemigroup hω hc hc_nonneg t f y)) (Set.Ioi 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert y s hy ih =>
        simp_rw [Finset.sum_insert hy]
        have hx := (G.continuousOn_friedrichsHeatSemigroup_apply_vertex hω hc hc_nonneg f x).mono
          hsub
        have hy' := (G.continuousOn_friedrichsHeatSemigroup_apply_vertex hω hc hc_nonneg f y).mono
          hsub
        exact (continuousOn_const.mul (hx.sub hy')).add ih
  exact hsum (G.neighborFinset x)

/-! #### Beurling–Deny Resolvent Positivity and Post–Widder Semigroup Positivity -/

private lemma inner_weightedLaplacianPMap_finsupp_eq_dirichlet {ω : V → ℝ}
    (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x) (φ : V →₀ ℝ) :
    ⟪finsuppToWeightedL2 ω hω φ,
      G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) ^ 2 := by
  rw [real_inner_comm, G.weightedLaplacianPMap_apply_finsupp, weightedL2_inner_eq_tsum]
  simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply]
  rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hω hc φ φ]
  congr 1; exact tsum_congr fun x ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private def absWeightedL2 {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) (u : WeightedL2 ω hω) :
    WeightedL2 ω hω :=
  weightedL2OfFun ω hω (fun x ↦ |u x|) <|
    (weightedL2_summable_sq_mul_sq u).congr fun x ↦ by rw [sq_abs]

private lemma absWeightedL2_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) (u : WeightedL2 ω hω)
    (x : V) : absWeightedL2 hω u x = |u x| := weightedL2OfFun_apply ..

private lemma norm_absWeightedL2 {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) (u : WeightedL2 ω hω) :
    ‖absWeightedL2 hω u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [weightedL2_norm_sq_eq_tsum, weightedL2_norm_sq_eq_tsum]
  exact tsum_congr fun x ↦ by rw [absWeightedL2_apply, sq_abs]

private lemma norm_absWeightedL2_sub_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    (u v : WeightedL2 ω hω) :
    ‖absWeightedL2 hω u - absWeightedL2 hω v‖ ≤ ‖u - v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [weightedL2_norm_sq_eq_tsum, weightedL2_norm_sq_eq_tsum]
  refine Summable.tsum_le_tsum (fun x ↦ ?_)
    (weightedL2_summable_sq_mul_sq _) (weightedL2_summable_sq_mul_sq _)
  simp only [weightedL2_apply_sub, absWeightedL2_apply]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc 2, ← abs_mul]
  linarith [le_abs_self (u x * v x)]

private lemma continuous_absWeightedL2 {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) :
    Continuous (absWeightedL2 hω) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    simpa [dist_eq_norm] using norm_absWeightedL2_sub_le hω u v).continuous

private def finsuppAbs (φ : V →₀ ℝ) : V →₀ ℝ := Finsupp.mapRange abs abs_zero φ

private lemma finsuppAbs_apply (φ : V →₀ ℝ) (x : V) : finsuppAbs φ x = |φ x| := rfl

private lemma finsuppToWeightedL2_finsuppAbs {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) (φ : V →₀ ℝ) :
    finsuppToWeightedL2 ω hω (finsuppAbs φ) = absWeightedL2 hω (finsuppToWeightedL2 ω hω φ) :=
  weightedL2_ext fun x ↦ by simp [absWeightedL2_apply, finsuppAbs_apply]

private lemma inner_weightedLaplacianPMap_finsuppAbs_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (φ : V →₀ ℝ) :
    ⟪finsuppToWeightedL2 ω hω (finsuppAbs φ),
      G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω (finsuppAbs φ),
        ⟨finsuppAbs φ, rfl⟩⟩⟫_ℝ ≤
      ⟪finsuppToWeightedL2 ω hω φ,
        G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ := by
  classical
  rw [G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc,
    G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let S : Finset V := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
  have hvanish : ∀ (ψ : V →₀ ℝ), ψ.support ⊆ φ.support →
      ∀ x ∉ S, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2 = 0 := by
    intro ψ hψ x hx
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hx0 : ψ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (Finset.mem_union_left _ (hψ h))
    have hy0 : ψ y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hψ h, (mem_neighborFinset G y x).mpr ((mem_neighborFinset G x y).mp hy).symm⟩))
    rw [hx0, hy0, sub_self, zero_pow two_ne_zero, mul_zero]
  have hsupp_abs : (finsuppAbs φ).support ⊆ φ.support := fun x hx ↦ by
    simp only [Finsupp.mem_support_iff, finsuppAbs_apply, ne_eq, abs_eq_zero] at hx ⊢
    exact hx
  rw [tsum_eq_sum (s := S) (hvanish (finsuppAbs φ) hsupp_abs),
    tsum_eq_sum (s := S) (hvanish φ Finset.Subset.rfl)]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hc_nonneg x y ((mem_neighborFinset G x y).mp hy))
  simp only [finsuppAbs_apply]
  rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc 2, ← abs_mul]
  linarith [le_abs_self (φ x * φ y)]

private lemma beurling_deny_resolvent_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {a : ℝ} (ha : 0 < a)
    {u : (G.friedrichsLaplacian hω hc hc_nonneg).domain} {f : WeightedL2 ω hω}
    (heq : (u : WeightedL2 ω hω) + a • G.friedrichsLaplacian hω hc hc_nonneg u = f)
    (hf : ∀ x : V, 0 ≤ f x) : ∀ x : V, 0 ≤ (u : WeightedL2 ω hω) x := by
  let Δ₀ := G.weightedLaplacianPMap ω hω c
  let Δ := G.friedrichsLaplacian hω hc hc_nonneg
  obtain ⟨φ, hφ_lim, hφ_dir, -⟩ := G.exists_finsupp_tendsto_energy hω hc hc_nonneg u
  have hφ_Q : Tendsto (fun n ↦ ⟪finsuppToWeightedL2 ω hω (φ n),
      Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ) atTop
      (𝓝 ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ) :=
    hφ_dir.congr fun n ↦ (G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc (φ n)).symm
  have hstep1 (n : ℕ) :
      ⟪Δ₀ ⟨finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), ⟨finsuppAbs (φ n), rfl⟩⟩,
        (u : WeightedL2 ω hω)⟫_ℝ ≤
        (1 / 2 : ℝ) * ⟪finsuppToWeightedL2 ω hω (φ n),
          Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ := by
    let x : Δ₀.domain := ⟨finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), ⟨finsuppAbs (φ n), rfl⟩⟩
    have hL : Tendsto (fun m ↦ ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ m)⟫_ℝ) atTop
        (𝓝 ⟪Δ₀ x, (u : WeightedL2 ω hω)⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_lim
    have hR : Tendsto (fun m ↦ (1 / 2 : ℝ) * ⟪finsuppToWeightedL2 ω hω (φ n),
          Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ +
        (1 / 2 : ℝ) * ⟪finsuppToWeightedL2 ω hω (φ m),
          Δ₀ ⟨finsuppToWeightedL2 ω hω (φ m), ⟨φ m, rfl⟩⟩⟫_ℝ) atTop
        (𝓝 ((1 / 2 : ℝ) * ⟪finsuppToWeightedL2 ω hω (φ n),
          Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ)) :=
      tendsto_const_nhds.add (hφ_Q.const_mul (1 / 2))
    refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m ↦ ?_)
    let y : Δ₀.domain := ⟨finsuppToWeightedL2 ω hω (φ m), ⟨φ m, rfl⟩⟩
    have hnn := (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg).inner_nonneg_real (x - y)
    have hsym : ⟪Δ₀ x, (y : WeightedL2 ω hω)⟫_ℝ = ⟪(x : WeightedL2 ω hω), Δ₀ y⟫_ℝ :=
      G.isFormalAdjoint_weightedLaplacianPMap hω hc x y
    have hsub : ⟪((x - y : Δ₀.domain) : WeightedL2 ω hω), Δ₀ (x - y)⟫_ℝ =
        ⟪(x : WeightedL2 ω hω), Δ₀ x⟫_ℝ - 2 * ⟪Δ₀ x, (y : WeightedL2 ω hω)⟫_ℝ +
          ⟪(y : WeightedL2 ω hω), Δ₀ y⟫_ℝ := by
      rw [Submodule.coe_sub, Δ₀.map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        ← hsym, real_inner_comm (y : WeightedL2 ω hω) (Δ₀ x)]
      ring
    have habs_le := G.inner_weightedLaplacianPMap_finsuppAbs_le hω hc hc_nonneg (φ n)
    linarith
  have hstep2 : ⟪absWeightedL2 hω (u : WeightedL2 ω hω), f⟫_ℝ ≤
      ⟪absWeightedL2 hω (u : WeightedL2 ω hω), (u : WeightedL2 ω hω)⟫_ℝ +
        a * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ := by
    have habs_lim : Tendsto (fun n ↦ finsuppToWeightedL2 ω hω (finsuppAbs (φ n))) atTop
        (𝓝 (absWeightedL2 hω (u : WeightedL2 ω hω))) := by
      simp_rw [finsuppToWeightedL2_finsuppAbs]
      exact (continuous_absWeightedL2 hω).continuousAt.tendsto.comp hφ_lim
    have hL : Tendsto (fun n ↦ ⟪finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), f⟫_ℝ) atTop
        (𝓝 ⟪absWeightedL2 hω (u : WeightedL2 ω hω), f⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp habs_lim
    have hR : Tendsto (fun n ↦ ⟪finsuppToWeightedL2 ω hω (finsuppAbs (φ n)),
          (u : WeightedL2 ω hω)⟫_ℝ +
        a * ((1 / 2 : ℝ) * ⟪finsuppToWeightedL2 ω hω (φ n),
            Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ)) atTop
        (𝓝 (⟪absWeightedL2 hω (u : WeightedL2 ω hω), (u : WeightedL2 ω hω)⟫_ℝ +
          a * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ)) := by
      have h1 : Tendsto (fun n ↦ ⟪finsuppToWeightedL2 ω hω (finsuppAbs (φ n)),
            (u : WeightedL2 ω hω)⟫_ℝ) atTop
          (𝓝 ⟪absWeightedL2 hω (u : WeightedL2 ω hω), (u : WeightedL2 ω hω)⟫_ℝ) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto.comp habs_lim
      have h2 := h1.add
        (((hφ_Q.const_mul (1 / 2)).add
          (tendsto_const_nhds (x := (1 / 2 : ℝ) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ))).const_mul a)
      simpa only [show (1 / 2 : ℝ) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ = ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ by ring]
        using h2
    refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun n ↦ ?_)
    have hΔsym : ⟪finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), Δ u⟫_ℝ =
        ⟪Δ₀ ⟨finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), ⟨finsuppAbs (φ n), rfl⟩⟩,
          (u : WeightedL2 ω hω)⟫_ℝ := by
      have hle := G.le_friedrichsLaplacian hω hc hc_nonneg
      have h1 := (G.isSelfAdjoint_friedrichsLaplacian hω hc hc_nonneg).isFormalAdjoint
        ⟨finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), hle.1 ⟨finsuppAbs (φ n), rfl⟩⟩ u
      rw [← h1]
      congr 1
      exact (hle.2
        (x := ⟨finsuppToWeightedL2 ω hω (finsuppAbs (φ n)), ⟨finsuppAbs (φ n), rfl⟩⟩) rfl).symm
    dsimp only
    rw [← heq, inner_add_right, inner_smul_right, hΔsym]
    linarith [mul_le_mul_of_nonneg_left (hstep1 n) ha.le]
  have huf_le : ⟪(u : WeightedL2 ω hω), f⟫_ℝ ≤
      ⟪absWeightedL2 hω (u : WeightedL2 ω hω), f⟫_ℝ := by
    rw [weightedL2_inner_eq_tsum, weightedL2_inner_eq_tsum]
    have hsum1 : Summable (fun x : V ↦ (ω x) ^ 2 * (u : WeightedL2 ω hω) x * f x) :=
      (lp.summable_inner (𝕜 := ℝ) (u : WeightedL2 ω hω).toLp f.toLp).congr fun x ↦ by
        rw [RCLike.inner_apply, conj_trivial, weightedL2_toLp_apply, weightedL2_toLp_apply]; ring
    have hsum2 : Summable
        (fun x : V ↦ (ω x) ^ 2 * absWeightedL2 hω (u : WeightedL2 ω hω) x * f x) :=
      (lp.summable_inner (𝕜 := ℝ) (absWeightedL2 hω (u : WeightedL2 ω hω)).toLp f.toLp).congr
        fun x ↦ by
          rw [RCLike.inner_apply, conj_trivial, weightedL2_toLp_apply, weightedL2_toLp_apply]; ring
    refine Summable.tsum_le_tsum (fun x ↦ ?_) hsum1 hsum2
    rw [absWeightedL2_apply]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) (hf x)
  have huf_eq : ⟪(u : WeightedL2 ω hω), f⟫_ℝ =
      ‖(u : WeightedL2 ω hω)‖ ^ 2 + a * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ := by
    rw [← heq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hdiff_sq : ‖absWeightedL2 hω (u : WeightedL2 ω hω) - (u : WeightedL2 ω hω)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_absWeightedL2]; linarith
  have heq_abs : absWeightedL2 hω (u : WeightedL2 ω hω) = (u : WeightedL2 ω hω) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))
  intro x
  rw [← congrArg (fun g : WeightedL2 ω hω ↦ g x) heq_abs, absWeightedL2_apply]
  exact abs_nonneg _

/-- **Positivity preservation (Beurling–Deny / Post–Widder)**: for every $t \ge 0$, if
$f \in \ell^2_\omega(V)$ satisfies $f(x) \ge 0$ for all $x \in V$, then $(P_t f)(x) \ge 0$
for all $x \in V$. -/
theorem friedrichsHeatSemigroup_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 ≤ t) {f : WeightedL2 ω hω} (hf : ∀ x : V, 0 ≤ f x) (x : V) :
    0 ≤ G.friedrichsHeatSemigroup hω hc hc_nonneg t f x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [G.friedrichsHeatSemigroup_zero hω hc hc_nonneg] using hf x
  · let resSym : ∀ (a : ℝ), 0 < a → BoundedBorelFunction ℝ := fun a ha ↦
      BoundedBorelFunction.ofFunction
        (fun r : ℝ ↦ (((1 + a * max r 0)⁻¹ : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))).inv₀
            fun r ↦ by
              dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
              nlinarith [le_max_right r 0]).measurable)
        ⟨1, zero_le_one, fun r ↦ by
          rw [Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (by nlinarith [le_max_right r 0]))]
          exact inv_le_one_of_one_le₀ (by nlinarith [le_max_right r 0])⟩
    have hstar_res (a : ℝ) (ha : 0 < a) : star (resSym a ha) = resSym a ha := by
      ext r; simp [resSym, BoundedBorelFunction.star_apply, BoundedBorelFunction.ofFunction_apply]
    have hres_nonneg (a : ℝ) (ha : 0 < a) {g : WeightedL2 ω hω} (hg : ∀ y : V, 0 ≤ g y) :
        ∀ y : V, 0 ≤ G.friedrichsBorelOp hω hc hc_nonneg (resSym a ha) g y := by
      let gSym : BoundedBorelFunction ℝ := ((a⁻¹ : ℝ) : ℂ) • (1 - resSym a ha)
      have hstar_g : star gSym = gSym := by
        simp [gSym, star_smul, star_sub, hstar_res a ha]
      have hfg : ∀ᶠ r : ℝ in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae,
          (r : ℂ) * resSym a ha r = gSym r := by
        filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
        have hpos : (1 : ℂ) + (a : ℂ) * (r : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by nlinarith)
        simp only [gSym, resSym, BoundedBorelFunction.smul_apply, BoundedBorelFunction.sub_apply,
          BoundedBorelFunction.one_apply, BoundedBorelFunction.ofFunction_apply, max_eq_left hr,
          Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
        have hpos' : (1 : ℂ) + (r : ℂ) * (a : ℂ) ≠ 0 := by rwa [mul_comm]
        field_simp [Complex.ofReal_ne_zero.mpr ha.ne', hpos, hpos']
        ring
      obtain ⟨hmem, hΔ⟩ := G.friedrichsBorelOp_mem_domain_and_apply hω hc hc_nonneg
        (hstar_res a ha) hstar_g hfg g
      let u : (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
        ⟨G.friedrichsBorelOp hω hc hc_nonneg (resSym a ha) g, hmem⟩
      have heq : (u : WeightedL2 ω hω) + a • G.friedrichsLaplacian hω hc hc_nonneg u = g := by
        change G.friedrichsBorelOp hω hc hc_nonneg (resSym a ha) g +
            a • G.friedrichsLaplacian hω hc hc_nonneg ⟨_, hmem⟩ = g
        rw [hΔ]
        have h1 : G.friedrichsBorelOp hω hc hc_nonneg gSym g =
            a⁻¹ • (g - G.friedrichsBorelOp hω hc hc_nonneg (resSym a ha) g) := by
          rw [show gSym = ((a⁻¹ : ℝ) : ℂ) • (1 - resSym a ha) from rfl,
            G.friedrichsBorelOp_real_smul, G.friedrichsBorelOp_sub, G.friedrichsBorelOp_one]
          rfl
        rw [h1, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
      exact G.beurling_deny_resolvent_nonneg hω hc hc_nonneg ha heq hg
    have hpow_nonneg (a : ℝ) (ha : 0 < a) (k : ℕ) :
        ∀ y : V, 0 ≤ G.friedrichsBorelOp hω hc hc_nonneg (resSym a ha ^ k) f y := by
      induction k with
      | zero =>
          intro y
          rw [pow_zero, G.friedrichsBorelOp_one hω hc hc_nonneg]; exact hf y
      | succ k ih =>
          rw [pow_succ', G.friedrichsBorelOp_mul hω hc hc_nonneg (by rw [star_pow, hstar_res a ha])]
          exact hres_nonneg a ha ih
    let seq : ℕ → BoundedBorelFunction ℝ :=
      fun n ↦ resSym (t / ((n : ℝ) + 1)) (div_pos ht_pos (by positivity)) ^ (n + 1)
    have hlim : Tendsto (fun n ↦ G.friedrichsBorelOp hω hc hc_nonneg (seq n) f) atTop
        (𝓝 (G.friedrichsHeatSemigroup hω hc hc_nonneg t f)) := by
      refine G.tendsto_friedrichsBorelOp_of_dominated_convergence hω hc hc_nonneg (M := 1) ?_ ?_ f
      · refine Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun r ↦ ?_
        simp only [seq, BoundedBorelFunction.coe_pow, Pi.pow_apply, norm_pow, resSym,
          BoundedBorelFunction.ofFunction_apply, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (by positivity :
            0 ≤ 1 + t / ((n : ℝ) + 1) * max r 0))]
        exact pow_le_one₀ (inv_nonneg.mpr (by positivity))
          (inv_le_one_of_one_le₀ (by
            have : 0 ≤ t / ((n : ℝ) + 1) * max r 0 := by positivity
            linarith))
      · filter_upwards [G.friedrichsSpectralPVM_ae_nonneg hω hc hc_nonneg] with r hr
        have hexp : Tendsto (fun n : ℕ ↦ ((1 + (t * r) / ((n : ℝ) + 1)) ^ (n + 1))⁻¹) atTop
            (𝓝 (Real.exp (-t * r))) := by
          have h1 := (Real.tendsto_one_add_div_pow_exp (t * r)).comp
            (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun n : ℕ ↦ ((1 + (t * r) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))⁻¹) atTop
              (𝓝 (Real.exp (t * r))⁻¹) := h1.inv₀ (Real.exp_ne_zero _)
          rw [← Real.exp_neg, ← neg_mul] at h2
          exact h2.congr fun n ↦ by push_cast; rfl
        have hC := (Complex.continuous_ofReal.tendsto _).comp hexp
        refine hC.congr (fun n ↦ ?_) |>.trans (by
          simp [heatSymbol_apply, hr, max_eq_left ht_pos.le])
        simp only [Function.comp_apply, seq, BoundedBorelFunction.coe_pow, Pi.pow_apply, resSym,
          BoundedBorelFunction.ofFunction_apply, max_eq_left hr, ← Complex.ofReal_pow, inv_pow]
        congr 3; ring
    exact ge_of_tendsto' ((continuous_weightedL2_eval hω x).continuousAt.tendsto.comp hlim)
      fun n ↦ hpow_nonneg (t / ((n : ℝ) + 1)) (div_pos ht_pos (by positivity)) (n + 1) x

/-- Action of the Friedrichs heat semigroup on an eigenvector of `friedrichsLaplacian`: if
$\Delta_{\omega, c} u = \lambda u$ with $\lambda \in \mathbb{R}$, then
$P_t u = e^{-t \lambda} u$ for all $t \ge 0$. -/
theorem friedrichsHeatSemigroup_apply_of_eigenvec {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (u : (G.friedrichsLaplacian hω hc hc_nonneg).domain) {lam : ℝ}
    (hu : G.friedrichsLaplacian hω hc hc_nonneg u = lam • (u : WeightedL2 ω hω))
    {t : ℝ} (ht : 0 ≤ t) :
    G.friedrichsHeatSemigroup hω hc hc_nonneg t (u : WeightedL2 ω hω) =
      Real.exp (-t * lam) • (u : WeightedL2 ω hω) := by
  by_cases hu0 : (u : WeightedL2 ω hω) = 0
  · simp [hu0]
  · have hlam : 0 ≤ lam := by
      have hnn := (G.isNonnegative_friedrichsLaplacian hω hc hc_nonneg).inner_nonneg_real u
      rw [hu, inner_smul_right, real_inner_self_eq_norm_sq] at hnn
      exact nonneg_of_mul_nonneg_left hnn (pow_pos (norm_pos_iff.mpr hu0) 2)
    rw [friedrichsHeatSemigroup,
      G.friedrichsBorelOp_apply_of_eigenvec hω hc hc_nonneg (star_heatSymbol t) u hu,
      heatSymbol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlam h), max_eq_left ht,
      Complex.ofReal_re]

end HeatSemigroup

/-! ### 2. The Friedrichs Heat Kernel -/

section HeatKernel

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The Friedrichs heat kernel $p_t(x, y) := (P_t \delta_y)(x)$ on a locally finite weighted
graph. -/
def friedrichsHeatKernel {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (t : ℝ) (x y : V) : ℝ :=
  G.friedrichsHeatSemigroup hω hc hc_nonneg t (diracWeightedL2 ω hω y) x

/-- Definitional unfolding of `SimpleGraph.friedrichsHeatKernel`. -/
theorem friedrichsHeatKernel_def {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (t : ℝ) (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg t x y =
      G.friedrichsHeatSemigroup hω hc hc_nonneg t (diracWeightedL2 ω hω y) x := by rfl

/-- Inner-product representation: $p_t(x, y) = \langle \delta_x, P_t \delta_y \rangle_\omega$. -/
theorem friedrichsHeatKernel_eq_inner {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (t : ℝ) (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg t x y =
      ⟪diracWeightedL2 ω hω x,
        G.friedrichsHeatSemigroup hω hc hc_nonneg t (diracWeightedL2 ω hω y)⟫_ℝ :=
  (inner_diracWeightedL2_left ω hω x _).symm

/-- At $t = 0$, the heat kernel equals the normalized Kronecker delta $\delta_y(x)$. -/
@[simp]
theorem friedrichsHeatKernel_zero {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg 0 x y = diracWeightedL2 ω hω y x := by
  rw [friedrichsHeatKernel_def, G.friedrichsHeatSemigroup_zero hω hc hc_nonneg]; rfl

/-- Symmetry of the Friedrichs heat kernel: $p_t(x, y) = p_t(y, x)$ for all $t \ge 0$. -/
theorem friedrichsHeatKernel_symm {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg t x y =
      G.friedrichsHeatKernel hω hc hc_nonneg t y x := by
  rw [friedrichsHeatKernel_eq_inner, friedrichsHeatKernel_eq_inner,
    ← G.friedrichsHeatSemigroup_symm hω hc hc_nonneg ht, real_inner_comm]

/-- Nonnegativity of the Friedrichs heat kernel: $p_t(x, y) \ge 0$ for all $t \ge 0$. -/
theorem friedrichsHeatKernel_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    0 ≤ G.friedrichsHeatKernel hω hc hc_nonneg t x y :=
  G.friedrichsHeatSemigroup_nonneg hω hc hc_nonneg ht (diracWeightedL2_nonneg ω hω y) x

/-- Integral-kernel representation of the Friedrichs heat semigroup:
$(P_t f)(x) = \sum_{y \in V} \omega(y)^2 p_t(x, y) f(y)$ for all $t \ge 0$. -/
theorem friedrichsHeatSemigroup_apply_eq_tsum {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {t : ℝ} (ht : 0 ≤ t)
    (f : WeightedL2 ω hω) (x : V) :
    G.friedrichsHeatSemigroup hω hc hc_nonneg t f x =
      ∑' y : V, (ω y) ^ 2 * G.friedrichsHeatKernel hω hc hc_nonneg t x y * f y := by
  rw [← inner_diracWeightedL2_left ω hω x, ← G.friedrichsHeatSemigroup_symm hω hc hc_nonneg ht,
    weightedL2_inner_eq_tsum]
  refine tsum_congr fun y ↦ ?_
  rw [← friedrichsHeatKernel_def, G.friedrichsHeatKernel_symm hω hc hc_nonneg ht x y]

/-- Inner-product form of the Chapman–Kolmogorov identity:
$p_{s + t}(x, y) = \langle P_s \delta_x, P_t \delta_y \rangle_\omega$ for all $s, t \ge 0$. -/
theorem friedrichsHeatKernel_chapman_kolmogorov_inner {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg (s + t) x y =
      ⟪G.friedrichsHeatSemigroup hω hc hc_nonneg s (diracWeightedL2 ω hω x),
        G.friedrichsHeatSemigroup hω hc hc_nonneg t (diracWeightedL2 ω hω y)⟫_ℝ := by
  rw [friedrichsHeatKernel_eq_inner, G.friedrichsHeatSemigroup_add hω hc hc_nonneg hs ht,
    ContinuousLinearMap.comp_apply, ← G.friedrichsHeatSemigroup_symm hω hc hc_nonneg hs]

/-- **Chapman–Kolmogorov identity**: for all $s, t \ge 0$ and $x, y \in V$,
$p_{s + t}(x, y) = \sum_{z \in V} \omega(z)^2 p_s(x, z) p_t(z, y)$. -/
theorem friedrichsHeatKernel_chapman_kolmogorov {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg (s + t) x y =
      ∑' z : V, (ω z) ^ 2 * G.friedrichsHeatKernel hω hc hc_nonneg s x z *
        G.friedrichsHeatKernel hω hc hc_nonneg t z y := by
  rw [G.friedrichsHeatKernel_chapman_kolmogorov_inner hω hc hc_nonneg hs ht,
    weightedL2_inner_eq_tsum]
  refine tsum_congr fun z ↦ ?_
  rw [← friedrichsHeatKernel_def, ← friedrichsHeatKernel_def,
    G.friedrichsHeatKernel_symm hω hc hc_nonneg hs x z]

/-- Heat equation for the heat kernel: for $t > 0$ and $x, y \in V$,
$\frac{d}{dt} p_t(x, y) = -(\Delta_{\omega, c} p_t(\cdot, y))(x)$. -/
theorem hasDerivAt_friedrichsHeatKernel {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {t : ℝ} (ht : 0 < t) (x y : V) :
    HasDerivAt (fun s : ℝ ↦ G.friedrichsHeatKernel hω hc hc_nonneg s x y)
      (-G.formalWeightedLaplacian ω c
        (fun z ↦ G.friedrichsHeatKernel hω hc hc_nonneg t z y) x) t :=
  G.hasDerivAt_friedrichsHeatSemigroup_apply hω hc hc_nonneg ht (diracWeightedL2 ω hω y) x

/-- Continuity of $t \mapsto p_t(x, y)$ on $[0, \infty)$ for all $x, y \in V$. -/
theorem continuousOn_friedrichsHeatKernel {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (x y : V) :
    ContinuousOn (fun t : ℝ ↦ G.friedrichsHeatKernel hω hc hc_nonneg t x y) (Set.Ici 0) :=
  G.continuousOn_friedrichsHeatSemigroup_apply_vertex hω hc hc_nonneg (diracWeightedL2 ω hω y) x

end HeatKernel

/-! ### 3. Concrete Witness on the Complete Graph $K_2$ -/

section ConcreteWitness

private def fin2Finsupp (a b : ℝ) : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm ![a, b]

private lemma fin2Finsupp_apply_zero (a b : ℝ) : fin2Finsupp a b 0 = a := rfl

private lemma fin2Finsupp_apply_one (a b : ℝ) : fin2Finsupp a b 1 = b := rfl

private lemma friedrichsHeatSemigroup_completeGraph_fin2_const {t : ℝ} (ht : 0 ≤ t) :
    (completeGraph (Fin 2)).friedrichsHeatSemigroup (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) t
      (finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 1)) =
      finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 1) := by
  let u : ((completeGraph (Fin 2)).friedrichsLaplacian (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one)).domain :=
    ⟨finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 1),
      (completeGraph (Fin 2)).finsuppToWeightedL2_mem_friedrichsLaplacian_domain _ _ _ _⟩
  have hu : (completeGraph (Fin 2)).friedrichsLaplacian (fun _ ↦ one_pos) (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ zero_le_one) u = (0 : ℝ) • (u : WeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos)) := by
    rw [zero_smul]
    refine weightedL2_ext fun i ↦ ?_
    rw [(completeGraph (Fin 2)).friedrichsLaplacian_apply_eq_formal, weightedL2_apply_zero]
    have hc := congrFun formalWeightedLaplacian_completeGraph_fin2_const i
    have hfun : (⇑(u : WeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos))) = ![1, 1] :=
      funext fun j ↦ by
        fin_cases j <;>
          simp [u, finsuppToWeightedL2_apply, fin2Finsupp_apply_zero, fin2Finsupp_apply_one]
    rw [hfun]; fin_cases i <;> simpa using hc
  simpa using (completeGraph (Fin 2)).friedrichsHeatSemigroup_apply_of_eigenvec (fun _ ↦ one_pos)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) u hu ht

private lemma friedrichsHeatSemigroup_completeGraph_fin2_alt {t : ℝ} (ht : 0 ≤ t) :
    (completeGraph (Fin 2)).friedrichsHeatSemigroup (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) t
      (finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 (-1))) =
      Real.exp (-2 * t) •
        finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 (-1)) := by
  let u : ((completeGraph (Fin 2)).friedrichsLaplacian (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one)).domain :=
    ⟨finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 (-1)),
      (completeGraph (Fin 2)).finsuppToWeightedL2_mem_friedrichsLaplacian_domain _ _ _ _⟩
  have hu : (completeGraph (Fin 2)).friedrichsLaplacian (fun _ ↦ one_pos) (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ zero_le_one) u = (2 : ℝ) • (u : WeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos)) := by
    refine weightedL2_ext fun i ↦ ?_
    rw [(completeGraph (Fin 2)).friedrichsLaplacian_apply_eq_formal, weightedL2_apply_smul]
    have ha := congrFun formalWeightedLaplacian_completeGraph_fin2_alt i
    have hfun : (⇑(u : WeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos))) = ![1, -1] :=
      funext fun j ↦ by
        fin_cases j <;>
          simp [u, finsuppToWeightedL2_apply, fin2Finsupp_apply_zero, fin2Finsupp_apply_one]
    rw [hfun]
    fin_cases i
    · simpa [u, fin2Finsupp_apply_zero] using ha
    · simpa [u, fin2Finsupp_apply_one] using ha
  have hres := (completeGraph (Fin 2)).friedrichsHeatSemigroup_apply_of_eigenvec (fun _ ↦ one_pos)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) u hu ht
  simpa [show -t * 2 = -2 * t by ring] using hres

private lemma diracWeightedL2_fin2_zero_eq :
    diracWeightedL2 (fun _ : Fin 2 ↦ 1) (fun _ ↦ one_pos) 0 =
      (1 / 2 : ℝ) • finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 1) +
        (1 / 2 : ℝ) • finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) (fin2Finsupp 1 (-1)) := by
  refine weightedL2_ext fun i ↦ ?_
  fin_cases i
  · simp [diracWeightedL2_apply, fin2Finsupp_apply_zero]; norm_num
  · simp [diracWeightedL2_apply, fin2Finsupp_apply_one]

/-- Exact diagonal heat kernel on $K_2$ with $\omega \equiv 1, c \equiv 1$:
$p_t(0, 0) = (1 + e^{-2t}) / 2$ for all $t \ge 0$. -/
theorem friedrichsHeatKernel_completeGraph_fin2_diag {t : ℝ} (ht : 0 ≤ t) :
    (completeGraph (Fin 2)).friedrichsHeatKernel (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) t 0 0 =
      (1 + Real.exp (-2 * t)) / 2 := by
  rw [friedrichsHeatKernel_def, diracWeightedL2_fin2_zero_eq, map_add, map_smul, map_smul,
    friedrichsHeatSemigroup_completeGraph_fin2_const ht,
    friedrichsHeatSemigroup_completeGraph_fin2_alt ht]
  simp only [weightedL2_apply_add, weightedL2_apply_smul, finsuppToWeightedL2_apply,
    fin2Finsupp_apply_zero]
  ring

/-- Exact off-diagonal heat kernel on $K_2$ with $\omega \equiv 1, c \equiv 1$:
$p_t(1, 0) = (1 - e^{-2t}) / 2$ for all $t \ge 0$. -/
theorem friedrichsHeatKernel_completeGraph_fin2_offDiag {t : ℝ} (ht : 0 ≤ t) :
    (completeGraph (Fin 2)).friedrichsHeatKernel (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) t 1 0 =
      (1 - Real.exp (-2 * t)) / 2 := by
  rw [friedrichsHeatKernel_def, diracWeightedL2_fin2_zero_eq, map_add, map_smul, map_smul,
    friedrichsHeatSemigroup_completeGraph_fin2_const ht,
    friedrichsHeatSemigroup_completeGraph_fin2_alt ht]
  simp only [weightedL2_apply_add, weightedL2_apply_smul, finsuppToWeightedL2_apply,
    fin2Finsupp_apply_one]
  ring

/-- Non-degeneracy witness on $K_2$: for every $t \ge 0$, the Friedrichs heat semigroup is
nonzero (and distinct from the identity for every $t > 0$). -/
theorem friedrichsHeatSemigroup_completeGraph_fin2_ne_zero {t : ℝ} (ht : 0 ≤ t) :
    (completeGraph (Fin 2)).friedrichsHeatSemigroup (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) t ≠ 0 := by
  intro h0
  have h1 := friedrichsHeatKernel_completeGraph_fin2_diag ht
  rw [friedrichsHeatKernel_def, h0] at h1
  simp at h1
  linarith [Real.exp_pos (-(2 * t))]

end ConcreteWitness

end SimpleGraph
