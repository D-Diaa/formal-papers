module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Polyharmonic Heat Kernels, Killed Exit Series, and Gaussian Sub-Markov Base Case

This module develops the canonical analytical objects governing discrete-time first-exit series for
one-dimensional $2N$-th order polyharmonic heat equations
$$\frac{\partial u}{\partial t} = (-1)^{N-1} \frac{\partial^{2N} u}{\partial x^{2N}},$$
establishes their algebraic and measure-theoretic operator API, proves the Gaussian ($N = 1$)
evaluation and exact sub-Markov exit-series bound (giving the $N = 1$ boundary-layer estimate with
sharp constant $1$), and establishes sharpness counterexamples demonstrating the necessity of
nonnegative discounting ($\lambda \ge 0$) and exterior growth control.

## Main declarations

- `PaperLib.ProbabilityTheory.polyharmonicHeatSymbol`: Fourier symbol $\mathrm{e}^{-t u^{2N}}$ of
  the $2N$-th order polyharmonic heat operator, with `_def`, `@[simp, grind =]` evaluation lemmas,
  positivity, semigroup identity, and $L^1(\mathbb{R})$ integrability.
- `PaperLib.ProbabilityTheory.polyharmonicHeatKernel`: real-valued polyharmonic heat-type kernel
  $p_N(t; x) = (2\pi)^{-1} \int_{\mathbb{R}} \mathrm{e}^{-t u^{2N}} \cos(ux)\,\mathrm{d}u$, with
  spatial evenness, uniform pointwise bound, and self-similar $t^{-1/(2N)}$ scaling.
- `PaperLib.ProbabilityTheory.polyharmonicKilledOp`,
  `PaperLib.ProbabilityTheory.polyharmonicExteriorOp`: one-step interior killed and exterior exit
  integral operators on $(\min(a, b), \max(a, b))$ and its complement, with endpoint-swap symmetry,
  ordered-interval (`a < b`) and degenerate (`a = b`) specializations, support congruence, and
  scalar homogeneity.
- `PaperLib.ProbabilityTheory.polyharmonicExitStep`,
  `PaperLib.ProbabilityTheory.polyharmonicExitSeries`: discounted $m$-step exit functional and
  infinite exit-step series, with step-$0$ evaluation, one-step recurrence, endpoint-swap symmetry,
  exterior congruence, and scalar homogeneity.
- `PaperLib.ProbabilityTheory.polyharmonicHeatKernel_one_eq_gaussian`,
  `PaperLib.ProbabilityTheory.polyharmonicHeatKernel_one_pos`,
  `PaperLib.ProbabilityTheory.integral_polyharmonicHeatKernel_one`: explicit Gaussian formula
  $(4\pi t)^{-1/2} \mathrm{e}^{-x^2/(4t)}$, strict positivity, and unit total mass at $N = 1$.
- `PaperLib.ProbabilityTheory.abs_polyharmonicExitStep_one_le_iterate`,
  `PaperLib.ProbabilityTheory.sum_range_iterate_polyharmonicKilledOp_one_const_le`,
  `PaperLib.ProbabilityTheory.summable_polyharmonicExitStep_one_of_bdd`,
  `PaperLib.ProbabilityTheory.abs_polyharmonicExitSeries_one_le_of_bdd`,
  `PaperLib.ProbabilityTheory.polyharmonicExitSeries_one_boundary_layer_bound`: exact $N = 1$
  sub-Markov comparison, finite partial-sum bound $\le B$, summability, uniform exit-series bound
  $\le B$, and boundary-layer specialization with constant $1$.
- `PaperLib.ProbabilityTheory.exists_neg_lam_not_summable_polyharmonicExitStep_one`,
  `PaperLib.ProbabilityTheory.not_integrableOn_polyharmonicHeatKernel_one_mul_exp_pow_four`:
  sharpness counterexamples showing divergence for $\lambda < 0$ on boundary-layer data and failure
  of exterior integrability for super-Gaussian growth $\mathrm{e}^{y^4}$.

## References

- Aimé Lachal, *Distributions of Sojourn Time, Maximum and Minimum for Pseudo-Processes Governed by
  Higher-Order Heat-Type Equations*, Electron. J. Probab. 8 (2003), 1–53.
  DOI: `10.1214/ejp.v8-178`.
- Aimé Lachal, *First hitting time and place, monopoles and multipoles for pseudo-processes
  driven by the equation $\partial/\partial t = \pm \partial^N/\partial x^N$*, Electron. J. Probab.
  12 (2007), 300–353.
-/

public section

namespace PaperLib.ProbabilityTheory

open MeasureTheory Filter
open scoped Topology

/-! ### Polyharmonic Fourier symbol and heat-type kernel -/

section PolyharmonicHeatKernel

/-- The Fourier symbol $\mathrm{e}^{-t u^{2N}}$ of the one-dimensional $2N$-th order polyharmonic
heat operator $\partial_t = (-1)^{N-1}\partial_x^{2N}$ at time $t$ and frequency $u$. -/
@[expose]
noncomputable def polyharmonicHeatSymbol (N : ℕ) (t u : ℝ) : ℝ :=
  Real.exp (-t * u ^ (2 * N))

lemma polyharmonicHeatSymbol_def (N : ℕ) (t u : ℝ) :
    polyharmonicHeatSymbol N t u = Real.exp (-t * u ^ (2 * N)) := rfl

@[simp, grind =] lemma polyharmonicHeatSymbol_zero_left (N : ℕ) (u : ℝ) :
    polyharmonicHeatSymbol N 0 u = 1 := by simp [polyharmonicHeatSymbol]

@[simp, grind =] lemma polyharmonicHeatSymbol_zero_right {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    polyharmonicHeatSymbol N t 0 = 1 := by
  simp [polyharmonicHeatSymbol, zero_pow (by omega : 2 * N ≠ 0)]

@[simp, grind =] lemma polyharmonicHeatSymbol_neg (N : ℕ) (t u : ℝ) :
    polyharmonicHeatSymbol N t (-u) = polyharmonicHeatSymbol N t u := by
  simp [polyharmonicHeatSymbol, pow_mul]

/-- The Fourier symbol $\mathrm{e}^{-t u^{2N}}$ is strictly positive for all $N$, $t$, and $u$. -/
theorem polyharmonicHeatSymbol_pos (N : ℕ) (t u : ℝ) : 0 < polyharmonicHeatSymbol N t u :=
  Real.exp_pos _

lemma polyharmonicHeatSymbol_nonneg (N : ℕ) (t u : ℝ) : 0 ≤ polyharmonicHeatSymbol N t u :=
  (polyharmonicHeatSymbol_pos N t u).le

/-- For $t \ge 0$, the Fourier symbol satisfies $\mathrm{e}^{-t u^{2N}} \le 1$. -/
theorem polyharmonicHeatSymbol_le_one (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    polyharmonicHeatSymbol N t u ≤ 1 := by
  rw [polyharmonicHeatSymbol_def, Real.exp_le_one_iff, pow_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)

/-- Semigroup identity $\mathrm{e}^{-(s + t) u^{2N}} = \mathrm{e}^{-s u^{2N}}\mathrm{e}^{-t u^{2N}}$
for `polyharmonicHeatSymbol`. -/
theorem polyharmonicHeatSymbol_add (N : ℕ) (s t u : ℝ) :
    polyharmonicHeatSymbol N (s + t) u =
      polyharmonicHeatSymbol N s u * polyharmonicHeatSymbol N t u := by
  simp only [polyharmonicHeatSymbol_def, ← Real.exp_add]; ring_nf

private lemma polyharmonicHeatSymbol_le_exp_mul_gaussian {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 ≤ t) (u : ℝ) :
    polyharmonicHeatSymbol N t u ≤ Real.exp t * Real.exp (-t * u ^ 2) := by
  rw [polyharmonicHeatSymbol_def, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_or_gt (u ^ 2) 1 with hu | hu
  · have h1 : -t * u ^ (2 * N) ≤ 0 := by
      rw [pow_mul]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)
    exact h1.trans (by nlinarith)
  · have hpow : u ^ 2 ≤ u ^ (2 * N) := by rw [pow_mul]; exact le_self_pow₀ hu.le (by omega)
    nlinarith

/-- For $N \ge 1$ and $t > 0$, the Fourier symbol $u \mapsto \mathrm{e}^{-t u^{2N}}$ is integrable
on $\mathbb{R}$. -/
theorem integrable_polyharmonicHeatSymbol {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    Integrable (polyharmonicHeatSymbol N t) := by
  refine ((integrable_exp_neg_mul_sq ht).const_mul (Real.exp t)).mono'
    (by unfold polyharmonicHeatSymbol; fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (polyharmonicHeatSymbol_nonneg N t u)]
  exact polyharmonicHeatSymbol_le_exp_mul_gaussian hN ht.le u

/-- The real-valued polyharmonic heat-type kernel
$$p_N(t; x) = (2\pi)^{-1} \int_{\mathbb{R}} \mathrm{e}^{-t u^{2N}} \cos(u x)\,\mathrm{d}u$$
associated with $\partial_t = (-1)^{N-1}\partial_x^{2N}$. -/
@[expose]
noncomputable def polyharmonicHeatKernel (N : ℕ) (t x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u : ℝ, polyharmonicHeatSymbol N t u * Real.cos (u * x)

lemma polyharmonicHeatKernel_def (N : ℕ) (t x : ℝ) :
    polyharmonicHeatKernel N t x =
      (2 * Real.pi)⁻¹ * ∫ u : ℝ, polyharmonicHeatSymbol N t u * Real.cos (u * x) := rfl

/-- Spatial evenness of the polyharmonic heat kernel: $p_N(t; -x) = p_N(t; x)$. -/
@[simp, grind =] theorem polyharmonicHeatKernel_neg (N : ℕ) (t x : ℝ) :
    polyharmonicHeatKernel N t (-x) = polyharmonicHeatKernel N t x := by
  simp [polyharmonicHeatKernel_def, mul_neg, Real.cos_neg]

lemma polyharmonicHeatKernel_sub_comm (N : ℕ) (t x y : ℝ) :
    polyharmonicHeatKernel N t (x - y) = polyharmonicHeatKernel N t (y - x) := by
  rw [← polyharmonicHeatKernel_neg, neg_sub]

/-- Pointwise Fourier $L^1$ bound on `polyharmonicHeatKernel`: for $N \ge 1$ and $t > 0$,
$|p_N(t; x)| \le (2\pi)^{-1} \int_{\mathbb{R}} \mathrm{e}^{-t u^{2N}}\,\mathrm{d}u$. -/
theorem abs_polyharmonicHeatKernel_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |polyharmonicHeatKernel N t x| ≤
      (2 * Real.pi)⁻¹ * ∫ u : ℝ, polyharmonicHeatSymbol N t u := by
  rw [polyharmonicHeatKernel_def, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  gcongr
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_polyharmonicHeatSymbol hN ht)
    (Eventually.of_forall fun u ↦ ?_))
  dsimp only; rw [abs_mul, abs_of_pos (polyharmonicHeatSymbol_pos N t u)]
  exact mul_le_of_le_one_right (polyharmonicHeatSymbol_nonneg N t u) (Real.abs_cos_le_one _)

/-- Self-similar scaling of `polyharmonicHeatKernel`: for $N \ge 1$, $t > 0$, and
$x \in \mathbb{R}$,
$$p_N(t; x) = t^{-1/(2N)} p_N\!\left(1;\, \frac{x}{t^{1/(2N)}}\right).$$ -/
theorem polyharmonicHeatKernel_scaling {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    polyharmonicHeatKernel N t x =
      t ^ (-(1 / (2 * N : ℝ))) * polyharmonicHeatKernel N 1 (x / t ^ (1 / (2 * N : ℝ))) := by
  set c : ℝ := t ^ (1 / (2 * N : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have h2N : (2 * N : ℝ) ≠ 0 := by positivity
  have hc_pow : c ^ (2 * N) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      show 1 / (2 * N : ℝ) * ((2 * N : ℕ) : ℝ) = 1 by push_cast; field_simp [h2N], Real.rpow_one]
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ polyharmonicHeatSymbol N t u * Real.cos (u * x)) c⁻¹
  rw [inv_inv, abs_of_pos hc, smul_eq_mul] at hcomp
  have hsub : (∫ u : ℝ, polyharmonicHeatSymbol N t u * Real.cos (u * x)) =
      c⁻¹ * ∫ v : ℝ, polyharmonicHeatSymbol N 1 v * Real.cos (v * (x / c)) := by
    rw [show (∫ u : ℝ, polyharmonicHeatSymbol N t u * Real.cos (u * x)) =
        c⁻¹ * ∫ v : ℝ, polyharmonicHeatSymbol N t (c⁻¹ * v) * Real.cos (c⁻¹ * v * x) by
      rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; refine congr_arg₂ (· * ·) ?_ (by congr 1; ring)
    simp only [polyharmonicHeatSymbol_def, mul_pow, inv_pow, hc_pow]; congr 1; field_simp [ht.ne']
  rw [polyharmonicHeatKernel_def, polyharmonicHeatKernel_def, hsub, Real.rpow_neg ht.le]; ring

end PolyharmonicHeatKernel

/-! ### Killed interior operator, exterior exit operator, and discrete exit series -/

section KilledAndExitOperators

/-- One-step interior killed transition operator on $(\min(a, b), \max(a, b))$ associated with
`polyharmonicHeatKernel`. -/
@[expose]
noncomputable def polyharmonicKilledOp (N : ℕ) (a b t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioo (min a b) (max a b), polyharmonicHeatKernel N t (x - y) * f y

lemma polyharmonicKilledOp_def (N : ℕ) (a b t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    polyharmonicKilledOp N a b t f x =
      ∫ y in Set.Ioo (min a b) (max a b), polyharmonicHeatKernel N t (x - y) * f y := rfl

/-- Endpoint-swap symmetry of `polyharmonicKilledOp`. -/
theorem polyharmonicKilledOp_swap (N : ℕ) (a b : ℝ) :
    polyharmonicKilledOp N b a = polyharmonicKilledOp N a b := by
  ext t f x; simp only [polyharmonicKilledOp_def, min_comm b a, max_comm b a]

lemma polyharmonicKilledOp_swap_apply (N : ℕ) (a b t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    polyharmonicKilledOp N b a t f x = polyharmonicKilledOp N a b t f x :=
  congr_fun₃ (polyharmonicKilledOp_swap N a b) t f x

/-- Ordered-interval formula for `polyharmonicKilledOp` when $a < b$. -/
theorem polyharmonicKilledOp_of_lt (N : ℕ) {a b : ℝ} (hab : a < b) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    polyharmonicKilledOp N a b t f x =
      ∫ y in Set.Ioo a b, polyharmonicHeatKernel N t (x - y) * f y := by
  rw [polyharmonicKilledOp_def, min_eq_left hab.le, max_eq_right hab.le]

@[simp, grind =] lemma polyharmonicKilledOp_self (N : ℕ) (a t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    polyharmonicKilledOp N a a t f x = 0 := by simp [polyharmonicKilledOp_def]

/-- `polyharmonicKilledOp` depends on $f$ only on `Set.Ioo (min a b) (max a b)`. -/
theorem polyharmonicKilledOp_congr_Ioo (N : ℕ) (a b t : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ y ∈ Set.Ioo (min a b) (max a b), f₁ y = f₂ y) (x : ℝ) :
    polyharmonicKilledOp N a b t f₁ x = polyharmonicKilledOp N a b t f₂ x :=
  setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [h y hy]

@[simp, grind =] lemma polyharmonicKilledOp_zero (N : ℕ) (a b t : ℝ) (x : ℝ) :
    polyharmonicKilledOp N a b t 0 x = 0 := by simp [polyharmonicKilledOp_def]

/-- Scalar homogeneity of `polyharmonicKilledOp`. -/
@[simp] theorem polyharmonicKilledOp_const_mul (N : ℕ) (a b t c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    polyharmonicKilledOp N a b t (fun y ↦ c * f y) x =
      c * polyharmonicKilledOp N a b t f x := by
  rw [polyharmonicKilledOp_def, polyharmonicKilledOp_def]
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]; exact integral_const_mul c _

/-- Scalar homogeneity of iterates of `polyharmonicKilledOp`. -/
theorem polyharmonicKilledOp_iterate_const_mul (N : ℕ) (a b t c : ℝ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    (polyharmonicKilledOp N a b t)^[m] (fun y ↦ c * f y) x =
      c * (polyharmonicKilledOp N a b t)^[m] f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (polyharmonicKilledOp N a b t)^[m] (fun y ↦ c * f y) =
        fun y ↦ c * (polyharmonicKilledOp N a b t)^[m] f y from funext ih,
      polyharmonicKilledOp_const_mul]

/-- One-step exterior exit operator on $(\min(a, b), \max(a, b))^c$ associated with
`polyharmonicHeatKernel`. -/
@[expose]
noncomputable def polyharmonicExteriorOp (N : ℕ) (a b t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (Set.Ioo (min a b) (max a b))ᶜ, polyharmonicHeatKernel N t (x - y) * φ y

lemma polyharmonicExteriorOp_def (N : ℕ) (a b t : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExteriorOp N a b t φ x =
      ∫ y in (Set.Ioo (min a b) (max a b))ᶜ, polyharmonicHeatKernel N t (x - y) * φ y := rfl

/-- Endpoint-swap symmetry of `polyharmonicExteriorOp`. -/
theorem polyharmonicExteriorOp_swap (N : ℕ) (a b : ℝ) :
    polyharmonicExteriorOp N b a = polyharmonicExteriorOp N a b := by
  ext t φ x; simp only [polyharmonicExteriorOp_def, min_comm b a, max_comm b a]

lemma polyharmonicExteriorOp_swap_apply (N : ℕ) (a b t : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExteriorOp N b a t φ x = polyharmonicExteriorOp N a b t φ x :=
  congr_fun₃ (polyharmonicExteriorOp_swap N a b) t φ x

/-- Ordered-interval formula for `polyharmonicExteriorOp` when $a < b$. -/
theorem polyharmonicExteriorOp_of_lt (N : ℕ) {a b : ℝ} (hab : a < b) (t : ℝ) (φ : ℝ → ℝ)
    (x : ℝ) :
    polyharmonicExteriorOp N a b t φ x =
      ∫ y in (Set.Ioo a b)ᶜ, polyharmonicHeatKernel N t (x - y) * φ y := by
  rw [polyharmonicExteriorOp_def, min_eq_left hab.le, max_eq_right hab.le]

lemma polyharmonicExteriorOp_self (N : ℕ) (a t : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExteriorOp N a a t φ x = ∫ y : ℝ, polyharmonicHeatKernel N t (x - y) * φ y := by
  simp [polyharmonicExteriorOp_def]

/-- `polyharmonicExteriorOp` depends on $\varphi$ only outside `Set.Ioo (min a b) (max a b)`. -/
theorem polyharmonicExteriorOp_congr_compl (N : ℕ) (a b t : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (h : ∀ y ∉ Set.Ioo (min a b) (max a b), φ₁ y = φ₂ y) (x : ℝ) :
    polyharmonicExteriorOp N a b t φ₁ x = polyharmonicExteriorOp N a b t φ₂ x :=
  setIntegral_congr_fun measurableSet_Ioo.compl fun y hy ↦ by rw [h y hy]

@[simp, grind =] lemma polyharmonicExteriorOp_zero (N : ℕ) (a b t : ℝ) (x : ℝ) :
    polyharmonicExteriorOp N a b t 0 x = 0 := by simp [polyharmonicExteriorOp_def]

/-- Scalar homogeneity of `polyharmonicExteriorOp`. -/
@[simp] theorem polyharmonicExteriorOp_const_mul (N : ℕ) (a b t c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExteriorOp N a b t (fun y ↦ c * φ y) x =
      c * polyharmonicExteriorOp N a b t φ x := by
  rw [polyharmonicExteriorOp_def, polyharmonicExteriorOp_def]
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]; exact integral_const_mul c _

/-- Discounted $m$-step exit functional
$$\mathrm{e}^{-\lambda(m + 1)t}\,
\bigl((\mathcal{K}_{N, a, b, t})^m(\mathcal{E}_{N, a, b, t}\varphi)\bigr)(x)$$
recording survival inside $(\min(a, b), \max(a, b))$ for $m$ time steps of length $t$ followed by
exit on step $m + 1$. -/
@[expose]
noncomputable def polyharmonicExitStep (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-lam * ((m : ℝ) + 1) * t) *
    ((polyharmonicKilledOp N a b t)^[m] (polyharmonicExteriorOp N a b t φ) x)

lemma polyharmonicExitStep_def (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    polyharmonicExitStep N a b lam t φ m x =
      Real.exp (-lam * ((m : ℝ) + 1) * t) *
        ((polyharmonicKilledOp N a b t)^[m] (polyharmonicExteriorOp N a b t φ) x) := rfl

/-- At $m = 0$, `polyharmonicExitStep` equals $\mathrm{e}^{-\lambda t}$ times
`polyharmonicExteriorOp`. -/
@[simp, grind =] theorem polyharmonicExitStep_zero (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExitStep N a b lam t φ 0 x =
      Real.exp (-lam * t) * polyharmonicExteriorOp N a b t φ x := by
  simp [polyharmonicExitStep_def]

/-- One-step recursion for `polyharmonicExitStep` across step index $m \mapsto m + 1$. -/
theorem polyharmonicExitStep_succ (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    polyharmonicExitStep N a b lam t φ (m + 1) x =
      Real.exp (-lam * t) *
        polyharmonicKilledOp N a b t (polyharmonicExitStep N a b lam t φ m) x := by
  rw [show polyharmonicExitStep N a b lam t φ m =
      fun y ↦ Real.exp (-lam * ((m : ℝ) + 1) * t) *
        ((polyharmonicKilledOp N a b t)^[m] (polyharmonicExteriorOp N a b t φ) y) from
      funext (polyharmonicExitStep_def N a b lam t φ m),
    polyharmonicKilledOp_const_mul, ← mul_assoc, ← Real.exp_add, polyharmonicExitStep_def,
    Function.iterate_succ_apply']
  congr 2; push_cast; ring

/-- Endpoint-swap symmetry of `polyharmonicExitStep`. -/
theorem polyharmonicExitStep_swap (N : ℕ) (a b : ℝ) :
    polyharmonicExitStep N b a = polyharmonicExitStep N a b := by
  ext lam t φ m x
  simp only [polyharmonicExitStep_def, polyharmonicKilledOp_swap, polyharmonicExteriorOp_swap]

lemma polyharmonicExitStep_swap_apply (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    polyharmonicExitStep N b a lam t φ m x = polyharmonicExitStep N a b lam t φ m x :=
  congr_fun (congr_fun (congr_fun₃ (polyharmonicExitStep_swap N a b) lam t φ) m) x

/-- `polyharmonicExitStep` depends on $\varphi$ only outside `Set.Ioo (min a b) (max a b)`. -/
theorem polyharmonicExitStep_congr_compl (N : ℕ) (a b lam t : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (h : ∀ y ∉ Set.Ioo (min a b) (max a b), φ₁ y = φ₂ y) (m : ℕ) (x : ℝ) :
    polyharmonicExitStep N a b lam t φ₁ m x = polyharmonicExitStep N a b lam t φ₂ m x := by
  rw [polyharmonicExitStep_def, polyharmonicExitStep_def,
    show polyharmonicExteriorOp N a b t φ₁ = polyharmonicExteriorOp N a b t φ₂ from
      funext (polyharmonicExteriorOp_congr_compl N a b t h)]

@[simp, grind =] lemma polyharmonicExitStep_zero_fun (N : ℕ) (a b lam t : ℝ) (m : ℕ) (x : ℝ) :
    polyharmonicExitStep N a b lam t 0 m x = 0 := by
  rw [polyharmonicExitStep_def,
    show polyharmonicExteriorOp N a b t 0 = fun _ ↦ (0 : ℝ) from
      funext (polyharmonicExteriorOp_zero N a b t),
    show (fun _ : ℝ ↦ (0 : ℝ)) = fun y ↦ 0 * (0 : ℝ → ℝ) y by ext; simp,
    polyharmonicKilledOp_iterate_const_mul]
  ring

/-- Scalar homogeneity of `polyharmonicExitStep`. -/
@[simp] theorem polyharmonicExitStep_const_mul (N : ℕ) (a b lam t c : ℝ) (φ : ℝ → ℝ) (m : ℕ)
    (x : ℝ) :
    polyharmonicExitStep N a b lam t (fun y ↦ c * φ y) m x =
      c * polyharmonicExitStep N a b lam t φ m x := by
  rw [polyharmonicExitStep_def,
    show polyharmonicExteriorOp N a b t (fun y ↦ c * φ y) =
      fun y ↦ c * polyharmonicExteriorOp N a b t φ y from
      funext (polyharmonicExteriorOp_const_mul N a b t c φ),
    polyharmonicKilledOp_iterate_const_mul, polyharmonicExitStep_def]
  ring

/-- Infinite discrete-time killed exit series
$$\mathcal{S}_{N, a, b, \lambda, t}(\varphi)(x) =
\sum_{m=0}^{\infty} \mathrm{e}^{-\lambda(m + 1)t}\,
\bigl((\mathcal{K}_{N, a, b, t})^m(\mathcal{E}_{N, a, b, t}\varphi)\bigr)(x).$$ -/
@[expose]
noncomputable def polyharmonicExitSeries (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, polyharmonicExitStep N a b lam t φ m x

lemma polyharmonicExitSeries_def (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExitSeries N a b lam t φ x =
      ∑' m : ℕ, polyharmonicExitStep N a b lam t φ m x := rfl

/-- Endpoint-swap symmetry of `polyharmonicExitSeries`. -/
theorem polyharmonicExitSeries_swap (N : ℕ) (a b : ℝ) :
    polyharmonicExitSeries N b a = polyharmonicExitSeries N a b := by
  ext lam t φ x; simp only [polyharmonicExitSeries_def, polyharmonicExitStep_swap]

lemma polyharmonicExitSeries_swap_apply (N : ℕ) (a b lam t : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExitSeries N b a lam t φ x = polyharmonicExitSeries N a b lam t φ x :=
  congr_fun (congr_fun₃ (polyharmonicExitSeries_swap N a b) lam t φ) x

/-- `polyharmonicExitSeries` depends on $\varphi$ only outside `Set.Ioo (min a b) (max a b)`. -/
theorem polyharmonicExitSeries_congr_compl (N : ℕ) (a b lam t : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (h : ∀ y ∉ Set.Ioo (min a b) (max a b), φ₁ y = φ₂ y) (x : ℝ) :
    polyharmonicExitSeries N a b lam t φ₁ x = polyharmonicExitSeries N a b lam t φ₂ x := by
  simp only [polyharmonicExitSeries_def, polyharmonicExitStep_congr_compl N a b lam t h _ x]

@[simp, grind =] lemma polyharmonicExitSeries_zero_fun (N : ℕ) (a b lam t : ℝ) (x : ℝ) :
    polyharmonicExitSeries N a b lam t 0 x = 0 := by simp [polyharmonicExitSeries_def]

/-- Scalar homogeneity of `polyharmonicExitSeries`. -/
@[simp] theorem polyharmonicExitSeries_const_mul (N : ℕ) (a b lam t c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    polyharmonicExitSeries N a b lam t (fun y ↦ c * φ y) x =
      c * polyharmonicExitSeries N a b lam t φ x := by
  simp only [polyharmonicExitSeries_def, polyharmonicExitStep_const_mul, tsum_mul_left]

end KilledAndExitOperators

/-! ### $N = 1$ Gaussian heat kernel and exact sub-Markov exit bound -/

section GaussianSubMarkovBaseCase

/-- Explicit Gaussian evaluation of the polyharmonic heat kernel at $N = 1$: for $t > 0$ and
$x \in \mathbb{R}$,
$$p_1(t; x) = (4\pi t)^{-1/2} \exp\!\left(-\frac{x^2}{4t}\right).$$ -/
theorem polyharmonicHeatKernel_one_eq_gaussian {t : ℝ} (ht : 0 < t) (x : ℝ) :
    polyharmonicHeatKernel 1 t x =
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * t)) := by
  have hb : 0 < (t : ℂ).re := by simpa using ht
  have hint : Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)) * Complex.exp (-(t : ℂ) * (u : ℂ) ^ 2)) := by
    refine (integrable_cexp_quadratic hb (Complex.I * (x : ℂ)) 0).congr
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [add_zero, add_comm, Complex.exp_add]
  have hfour := congr_arg Complex.re (fourierIntegral_gaussian hb (x : ℂ))
  rw [← RCLike.re_to_complex, ← integral_re hint] at hfour
  have hlhs : (∫ u : ℝ,
      RCLike.re (Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)) *
        Complex.exp (-(t : ℂ) * (u : ℂ) ^ 2))) =
      ∫ u : ℝ, polyharmonicHeatSymbol 1 t u * Real.cos (u * x) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [RCLike.re_to_complex,
      show Complex.I * (x : ℂ) * (u : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(t : ℂ) * (u : ℂ) ^ 2 = ((-t * u ^ (2 * 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp, ← polyharmonicHeatSymbol_def]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, mul_comm]
  have hrhs : (((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(x : ℂ) ^ 2 / (4 * (t : ℂ)))).re =
      Real.sqrt (Real.pi / t) * Real.exp (-x ^ 2 / (4 * t)) := by
    have hpit_nn : 0 ≤ Real.pi / t := by positivity
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpit_nn, ← Real.sqrt_eq_rpow,
      show -(x : ℂ) ^ 2 / (4 * (t : ℂ)) = ((-x ^ 2 / (4 * t) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hfour
  have hpref : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / t) =
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have ht_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    rw [Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), ← Real.sqrt_eq_rpow,
      Real.sqrt_div Real.pi_pos.le,
      show 4 * Real.pi * t = (2 * Real.sqrt Real.pi) ^ 2 * t by
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show 2 * Real.pi = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) by
        rw [Real.mul_self_sqrt Real.pi_pos.le]]
    field_simp [hpi_pos.ne', ht_pos.ne']
  rw [polyharmonicHeatKernel_def, hfour, ← mul_assoc, hpref]

/-- Strict positivity of the $N = 1$ heat kernel: for $t > 0$ and $x \in \mathbb{R}$,
$0 < p_1(t; x)$. -/
theorem polyharmonicHeatKernel_one_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < polyharmonicHeatKernel 1 t x := by
  rw [polyharmonicHeatKernel_one_eq_gaussian ht x]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Continuity of the spatial heat kernel $x \mapsto p_1(t; x)$ for $t > 0$. -/
theorem continuous_polyharmonicHeatKernel_one {t : ℝ} (ht : 0 < t) :
    Continuous (polyharmonicHeatKernel 1 t) := by
  rw [show polyharmonicHeatKernel 1 t =
      fun x : ℝ ↦ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * t)) from
    funext (polyharmonicHeatKernel_one_eq_gaussian ht)]
  fun_prop

/-- Integrability of the spatial heat kernel $x \mapsto p_1(t; x)$ on $\mathbb{R}$ for $t > 0$. -/
theorem integrable_polyharmonicHeatKernel_one {t : ℝ} (ht : 0 < t) :
    Integrable (polyharmonicHeatKernel 1 t) := by
  have hb : 0 < (4 * t)⁻¹ := inv_pos.mpr (by positivity)
  refine ((integrable_exp_neg_mul_sq hb).const_mul ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))).congr
    (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [polyharmonicHeatKernel_one_eq_gaussian ht z]; congr 2; ring

/-- Unit total mass of the $N = 1$ Gaussian heat kernel: for $t > 0$,
$\int_{\mathbb{R}} p_1(t; z)\,\mathrm{d}z = 1$. -/
theorem integral_polyharmonicHeatKernel_one {t : ℝ} (ht : 0 < t) :
    (∫ z : ℝ, polyharmonicHeatKernel 1 t z) = 1 := by
  have heq : (fun z : ℝ ↦ polyharmonicHeatKernel 1 t z) =
      fun z : ℝ ↦ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * t)⁻¹ * z ^ 2) := by
    ext z; rw [polyharmonicHeatKernel_one_eq_gaussian ht z]; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian ((4 * t)⁻¹), div_inv_eq_mul,
    Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), ← Real.sqrt_eq_rpow,
    show Real.pi * (4 * t) = 4 * Real.pi * t by ring,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integrable_polyharmonicHeatKernel_one_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ polyharmonicHeatKernel 1 t (x - y)) :=
  (integrable_polyharmonicHeatKernel_one ht).comp_sub_left x

private lemma integral_polyharmonicHeatKernel_one_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, polyharmonicHeatKernel 1 t (x - y)) = 1 := by
  rw [integral_sub_left_eq_self (polyharmonicHeatKernel 1 t) volume x,
    integral_polyharmonicHeatKernel_one ht]

/-- Partition of constant mass $B$ between the interior killed operator and exterior exit operator
at $N = 1$ for $t > 0$. -/
theorem polyharmonicKilledOp_one_const_add_exteriorOp_one_const (a b : ℝ) {t : ℝ} (ht : 0 < t)
    (B x : ℝ) :
    polyharmonicKilledOp 1 a b t (fun _ ↦ B) x +
      polyharmonicExteriorOp 1 a b t (fun _ ↦ B) x = B := by
  rw [polyharmonicKilledOp_def, polyharmonicExteriorOp_def,
    integral_add_compl measurableSet_Ioo
      ((integrable_polyharmonicHeatKernel_one_sub ht x).mul_const B),
    integral_mul_const, integral_polyharmonicHeatKernel_one_sub ht x, one_mul]

private lemma integrableOn_polyharmonicHeatKernel_one_mul_of_bdd {s : Set ℝ} (hs : MeasurableSet s)
    {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict s)) {C : ℝ}
    (hbdd : ∀ y ∈ s, |g y| ≤ C) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ polyharmonicHeatKernel 1 t (x - y) * g y) s := by
  refine ((integrable_polyharmonicHeatKernel_one_sub ht x).mul_const (max C 0)).integrableOn.mono'
    ((((continuous_polyharmonicHeatKernel_one ht).comp
      (by fun_prop)).aestronglyMeasurable.restrict).mul hg) ?_
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (polyharmonicHeatKernel_one_pos ht (x - y))]
  exact mul_le_mul_of_nonneg_left ((hbdd y hy).trans (le_max_left C 0))
    (polyharmonicHeatKernel_one_pos ht (x - y)).le

private lemma aestronglyMeasurable_setIntegral_polyharmonicHeatKernel_one {s : Set ℝ} {t : ℝ}
    (ht : 0 < t) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict s)) :
    AEStronglyMeasurable (fun x : ℝ ↦ ∫ y in s, polyharmonicHeatKernel 1 t (x - y) * g y)
      volume :=
  AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict s)
    (f := fun p : ℝ × ℝ ↦ polyharmonicHeatKernel 1 t (p.1 - p.2) * g p.2)
    ((((continuous_polyharmonicHeatKernel_one ht).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

private lemma iterate_polyharmonicKilledOp_one_const_bounds (a b : ℝ) {t : ℝ} (ht : 0 < t)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ m : ℕ,
      AEStronglyMeasurable
        ((polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B))) volume ∧
      (∀ x : ℝ, 0 ≤
        (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x) ∧
      (∀ x : ℝ,
        (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x ≤ B) := by
  intro m; induction m with
  | zero =>
    refine ⟨aestronglyMeasurable_setIntegral_polyharmonicHeatKernel_one ht
        aestronglyMeasurable_const,
      fun x ↦ integral_nonneg fun y ↦
        mul_nonneg (polyharmonicHeatKernel_one_pos ht (x - y)).le hB, fun x ↦ ?_⟩
    have hkill_nn : 0 ≤ polyharmonicKilledOp 1 a b t (fun _ ↦ B) x :=
      integral_nonneg fun y ↦ mul_nonneg (polyharmonicHeatKernel_one_pos ht (x - y)).le hB
    dsimp only [Function.iterate_zero, id_eq]
    linarith [polyharmonicKilledOp_one_const_add_exteriorOp_one_const a b ht B x]
  | succ m ih =>
    obtain ⟨hm_meas, hm_nn, hm_le⟩ := ih
    rw [Function.iterate_succ']
    refine ⟨aestronglyMeasurable_setIntegral_polyharmonicHeatKernel_one ht hm_meas.restrict,
      fun x ↦ integral_nonneg fun y ↦
        mul_nonneg (polyharmonicHeatKernel_one_pos ht (x - y)).le (hm_nn y), fun x ↦ ?_⟩
    dsimp only [Function.comp_apply]
    have hmono : polyharmonicKilledOp 1 a b t
        ((polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B))) x ≤
        polyharmonicKilledOp 1 a b t (fun _ ↦ B) x :=
      setIntegral_mono_on
        (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo ht hm_meas.restrict
          (fun y _ ↦ by rw [abs_of_nonneg (hm_nn y)]; exact hm_le y) x)
        (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo ht
          aestronglyMeasurable_const (fun _ _ ↦ le_rfl) x)
        measurableSet_Ioo fun y _ ↦
          mul_le_mul_of_nonneg_left (hm_le y) (polyharmonicHeatKernel_one_pos ht (x - y)).le
    have hext_nn : 0 ≤ polyharmonicExteriorOp 1 a b t (fun _ ↦ B) x :=
      integral_nonneg fun y ↦ mul_nonneg (polyharmonicHeatKernel_one_pos ht (x - y)).le hB
    linarith [polyharmonicKilledOp_one_const_add_exteriorOp_one_const a b ht B x]

/-- Exact finite-horizon sub-Markov bound at $N = 1$: for $t > 0$ and $B \ge 0$, all partial sums
of the undiscounted exit-step iterates associated with constant exterior value $B$ satisfy
$$\sum_{m=0}^{K-1}
\bigl((\mathcal{K}_{1, a, b, t})^m(\mathcal{E}_{1, a, b, t} B)\bigr)(x) \le B.$$ -/
theorem sum_range_iterate_polyharmonicKilledOp_one_const_le (a b : ℝ) {t : ℝ} (ht : 0 < t)
    {B : ℝ} (hB : 0 ≤ B) (K : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range K,
      (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x ≤ B := by
  induction K generalizing x with
  | zero => simp [hB]
  | succ K ih =>
    let u : ℕ → ℝ → ℝ := fun m ↦
      (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B))
    have hu_int (m : ℕ) (z : ℝ) :
        IntegrableOn (fun y : ℝ ↦ polyharmonicHeatKernel 1 t (z - y) * u m y)
          (Set.Ioo (min a b) (max a b)) := by
      obtain ⟨hm_meas, hm_nn, hm_le⟩ := iterate_polyharmonicKilledOp_one_const_bounds a b ht hB m
      exact integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo ht hm_meas.restrict
        (fun y _ ↦ by rw [abs_of_nonneg (hm_nn y)]; exact hm_le y) z
    rw [Finset.sum_range_succ']
    have hsum_eq : (∑ m ∈ Finset.range K, u (m + 1) x) =
        ∫ y in Set.Ioo (min a b) (max a b),
          polyharmonicHeatKernel 1 t (x - y) * ∑ m ∈ Finset.range K, u m y := by
      calc (∑ m ∈ Finset.range K, u (m + 1) x)
        _ = ∑ m ∈ Finset.range K,
              ∫ y in Set.Ioo (min a b) (max a b), polyharmonicHeatKernel 1 t (x - y) * u m y :=
            Finset.sum_congr rfl fun m _ ↦ by
              dsimp only [u]; rw [Function.iterate_succ_apply', polyharmonicKilledOp_def]
        _ = ∫ y in Set.Ioo (min a b) (max a b),
              ∑ m ∈ Finset.range K, polyharmonicHeatKernel 1 t (x - y) * u m y :=
            (integral_finsetSum (Finset.range K) fun m _ ↦ hu_int m x).symm
        _ = ∫ y in Set.Ioo (min a b) (max a b),
              polyharmonicHeatKernel 1 t (x - y) * ∑ m ∈ Finset.range K, u m y :=
            setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum_int : IntegrableOn
        (fun y : ℝ ↦ polyharmonicHeatKernel 1 t (x - y) * ∑ m ∈ Finset.range K, u m y)
        (Set.Ioo (min a b) (max a b)) :=
      (integrable_finsetSum (Finset.range K) fun m _ ↦ hu_int m x).congr
        (Eventually.of_forall fun y ↦ (Finset.mul_sum _ _ _).symm)
    have hsum_le : (∑ m ∈ Finset.range K, u (m + 1) x) ≤
        polyharmonicKilledOp 1 a b t (fun _ ↦ B) x := by
      rw [hsum_eq, polyharmonicKilledOp_def]
      exact setIntegral_mono_on hsum_int
        (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo ht
          aestronglyMeasurable_const (fun _ _ ↦ le_rfl) x)
        measurableSet_Ioo fun y _ ↦
          mul_le_mul_of_nonneg_left (ih y) (polyharmonicHeatKernel_one_pos ht (x - y)).le
    have hpart := polyharmonicKilledOp_one_const_add_exteriorOp_one_const a b ht B x
    change (∑ m ∈ Finset.range K, u (m + 1) x) + u 0 x ≤ B
    dsimp only [u, Function.iterate_zero, id_eq] at hpart ⊢; linarith

private lemma iterate_polyharmonicKilledOp_one_abs_le (a b : ℝ) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ volume) {B : ℝ}
    (hbdd : ∀ y ∉ Set.Ioo (min a b) (max a b), |φ y| ≤ B) :
    ∀ m : ℕ,
      AEStronglyMeasurable
        ((polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t φ)) volume ∧
      ∀ x : ℝ,
        |(polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t φ) x| ≤
          (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x := by
  have hB : 0 ≤ B := (abs_nonneg (φ (max a b))).trans (hbdd (max a b) fun h ↦ lt_irrefl _ h.2)
  intro m; induction m with
  | zero =>
    refine ⟨aestronglyMeasurable_setIntegral_polyharmonicHeatKernel_one ht hmeas.restrict,
      fun x ↦ ?_⟩
    dsimp only [Function.iterate_zero, id_eq]
    rw [polyharmonicExteriorOp_def, polyharmonicExteriorOp_def]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo.compl ht hmeas.restrict
        hbdd x).abs
      (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo.compl ht
        aestronglyMeasurable_const (fun _ _ ↦ le_rfl) x)
      measurableSet_Ioo.compl fun y hy ↦ ?_)
    rw [abs_mul, abs_of_pos (polyharmonicHeatKernel_one_pos ht (x - y))]
    exact mul_le_mul_of_nonneg_left (hbdd y hy) (polyharmonicHeatKernel_one_pos ht (x - y)).le
  | succ m ih =>
    obtain ⟨hm_meas, hm_le⟩ := ih
    obtain ⟨hbm_meas, hbm_nn, hbm_le⟩ := iterate_polyharmonicKilledOp_one_const_bounds a b ht hB m
    rw [Function.iterate_succ']
    refine ⟨aestronglyMeasurable_setIntegral_polyharmonicHeatKernel_one ht hm_meas.restrict,
      fun x ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [polyharmonicKilledOp_def, polyharmonicKilledOp_def]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo ht hm_meas.restrict
        (fun y _ ↦ (hm_le y).trans (hbm_le y)) x).abs
      (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo ht hbm_meas.restrict
        (fun y _ ↦ by rw [abs_of_nonneg (hbm_nn y)]; exact hbm_le y) x)
      measurableSet_Ioo fun y _ ↦ ?_)
    rw [abs_mul, abs_of_pos (polyharmonicHeatKernel_one_pos ht (x - y))]
    exact mul_le_mul_of_nonneg_left (hm_le y) (polyharmonicHeatKernel_one_pos ht (x - y)).le

/-- Pointwise domination of each discounted $N = 1$ exit step by the undiscounted constant-$B$
killed iterate when $t > 0$, $\lambda \ge 0$, and $|\varphi| \le B$ outside
`Set.Ioo (min a b) (max a b)`. -/
theorem abs_polyharmonicExitStep_one_le_iterate (a b : ℝ) {lam t : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ volume) {B : ℝ}
    (hbdd : ∀ y ∉ Set.Ioo (min a b) (max a b), |φ y| ≤ B) (m : ℕ) (x : ℝ) :
    |polyharmonicExitStep 1 a b lam t φ m x| ≤
      (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x := by
  have hexp_le : Real.exp (-lam * ((m : ℝ) + 1) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (by positivity)) ht.le
  rw [polyharmonicExitStep_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hexp_le).trans
    ((iterate_polyharmonicKilledOp_one_abs_le a b ht hmeas hbdd m).2 x)

private lemma summable_and_tsum_iterate_polyharmonicKilledOp_one_const_le (a b : ℝ) {t : ℝ}
    (ht : 0 < t) {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    Summable (fun m : ℕ ↦
      (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x) ∧
      (∑' m : ℕ,
        (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x) ≤ B := by
  have hnn : ∀ m : ℕ, 0 ≤
      (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x :=
    fun m ↦ (iterate_polyharmonicKilledOp_one_const_bounds a b ht hB m).2.1 x
  have hsum_le : ∀ K : ℕ, ∑ m ∈ Finset.range K,
      (polyharmonicKilledOp 1 a b t)^[m] (polyharmonicExteriorOp 1 a b t (fun _ ↦ B)) x ≤ B :=
    fun K ↦ sum_range_iterate_polyharmonicKilledOp_one_const_le a b ht hB K x
  have hsumm := summable_of_sum_range_le hnn hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hsum_le⟩

/-- Summability of the $N = 1$ exit-step series for bounded measurable exterior data when $t > 0$
and $\lambda \ge 0$. -/
theorem summable_polyharmonicExitStep_one_of_bdd (a b : ℝ) {lam t : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ volume) {B : ℝ}
    (hbdd : ∀ y ∉ Set.Ioo (min a b) (max a b), |φ y| ≤ B) (x : ℝ) :
    Summable (fun m : ℕ ↦ polyharmonicExitStep 1 a b lam t φ m x) := by
  have hB : 0 ≤ B := (abs_nonneg (φ (max a b))).trans (hbdd (max a b) fun h ↦ lt_irrefl _ h.2)
  refine Summable.of_norm_bounded
    (summable_and_tsum_iterate_polyharmonicKilledOp_one_const_le a b ht hB x).1 fun m ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_polyharmonicExitStep_one_le_iterate a b ht hlam hmeas hbdd m x

/-- Uniform sub-Markov exit-series bound $|\mathcal{S}_{1, a, b, \lambda, t}(\varphi)(x)| \le B$ at
$N = 1$ for $t > 0$, $\lambda \ge 0$, and measurable $\varphi$ satisfying $|\varphi(y)| \le B$
outside `Set.Ioo (min a b) (max a b)`. -/
theorem abs_polyharmonicExitSeries_one_le_of_bdd (a b : ℝ) {lam t : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ volume) {B : ℝ}
    (hbdd : ∀ y ∉ Set.Ioo (min a b) (max a b), |φ y| ≤ B) (x : ℝ) :
    |polyharmonicExitSeries 1 a b lam t φ x| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg (φ (max a b))).trans (hbdd (max a b) fun h ↦ lt_irrefl _ h.2)
  obtain ⟨hsumm_B, htsum_B⟩ :=
    summable_and_tsum_iterate_polyharmonicKilledOp_one_const_le a b ht hB x
  have hsumm := summable_polyharmonicExitStep_one_of_bdd a b ht hlam hmeas hbdd x
  rw [polyharmonicExitSeries_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsumm.norm).trans
    ((Summable.tsum_le_tsum (fun m ↦ by
        rw [Real.norm_eq_abs]
        exact abs_polyharmonicExitStep_one_le_iterate a b ht hlam hmeas hbdd m x)
      hsumm.norm hsumm_B).trans htsum_B)

/-- Sharp $N = 1$ boundary-layer exit bound (with constant $C = 1$): for $\lambda \ge 0$,
$t \in (0, 1]$, and measurable $\varphi$ supported in the boundary layer
$[a - 1, a] \cup [b, b + 1]$ with $|\varphi(y)| \le 1$ there, the exit-step series is summable
and satisfies $|\mathcal{S}_{1, a, b, \lambda, t}(\varphi)(x)| \le 1$. -/
theorem polyharmonicExitSeries_one_boundary_layer_bound {a b lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ volume)
    (hsupp : ∀ y, y ∉ Set.Icc (a - 1) a ∪ Set.Icc b (b + 1) → φ y = 0)
    (hbdd : ∀ y ∈ Set.Icc (a - 1) a ∪ Set.Icc b (b + 1), |φ y| ≤ 1) (x : ℝ) :
    Summable (fun m : ℕ ↦ polyharmonicExitStep 1 a b lam t φ m x) ∧
      |polyharmonicExitSeries 1 a b lam t φ x| ≤ 1 := by
  have hbdd_all : ∀ y ∉ Set.Ioo (min a b) (max a b), |φ y| ≤ 1 := fun y _ ↦ by
    by_cases hy : y ∈ Set.Icc (a - 1) a ∪ Set.Icc b (b + 1)
    · exact hbdd y hy
    · rw [hsupp y hy, abs_zero]; exact zero_le_one
  exact ⟨summable_polyharmonicExitStep_one_of_bdd a b ht.1 hlam hmeas hbdd_all x,
    abs_polyharmonicExitSeries_one_le_of_bdd a b ht.1 hlam hmeas hbdd_all x⟩

end GaussianSubMarkovBaseCase

/-! ### Sharpness counterexamples -/

section SharpnessCounterexamples

private lemma polyharmonicHeatKernel_one_le_of_abs_le {t z R : ℝ} (ht : 0 < t) (hz : |z| ≤ R) :
    polyharmonicHeatKernel 1 t R ≤ polyharmonicHeatKernel 1 t z := by
  have hsq : z ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [polyharmonicHeatKernel_one_eq_gaussian ht R, polyharmonicHeatKernel_one_eq_gaussian ht z]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
    (Real.rpow_pos_of_pos (by positivity) _).le

/-- Necessity of nonnegative discounting ($\lambda \ge 0$): there exists $\lambda < 0$ for which the
$N = 1$ boundary-layer exit-step series on $(-1, 1)$ at $x = 0$, $t = 1$, and
$\varphi = \mathbf{1}_{[1, 2]}$ fails to be summable. -/
theorem exists_neg_lam_not_summable_polyharmonicExitStep_one :
    ∃ lam < 0,
      ¬ Summable (fun m : ℕ ↦
        polyharmonicExitStep 1 (-1) 1 lam 1 (Set.indicator (Set.Icc 1 2) 1) m 0) := by
  let φ : ℝ → ℝ := Set.indicator (Set.Icc 1 2) 1
  have hφ_meas : AEStronglyMeasurable φ volume :=
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have hφ_nn (y : ℝ) : 0 ≤ φ y := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hφ_le (y : ℝ) : |φ y| ≤ 1 := by
    rw [abs_of_nonneg (hφ_nn y)]; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y
  set c₀ : ℝ := polyharmonicHeatKernel 1 1 (5 / 2)
  have hc₀_pos : 0 < c₀ := polyharmonicHeatKernel_one_pos zero_lt_one (5 / 2)
  set r : ℝ := polyharmonicHeatKernel 1 1 1
  have hr_pos : 0 < r := polyharmonicHeatKernel_one_pos zero_lt_one 1
  let K : (ℝ → ℝ) → ℝ → ℝ := polyharmonicKilledOp 1 (-1) 1 1
  let g₀ : ℝ → ℝ := polyharmonicExteriorOp 1 (-1) 1 1 φ
  have hmin : min (-1 : ℝ) 1 = -1 := by norm_num
  have hmax : max (-1 : ℝ) 1 = 1 := by norm_num
  have hg₀_lb : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), c₀ ≤ g₀ x := by
    intro x hx
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ (Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1))ᶜ := by
      intro y hy; rw [hmin, hmax, Set.mem_compl_iff, Set.mem_Ioo]
      exact fun h ↦ by linarith [hy.1, h.2]
    have hint_compl : IntegrableOn (fun y : ℝ ↦ polyharmonicHeatKernel 1 1 (x - y) * φ y)
        (Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1))ᶜ :=
      integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo.compl
        zero_lt_one hφ_meas.restrict (fun y _ ↦ hφ_le y) x
    have hstep1 : (∫ y in Set.Icc (1 : ℝ) 2, polyharmonicHeatKernel 1 1 (x - y) * φ y) ≤ g₀ x :=
      setIntegral_mono_set hint_compl (Eventually.of_forall fun y ↦
        mul_nonneg (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le (hφ_nn y))
        hsub.eventuallySubset
    have hconst : (∫ _y in Set.Icc (1 : ℝ) 2, c₀) = c₀ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; ring
    refine (le_of_eq hconst.symm).trans ((setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (hint_compl.mono_set hsub) measurableSet_Icc fun y hy ↦ ?_).trans hstep1)
    rw [show φ y = 1 from Set.indicator_of_mem hy 1, mul_one]
    exact polyharmonicHeatKernel_one_le_of_abs_le zero_lt_one
      (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
  have hiter : ∀ m : ℕ,
      AEStronglyMeasurable (K^[m] g₀) volume ∧ (∀ x : ℝ, 0 ≤ K^[m] g₀ x) ∧
      (∀ x : ℝ, K^[m] g₀ x ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), c₀ * r ^ m ≤ K^[m] g₀ x) := by
    intro m; induction m with
    | zero =>
      obtain ⟨hmeas0, hle0⟩ :=
        iterate_polyharmonicKilledOp_one_abs_le (-1) 1 zero_lt_one hφ_meas (fun y _ ↦ hφ_le y) 0
      obtain ⟨_, _, hle_const0⟩ :=
        iterate_polyharmonicKilledOp_one_const_bounds (-1) 1 zero_lt_one zero_le_one 0
      refine ⟨hmeas0, fun x ↦ integral_nonneg fun y ↦
          mul_nonneg (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le (hφ_nn y),
        fun x ↦ (le_abs_self _).trans ((hle0 x).trans (hle_const0 x)), fun x hx ↦ ?_⟩
      simpa using hg₀_lb x hx
    | succ m ih =>
      obtain ⟨hm_meas, hm_nn, hm_le1, hm_lb⟩ := ih
      rw [Function.iterate_succ']
      have hint_Ioo (x : ℝ) : IntegrableOn
          (fun y : ℝ ↦ polyharmonicHeatKernel 1 1 (x - y) * K^[m] g₀ y)
          (Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1)) :=
        integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo
          zero_lt_one hm_meas.restrict (fun y _ ↦ by rw [abs_of_nonneg (hm_nn y)]; exact hm_le1 y) x
      refine ⟨aestronglyMeasurable_setIntegral_polyharmonicHeatKernel_one zero_lt_one
          hm_meas.restrict,
        fun x ↦ integral_nonneg fun y ↦
          mul_nonneg (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le (hm_nn y),
        fun x ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [Function.comp_apply, K]
        have hmono : polyharmonicKilledOp 1 (-1) 1 1 (K^[m] g₀) x ≤
            polyharmonicKilledOp 1 (-1) 1 1 (fun _ ↦ (1 : ℝ)) x :=
          setIntegral_mono_on (hint_Ioo x)
            (integrableOn_polyharmonicHeatKernel_one_mul_of_bdd measurableSet_Ioo zero_lt_one
              aestronglyMeasurable_const (fun _ _ ↦ le_rfl) x)
            measurableSet_Ioo fun y _ ↦
              mul_le_mul_of_nonneg_left (hm_le1 y)
                (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le
        have hext_nn : 0 ≤ polyharmonicExteriorOp 1 (-1) 1 1 (fun _ ↦ (1 : ℝ)) x :=
          integral_nonneg fun y ↦
            mul_nonneg (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le zero_le_one
        linarith [polyharmonicKilledOp_one_const_add_exteriorOp_one_const (-1) 1 zero_lt_one 1 x]
      · dsimp only [Function.comp_apply, K]
        have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1) := by
          intro y hy; rw [hmin, hmax, Set.mem_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hstep1 := setIntegral_mono_set (hint_Ioo x)
          (Eventually.of_forall fun y ↦
            mul_nonneg (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le (hm_nn y))
          hsub.eventuallySubset
        have hconst : (∫ _y in Set.Icc (-1 / 2 : ℝ) (1 / 2), c₀ * r ^ (m + 1)) =
            c₀ * r ^ (m + 1) := by
          rw [setIntegral_const,
            Real.volume_real_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]; ring
        refine (le_of_eq hconst.symm).trans ((setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          ((hint_Ioo x).mono_set hsub) measurableSet_Icc fun y hy ↦ ?_).trans hstep1)
        have hker : r ≤ polyharmonicHeatKernel 1 1 (x - y) :=
          polyharmonicHeatKernel_one_le_of_abs_le zero_lt_one
            (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
        calc c₀ * r ^ (m + 1) = r * (c₀ * r ^ m) := by rw [pow_succ]; ring
          _ ≤ polyharmonicHeatKernel 1 1 (x - y) * K^[m] g₀ y :=
              mul_le_mul hker (hm_lb y hy) (by positivity)
                (polyharmonicHeatKernel_one_pos zero_lt_one (x - y)).le
  let lam : ℝ := min (Real.log r) (-1)
  refine ⟨lam, (min_le_right _ _).trans_lt (by norm_num), fun hsumm ↦ ?_⟩
  have hterm_lb (m : ℕ) : c₀ ≤ polyharmonicExitStep 1 (-1) 1 lam 1 φ m 0 := by
    have hu0 : c₀ * r ^ m ≤ K^[m] g₀ 0 := (hiter m).2.2.2 0 (by norm_num)
    have hrinv : r⁻¹ ≤ Real.exp (-lam) := by
      rw [← Real.exp_log hr_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
    have hexp_m : (r⁻¹) ^ m ≤ Real.exp (-lam * ((m : ℝ) + 1) * 1) := by
      calc (r⁻¹) ^ m ≤ (Real.exp (-lam)) ^ m := pow_le_pow_left₀ (by positivity) hrinv m
        _ = Real.exp ((m : ℝ) * (-lam)) := (Real.exp_nat_mul (-lam) m).symm
        _ ≤ Real.exp (-lam * ((m : ℝ) + 1) * 1) :=
            Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m,
              (min_le_right (Real.log r) (-1)).trans_lt (by norm_num : (-1 : ℝ) < 0)])
    rw [polyharmonicExitStep_def]
    calc c₀ = (r⁻¹) ^ m * (c₀ * r ^ m) := by
          rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero m hr_pos.ne'), mul_one]
      _ ≤ Real.exp (-lam * ((m : ℝ) + 1) * 1) * K^[m] g₀ 0 :=
          mul_le_mul hexp_m hu0 (by positivity) (Real.exp_pos _).le
  obtain ⟨m, hm⟩ := (hsumm.tendsto_atTop_zero.eventually (gt_mem_nhds hc₀_pos)).exists
  linarith [hterm_lb m]

/-- Necessity of exterior growth control: for all $a, b, x \in \mathbb{R}$ and $t > 0$, the
super-Gaussian exterior integrand $y \mapsto p_1(t; x - y)\,\mathrm{e}^{y^4}$ is not Lebesgue
integrable on `(Set.Ioo a b)ᶜ`. -/
theorem not_integrableOn_polyharmonicHeatKernel_one_mul_exp_pow_four (a b x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    ¬ IntegrableOn (fun y : ℝ ↦ polyharmonicHeatKernel 1 t (x - y) * Real.exp (y ^ 4))
      (Set.Ioo a b)ᶜ := by
  intro hcompl
  set c : ℝ := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  set K₀ : ℝ := max (1 / (2 * t)) (x ^ 2 / (2 * t) + |Real.log c|)
  let M : ℝ := max 1 K₀ + 1
  let R : ℝ := max (max a b) M
  have hsub : Set.Ioi R ⊆ (Set.Ioo a b)ᶜ := by
    intro y hy; rw [Set.mem_Ioi] at hy; rw [Set.mem_compl_iff, Set.mem_Ioo]
    exact fun h ↦ by linarith [h.2, le_max_right a b, le_max_left (max a b) M]
  have hpt : ∀ y ∈ Set.Ioi R, 1 ≤ polyharmonicHeatKernel 1 t (x - y) * Real.exp (y ^ 4) := by
    intro y hy
    rw [Set.mem_Ioi] at hy
    have hyM : M ≤ y := (le_max_right (max a b) M).trans hy.le
    have hy1 : 1 ≤ y := (by linarith [le_max_left (1 : ℝ) K₀] : 1 ≤ M).trans hyM
    have hysq : y ≤ y ^ 2 := by nlinarith
    have h1 : 1 / (2 * t) + 1 ≤ y ^ 2 := by
      linarith [le_max_left (1 / (2 * t)) (x ^ 2 / (2 * t) + |Real.log c|),
        le_max_right (1 : ℝ) K₀]
    have h2 : x ^ 2 / (2 * t) + |Real.log c| ≤ y ^ 2 := by
      linarith [le_max_right (1 / (2 * t)) (x ^ 2 / (2 * t) + |Real.log c|),
        le_max_right (1 : ℝ) K₀]
    have hy4 : y ^ 2 / (2 * t) + x ^ 2 / (2 * t) + |Real.log c| ≤ y ^ 4 := by
      have hprod := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
      rw [show y ^ 2 * y ^ 2 = y ^ 4 by ring,
        show (1 / (2 * t) + 1) * y ^ 2 = y ^ 2 / (2 * t) + y ^ 2 by ring] at hprod
      linarith
    have hquad : (x - y) ^ 2 / (4 * t) ≤ x ^ 2 / (2 * t) + y ^ 2 / (2 * t) := by
      calc (x - y) ^ 2 / (4 * t)
        _ ≤ (2 * x ^ 2 + 2 * y ^ 2) / (4 * t) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x + y)]) (by positivity)
        _ = x ^ 2 / (2 * t) + y ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
    rw [polyharmonicHeatKernel_one_eq_gaussian ht (x - y), mul_assoc, ← Real.exp_add]
    calc (1 : ℝ) = c * Real.exp (-Real.log c) := by
          rw [Real.exp_neg, Real.exp_log hc_pos, mul_inv_cancel₀ hc_pos.ne']
      _ ≤ c * Real.exp (-(x - y) ^ 2 / (4 * t) + y ^ 4) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [neg_div]; linarith [neg_le_abs (Real.log c)])) hc_pos.le
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi R) := by
    refine (hcompl.mono_set hsub).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_one]
    exact hpt y hy
  have hfin : volume (Set.Ioi R) < ⊤ :=
    (integrableOn_const_iff (C := (1 : ℝ))).mp hint_one |>.resolve_left (by simp)
  simp [Real.volume_Ioi] at hfin

end SharpnessCounterexamples

end PaperLib.ProbabilityTheory
