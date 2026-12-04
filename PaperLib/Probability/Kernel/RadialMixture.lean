/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Kernel.Mixture
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Radial Characteristic Kernels, Gaussian Scale Mixtures, and Isotropic Stochastic Contractions

This module develops finite standard-simplex bridges, Pólya–Kendall radial spline kernels,
Schoenberg Gaussian mixture kernels and Gaussian scale-mixture Markov transition kernels, and
one-step isotropic stochastic norm contractions on top of `PaperLib.Probability.Kernel.Mixture`
and `Mathlib.Probability.Distributions.Gaussian.Real`:

1. **Standard simplex equivalence (`PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal`)**:
   canonical bijection `Convexity.StdSimplex ℝ≥0 I ≃ Convexity.StdSimplex ℝ I` identifying
   nonnegative and real-valued finitely supported probability weights, commuting with point masses,
   support pushforwards, `ProbabilityTheory.mixtureMeasure`, and
   `TauCeti.Probability.finiteMixtureMeasure`.
2. **Pólya–Kendall spline kernel (`PaperLib.ProbabilityTheory.polyaKendallKernel`)**: radial
   characteristic spline kernel $\psi_\alpha(t) = \max(0, 1 - |t|^\alpha)$ with origin
   normalization, evenness, unit interval bounds, compact-support vanishing on $|t| \ge 1$, strict
   positivity and zero-locus characterizations, continuity, and measurability.
3. **Schoenberg Gaussian mixture kernel and scale-mixture Markov kernels
   (`PaperLib.ProbabilityTheory.schoenbergGaussianKernel`,
   `PaperLib.ProbabilityTheory.gaussianScaleKernel`,
   `PaperLib.ProbabilityTheory.gaussianScaleMixtureKernel`)**: radial Gaussian mixture kernel
   $K_{w, v}(x, y) = \sum_{i=0}^{k-1} w_i \exp(-v_i \|x - y\|^2)$ on any seminormed additive
   commutative group, the real Gaussian transition kernel $G_v(x) = \mathcal{N}(x, 2v)$ collapsing
   to `ProbabilityTheory.Kernel.id` at $v = 0$, its $k$-fold mixture $G_{w, v}$, and Schoenberg's
   characteristic-function and Fourier-integral representation
   $\widehat{G_{w, v}(0)}(x - y) = \int_{\mathbb{R}} e^{i(x - y)z}\,\mathrm{d}G_{w, v}(0)(z)
   = K_{w, v}(x, y)$.
4. **Isotropic stochastic contraction factor
   (`PaperLib.ProbabilityTheory.isotropicContractionFactor`)**: quadratic factor
   $Y(\gamma_1, \gamma_2, s) = (1 - \gamma_1)^2 + \gamma_2^2 s^2 + 2(1 - \gamma_1)\gamma_2 s
   = (1 - \gamma_1 + \gamma_2 s)^2$, one-step squared-norm contraction on any real seminormed
   space, $L^2$ integrability, and exact expectation decomposition isolating the radial
   concentration defect $1 - \mathbb{E}[S]$ for unit-second-moment $L^2$ random variables.

## Main definitions

* `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal`: canonical equivalence
  `Convexity.StdSimplex ℝ≥0 I ≃ Convexity.StdSimplex ℝ I`.
* `PaperLib.ProbabilityTheory.polyaKendallKernel`: Pólya–Kendall radial spline kernel
  $\psi_\alpha(t) = \max(0, 1 - |t|^\alpha)$.
* `PaperLib.ProbabilityTheory.schoenbergGaussianKernel`: finite radial Gaussian mixture kernel
  $K_{w, v}(x, y)$ on a seminormed additive commutative group.
* `PaperLib.ProbabilityTheory.gaussianScaleKernel`,
  `PaperLib.ProbabilityTheory.gaussianScaleMixtureKernel`: Gaussian scale transition kernel
  $G_v(x) = \mathcal{N}(x, 2v)$ and its $k$-fold mixture $G_{w, v}$ on $\mathbb{R}$.
* `PaperLib.ProbabilityTheory.isotropicContractionFactor`: quadratic isotropic stochastic
  one-step contraction factor $Y(\gamma_1, \gamma_2, s)$.

## Main results

* `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal_single`,
  `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal_map`,
  `PaperLib.ProbabilityTheory.mixtureMeasure_stdSimplexNNRealEquivReal`,
  `PaperLib.ProbabilityTheory.mixtureKernel_stdSimplexNNRealEquivReal_apply`: vertex,
  pushforward, and finite-mixture bridges along `stdSimplexNNRealEquivReal`.
* `PaperLib.ProbabilityTheory.polyaKendallKernel_zero`,
  `PaperLib.ProbabilityTheory.polyaKendallKernel_neg`,
  `PaperLib.ProbabilityTheory.polyaKendallKernel_eq_zero_of_one_le_abs`,
  `PaperLib.ProbabilityTheory.polyaKendallKernel_pos_iff`,
  `PaperLib.ProbabilityTheory.polyaKendallKernel_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.continuous_polyaKendallKernel`,
  `PaperLib.ProbabilityTheory.measurable_polyaKendallKernel`: normalization, symmetry, bounds,
  compact-support characterization, continuity, and measurability of `polyaKendallKernel`.
* `PaperLib.ProbabilityTheory.schoenbergGaussianKernel_symm`,
  `PaperLib.ProbabilityTheory.schoenbergGaussianKernel_self`,
  `PaperLib.ProbabilityTheory.schoenbergGaussianKernel_nonneg`,
  `PaperLib.ProbabilityTheory.schoenbergGaussianKernel_le_one`,
  `PaperLib.ProbabilityTheory.continuous_schoenbergGaussianKernel`,
  `PaperLib.ProbabilityTheory.gaussianScaleKernel_zero`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelGaussianScaleKernel`,
  `PaperLib.ProbabilityTheory.charFun_gaussianScaleKernel_zero`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_gaussianScaleMixtureKernel`,
  `PaperLib.ProbabilityTheory.gaussianScaleMixtureKernel_comp_measure`,
  `PaperLib.ProbabilityTheory.charFun_gaussianScaleMixtureKernel_zero`,
  `PaperLib.ProbabilityTheory.integral_exp_gaussianScaleMixtureKernel_zero`: kernel bounds,
  continuity, Markov closure, and Schoenberg's Fourier-integral identity.
* `PaperLib.ProbabilityTheory.norm_smul_add_smul_sq_le`,
  `PaperLib.ProbabilityTheory.integral_add_mul_sq`,
  `PaperLib.ProbabilityTheory.isotropicContractionFactor_eq_sq`,
  `PaperLib.ProbabilityTheory.norm_smul_add_smul_sq_le_isotropicContractionFactor`,
  `PaperLib.ProbabilityTheory.integrable_isotropicContractionFactor`,
  `PaperLib.ProbabilityTheory.integral_isotropicContractionFactor_of_integral_sq_eq_one`: squared
  triangle inequality, $L^2$ quadratic expectation expansion, square factorization, one-step
  squared-norm contraction bound, and unit-second-moment expectation identity.

## References

* [I. J. Schoenberg, *Metric spaces and completely monotone functions*][schoenberg1938],
  Ann. of Math. (2) 39 (1938), no. 4, 811–841, doi:10.2307/1968466.
* [G. Pólya, *Remarks on characteristic functions*][polya1949], Proc. Berkeley Symp. Math.
  Stat. Probab. (1949), Univ. of California Press, Berkeley, CA, 115–123.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

standard simplex, radial kernel, Gaussian scale mixture, characteristic function, Markov kernel
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section StdSimplexEquiv

open MeasureTheory Finset
open scoped NNReal ENNReal

/-- Canonical bijection between the nonnegative standard simplex `Convexity.StdSimplex ℝ≥0 I` and
the real standard simplex `Convexity.StdSimplex ℝ I` on an arbitrary index type `I`, acting
coordinatewise by coercion `(↑) : ℝ≥0 → ℝ` and truncation `Real.toNNReal : ℝ → ℝ≥0`. -/
@[expose]
noncomputable def stdSimplexNNRealEquivReal {I : Type*} :
    Convexity.StdSimplex ℝ≥0 I ≃ Convexity.StdSimplex ℝ I where
  toFun p :=
    { weights := p.weights.mapRange (↑) NNReal.coe_zero
      nonneg i := (p.weights i).coe_nonneg
      total := by
        rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl), ← NNReal.toReal_finsuppSum, p.total,
          NNReal.coe_one] }
  invFun t :=
    { weights := t.weights.mapRange Real.toNNReal Real.toNNReal_zero
      nonneg i := by simp
      total := by
        apply NNReal.coe_injective
        rw [NNReal.toReal_finsuppSum, NNReal.coe_one, Finsupp.sum_mapRange_index (fun _ ↦ rfl),
          Finsupp.sum_congr (g2 := fun _ b ↦ b)
            (fun i _ ↦ Real.coe_toNNReal _ (t.weights_nonneg i)),
          t.total] }
  left_inv p := by
    ext i
    simp
  right_inv t := by
    ext i
    exact Real.coe_toNNReal (t.weights i) (t.weights_nonneg i)

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal`. -/
@[simp, grind =]
lemma stdSimplexNNRealEquivReal_weights_apply {I : Type*}
    (p : Convexity.StdSimplex ℝ≥0 I) (i : I) :
    (stdSimplexNNRealEquivReal p).weights i = (p.weights i : ℝ) :=
  rfl

/-- Coordinate evaluation of the inverse of
`PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal`. -/
@[simp, grind =]
lemma stdSimplexNNRealEquivReal_symm_weights_apply {I : Type*}
    (t : Convexity.StdSimplex ℝ I) (i : I) :
    (stdSimplexNNRealEquivReal.symm t).weights i = Real.toNNReal (t.weights i) :=
  rfl

/-- Coercing a nonnegative-real simplex weight obtained via `stdSimplexNNRealEquivReal.symm` back to
`ℝ` recovers the original real simplex coordinate. -/
lemma coe_stdSimplexNNRealEquivReal_symm_weights_apply {I : Type*}
    (t : Convexity.StdSimplex ℝ I) (i : I) :
    ((stdSimplexNNRealEquivReal.symm t).weights i : ℝ) = t.weights i :=
  Real.coe_toNNReal (t.weights i) (t.weights_nonneg i)

/-- `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal` sends point-mass vertices to point-mass
vertices. -/
@[simp]
theorem stdSimplexNNRealEquivReal_single {I : Type*} (i : I) :
    stdSimplexNNRealEquivReal (Convexity.StdSimplex.single i) =
      Convexity.StdSimplex.single i := by
  classical
  ext j
  by_cases hij : i = j <;> simp [hij]

/-- The inverse of `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal` sends point-mass vertices
to point-mass vertices. -/
@[simp]
theorem stdSimplexNNRealEquivReal_symm_single {I : Type*} (i : I) :
    stdSimplexNNRealEquivReal.symm (Convexity.StdSimplex.single i) =
      Convexity.StdSimplex.single i := by
  rw [Equiv.symm_apply_eq, stdSimplexNNRealEquivReal_single]

/-- `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal` commutes with
`Convexity.StdSimplex.map`. -/
theorem stdSimplexNNRealEquivReal_map {I J : Type*} (f : I → J)
    (p : Convexity.StdSimplex ℝ≥0 I) :
    stdSimplexNNRealEquivReal (p.map f) = (stdSimplexNNRealEquivReal p).map f := by
  apply Convexity.StdSimplex.ext
  have h1 : (stdSimplexNNRealEquivReal (p.map f)).weights =
      (p.map f).weights.mapRange (NNReal.toReal : ℝ≥0 → ℝ) NNReal.coe_zero := rfl
  have h2 : (stdSimplexNNRealEquivReal p).weights =
      p.weights.mapRange (NNReal.toReal : ℝ≥0 → ℝ) NNReal.coe_zero := rfl
  rw [h1, Convexity.StdSimplex.weights_map, Convexity.StdSimplex.weights_map, h2]
  exact (Finsupp.mapDomain_mapRange f p.weights (NNReal.toReal : ℝ≥0 → ℝ)
    NNReal.coe_zero NNReal.coe_add).symm

/-- The inverse of `PaperLib.ProbabilityTheory.stdSimplexNNRealEquivReal` commutes with
`Convexity.StdSimplex.map`. -/
theorem stdSimplexNNRealEquivReal_symm_map {I J : Type*} (f : I → J)
    (t : Convexity.StdSimplex ℝ I) :
    stdSimplexNNRealEquivReal.symm (t.map f) = (stdSimplexNNRealEquivReal.symm t).map f := by
  apply stdSimplexNNRealEquivReal.injective
  rw [Equiv.apply_symm_apply, stdSimplexNNRealEquivReal_map, Equiv.apply_symm_apply]

/-- Bridge between `ProbabilityTheory.mixtureMeasure` along `stdSimplexNNRealEquivReal` and
`TauCeti.Probability.finiteMixtureMeasure` on `Fin k`. -/
theorem mixtureMeasure_stdSimplexNNRealEquivReal {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (P : Fin k → Measure Ω) :
    mixtureMeasure ((stdSimplexNNRealEquivReal p).weights : Fin k → ℝ) P =
      TauCeti.Probability.finiteMixtureMeasure p P := by
  have h_weights :
      ((stdSimplexNNRealEquivReal p).weights : Fin k → ℝ) = fun i ↦ (p.weights i : ℝ) := by
    ext i
    exact stdSimplexNNRealEquivReal_weights_apply p i
  rw [h_weights, mixtureMeasure_coe_stdSimplex_eq_finiteMixtureMeasure]

/-- Bridge expressing `ProbabilityTheory.mixtureMeasure` at a real standard simplex point
`t : Convexity.StdSimplex ℝ (Fin k)` as `TauCeti.Probability.finiteMixtureMeasure` at
`stdSimplexNNRealEquivReal.symm t`. -/
theorem mixtureMeasure_stdSimplexNNRealEquivReal_symm {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Convexity.StdSimplex ℝ (Fin k)) (P : Fin k → Measure Ω) :
    TauCeti.Probability.finiteMixtureMeasure (stdSimplexNNRealEquivReal.symm t) P =
      mixtureMeasure (t.weights : Fin k → ℝ) P := by
  rw [← mixtureMeasure_stdSimplexNNRealEquivReal, Equiv.apply_symm_apply]

/-- Pointwise evaluation of `ProbabilityTheory.mixtureKernel` at `stdSimplexNNRealEquivReal p` in
terms of `TauCeti.Probability.finiteMixtureMeasure`. -/
theorem mixtureKernel_stdSimplexNNRealEquivReal_apply
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {k : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (κ : Fin k → Kernel S Ω) (s : S) :
    mixtureKernel ((stdSimplexNNRealEquivReal p).weights : Fin k → ℝ) κ s =
      TauCeti.Probability.finiteMixtureMeasure p (fun i ↦ κ i s) := by
  rw [mixtureKernel_apply, mixtureMeasure_stdSimplexNNRealEquivReal]

example :
    (stdSimplexNNRealEquivReal
      (Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ≥0)) (t := 1 / 2)
        zero_le zero_le (add_halves 1))).weights 0 = (1 / 2 : ℝ) := by
  simp

end StdSimplexEquiv

section PolyaKendallKernel

/-- The Pólya–Kendall radial characteristic spline kernel
$\psi_\alpha(t) = \max(0, 1 - |t|^\alpha)$ on $\mathbb{R}$. -/
noncomputable def polyaKendallKernel (α t : ℝ) : ℝ :=
  max 0 (1 - |t| ^ α)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.polyaKendallKernel`. -/
@[grind =]
lemma polyaKendallKernel_apply (α t : ℝ) :
    polyaKendallKernel α t = max 0 (1 - |t| ^ α) := by
  rfl

/-- For every strictly positive exponent $\alpha > 0$, the Pólya–Kendall kernel satisfies
$\psi_\alpha(0) = 1$. -/
theorem polyaKendallKernel_zero {α : ℝ} (hα : 0 < α) :
    polyaKendallKernel α 0 = 1 := by
  rw [polyaKendallKernel_apply, abs_zero, Real.zero_rpow hα.ne', sub_zero, max_eq_right zero_le_one]

/-- The Pólya–Kendall radial kernel is even: $\psi_\alpha(-t) = \psi_\alpha(t)$ for all
$\alpha, t \in \mathbb{R}$. -/
@[simp]
theorem polyaKendallKernel_neg (α t : ℝ) :
    polyaKendallKernel α (-t) = polyaKendallKernel α t := by
  rw [polyaKendallKernel_apply, polyaKendallKernel_apply, abs_neg]

/-- The Pólya–Kendall radial kernel is everywhere nonnegative: $0 \le \psi_\alpha(t)$. -/
theorem polyaKendallKernel_nonneg (α t : ℝ) :
    0 ≤ polyaKendallKernel α t :=
  le_max_left 0 (1 - |t| ^ α)

/-- The Pólya–Kendall radial kernel is bounded above by $1$: $\psi_\alpha(t) \le 1$ for all
$\alpha, t \in \mathbb{R}$. -/
theorem polyaKendallKernel_le_one (α t : ℝ) :
    polyaKendallKernel α t ≤ 1 := by
  rw [polyaKendallKernel_apply]
  exact max_le zero_le_one (sub_le_self 1 (Real.rpow_nonneg (abs_nonneg t) α))

/-- Compact support of the Pólya–Kendall radial kernel: for $\alpha \ge 0$ and $|t| \ge 1$,
$\psi_\alpha(t) = 0$. -/
theorem polyaKendallKernel_eq_zero_of_one_le_abs {α t : ℝ} (hα : 0 ≤ α) (ht : 1 ≤ |t|) :
    polyaKendallKernel α t = 0 := by
  rw [polyaKendallKernel_apply, max_eq_left_iff, sub_nonpos]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one ht hα

/-- For $\alpha > 0$, the Pólya–Kendall kernel $\psi_\alpha(t)$ is strictly positive if and only if
$|t| < 1$. -/
theorem polyaKendallKernel_pos_iff {α t : ℝ} (hα : 0 < α) :
    0 < polyaKendallKernel α t ↔ |t| < 1 := by
  rw [polyaKendallKernel_apply, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    ← Real.one_rpow α, Real.rpow_lt_rpow_iff (abs_nonneg t) zero_le_one hα, Real.one_rpow]

/-- For $\alpha > 0$, the Pólya–Kendall kernel $\psi_\alpha(t)$ vanishes if and only if
$|t| \ge 1$. -/
theorem polyaKendallKernel_eq_zero_iff {α t : ℝ} (hα : 0 < α) :
    polyaKendallKernel α t = 0 ↔ 1 ≤ |t| := by
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, polyaKendallKernel_eq_zero_of_one_le_abs hα.le⟩
  exact ((polyaKendallKernel_pos_iff hα).mpr hlt).ne' h

/-- Continuity of the Pólya–Kendall radial kernel $t \mapsto \psi_\alpha(t)$ for $\alpha \ge 0$. -/
@[fun_prop]
theorem continuous_polyaKendallKernel {α : ℝ} (hα : 0 ≤ α) :
    Continuous (polyaKendallKernel α) := by
  simp only [funext (polyaKendallKernel_apply α)]
  exact continuous_const.max (continuous_const.sub (continuous_abs.rpow_const fun _ ↦ Or.inr hα))

/-- Measurability of the Pólya–Kendall radial kernel $t \mapsto \psi_\alpha(t)$ for all
$\alpha \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_polyaKendallKernel (α : ℝ) :
    Measurable (polyaKendallKernel α) := by
  simp only [funext (polyaKendallKernel_apply α)]
  exact measurable_const.max (measurable_const.sub (continuous_abs.measurable.pow_const α))

example : 0 < polyaKendallKernel 1 0 := by
  rw [polyaKendallKernel_zero one_pos]
  exact one_pos

example : polyaKendallKernel 1 2 = 0 :=
  polyaKendallKernel_eq_zero_of_one_le_abs zero_le_one (by norm_num)

end PolyaKendallKernel

section SchoenbergGaussianKernel

open MeasureTheory Finset Complex
open scoped NNReal ENNReal

section SeminormedGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Schoenberg's finite radial Gaussian mixture kernel
$K_{w, v}(x, y) = \sum_{i=0}^{k-1} w_i \exp(-v_i \|x - y\|^2)$ on a seminormed additive commutative
group $E$. -/
noncomputable def schoenbergGaussianKernel {k : ℕ} (w v : Fin k → ℝ) (x y : E) : ℝ :=
  ∑ i : Fin k, w i * Real.exp (-v i * ‖x - y‖ ^ 2)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.schoenbergGaussianKernel`. -/
@[grind =]
lemma schoenbergGaussianKernel_apply {k : ℕ} (w v : Fin k → ℝ) (x y : E) :
    schoenbergGaussianKernel w v x y =
      ∑ i : Fin k, w i * Real.exp (-v i * ‖x - y‖ ^ 2) := by
  rfl

/-- Symmetry of Schoenberg's radial Gaussian mixture kernel:
$K_{w, v}(x, y) = K_{w, v}(y, x)$. -/
theorem schoenbergGaussianKernel_symm {k : ℕ} (w v : Fin k → ℝ) (x y : E) :
    schoenbergGaussianKernel w v x y = schoenbergGaussianKernel w v y x := by
  simp only [schoenbergGaussianKernel_apply, norm_sub_rev x y]

/-- Diagonal normalization of Schoenberg's radial Gaussian mixture kernel: when
$\sum_{i=0}^{k-1} w_i = 1$, $K_{w, v}(x, x) = 1$ for every $x \in E$. -/
theorem schoenbergGaussianKernel_self {k : ℕ} {w v : Fin k → ℝ} (hw : ∑ i, w i = 1) (x : E) :
    schoenbergGaussianKernel w v x x = 1 := by
  simp [schoenbergGaussianKernel_apply, hw]

/-- Nonnegativity of Schoenberg's radial Gaussian mixture kernel for nonnegative weights
$w_i \ge 0$. -/
theorem schoenbergGaussianKernel_nonneg {k : ℕ} {w v : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x y : E) :
    0 ≤ schoenbergGaussianKernel w v x y := by
  rw [schoenbergGaussianKernel_apply]
  exact sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.exp_nonneg _)

/-- Uniform unit upper bound on Schoenberg's radial Gaussian mixture kernel: if $w_i \ge 0$,
$\sum_{i=0}^{k-1} w_i = 1$, and $v_i \ge 0$ for every $i$, then $K_{w, v}(x, y) \le 1$. -/
theorem schoenbergGaussianKernel_le_one {k : ℕ} {w v : Fin k → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hv : ∀ i, 0 ≤ v i) (x y : E) :
    schoenbergGaussianKernel w v x y ≤ 1 := by
  rw [schoenbergGaussianKernel_apply, ← hw₁]
  refine sum_le_sum fun i _ ↦ ?_
  have hexp : Real.exp (-v i * ‖x - y‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv i)) (sq_nonneg ‖x - y‖))
  exact mul_le_of_le_one_right (hw₀ i) hexp

/-- Joint continuity of Schoenberg's radial Gaussian mixture kernel $(x, y) \mapsto K_{w, v}(x, y)$
on $E \times E$. -/
@[fun_prop]
theorem continuous_schoenbergGaussianKernel {k : ℕ} (w v : Fin k → ℝ) :
    Continuous (fun p : E × E ↦ schoenbergGaussianKernel w v p.1 p.2) := by
  simp_rw [schoenbergGaussianKernel_apply]
  fun_prop

end SeminormedGroup

section RealGaussianScaleMixture

/-- The Gaussian scale transition kernel $G_v : \mathbb{R} \leadsto \mathbb{R}$ sending each state
$x \in \mathbb{R}$ to the Gaussian law $\mathcal{N}(x, 2v)$ (which equals $\delta_x$ at $v = 0$).
-/
noncomputable def gaussianScaleKernel (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal x (2 * v)
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianScaleKernel` at $x \in \mathbb{R}$.
-/
@[grind =]
lemma gaussianScaleKernel_apply (v : ℝ≥0) (x : ℝ) :
    gaussianScaleKernel v x = gaussianReal x (2 * v) := by
  rfl

/-- At zero scale $v = 0$, the Gaussian scale transition kernel equals the identity Dirac Markov
kernel `ProbabilityTheory.Kernel.id`. -/
@[simp]
theorem gaussianScaleKernel_zero :
    gaussianScaleKernel 0 = Kernel.id := by
  ext x : 1
  rw [gaussianScaleKernel_apply, mul_zero, gaussianReal_zero_var, Kernel.id_apply]

/-- Every Gaussian scale transition kernel $G_v$ ($v \in \mathbb{R}_{\ge 0}$) is a Markov kernel on
$\mathbb{R}$. -/
instance instIsMarkovKernelGaussianScaleKernel (v : ℝ≥0) :
    IsMarkovKernel (gaussianScaleKernel v) where
  isProbabilityMeasure x := by
    rw [gaussianScaleKernel_apply]
    infer_instance

/-- Characteristic function of the centered Gaussian scale kernel $G_v(0) = \mathcal{N}(0, 2v)$ at
frequency $t \in \mathbb{R}$: $\widehat{G_v(0)}(t) = \exp(-v t^2)$. -/
theorem charFun_gaussianScaleKernel_zero (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianScaleKernel v 0) t = (Real.exp (-(v : ℝ) * t ^ 2) : ℂ) := by
  rw [gaussianScaleKernel_apply, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The $k$-fold Gaussian scale-mixture transition kernel
$G_{w, v} = M_w(i \mapsto G_{v_i})$ on $\mathbb{R}$ with weights
$w : \mathrm{Fin}\,k \to \mathbb{R}$
and scale parameters $v : \mathrm{Fin}\,k \to \mathbb{R}_{\ge 0}$. -/
noncomputable def gaussianScaleMixtureKernel {k : ℕ} (w : Fin k → ℝ) (v : Fin k → ℝ≥0) :
    Kernel ℝ ℝ :=
  mixtureKernel w (fun i ↦ gaussianScaleKernel (v i))

/-- Identification of `PaperLib.ProbabilityTheory.gaussianScaleMixtureKernel` as a `mixtureKernel`
of Gaussian scale transition kernels. -/
lemma gaussianScaleMixtureKernel_eq_mixtureKernel {k : ℕ} (w : Fin k → ℝ) (v : Fin k → ℝ≥0) :
    gaussianScaleMixtureKernel w v = mixtureKernel w (fun i ↦ gaussianScaleKernel (v i)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianScaleMixtureKernel` at
$x \in \mathbb{R}$. -/
@[grind =]
lemma gaussianScaleMixtureKernel_apply {k : ℕ} (w : Fin k → ℝ) (v : Fin k → ℝ≥0) (x : ℝ) :
    gaussianScaleMixtureKernel w v x = mixtureMeasure w (fun i ↦ gaussianReal x (2 * v i)) := by
  rw [gaussianScaleMixtureKernel_eq_mixtureKernel, mixtureKernel_apply]
  simp only [gaussianScaleKernel_apply]

/-- When $w_i \ge 0$ and $\sum_{i=0}^{k-1} w_i = 1$, the Gaussian scale-mixture kernel $G_{w, v}$
is a Markov kernel on $\mathbb{R}$. -/
theorem isMarkovKernel_gaussianScaleMixtureKernel {k : ℕ} {w : Fin k → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (v : Fin k → ℝ≥0) :
    IsMarkovKernel (gaussianScaleMixtureKernel w v) := by
  rw [gaussianScaleMixtureKernel_eq_mixtureKernel]
  exact isMarkovKernel_mixtureKernel hw₀ hw₁ (fun i ↦ gaussianScaleKernel (v i))

/-- For any standard simplex point $t \in \Delta_{k-1}$ and scale vector
$v : \mathrm{Fin}\,k \to \mathbb{R}_{\ge 0}$, the Gaussian scale-mixture kernel $G_{t, v}$ is a
Markov kernel on $\mathbb{R}$. -/
instance instIsMarkovKernelGaussianScaleMixtureKernelStdSimplex {k : ℕ}
    (t : Convexity.StdSimplex ℝ (Fin k)) (v : Fin k → ℝ≥0) :
    IsMarkovKernel (gaussianScaleMixtureKernel (t.weights : Fin k → ℝ) v) :=
  isMarkovKernel_gaussianScaleMixtureKernel t.weights_nonneg t.total_of_fintype v

/-- Pushforward composition of an initial measure $\mu$ on $\mathbb{R}$ through a Gaussian
scale-mixture kernel $G_{w, v}$ equals the $k$-fold mixture of the component pushforward laws
$G_{v_i} \star \mu$. -/
theorem gaussianScaleMixtureKernel_comp_measure {k : ℕ} (w : Fin k → ℝ) (v : Fin k → ℝ≥0)
    (μ : Measure ℝ) :
    (gaussianScaleMixtureKernel w v) ∘ₘ μ =
      mixtureMeasure w (fun i ↦ (gaussianScaleKernel (v i)) ∘ₘ μ) := by
  rw [gaussianScaleMixtureKernel_eq_mixtureKernel, mixtureKernel_comp_measure]

/-- Schoenberg's characteristic-function identity on $\mathbb{R}$: for nonnegative weights
$w_i \ge 0$, scale parameters $v_i \in \mathbb{R}_{\ge 0}$, and points $x, y \in \mathbb{R}$, the
characteristic function of the centered Gaussian scale-mixture law $G_{w, v}(0)$ at $x - y$ equals
$K_{w, v}(x, y)$. -/
theorem charFun_gaussianScaleMixtureKernel_zero {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (v : Fin k → ℝ≥0) (x y : ℝ) :
    charFun (gaussianScaleMixtureKernel w v 0) (x - y) =
      (schoenbergGaussianKernel w (fun i ↦ (v i : ℝ)) x y : ℂ) := by
  rw [gaussianScaleMixtureKernel_eq_mixtureKernel, mixtureKernel_apply,
    charFun_mixtureMeasure hw (fun i ↦ gaussianScaleKernel (v i) 0) (x - y),
    schoenbergGaussianKernel_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [charFun_gaussianScaleKernel_zero, Complex.ofReal_mul, Real.norm_eq_abs, sq_abs]

/-- Schoenberg's Fourier-integral representation on $\mathbb{R}$: for nonnegative weights
$w_i \ge 0$, scale parameters $v_i \in \mathbb{R}_{\ge 0}$, and points $x, y \in \mathbb{R}$,
$\int_{\mathbb{R}} e^{i(x - y)z}\,\mathrm{d}G_{w, v}(0)(z) = K_{w, v}(x, y)$. -/
theorem integral_exp_gaussianScaleMixtureKernel_zero {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (v : Fin k → ℝ≥0) (x y : ℝ) :
    ∫ z : ℝ, Complex.exp ((↑((x - y) * z) : ℂ) * Complex.I) ∂(gaussianScaleMixtureKernel w v 0) =
      (schoenbergGaussianKernel w (fun i ↦ (v i : ℝ)) x y : ℂ) := by
  rw [← charFun_gaussianScaleMixtureKernel_zero hw v x y, charFun_apply_real]
  congr with z
  push_cast
  rfl

example : schoenbergGaussianKernel (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) (0 : ℝ) 0 = 1 :=
  schoenbergGaussianKernel_self (by simp) 0

end RealGaussianScaleMixture

end SchoenbergGaussianKernel

section IsotropicContractionFactor

open MeasureTheory

/-- The isotropic stochastic one-step squared-norm contraction factor
$Y(\gamma_1, \gamma_2, s) = (1 - \gamma_1)^2 + \gamma_2^2 s^2 + 2(1 - \gamma_1)\gamma_2 s$. -/
def isotropicContractionFactor (γ₁ γ₂ s : ℝ) : ℝ :=
  (1 - γ₁) ^ 2 + γ₂ ^ 2 * s ^ 2 + 2 * (1 - γ₁) * γ₂ * s

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.isotropicContractionFactor`. -/
@[grind =]
lemma isotropicContractionFactor_apply (γ₁ γ₂ s : ℝ) :
    isotropicContractionFactor γ₁ γ₂ s =
      (1 - γ₁) ^ 2 + γ₂ ^ 2 * s ^ 2 + 2 * (1 - γ₁) * γ₂ * s := by
  rfl

/-- Exact square factorization $Y(\gamma_1, \gamma_2, s) = (1 - \gamma_1 + \gamma_2 s)^2$. -/
theorem isotropicContractionFactor_eq_sq (γ₁ γ₂ s : ℝ) :
    isotropicContractionFactor γ₁ γ₂ s = (1 - γ₁ + γ₂ * s) ^ 2 := by
  rw [isotropicContractionFactor_apply]
  ring

/-- Global nonnegativity of the isotropic contraction factor:
$0 \le Y(\gamma_1, \gamma_2, s)$ for all $\gamma_1, \gamma_2, s \in \mathbb{R}$. -/
theorem isotropicContractionFactor_nonneg (γ₁ γ₂ s : ℝ) :
    0 ≤ isotropicContractionFactor γ₁ γ₂ s := by
  rw [isotropicContractionFactor_eq_sq]
  exact sq_nonneg (1 - γ₁ + γ₂ * s)

/-- At zero radial noise $s = 0$, the isotropic contraction factor reduces to the deterministic
damping factor $(1 - \gamma_1)^2$. -/
@[simp]
theorem isotropicContractionFactor_zero_noise (γ₁ γ₂ : ℝ) :
    isotropicContractionFactor γ₁ γ₂ 0 = (1 - γ₁) ^ 2 := by
  rw [isotropicContractionFactor_eq_sq, mul_zero, add_zero]

/-- At unit radial scale $s = 1$, the isotropic contraction factor equals
$(1 - \gamma_1 + \gamma_2)^2$. -/
@[simp]
theorem isotropicContractionFactor_one_noise (γ₁ γ₂ : ℝ) :
    isotropicContractionFactor γ₁ γ₂ 1 = (1 - γ₁ + γ₂) ^ 2 := by
  rw [isotropicContractionFactor_eq_sq, mul_one]

/-- Continuity of $s \mapsto Y(\gamma_1, \gamma_2, s)$. -/
@[fun_prop]
theorem continuous_isotropicContractionFactor (γ₁ γ₂ : ℝ) :
    Continuous (isotropicContractionFactor γ₁ γ₂) := by
  simp only [funext (isotropicContractionFactor_apply γ₁ γ₂)]
  fun_prop

/-- One-step squared-norm contraction bound on any real seminormed vector space $E$: for
$u, \eta \in E$, dimension parameter $d > 0$, and $1 - \gamma_1 \ge 0$, $\gamma_2 \ge 0$,
$\|(1 - \gamma_1)u + (\gamma_2 \|u\| / \sqrt{d})\,\eta\|^2 \le
Y(\gamma_1, \gamma_2, \|\eta\| / \sqrt{d})\,\|u\|^2$. -/
theorem norm_smul_add_smul_sq_le_isotropicContractionFactor
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u η : E) {d : ℕ} (hd : 0 < d) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ 1 - γ₁) (hγ₂ : 0 ≤ γ₂) :
    ‖(1 - γ₁) • u + (γ₂ * ‖u‖ / Real.sqrt d) • η‖ ^ 2 ≤
      isotropicContractionFactor γ₁ γ₂ (‖η‖ / Real.sqrt d) * ‖u‖ ^ 2 := by
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hc₁ : ‖(1 - γ₁) • u‖ = (1 - γ₁) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ₁]
  have hc₂ : ‖(γ₂ * ‖u‖ / Real.sqrt d) • η‖ = γ₂ * (‖η‖ / Real.sqrt d) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hγ₂ (norm_nonneg u)) hsd_pos.le)]
    ring
  have htri :
      ‖(1 - γ₁) • u + (γ₂ * ‖u‖ / Real.sqrt d) • η‖ ≤
        (1 - γ₁ + γ₂ * (‖η‖ / Real.sqrt d)) * ‖u‖ :=
    calc
      ‖(1 - γ₁) • u + (γ₂ * ‖u‖ / Real.sqrt d) • η‖
        ≤ ‖(1 - γ₁) • u‖ + ‖(γ₂ * ‖u‖ / Real.sqrt d) • η‖ := norm_add_le _ _
      _ = (1 - γ₁ + γ₂ * (‖η‖ / Real.sqrt d)) * ‖u‖ := by
        rw [hc₁, hc₂]
        ring
  calc
    ‖(1 - γ₁) • u + (γ₂ * ‖u‖ / Real.sqrt d) • η‖ ^ 2
      ≤ ((1 - γ₁ + γ₂ * (‖η‖ / Real.sqrt d)) * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = (1 - γ₁ + γ₂ * (‖η‖ / Real.sqrt d)) ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
    _ = isotropicContractionFactor γ₁ γ₂ (‖η‖ / Real.sqrt d) * ‖u‖ ^ 2 := by
        rw [isotropicContractionFactor_eq_sq]

/-- Integrability of $\omega \mapsto Y(\gamma_1, \gamma_2, S(\omega))$ on a finite measure space
whenever $S \in L^2(P)$. -/
@[fun_prop]
theorem integrable_isotropicContractionFactor
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {S : Ω → ℝ} (hS : MemLp S 2 P) (γ₁ γ₂ : ℝ) :
    Integrable (fun ω ↦ isotropicContractionFactor γ₁ γ₂ (S ω)) P := by
  have hS1 : Integrable S P := hS.integrable one_le_two
  have hS_sq : Integrable (fun ω ↦ S ω ^ 2) P := hS.integrable_sq
  simp_rw [isotropicContractionFactor_apply]
  exact ((integrable_const ((1 - γ₁) ^ 2)).add (hS_sq.const_mul (γ₂ ^ 2))).add
    (hS1.const_mul (2 * (1 - γ₁) * γ₂))

/-- Unit-second-moment expectation decomposition on a probability space: if $S \in L^2(P)$
satisfies $\int S^2\,\mathrm{d}P = 1$, then
$\int Y(\gamma_1, \gamma_2, S)\,\mathrm{d}P =
(1 - \gamma_1 + \gamma_2)^2 - 2(1 - \gamma_1)\gamma_2\bigl(1 - \int S\,\mathrm{d}P\bigr)$. -/
theorem integral_isotropicContractionFactor_of_integral_sq_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : MemLp S 2 P) (hS2 : ∫ ω, S ω ^ 2 ∂P = 1) (γ₁ γ₂ : ℝ) :
    ∫ ω, isotropicContractionFactor γ₁ γ₂ (S ω) ∂P =
      (1 - γ₁ + γ₂) ^ 2 - 2 * (1 - γ₁) * γ₂ * (1 - ∫ ω, S ω ∂P) := by
  have hS1 : Integrable S P := hS.integrable one_le_two
  have hS_sq : Integrable (fun ω ↦ S ω ^ 2) P := hS.integrable_sq
  have h1 : Integrable (fun _ : Ω ↦ (1 - γ₁) ^ 2) P := integrable_const _
  have h2 : Integrable (fun ω ↦ γ₂ ^ 2 * S ω ^ 2) P := hS_sq.const_mul (γ₂ ^ 2)
  have h3 : Integrable (fun ω ↦ 2 * (1 - γ₁) * γ₂ * S ω) P :=
    hS1.const_mul (2 * (1 - γ₁) * γ₂)
  have hconst : ∫ _ : Ω, (1 - γ₁) ^ 2 ∂P = (1 - γ₁) ^ 2 := by simp
  calc
    ∫ ω, isotropicContractionFactor γ₁ γ₂ (S ω) ∂P
      = ∫ ω, ((1 - γ₁) ^ 2 + γ₂ ^ 2 * S ω ^ 2 + 2 * (1 - γ₁) * γ₂ * S ω) ∂P := by
        simp_rw [isotropicContractionFactor_apply]
    _ = ∫ ω, ((1 - γ₁) ^ 2 + γ₂ ^ 2 * S ω ^ 2) ∂P +
          ∫ ω, 2 * (1 - γ₁) * γ₂ * S ω ∂P := integral_add (h1.add h2) h3
    _ = (∫ _ : Ω, (1 - γ₁) ^ 2 ∂P + ∫ ω, γ₂ ^ 2 * S ω ^ 2 ∂P) +
          ∫ ω, 2 * (1 - γ₁) * γ₂ * S ω ∂P := by rw [integral_add h1 h2]
    _ = (1 - γ₁) ^ 2 + γ₂ ^ 2 * (∫ ω, S ω ^ 2 ∂P) +
          2 * (1 - γ₁) * γ₂ * ∫ ω, S ω ∂P := by
        rw [hconst, integral_const_mul, integral_const_mul]
    _ = (1 - γ₁ + γ₂) ^ 2 - 2 * (1 - γ₁) * γ₂ * (1 - ∫ ω, S ω ∂P) := by
        rw [hS2]
        ring

example : isotropicContractionFactor (1 / 2) (1 / 4) 1 = (3 / 4 : ℝ) ^ 2 := by
  rw [isotropicContractionFactor_one_noise]
  norm_num

end IsotropicContractionFactor

end PaperLib.ProbabilityTheory
