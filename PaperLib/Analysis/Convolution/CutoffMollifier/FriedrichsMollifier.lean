/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convolution.HolderMollifier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Friedrichs Mollifiers and Smooth Approximation in $L^p(\mathbb{R}^d)$

Standard radial Friedrichs mollifiers $\eta \in C_c^\infty(\mathbb{R}^d)$, their mass-preserving
dilations $\eta_\varepsilon(x) = \varepsilon^{-d}\,\eta(x / \varepsilon)$, and the Friedrichs
mollification operator $J_\varepsilon f = \eta_\varepsilon * f$ for Banach-space-valued functions
on Euclidean space `EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.Convolution.stdRadialMollifier`: standard normalized radial
  smooth bump on $\mathbb{R}^d$, supported on the open unit ball $B(0, 1)$ with unit mass.
* `PaperLib.Analysis.Convolution.rescaledMollifier`: mass-preserving
  $\varepsilon$-dilation $\eta_\varepsilon(x) = \varepsilon^{-d}\eta(\varepsilon^{-1} x)$, bridged
  to `MeasureTheory.rescaledMollifier`.
* `PaperLib.Analysis.Convolution.friedrichsMollify`: Friedrichs mollification
  $J_\varepsilon f = \eta_\varepsilon * f$ for Banach-space-valued functions on $\mathbb{R}^d$.

## Main results

* `PaperLib.Analysis.Convolution.stdRadialMollifier_nonneg`,
  `PaperLib.Analysis.Convolution.stdRadialMollifier_pos_of_norm_lt_one`,
  `PaperLib.Analysis.Convolution.support_stdRadialMollifier`,
  `PaperLib.Analysis.Convolution.contDiff_stdRadialMollifier`,
  `PaperLib.Analysis.Convolution.integral_stdRadialMollifier`,
  `PaperLib.Analysis.Convolution.eLpNorm_stdRadialMollifier_one`: support,
  $C^\infty$ regularity, orthogonal invariance, and unit $L^1$ norm of $\eta$.
* `PaperLib.Analysis.Convolution.support_rescaledMollifier`,
  `PaperLib.Analysis.Convolution.contDiff_rescaledMollifier`,
  `PaperLib.Analysis.Convolution.rescaledMollifier_comp_linearIsometryEquiv`,
  `PaperLib.Analysis.Convolution.integral_rescaledMollifier`,
  `PaperLib.Analysis.Convolution.eLpNorm_rescaledMollifier_one`: exact
  $B(0, \varepsilon)$ support, smoothness, radial symmetry, and unit $L^1$ norm of
  $\eta_\varepsilon$.
* `PaperLib.Analysis.Convolution.contDiff_friedrichsMollify`,
  `PaperLib.Analysis.Convolution.hasFDerivAt_friedrichsMollify`,
  `PaperLib.Analysis.Convolution.iteratedFDeriv_friedrichsMollify_eq`,
  `PaperLib.Analysis.Convolution.fderiv_friedrichsMollify_eq_friedrichsMollify_fderiv`:
  $C^\infty$ smoothing, derivatives under the mollifier, and commutation with $D$ on $C^1$.
* `PaperLib.Analysis.Convolution.support_friedrichsMollify_subset`,
  `PaperLib.Analysis.Convolution.tsupport_friedrichsMollify_subset`,
  `PaperLib.Analysis.Convolution.hasCompactSupport_friedrichsMollify`,
  `PaperLib.Analysis.Convolution.friedrichsMollify_eq_zero_of_eq_zero_on_closedBall`,
  `PaperLib.Analysis.Convolution.friedrichsMollify_eq_of_eq_on_ball`: support
  containment and locality of $J_\varepsilon$.
* `PaperLib.Analysis.Convolution.tendsto_friedrichsMollify_of_continuousAt`,
  `PaperLib.Analysis.Convolution.tendstoUniformlyOn_friedrichsMollify_of_continuous`,
  `PaperLib.Analysis.Convolution.tendstoUniformly_friedrichsMollify_of_uniformContinuous`:
  pointwise, compact-uniform, and global uniform convergence as $\varepsilon \to 0^+$.
* `PaperLib.Analysis.Convolution.eLpNorm_friedrichsMollify_le`,
  `PaperLib.Analysis.Convolution.memLp_friedrichsMollify`,
  `PaperLib.Analysis.Convolution.tendsto_eLpNorm_friedrichsMollify_sub`: Young
  $L^p$ contraction and strong $L^p$ convergence for $1 \le p < \infty$.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 3 and Ch.
  8, ISBN 0-07-100276-6.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Classics in Mathematics, Ch. I, §1.3 and Ch. IV, §4.1,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2025), Textbooks in Mathematics, Section 4.2.1,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.

## Tags

friedrichs mollifier, radial mollifier, convolution, smooth approximation, lp convergence
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Convolution ENNReal Pointwise

namespace PaperLib.Analysis.Convolution

/-! ### Section 1: Standard radial mollifier on $\mathbb{R}^d$ -/

section StdRadialMollifier

private lemma eLpNorm_one_eq_one_of_nonneg {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_int : Integrable φ volume) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_one : ∫ x, φ x = 1) :
    eLpNorm φ 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm hφ_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hφ_int]
  have hnorm : (fun x ↦ ‖φ x‖) = φ := funext fun x ↦ Real.norm_of_nonneg (hφ_nn x)
  rw [hnorm, hφ_one, ENNReal.ofReal_one]

/-- Standard normalized smooth radial mollifier $\eta \in C_c^\infty(\mathbb{R}^d)$ supported in
the unit ball. -/
def stdRadialMollifier (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.normalizedRadialBump x

/-- Definitional formula for `stdRadialMollifier`. -/
theorem stdRadialMollifier_def (d : ℕ) :
    stdRadialMollifier d = fun x ↦ MeasureTheory.normalizedRadialBump x := by rfl

/-- Pointwise evaluation of `stdRadialMollifier`. -/
theorem stdRadialMollifier_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdRadialMollifier d x = MeasureTheory.normalizedRadialBump x := by rfl

/-- Pointwise nonnegativity of `stdRadialMollifier`. -/
theorem stdRadialMollifier_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stdRadialMollifier d x :=
  MeasureTheory.normalizedRadialBump_nonneg x

/-- Strict positivity $\eta(x) > 0$ on the open unit ball $\|x\| < 1$. -/
theorem stdRadialMollifier_pos_of_norm_lt_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ < 1) : 0 < stdRadialMollifier d x := by
  rw [stdRadialMollifier_apply, MeasureTheory.normalizedRadialBump_apply,
    MeasureTheory.radialSmoothBump_apply]
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact mul_pos (inv_pos.mpr MeasureTheory.integral_radialSmoothBump_pos)
    (expNegInvGlue.pos_of_pos hpos)

/-- Vanishing $\eta(x) = 0$ outside the open unit ball ($\|x\| \ge 1$). -/
theorem stdRadialMollifier_eq_zero_of_one_le_norm {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ ‖x‖) : stdRadialMollifier d x = 0 :=
  MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm hx

/-- Exact support identity $\{x \in \mathbb{R}^d : \eta(x) \neq 0\} = B(0, 1)$. -/
theorem support_stdRadialMollifier (d : ℕ) :
    Function.support (stdRadialMollifier d) = Metric.ball 0 1 := by
  ext x
  simp only [Function.mem_support, Metric.mem_ball, dist_zero_right]
  refine ⟨fun hne ↦ ?_, fun hx ↦ (stdRadialMollifier_pos_of_norm_lt_one hx).ne'⟩
  by_contra hge
  push Not at hge
  exact hne (stdRadialMollifier_eq_zero_of_one_le_norm hge)

/-- Topological support containment $\mathrm{supp}(\eta) \subseteq \overline{B(0, 1)}$. -/
theorem tsupport_stdRadialMollifier_subset (d : ℕ) :
    tsupport (stdRadialMollifier d) ⊆ Metric.closedBall 0 1 := by
  rw [tsupport, support_stdRadialMollifier]
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

/-- Compact support of `stdRadialMollifier`. -/
theorem hasCompactSupport_stdRadialMollifier (d : ℕ) :
    HasCompactSupport (stdRadialMollifier d) :=
  MeasureTheory.hasCompactSupport_normalizedRadialBump

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of `stdRadialMollifier`. -/
@[fun_prop]
theorem contDiff_stdRadialMollifier (d : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (stdRadialMollifier d) :=
  MeasureTheory.contDiff_normalizedRadialBump

/-- Evenness $\eta(-x) = \eta(x)$ of `stdRadialMollifier`. -/
theorem stdRadialMollifier_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdRadialMollifier d (-x) = stdRadialMollifier d x :=
  MeasureTheory.normalizedRadialBump_neg x

/-- Orthogonal invariance $\eta(O x) = \eta(x)$ for every linear isometry equivalence $O$. -/
theorem stdRadialMollifier_comp_linearIsometryEquiv (d : ℕ)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    stdRadialMollifier d (O x) = stdRadialMollifier d x :=
  MeasureTheory.normalizedRadialBump_comp_linearIsometryEquiv O x

/-- Lebesgue integrability of `stdRadialMollifier`. -/
@[fun_prop]
theorem integrable_stdRadialMollifier (d : ℕ) :
    Integrable (stdRadialMollifier d) volume :=
  MeasureTheory.integrable_normalizedRadialBump

/-- Unit total mass $\int_{\mathbb{R}^d} \eta(x)\,\mathrm{d}x = 1$. -/
theorem integral_stdRadialMollifier (d : ℕ) :
    ∫ x, stdRadialMollifier d x = 1 :=
  MeasureTheory.integral_normalizedRadialBump

/-- Unit $L^1$ seminorm $\|\eta\|_{L^1(\mathbb{R}^d)} = 1$. -/
theorem eLpNorm_stdRadialMollifier_one (d : ℕ) :
    eLpNorm (stdRadialMollifier d) 1 volume = 1 :=
  eLpNorm_one_eq_one_of_nonneg (integrable_stdRadialMollifier d)
    (stdRadialMollifier_nonneg d) (integral_stdRadialMollifier d)

end StdRadialMollifier

/-! ### Section 2: Mass-preserving rescaled mollifier $\eta_\varepsilon$ -/

section RescaledMollifier

/-- Mass-preserving $\varepsilon$-rescaled radial mollifier
$\eta_\varepsilon(x) = \varepsilon^{-d}\,\eta(\varepsilon^{-1} x)$. -/
def rescaledMollifier (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε ^ (-(d : ℝ)) * stdRadialMollifier d (ε⁻¹ • x)

/-- Definitional formula for `rescaledMollifier`. -/
theorem rescaledMollifier_def (d : ℕ) (ε : ℝ) :
    rescaledMollifier d ε = fun x ↦ ε ^ (-(d : ℝ)) * stdRadialMollifier d (ε⁻¹ • x) := by rfl

/-- Pointwise evaluation of `rescaledMollifier`. -/
theorem rescaledMollifier_apply (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledMollifier d ε x = ε ^ (-(d : ℝ)) * stdRadialMollifier d (ε⁻¹ • x) := by rfl

/-- Bridge identifying `rescaledMollifier` with
`MeasureTheory.rescaledMollifier (stdRadialMollifier d) ε`. -/
theorem rescaledMollifier_eq_measureTheory (d : ℕ) (ε : ℝ) :
    rescaledMollifier d ε = MeasureTheory.rescaledMollifier (stdRadialMollifier d) ε := by
  ext x
  simp [rescaledMollifier_apply, MeasureTheory.rescaledMollifier_apply]

/-- Unit-scale identity $\eta_1 = \eta$. -/
theorem rescaledMollifier_one (d : ℕ) :
    rescaledMollifier d 1 = stdRadialMollifier d := by
  rw [rescaledMollifier_eq_measureTheory, MeasureTheory.rescaledMollifier_one]

/-- Pointwise nonnegativity $\eta_\varepsilon(x) \ge 0$ for $\varepsilon \ge 0$. -/
theorem rescaledMollifier_nonneg (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rescaledMollifier d ε x := by
  rw [rescaledMollifier_eq_measureTheory]
  exact MeasureTheory.rescaledMollifier_nonneg hε (stdRadialMollifier_nonneg d) x

/-- Strict positivity $\eta_\varepsilon(x) > 0$ on the open ball $\|x\| < \varepsilon$. -/
theorem rescaledMollifier_pos_of_norm_lt {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < ε) : 0 < rescaledMollifier d ε x := by
  rw [rescaledMollifier_apply]
  have hnorm : ‖ε⁻¹ • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact (inv_mul_lt_one₀ hε).mpr hx
  exact mul_pos (Real.rpow_pos_of_pos hε _) (stdRadialMollifier_pos_of_norm_lt_one hnorm)

/-- Vanishing $\eta_\varepsilon(x) = 0$ for $\|x\| \ge \varepsilon$ ($\varepsilon > 0$). -/
theorem rescaledMollifier_eq_zero_of_le_norm {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ε ≤ ‖x‖) : rescaledMollifier d ε x = 0 := by
  rw [rescaledMollifier_eq_measureTheory]
  exact MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε
    (fun _ hw ↦ stdRadialMollifier_eq_zero_of_one_le_norm hw) hx

/-- Exact support identity $\{x \in \mathbb{R}^d : \eta_\varepsilon(x) \neq 0\} = B(0, \varepsilon)$
for $\varepsilon > 0$. -/
theorem support_rescaledMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (rescaledMollifier d ε) = Metric.ball 0 ε := by
  ext x
  simp only [Function.mem_support, Metric.mem_ball, dist_zero_right]
  refine ⟨fun hne ↦ ?_, fun hx ↦ (rescaledMollifier_pos_of_norm_lt hε hx).ne'⟩
  by_contra hge
  push Not at hge
  exact hne (rescaledMollifier_eq_zero_of_le_norm hε hge)

/-- Topological support containment
$\mathrm{supp}(\eta_\varepsilon) \subseteq \overline{B(0, \varepsilon)}$ for $\varepsilon > 0$. -/
theorem tsupport_rescaledMollifier_subset (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (rescaledMollifier d ε) ⊆ Metric.closedBall 0 ε := by
  rw [tsupport, support_rescaledMollifier d hε]
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

/-- Compact support of `rescaledMollifier` for $\varepsilon > 0$. -/
theorem hasCompactSupport_rescaledMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rescaledMollifier d ε) := by
  rw [rescaledMollifier_eq_measureTheory]
  exact MeasureTheory.hasCompactSupport_rescaledMollifier hε
    (fun _ hw ↦ stdRadialMollifier_eq_zero_of_one_le_norm hw)

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of `rescaledMollifier`. -/
@[fun_prop]
theorem contDiff_rescaledMollifier (d : ℕ) (ε : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (rescaledMollifier d ε) := by
  rw [rescaledMollifier_eq_measureTheory]
  exact MeasureTheory.contDiff_rescaledMollifier ε (contDiff_stdRadialMollifier d)

/-- Evenness $\eta_\varepsilon(-x) = \eta_\varepsilon(x)$ of `rescaledMollifier`. -/
theorem rescaledMollifier_neg (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledMollifier d ε (-x) = rescaledMollifier d ε x := by
  simp only [rescaledMollifier_apply, smul_neg, stdRadialMollifier_neg]

/-- Orthogonal invariance $\eta_\varepsilon(O x) = \eta_\varepsilon(x)$ for every linear isometry
equivalence $O$. -/
theorem rescaledMollifier_comp_linearIsometryEquiv (d : ℕ) (ε : ℝ)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledMollifier d ε (O x) = rescaledMollifier d ε x := by
  rw [rescaledMollifier_eq_measureTheory]
  exact MeasureTheory.rescaledMollifier_comp_linearIsometryEquiv ε O
    (stdRadialMollifier_comp_linearIsometryEquiv d O) x

/-- Lebesgue integrability of `rescaledMollifier` for $\varepsilon > 0$. -/
@[fun_prop]
theorem integrable_rescaledMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (rescaledMollifier d ε) volume := by
  rw [rescaledMollifier_eq_measureTheory]
  exact MeasureTheory.integrable_rescaledMollifier hε (integrable_stdRadialMollifier d)

/-- Unit total mass $\int_{\mathbb{R}^d} \eta_\varepsilon(x)\,\mathrm{d}x = 1$ for
$\varepsilon > 0$. -/
theorem integral_rescaledMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, rescaledMollifier d ε x = 1 := by
  rw [rescaledMollifier_eq_measureTheory, MeasureTheory.integral_rescaledMollifier hε,
    integral_stdRadialMollifier]

/-- Unit $L^1$ seminorm $\|\eta_\varepsilon\|_{L^1(\mathbb{R}^d)} = 1$ for $\varepsilon > 0$. -/
theorem eLpNorm_rescaledMollifier_one (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (rescaledMollifier d ε) 1 volume = 1 :=
  eLpNorm_one_eq_one_of_nonneg (integrable_rescaledMollifier d hε)
    (rescaledMollifier_nonneg d hε.le) (integral_rescaledMollifier d hε)

end RescaledMollifier

/-! ### Section 3: Friedrichs mollification operator $J_\varepsilon$ -/

section FriedrichsMollifyBasic

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Friedrichs mollification $J_\varepsilon f = \eta_\varepsilon * f$ of a Banach-space-valued
function on $\mathbb{R}^d$. -/
def friedrichsMollify (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  (rescaledMollifier d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x

/-- Definitional formula for `friedrichsMollify`. -/
theorem friedrichsMollify_def (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) :
    friedrichsMollify ε f =
      rescaledMollifier d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by rfl

/-- Integral formula
$J_\varepsilon f(x) = \int_{\mathbb{R}^d} \eta_\varepsilon(y)\,f(x - y)\,\mathrm{d}y$. -/
theorem friedrichsMollify_apply (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    friedrichsMollify ε f x = ∫ y, rescaledMollifier d ε y • f (x - y) := by rfl

/-- Swapped integral formula
$J_\varepsilon f(x) = \int_{\mathbb{R}^d} \eta_\varepsilon(x - y)\,f(y)\,\mathrm{d}y$. -/
theorem friedrichsMollify_apply_swap (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    friedrichsMollify ε f x = ∫ y, rescaledMollifier d ε (x - y) • f y := by
  rw [friedrichsMollify_def, convolution_lsmul_swap]

/-- Preservation of constant functions $J_\varepsilon(c)(x) = c$ for $\varepsilon > 0$. -/
theorem friedrichsMollify_const [CompleteSpace F] {ε : ℝ} (hε : 0 < ε) (c : F)
    (x : EuclideanSpace ℝ (Fin d)) :
    friedrichsMollify ε (fun _ ↦ c) x = c := by
  rw [friedrichsMollify_apply, integral_smul_const, integral_rescaledMollifier d hε, one_smul]

private lemma integrable_mollify_integrand {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ rescaledMollifier d ε y • f (x - y)) volume :=
  ((hasCompactSupport_rescaledMollifier d hε).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_rescaledMollifier d ε (n := 0)).continuous hf x).integrable

/-- Additivity $J_\varepsilon(f + g) = J_\varepsilon f + J_\varepsilon g$ on locally integrable
functions for $\varepsilon > 0$. -/
theorem friedrichsMollify_add {ε : ℝ} (hε : 0 < ε) {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    friedrichsMollify ε (f + g) x = friedrichsMollify ε f x + friedrichsMollify ε g x := by
  simp only [friedrichsMollify_apply, Pi.add_apply, smul_add]
  exact integral_add (integrable_mollify_integrand hε hf x) (integrable_mollify_integrand hε hg x)

/-- Subtraction linearity $J_\varepsilon(f - g) = J_\varepsilon f - J_\varepsilon g$ on locally
integrable functions for $\varepsilon > 0$. -/
theorem friedrichsMollify_sub {ε : ℝ} (hε : 0 < ε) {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    friedrichsMollify ε (f - g) x = friedrichsMollify ε f x - friedrichsMollify ε g x := by
  simp only [friedrichsMollify_apply, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_mollify_integrand hε hf x) (integrable_mollify_integrand hε hg x)

/-- Scalar homogeneity $J_\varepsilon(c \cdot f) = c \cdot J_\varepsilon f$. -/
theorem friedrichsMollify_smul (ε c : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    friedrichsMollify ε (c • f) x = c • friedrichsMollify ε f x := by
  simp only [friedrichsMollify_apply, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Preservation of nonnegativity $J_\varepsilon f \ge 0$ for scalar functions $f \ge 0$ and
$\varepsilon \ge 0$. -/
theorem friedrichsMollify_nonneg {ε : ℝ} (hε : 0 ≤ ε) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ friedrichsMollify ε f x := by
  rw [friedrichsMollify_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (rescaledMollifier_nonneg d hε y) (hf (x - y))

end FriedrichsMollifyBasic

/-! ### Section 4: Smoothness and differentiation under mollification -/

section SmoothnessAndDerivatives

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of $J_\varepsilon f$ for locally integrable $f$
and $\varepsilon > 0$. -/
@[fun_prop]
theorem contDiff_friedrichsMollify {n : ℕ∞} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ n (friedrichsMollify ε f) := by
  rw [friedrichsMollify_def]
  exact (hasCompactSupport_rescaledMollifier d hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_rescaledMollifier d ε) hf

/-- Infinite smoothness $J_\varepsilon f \in C^\infty(\mathbb{R}^d, F)$ for locally integrable
$f$ and $\varepsilon > 0$. -/
theorem contDiff_top_friedrichsMollify {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (friedrichsMollify ε f) :=
  contDiff_friedrichsMollify (n := (⊤ : ℕ∞)) hε hf

/-- Fréchet differentiability of $J_\varepsilon f$ with derivative given by convolving
$D \eta_\varepsilon$ against $f$. -/
theorem hasFDerivAt_friedrichsMollify {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (friedrichsMollify ε f)
      ((fderiv ℝ (rescaledMollifier d ε) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin d)), volume] f) x) x := by
  rw [friedrichsMollify_def]
  exact (hasCompactSupport_rescaledMollifier d hε).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_rescaledMollifier d ε) hf x

/-- Directional Fréchet derivative formula
$D(J_\varepsilon f)(x)(v) = \int_{\mathbb{R}^d} (D \eta_\varepsilon(y)(v)) \cdot
f(x - y)\,\mathrm{d}y$. -/
theorem fderiv_friedrichsMollify_apply {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (friedrichsMollify ε f) x v =
      ∫ y, (fderiv ℝ (rescaledMollifier d ε) y v) • f (x - y) := by
  have hflip : friedrichsMollify ε f =
      f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] rescaledMollifier d ε := by
    rw [friedrichsMollify_def, ← convolution_flip]
  rw [hflip, (hasCompactSupport_rescaledMollifier d hε).fderiv_convolution_right_apply
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hf (contDiff_rescaledMollifier d ε) x v]
  rw [← convolution_flip]
  rfl

/-- Higher-order Fréchet derivative identity transferring $D^n$ onto the smooth kernel
$\eta_\varepsilon$ for locally integrable $f$. -/
theorem iteratedFDeriv_friedrichsMollify_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume) :
    iteratedFDeriv ℝ n (friedrichsMollify ε f) =
      f ⋆[(ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ F).comp
        (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      iteratedFDeriv ℝ n (rescaledMollifier d ε) := by
  have hflip : friedrichsMollify ε f =
      f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] rescaledMollifier d ε := by
    rw [friedrichsMollify_def, ← convolution_flip]
  rw [hflip]
  exact (hasCompactSupport_rescaledMollifier d hε).iteratedFDeriv_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hf (contDiff_rescaledMollifier d ε (n := n)) le_rfl

/-- Commutation of Friedrichs mollification with the Fréchet derivative on $C^1$ functions:
$D(J_\varepsilon f) = J_\varepsilon(Df)$. -/
theorem fderiv_friedrichsMollify_eq_friedrichsMollify_fderiv {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (friedrichsMollify ε f) = friedrichsMollify ε (fderiv ℝ f) := by
  ext x₀
  -- Step 1: Bound `Df` on `closedBall x₀ (1 + ε)` and dominate the integrand's derivative.
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (1 + ε)).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun y ↦ rescaledMollifier d ε y • f (x - y)) volume :=
    Eventually.of_forall fun x ↦
      (((contDiff_rescaledMollifier d ε (n := 0)).continuous).smul
        (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (fun y ↦ rescaledMollifier d ε y • f (x₀ - y)) volume :=
    integrable_mollify_integrand hε hf.continuous.locallyIntegrable x₀
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ rescaledMollifier d ε y • fderiv ℝ f (x₀ - y)) volume :=
    (((contDiff_rescaledMollifier d ε (n := 0)).continuous).smul
      (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound_int : Integrable (fun y ↦ M * rescaledMollifier d ε y) volume :=
    (integrable_rescaledMollifier d hε).const_mul M
  have hbound : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1,
      ‖rescaledMollifier d ε y • fderiv ℝ f (x - y)‖ ≤ M * rescaledMollifier d ε y := by
    refine Eventually.of_forall fun y x hx ↦ ?_
    by_cases hy : ε ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le_norm hε hy, zero_smul, norm_zero, mul_zero]
    · push Not at hy
      have hxy : x - y ∈ Metric.closedBall x₀ (1 + ε) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hx1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        calc ‖x - y - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 1 + ε := by linarith
      rw [norm_smul, Real.norm_of_nonneg (rescaledMollifier_nonneg d hε.le y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (x - y) hxy) (rescaledMollifier_nonneg d hε.le y)
  -- Step 2: Differentiate under the Bochner integral and identify with `J_ε(Df)`.
  have hdiff : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun x ↦ rescaledMollifier d ε y • f (x - y))
        (rescaledMollifier d ε y • fderiv ℝ f (x - y)) x := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    have hf_sub_deriv : HasFDerivAt (fun z ↦ f (z - y)) (fderiv ℝ f (x - y)) x := by
      simpa [Function.comp_def] using
        ((hf.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const y)
    exact hf_sub_deriv.const_smul (rescaledMollifier d ε y)
  have hderiv : HasFDerivAt (fun x ↦ ∫ y, rescaledMollifier d ε y • f (x - y))
      (∫ y, rescaledMollifier d ε y • fderiv ℝ f (x₀ - y)) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have heq : friedrichsMollify ε f = fun x ↦ ∫ y, rescaledMollifier d ε y • f (x - y) :=
    funext fun x ↦ friedrichsMollify_apply ε f x
  rw [heq, hderiv.fderiv, friedrichsMollify_apply]

end SmoothnessAndDerivatives

/-! ### Section 5: Support containment and locality -/

section SupportAndLocality

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Open support growth bound
$\{x : J_\varepsilon f(x) \neq 0\} \subseteq B(0, \varepsilon) + \{y : f(y) \neq 0\}$. -/
theorem support_friedrichsMollify_subset {ε : ℝ} (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    Function.support (friedrichsMollify ε f) ⊆ Metric.ball 0 ε + Function.support f := by
  rw [friedrichsMollify_def, ← support_rescaledMollifier d hε]
  exact support_convolution_subset _

/-- Topological support growth bound
$\mathrm{supp}(J_\varepsilon f) \subseteq \overline{B(0, \varepsilon)} + \mathrm{supp}(f)$. -/
theorem tsupport_friedrichsMollify_subset {ε : ℝ} (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    tsupport (friedrichsMollify ε f) ⊆ Metric.closedBall 0 ε + tsupport f := by
  refine closure_minimal ?_
    (isClosed_closure.add_left_of_isCompact (isCompact_closedBall 0 ε))
  exact (support_friedrichsMollify_subset hε f).trans
    (Set.add_subset_add Metric.ball_subset_closedBall subset_closure)

/-- Compact support preservation: if $f$ has compact support, then so does $J_\varepsilon f$. -/
theorem hasCompactSupport_friedrichsMollify {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : HasCompactSupport f) :
    HasCompactSupport (friedrichsMollify ε f) :=
  HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall 0 ε).add hf.isCompact)
    (subset_closure.trans (tsupport_friedrichsMollify_subset hε f))

/-- Local vanishing: if $f = 0$ on $\overline{B(x, \varepsilon)}$, then
$J_\varepsilon f(x) = 0$. -/
theorem friedrichsMollify_eq_zero_of_eq_zero_on_closedBall {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ y ∈ Metric.closedBall x ε, f y = 0) :
    friedrichsMollify ε f x = 0 := by
  rw [friedrichsMollify_apply]
  have hzero : ∀ y, rescaledMollifier d ε y • f (x - y) = 0 := fun y ↦ by
    by_cases hy : ε ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le_norm hε hy, zero_smul]
    · push Not at hy
      have hmem : x - y ∈ Metric.closedBall x ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy.le
      rw [hf (x - y) hmem, smul_zero]
  simp_rw [hzero]
  simp

/-- Local constancy: if $f = c$ on $B(x, \varepsilon)$, then $J_\varepsilon f(x) = c$. -/
theorem friedrichsMollify_eq_of_eq_on_ball [CompleteSpace F] {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)} {c : F}
    (hf : ∀ y ∈ Metric.ball x ε, f y = c) :
    friedrichsMollify ε f x = c := by
  rw [friedrichsMollify_def, convolution_eq_right' (ContinuousLinearMap.lsmul ℝ ℝ)
    (support_rescaledMollifier d hε).subset
    (fun y hy ↦ (hf y hy).trans (hf x (Metric.mem_ball_self hε)).symm),
    hf x (Metric.mem_ball_self hε)]
  simp only [ContinuousLinearMap.lsmul_apply, integral_smul_const,
    integral_rescaledMollifier d hε, one_smul]

end SupportAndLocality

/-! ### Section 6: Pointwise and uniform convergence as $\varepsilon \to 0^+$ -/

section UniformConvergence

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma norm_friedrichsMollify_sub_le {ε C : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume)
    {x : EuclideanSpace ℝ (Fin d)} (hbound : ∀ y ∈ Metric.ball x ε, ‖f y - f x‖ ≤ C) :
    ‖friedrichsMollify ε f x - f x‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg (f x - f x)).trans (hbound x (Metric.mem_ball_self hε))
  rw [← dist_eq_norm, friedrichsMollify_def]
  exact dist_convolution_le hC (support_rescaledMollifier d hε).subset
    (rescaledMollifier_nonneg d hε.le) (integral_rescaledMollifier d hε)
    hf.aestronglyMeasurable fun y hy ↦ by simpa only [dist_eq_norm] using hbound y hy

/-- Pointwise convergence $J_\varepsilon f(x) \to f(x)$ as $\varepsilon \to 0^+$ at every point of
continuity of a locally integrable function $f$. -/
theorem tendsto_friedrichsMollify_of_continuousAt {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : LocallyIntegrable f volume) {x : EuclideanSpace ℝ (Fin d)} (hfc : ContinuousAt f x) :
    Tendsto (fun ε ↦ friedrichsMollify ε f x) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.mp hfc (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt⟩
  rw [dist_eq_norm]
  refine (norm_friedrichsMollify_sub_le hε_pos hf fun y hy ↦ ?_).trans_lt (half_lt_self hδ)
  have hyr : dist y x < r := (Metric.mem_ball.mp hy).trans hε_lt
  exact (dist_eq_norm (f y) (f x) ▸ hfr hyr).le

/-- Uniform convergence $J_\varepsilon f \to f$ on compact sets $K \subseteq \mathbb{R}^d$ as
$\varepsilon \to 0^+$ for every continuous function $f$. -/
theorem tendstoUniformlyOn_friedrichsMollify_of_continuous {f : EuclideanSpace ℝ (Fin d) → F}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hf : Continuous f) :
    TendstoUniformlyOn (fun ε ↦ friedrichsMollify ε f) f (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1 + K
  have hK₁ : IsCompact K₁ := (isCompact_closedBall 0 1).add hK
  have huc : UniformContinuousOn f K₁ := hK₁.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨r, hr, hfr⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hr)] with ε ⟨hε_pos, hε_lt⟩ x hx
  have hx1 : x ∈ K₁ := ⟨0, Metric.mem_closedBall_self zero_le_one, x, hx, zero_add x⟩
  rw [dist_comm, dist_eq_norm]
  refine (norm_friedrichsMollify_sub_le hε_pos hf.locallyIntegrable fun y hy ↦ ?_).trans_lt
    (half_lt_self hδ)
  have hyx : dist y x < ε := Metric.mem_ball.mp hy
  have hy1 : y ∈ K₁ := by
    refine ⟨y - x, ?_, x, hx, sub_add_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((dist_eq_norm y x ▸ hyx).trans (hε_lt.trans_le (min_le_left _ _))).le
  have hyr : dist y x < r := hyx.trans (hε_lt.trans_le (min_le_right _ _))
  exact (dist_eq_norm (f y) (f x) ▸ hfr y hy1 x hx1 hyr).le

/-- Global uniform convergence $J_\varepsilon f \to f$ on $\mathbb{R}^d$ as $\varepsilon \to 0^+$
for every uniformly continuous function $f$. -/
theorem tendstoUniformly_friedrichsMollify_of_uniformContinuous {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : UniformContinuous f) :
    TendstoUniformly (fun ε ↦ friedrichsMollify ε f) f (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨r, hr, hfr⟩ := Metric.uniformContinuous_iff.mp hf (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt⟩ x
  rw [dist_comm, dist_eq_norm]
  refine (norm_friedrichsMollify_sub_le hε_pos hf.continuous.locallyIntegrable
    fun y hy ↦ ?_).trans_lt (half_lt_self hδ)
  have hyr : dist y x < r := (Metric.mem_ball.mp hy).trans hε_lt
  exact (dist_eq_norm (f y) (f x) ▸ hfr hyr).le

end UniformConvergence

/-! ### Section 7: $L^p$ contraction and strong $L^p$ convergence -/

section LpConvergence

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma opENorm_lsmul_le_one :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le).trans_eq ENNReal.ofReal_one

/-- Young $L^p$ contraction $\|J_\varepsilon f\|_{L^p} \le \|f\|_{L^p}$ for all
$1 \le p \le \infty$ and $\varepsilon > 0$. -/
theorem eLpNorm_friedrichsMollify_le {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (friedrichsMollify ε f) p volume ≤ eLpNorm f p volume := by
  rw [friedrichsMollify_def]
  calc eLpNorm (rescaledMollifier d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (rescaledMollifier d ε) 1 volume * eLpNorm f p volume :=
        MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
          (integrable_rescaledMollifier d hε).aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by
        rw [eLpNorm_rescaledMollifier_one d hε]
        gcongr
        exact opENorm_lsmul_le_one
    _ = eLpNorm f p volume := by simp

/-- Membership $J_\varepsilon f \in L^p(\mathbb{R}^d, F)$ for $f \in L^p(\mathbb{R}^d, F)$,
$1 \le p \le \infty$, and $\varepsilon > 0$. -/
theorem memLp_friedrichsMollify {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    MemLp (friedrichsMollify ε f) p volume :=
  (eLpNorm_friedrichsMollify_le hp hε hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top

private lemma eventually_eLpNorm_friedrichsMollify_sub_le_of_hasCompactSupport [CompleteSpace F]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {η : ℝ≥0∞} (hη_ne_zero : η ≠ 0) (hη_ne_top : η ≠ ∞)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg_cs : HasCompactSupport g) (hg_cont : Continuous g)
    (hg_mem : MemLp g p volume) :
    ∀ᶠ ε in 𝓝[>] 0, eLpNorm (friedrichsMollify ε g - g) p volume ≤ η := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1 + tsupport g
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hg_cs.isCompact
  have hvol_fin : volume K ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hK.measure_lt_top.ne
  have hM_pos : 0 < (volume K ^ p.toReal⁻¹ + 1).toReal :=
    ENNReal.toReal_pos (by simp) (ENNReal.add_ne_top.mpr ⟨hvol_fin, ENNReal.one_ne_top⟩)
  let c : ℝ := η.toReal / (volume K ^ p.toReal⁻¹ + 1).toReal
  have hc_pos : 0 < c := div_pos (ENNReal.toReal_pos hη_ne_zero hη_ne_top) hM_pos
  have hc_bound : volume K ^ p.toReal⁻¹ * ENNReal.ofReal c ≤ η := by
    have hc_le : ENNReal.ofReal c * (volume K ^ p.toReal⁻¹ + 1) = η := by
      rw [ENNReal.ofReal_div_of_pos hM_pos, ENNReal.ofReal_toReal hη_ne_top,
        ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hvol_fin, ENNReal.one_ne_top⟩)]
      exact ENNReal.div_mul_cancel (by simp)
        (ENNReal.add_ne_top.mpr ⟨hvol_fin, ENNReal.one_ne_top⟩)
    calc volume K ^ p.toReal⁻¹ * ENNReal.ofReal c
        = ENNReal.ofReal c * volume K ^ p.toReal⁻¹ := mul_comm _ _
      _ ≤ ENNReal.ofReal c * (volume K ^ p.toReal⁻¹ + 1) := by
          gcongr; exact le_self_add
      _ = η := hc_le
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_friedrichsMollify_of_continuous hK hg_cont) c hc_pos
  filter_upwards [hunif, Ioo_mem_nhdsGT zero_lt_one] with ε hε_unif ⟨hε_pos, hε_lt1⟩
  have hsupp_g : Function.support (friedrichsMollify ε g - g) ⊆ K := by
    intro x hx
    rw [Function.mem_support, Pi.sub_apply] at hx
    by_cases hxg : g x = 0
    · have hxJ : x ∈ Function.support (friedrichsMollify ε g) := by
        rw [Function.mem_support]; intro h0; exact hx (by rw [h0, hxg, sub_self])
      exact (support_friedrichsMollify_subset hε_pos g hxJ) |> fun ⟨y, hy, z, hz, hyz⟩ ↦
        ⟨y, Metric.ball_subset_closedBall (Metric.ball_subset_ball hε_lt1.le hy),
          z, subset_closure hz, hyz⟩
    · exact ⟨0, Metric.mem_closedBall_self zero_le_one, x, subset_closure hxg, zero_add x⟩
  have h_ae_c : ∀ᵐ x ∂volume, ‖(friedrichsMollify ε g - g) x‖ ≤ c := by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hxK : x ∈ K
    · rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
      exact (hε_unif x hxK).le
    · have h0 : (friedrichsMollify ε g - g) x = 0 := by
        by_contra hne
        exact hxK (hsupp_g (Function.mem_support.mpr hne))
      rw [h0, norm_zero]
      exact hc_pos.le
  exact (eLpNorm_le_of_ae_bound_of_support_subset
    ((memLp_friedrichsMollify hp1 hε_pos hg_mem).aestronglyMeasurable.sub
      hg_mem.aestronglyMeasurable) hsupp_g h_ae_c).trans hc_bound

/-- Strong $L^p$ convergence $\|J_\varepsilon f - f\|_{L^p} \to 0$ as $\varepsilon \to 0^+$ for
every $f \in L^p(\mathbb{R}^d, F)$ with $1 \le p < \infty$. -/
theorem tendsto_eLpNorm_friedrichsMollify_sub [CompleteSpace F] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_top : p ≠ ∞) {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    Tendsto (fun ε ↦ eLpNorm (friedrichsMollify ε f - f) p volume) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  -- Step 1: Choose `η ≤ δ / 3` and approximate `f` in `L^p` by a compactly supported `g ∈ C_c`.
  let η : ℝ≥0∞ := min (δ / 3) 1
  have hη_pos : 0 < η := lt_min (ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top) zero_lt_one
  have hη_ne_zero : η ≠ 0 := hη_pos.ne'
  have hη_ne_top : η ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h3η : η + η + η ≤ δ := by
    have hle : η ≤ δ / 3 := min_le_left _ _
    calc η + η + η ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hle hle) hle
      _ = 3 * (δ / 3) := by ring
      _ ≤ δ := ENNReal.mul_div_le
  obtain ⟨g, hg_cs, hfg, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hη_ne_zero
  -- Step 2: Obtain `‖J_ε g - g‖_{L^p} ≤ η` for small `ε > 0`.
  have hg_ev := eventually_eLpNorm_friedrichsMollify_sub_le_of_hasCompactSupport
    hp1 hη_ne_zero hη_ne_top hg_cs hg_cont hg_mem
  -- Step 3: Combine via Minkowski's inequality and the Young `L^p` contraction.
  filter_upwards [hg_ev, self_mem_nhdsWithin] with ε h_mid hε_pos
  have hdecomp : friedrichsMollify ε f - f =
      friedrichsMollify ε (f - g) + (friedrichsMollify ε g - g) + (g - f) := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply,
      friedrichsMollify_sub hε_pos (hf.locallyIntegrable hp1) (hg_mem.locallyIntegrable hp1) x]
    abel
  calc eLpNorm (friedrichsMollify ε f - f) p volume
      = eLpNorm (friedrichsMollify ε (f - g) + (friedrichsMollify ε g - g) + (g - f)) p volume := by
        rw [hdecomp]
    _ ≤ eLpNorm (friedrichsMollify ε (f - g) + (friedrichsMollify ε g - g)) p volume +
          eLpNorm (g - f) p volume :=
        eLpNorm_add_le hp1
    _ ≤ eLpNorm (friedrichsMollify ε (f - g)) p volume +
          eLpNorm (friedrichsMollify ε g - g) p volume + eLpNorm (g - f) p volume := by
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ eLpNorm (f - g) p volume + η + eLpNorm (f - g) p volume := by
        rw [eLpNorm_sub_comm g f p volume]
        exact add_le_add (add_le_add
          (eLpNorm_friedrichsMollify_le hp1 hε_pos (hf.sub hg_mem).aestronglyMeasurable) h_mid)
          le_rfl
    _ ≤ η + η + η := add_le_add (add_le_add hfg le_rfl) hfg
    _ ≤ δ := h3η

end LpConvergence

/-! ### Section 8: Concrete properties on $\mathbb{R}^1$ -/

section ConcreteExamples

/-- Concrete evaluation: the one-dimensional standard radial mollifier is strictly positive at
$0$. -/
theorem stdRadialMollifier_one_zero_pos :
    0 < stdRadialMollifier 1 (0 : EuclideanSpace ℝ (Fin 1)) :=
  stdRadialMollifier_pos_of_norm_lt_one (by simp)

/-- Concrete evaluation: the one-dimensional standard radial mollifier integrates to $1$. -/
theorem integral_stdRadialMollifier_one :
    ∫ x : EuclideanSpace ℝ (Fin 1), stdRadialMollifier 1 x = 1 :=
  integral_stdRadialMollifier 1

/-- Concrete evaluation: mollifying a constant profile on $\mathbb{R}^1$ reproduces the
constant. -/
theorem friedrichsMollify_const_one_dim (c : ℝ) :
    friedrichsMollify (d := 1) 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) 0 = c :=
  friedrichsMollify_const zero_lt_one c 0

/-- Concrete evaluation: mollifying the standard one-dimensional bump stays in
$L^2(\mathbb{R}^1)$. -/
theorem memLp_friedrichsMollify_stdRadialMollifier_one_dim :
    MemLp (friedrichsMollify (d := 1) 1 (stdRadialMollifier 1)) 2 volume := by
  have hmem : MemLp (stdRadialMollifier 1) 2 volume :=
    (contDiff_stdRadialMollifier 1 (n := 0)).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_stdRadialMollifier 1)
  exact memLp_friedrichsMollify (by norm_num) zero_lt_one hmem

end ConcreteExamples

end PaperLib.Analysis.Convolution
