/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.MarkovProcess.MarkovL1Semigroup

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Divergence-Form Advection–Diffusion Stationary Densities and Scale Bounds

This module develops the one-dimensional stationary calculus for divergence-form (Fickian)
advection–diffusion operators $\mathcal{L}u = \partial_x(D(x)\partial_x u - v(x)u)$ on bounded
intervals $[a, b]$ and on the whole real line $\mathbb{R}$. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fickian flux and unnormalized stationary weight**:
   `ProbabilityTheory.fickianFlux`, `ProbabilityTheory.fickianFluxWithin`,
   `ProbabilityTheory.divergenceFormAdvDiff`, and `ProbabilityTheory.fickianStationaryWeight`,
   with positivity, differentiability on $\mathbb{R}$ and on compact intervals $[a, b]$ (including
   endpoints), zero-flux stationarity, and $C^2$ regularity.
2. **Normalized stationary density on compact intervals $[a, b]$**:
   `ProbabilityTheory.intervalStationaryPartition`, `ProbabilityTheory.intervalStationaryDensity`,
   and `ProbabilityTheory.intervalStationaryLp`, establishing strict positivity, unit normalization
   on $[a, b]$ and $(a, b)$, zero Fickian flux up to the boundary, $C^2([a, b])$ smoothness,
   Gibbs–Boltzmann reduction when $v = -P'$ (both for variable and constant diffusivity), and the
   one-dimensional Sturm–Liouville Poincaré inequality lower bound on $[a, b]$.
3. **Normalized stationary density on $\mathbb{R}$ and Feller scale divergence**:
   `ProbabilityTheory.lineStationaryPartition`, `ProbabilityTheory.lineStationaryDensity`,
   `ProbabilityTheory.lineStationaryLp`, and `ProbabilityTheory.HasInfiniteFickianScaleAtInfty`,
   proving normalization, zero flux, whole-line Gibbs–Boltzmann reduction, Ornstein–Uhlenbeck
   Gaussian specialization, and Feller's non-explosion criterion under bounded diffusivity.

## Main definitions

* `ProbabilityTheory.fickianFlux`, `ProbabilityTheory.fickianFluxWithin`: pointwise and
  set-restricted Fickian negative probability flux $D(x) u'(x) - v(x) u(x)$.
* `ProbabilityTheory.divergenceFormAdvDiff`: divergence-form advection–diffusion operator
  $\mathcal{L}u(x) = \partial_x(D(x) u'(x) - v(x) u(x))$.
* `ProbabilityTheory.fickianStationaryWeight`: unnormalized stationary weight
  $\exp(\int_{x_0}^x (v(y) / D(y))\,\mathrm{d}y)$ anchored at $x_0$.
* `ProbabilityTheory.intervalStationaryPartition`, `ProbabilityTheory.intervalStationaryDensity`,
  `ProbabilityTheory.intervalStationaryLp`: partition function, normalized density, and canonical
  $L^1((a, b))$ representative on a compact interval $[a, b]$.
* `ProbabilityTheory.lineStationaryPartition`, `ProbabilityTheory.lineStationaryDensity`,
  `ProbabilityTheory.lineStationaryLp`: partition function, normalized density, and canonical
  $L^1(\mathbb{R})$ representative on $\mathbb{R}$.
* `ProbabilityTheory.HasInfiniteFickianScaleAtInfty`: Feller's infinite-scale / non-explosion
  condition $\int_0^\infty (D\psi)^{-1} = \infty$ and $\int_{-\infty}^0 (D\psi)^{-1} = \infty$.

## Main results

* `ProbabilityTheory.hasDerivAt_fickianStationaryWeight`,
  `ProbabilityTheory.contDiff_one_fickianStationaryWeight`,
  `ProbabilityTheory.fickianFlux_fickianStationaryWeight`,
  `ProbabilityTheory.divergenceFormAdvDiff_fickianStationaryWeight`: whole-line calculus and
  zero-flux stationarity of the unnormalized weight.
* `ProbabilityTheory.contDiffOn_two_intervalStationaryDensity`,
  `ProbabilityTheory.fickianFluxWithin_intervalStationaryDensity`,
  `ProbabilityTheory.isLpProbDensity_intervalStationaryLp`,
  `ProbabilityTheory.intervalStationaryDensity_const_diff_eq_boltzmann`: compact-interval
  regularity, no-flux stationarity, $L^1$ probability law, and Boltzmann reduction.
* `ProbabilityTheory.interval_weighted_poincare_le`: Sturm–Liouville weighted Poincaré lower bound
  on $[a, b]$.
* `ProbabilityTheory.isLpProbDensity_lineStationaryLp`,
  `ProbabilityTheory.lineStationaryDensity_const_diff_eq_boltzmann`,
  `ProbabilityTheory.lineStationaryDensity_ornsteinUhlenbeck`: whole-line probability density,
  Boltzmann formula, and Ornstein–Uhlenbeck Gaussian law.
* `ProbabilityTheory.hasInfiniteFickianScaleAtInfty_of_bddAbove`: Feller's non-explosion
  criterion under bounded diffusivity.

## References

* C. W. Gardiner, *Handbook of Stochastic Methods*, Springer, 1983,
  doi:10.1007/978-3-662-02377-8.
* W. Feller, *Diffusion Processes in One Dimension*, Trans. Amer. Math. Soc. **77** (1954), 1–31,
  doi:10.1090/s0002-9947-1954-0063607-6.
* G. A. Pavliotis, *Stochastic Processes and Applications*, Springer, 2014,
  doi:10.1007/978-1-4939-1323-7.
* V. Bogachev, N. Krylov, M. Röckner, and S. Shaposhnikov, *Fokker–Planck–Kolmogorov Equations*,
  AMS Math. Surveys Monogr. **207**, 2015, doi:10.1090/surv/207.

## Tags

diffusion, Fokker–Planck, Fickian flux, stationary density, Poincaré inequality, Feller scale
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Fickian flux and unnormalized stationary weight -/

section FickianFluxAndWeight

/-- Pointwise Fickian negative probability flux $D(x) u'(x) - v(x) u(x)$ on $\mathbb{R}$. -/
@[expose] def fickianFlux (D v u : ℝ → ℝ) (x : ℝ) : ℝ :=
  D x * deriv u x - v x * u x

/-- Definitional unfolding of `fickianFlux`. -/
theorem fickianFlux_def (D v u : ℝ → ℝ) :
    fickianFlux D v u = fun x ↦ D x * deriv u x - v x * u x := rfl

@[simp]
lemma fickianFlux_apply (D v u : ℝ → ℝ) (x : ℝ) :
    fickianFlux D v u x = D x * deriv u x - v x * u x := rfl

/-- The Fickian flux of the identically zero density vanishes everywhere. -/
lemma fickianFlux_zero (D v : ℝ → ℝ) (x : ℝ) :
    fickianFlux D v 0 x = 0 := by
  simp [fickianFlux]

/-- Fickian flux $D(x)\,\partial_{x,s} u(x) - v(x) u(x)$ on $s \subseteq \mathbb{R}$. -/
@[expose] def fickianFluxWithin (s : Set ℝ) (D v u : ℝ → ℝ) (x : ℝ) : ℝ :=
  D x * derivWithin u s x - v x * u x

/-- Definitional unfolding of `fickianFluxWithin`. -/
theorem fickianFluxWithin_def (s : Set ℝ) (D v u : ℝ → ℝ) :
    fickianFluxWithin s D v u = fun x ↦ D x * derivWithin u s x - v x * u x := rfl

@[simp]
lemma fickianFluxWithin_apply (s : Set ℝ) (D v u : ℝ → ℝ) (x : ℝ) :
    fickianFluxWithin s D v u x = D x * derivWithin u s x - v x * u x := rfl

/-- On `Set.univ`, `fickianFluxWithin` agrees with `fickianFlux`. -/
lemma fickianFluxWithin_univ (D v u : ℝ → ℝ) (x : ℝ) :
    fickianFluxWithin Set.univ D v u x = fickianFlux D v u x := by
  simp [fickianFluxWithin, fickianFlux]

/-- One-dimensional divergence-form advection–diffusion operator
$\mathcal{L}u(x) = \partial_x\bigl(D(x)u'(x) - v(x)u(x)\bigr)$. -/
@[expose] def divergenceFormAdvDiff (D v u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fickianFlux D v u) x

/-- Definitional unfolding of `divergenceFormAdvDiff`. -/
theorem divergenceFormAdvDiff_def (D v u : ℝ → ℝ) :
    divergenceFormAdvDiff D v u = fun x ↦ deriv (fickianFlux D v u) x := rfl

@[simp]
lemma divergenceFormAdvDiff_apply (D v u : ℝ → ℝ) (x : ℝ) :
    divergenceFormAdvDiff D v u x = deriv (fickianFlux D v u) x := rfl

/-- Unnormalized divergence-form stationary weight
$w(x) = \exp\bigl(\int_{x_0}^x \frac{v(y)}{D(y)}\,\mathrm{d}y\bigr)$ anchored at $x_0$. -/
@[expose] def fickianStationaryWeight (D v : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (∫ y in x₀..x, v y / D y)

/-- Definitional unfolding of `fickianStationaryWeight`. -/
theorem fickianStationaryWeight_def (D v : ℝ → ℝ) (x₀ : ℝ) :
    fickianStationaryWeight D v x₀ = fun x ↦ Real.exp (∫ y in x₀..x, v y / D y) := rfl

@[simp]
lemma fickianStationaryWeight_apply (D v : ℝ → ℝ) (x₀ x : ℝ) :
    fickianStationaryWeight D v x₀ x = Real.exp (∫ y in x₀..x, v y / D y) := rfl

/-- At the basepoint $x_0$, `fickianStationaryWeight D v x₀ x₀ = 1`. -/
lemma fickianStationaryWeight_self (D v : ℝ → ℝ) (x₀ : ℝ) :
    fickianStationaryWeight D v x₀ x₀ = 1 := by
  simp [fickianStationaryWeight]

/-- Strict positivity of `fickianStationaryWeight`. -/
theorem fickianStationaryWeight_pos (D v : ℝ → ℝ) (x₀ x : ℝ) :
    0 < fickianStationaryWeight D v x₀ x :=
  Real.exp_pos _

/-- Non-vanishing of `fickianStationaryWeight`. -/
theorem fickianStationaryWeight_ne_zero (D v : ℝ → ℝ) (x₀ x : ℝ) :
    fickianStationaryWeight D v x₀ x ≠ 0 :=
  (fickianStationaryWeight_pos D v x₀ x).ne'

/-- Pointwise derivative $w'(x) = (v(x)/D(x))\,w(x)$ on $\mathbb{R}$ when $D, v$ are continuous
and $D > 0$. -/
theorem hasDerivAt_fickianStationaryWeight {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x₀ x : ℝ) :
    HasDerivAt (fickianStationaryWeight D v x₀)
      ((v x / D x) * fickianStationaryWeight D v x₀ x) x := by
  have hdiv : Continuous (fun y ↦ v y / D y) := hv.div hD fun y ↦ (hD_pos y).ne'
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hdiv.intervalIntegrable x₀ x) (hdiv.stronglyMeasurableAtFilter volume (𝓝 x))
    hdiv.continuousAt
  have hexp := hI.exp
  change HasDerivAt (fickianStationaryWeight D v x₀) _ x at hexp
  exact hexp.congr_deriv (by rw [fickianStationaryWeight_apply]; ring)

/-- Derivative formula `deriv (fickianStationaryWeight D v x₀) x = (v x / D x) * w(x)`. -/
theorem deriv_fickianStationaryWeight {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x₀ x : ℝ) :
    deriv (fickianStationaryWeight D v x₀) x =
      (v x / D x) * fickianStationaryWeight D v x₀ x :=
  (hasDerivAt_fickianStationaryWeight hD hD_pos hv x₀ x).deriv

/-- Continuous differentiability of `fickianStationaryWeight` on $\mathbb{R}$ under continuous
$D > 0$ and $v$. -/
theorem contDiff_one_fickianStationaryWeight {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x₀ : ℝ) :
    ContDiff ℝ 1 (fickianStationaryWeight D v x₀) := by
  have hdiv : Continuous (fun y ↦ v y / D y) := hv.div hD fun y ↦ (hD_pos y).ne'
  have hF_deriv : ∀ x, HasDerivAt (fun x ↦ ∫ y in x₀..x, v y / D y) (v x / D x) x :=
    fun x ↦ intervalIntegral.integral_hasDerivAt_right
      (hdiv.intervalIntegrable x₀ x) (hdiv.stronglyMeasurableAtFilter volume (𝓝 x))
      hdiv.continuousAt
  have hF_c1 : ContDiff ℝ 1 (fun x ↦ ∫ y in x₀..x, v y / D y) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hF_deriv x).differentiableAt, ?_⟩
    rwa [show deriv (fun x ↦ ∫ y in x₀..x, v y / D y) = fun x ↦ v x / D x from
      funext fun x ↦ (hF_deriv x).deriv]
  exact Real.contDiff_exp.comp hF_c1

/-- Continuity of `fickianStationaryWeight` on $\mathbb{R}$ under continuous $D > 0$ and $v$. -/
theorem continuous_fickianStationaryWeight {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x₀ : ℝ) :
    Continuous (fickianStationaryWeight D v x₀) :=
  (contDiff_one_fickianStationaryWeight hD hD_pos hv x₀).continuous

/-- Zero Fickian flux of `fickianStationaryWeight` on $\mathbb{R}$. -/
theorem fickianFlux_fickianStationaryWeight {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x₀ x : ℝ) :
    fickianFlux D v (fickianStationaryWeight D v x₀) x = 0 := by
  rw [fickianFlux_apply, deriv_fickianStationaryWeight hD hD_pos hv x₀ x]
  have hne : D x ≠ 0 := (hD_pos x).ne'
  field_simp [hne]
  ring

/-- Stationarity $\mathcal{L}w = 0$ of `fickianStationaryWeight` on $\mathbb{R}$. -/
theorem divergenceFormAdvDiff_fickianStationaryWeight {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x₀ x : ℝ) :
    divergenceFormAdvDiff D v (fickianStationaryWeight D v x₀) x = 0 := by
  rw [divergenceFormAdvDiff_apply,
    show fickianFlux D v (fickianStationaryWeight D v x₀) = fun _ ↦ 0 from
      funext (fickianFlux_fickianStationaryWeight hD hD_pos hv x₀),
    deriv_const]

end FickianFluxAndWeight

/-! ### 2. Normalized stationary density on compact intervals $[a, b]$ -/

section IntervalStationary

private lemma eqOn_fickianStationaryWeight_projIcc {a b : ℝ} (hab : a ≤ b) (D v : ℝ → ℝ) :
    Set.EqOn (fickianStationaryWeight D v a)
      (fickianStationaryWeight ((Set.Icc a b).domRestrict D ∘ Set.projIcc a b hab)
        ((Set.Icc a b).domRestrict v ∘ Set.projIcc a b hab) a) (Set.Icc a b) := by
  intro x hx
  simp only [fickianStationaryWeight_apply, Function.comp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have hy_mem : y ∈ Set.Icc a b := by
    rw [uIcc_of_le hx.1] at hy
    exact ⟨hy.1, hy.2.trans hx.2⟩
  simp [Set.projIcc_of_mem hab hy_mem, Set.domRestrict_apply]

/-- Partition function
$Z_{a,b} = \int_a^b \exp\bigl(\int_a^x \frac{v(y)}{D(y)}\,\mathrm{d}y\bigr)\,\mathrm{d}x$
on a compact interval $[a, b]$. -/
@[expose] def intervalStationaryPartition (a b : ℝ) (D v : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, fickianStationaryWeight D v a x

/-- Definitional unfolding of `intervalStationaryPartition`. -/
theorem intervalStationaryPartition_def (a b : ℝ) (D v : ℝ → ℝ) :
    intervalStationaryPartition a b D v = ∫ x in a..b, fickianStationaryWeight D v a x := rfl

/-- Normalized stationary probability density on $[a, b]$:
$\psi_{a,b}(x) = Z_{a,b}^{-1}\exp\bigl(\int_a^x \frac{v(y)}{D(y)}\,\mathrm{d}y\bigr)$. -/
@[expose] def intervalStationaryDensity (a b : ℝ) (D v : ℝ → ℝ) (x : ℝ) : ℝ :=
  fickianStationaryWeight D v a x / intervalStationaryPartition a b D v

/-- Definitional unfolding of `intervalStationaryDensity`. -/
theorem intervalStationaryDensity_def (a b : ℝ) (D v : ℝ → ℝ) :
    intervalStationaryDensity a b D v =
      fun x ↦ fickianStationaryWeight D v a x / intervalStationaryPartition a b D v := rfl

@[simp]
lemma intervalStationaryDensity_apply (a b : ℝ) (D v : ℝ → ℝ) (x : ℝ) :
    intervalStationaryDensity a b D v x =
      fickianStationaryWeight D v a x / intervalStationaryPartition a b D v := rfl

/-- $C^1([a, b])$ smoothness of `fickianStationaryWeight D v a` for continuous $D > 0$ and $v$. -/
theorem contDiffOn_one_fickianStationaryWeight {a b : ℝ} (hab : a ≤ b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    ContDiffOn ℝ 1 (fickianStationaryWeight D v a) (Set.Icc a b) := by
  have hD_cl : Continuous ((Set.Icc a b).domRestrict D ∘ Set.projIcc a b hab) :=
    hD.domRestrict.comp continuous_projIcc
  have hv_cl : Continuous ((Set.Icc a b).domRestrict v ∘ Set.projIcc a b hab) :=
    hv.domRestrict.comp continuous_projIcc
  have hpos_cl : ∀ x, 0 < ((Set.Icc a b).domRestrict D ∘ Set.projIcc a b hab) x :=
    fun x ↦ hD_pos _ (Set.projIcc a b hab x).2
  exact (contDiff_one_fickianStationaryWeight hD_cl hpos_cl hv_cl a).contDiffOn.congr
    (eqOn_fickianStationaryWeight_projIcc hab D v)

/-- Continuity on $[a, b]$ of `fickianStationaryWeight D v a` under continuous $D > 0$ and $v$. -/
theorem continuousOn_fickianStationaryWeight {a b : ℝ} (hab : a ≤ b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    ContinuousOn (fickianStationaryWeight D v a) (Set.Icc a b) :=
  (contDiffOn_one_fickianStationaryWeight hab hD hD_pos hv).continuousOn

/-- Derivative within $[a, b]$ (including endpoints) of `fickianStationaryWeight D v a`. -/
theorem hasDerivWithinAt_fickianStationaryWeight {a b : ℝ} (hab : a ≤ b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fickianStationaryWeight D v a)
      ((v x / D x) * fickianStationaryWeight D v a x) (Set.Icc a b) x := by
  have hD_cl : Continuous ((Set.Icc a b).domRestrict D ∘ Set.projIcc a b hab) :=
    hD.domRestrict.comp continuous_projIcc
  have hv_cl : Continuous ((Set.Icc a b).domRestrict v ∘ Set.projIcc a b hab) :=
    hv.domRestrict.comp continuous_projIcc
  have hpos_cl : ∀ y, 0 < ((Set.Icc a b).domRestrict D ∘ Set.projIcc a b hab) y :=
    fun y ↦ hD_pos _ (Set.projIcc a b hab y).2
  have hd := (hasDerivAt_fickianStationaryWeight hD_cl hpos_cl hv_cl a x).hasDerivWithinAt
    (s := Set.Icc a b)
  have heq := eqOn_fickianStationaryWeight_projIcc hab D v
  have hd' := hd.congr heq (heq hx)
  simpa only [Function.comp_apply, Set.projIcc_of_mem hab hx, Set.domRestrict_apply,
    ← heq hx] using hd'

/-- Strict positivity of `intervalStationaryPartition a b D v` when $a < b$. -/
theorem intervalStationaryPartition_pos {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    0 < intervalStationaryPartition a b D v := by
  have hcont := continuousOn_fickianStationaryWeight hab.le hD hD_pos hv
  have hne : (Set.Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  rcases isCompact_Icc.exists_isMinOn hne hcont with ⟨x₀, _, hx₀_min⟩
  have hw₀ : 0 < fickianStationaryWeight D v a x₀ := fickianStationaryWeight_pos D v a x₀
  have hmono : ∫ _ in a..b, fickianStationaryWeight D v a x₀ ≤
      ∫ x in a..b, fickianStationaryWeight D v a x :=
    intervalIntegral.integral_mono_on hab.le
      (continuousOn_const.intervalIntegrable_of_Icc hab.le)
      (hcont.intervalIntegrable_of_Icc hab.le) fun x hx ↦ hx₀_min hx
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hw₀) hmono

/-- Strict positivity of `intervalStationaryDensity` when $a < b$. -/
theorem intervalStationaryDensity_pos {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) (x : ℝ) :
    0 < intervalStationaryDensity a b D v x :=
  div_pos (fickianStationaryWeight_pos D v a x)
    (intervalStationaryPartition_pos hab hD hD_pos hv)

/-- Unit interval integral $\int_a^b \psi_{a,b}(x)\,\mathrm{d}x = 1$. -/
theorem integral_intervalStationaryDensity {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    ∫ x in a..b, intervalStationaryDensity a b D v x = 1 := by
  have hZ : 0 < intervalStationaryPartition a b D v :=
    intervalStationaryPartition_pos hab hD hD_pos hv
  simp only [intervalStationaryDensity_apply, intervalIntegral.integral_div]
  exact div_self hZ.ne'

/-- Unit integral $\int_{(a,b)} \psi_{a,b}(x)\,\mathrm{d}x = 1$ over the open interval $(a, b)$. -/
theorem setIntegral_Ioo_intervalStationaryDensity {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    ∫ x in Set.Ioo a b, intervalStationaryDensity a b D v x = 1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]
  exact integral_intervalStationaryDensity hab hD hD_pos hv

/-- Derivative within $[a, b]$ of `intervalStationaryDensity`. -/
theorem hasDerivWithinAt_intervalStationaryDensity {a b : ℝ} (hab : a ≤ b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (intervalStationaryDensity a b D v)
      ((v x / D x) * intervalStationaryDensity a b D v x) (Set.Icc a b) x := by
  have hd := (hasDerivWithinAt_fickianStationaryWeight hab hD hD_pos hv hx).div_const
    (intervalStationaryPartition a b D v)
  exact hd.congr_deriv (by rw [intervalStationaryDensity_apply]; ring)

/-- Zero Fickian flux of `intervalStationaryDensity` across $[a, b]$ (including $a$ and $b$). -/
theorem fickianFluxWithin_intervalStationaryDensity {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    fickianFluxWithin (Set.Icc a b) D v (intervalStationaryDensity a b D v) x = 0 := by
  have hd := (hasDerivWithinAt_intervalStationaryDensity hab.le hD hD_pos hv hx).derivWithin
    (uniqueDiffOn_Icc hab x hx)
  rw [fickianFluxWithin_apply, hd]
  have hne : D x ≠ 0 := (hD_pos x hx).ne'
  field_simp [hne]
  ring

/-- $C^2([a, b])$ regularity of `intervalStationaryDensity` when $D, v \in C^1([a, b])$ and
$D > 0$. -/
theorem contDiffOn_two_intervalStationaryDensity {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContDiffOn ℝ 1 D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContDiffOn ℝ 1 v (Set.Icc a b)) :
    ContDiffOn ℝ 2 (intervalStationaryDensity a b D v) (Set.Icc a b) := by
  have hψ_c1 : ContDiffOn ℝ 1 (intervalStationaryDensity a b D v) (Set.Icc a b) :=
    (contDiffOn_one_fickianStationaryWeight hab.le hD.continuousOn hD_pos
      hv.continuousOn).div_const (intervalStationaryPartition a b D v)
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun x hx ↦ (hasDerivWithinAt_intervalStationaryDensity hab.le hD.continuousOn hD_pos
    hv.continuousOn hx).differentiableWithinAt, by simp, ?_⟩
  have hderiv_eq : Set.EqOn (derivWithin (intervalStationaryDensity a b D v) (Set.Icc a b))
      (fun x ↦ (v x / D x) * intervalStationaryDensity a b D v x) (Set.Icc a b) :=
    fun x hx ↦ (hasDerivWithinAt_intervalStationaryDensity hab.le hD.continuousOn hD_pos
      hv.continuousOn hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  exact ((hv.div hD fun x hx ↦ (hD_pos x hx).ne').mul hψ_c1).congr hderiv_eq

/-- Canonical $L^1((a, b))$ representative of `intervalStationaryDensity`. -/
@[expose] def intervalStationaryLp {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    Lp ℝ 1 (volume.restrict (Set.Ioo a b)) :=
  have hcont : ContinuousOn (intervalStationaryDensity a b D v) (Set.Icc a b) :=
    (contDiffOn_one_fickianStationaryWeight hab.le hD hD_pos hv).continuousOn.div_const _
  have hint : IntegrableOn (intervalStationaryDensity a b D v) (Set.Ioo a b) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  (memLp_one_iff_integrable.mpr hint).toLp (intervalStationaryDensity a b D v)

/-- Almost-everywhere agreement of `intervalStationaryLp` with `intervalStationaryDensity` on
$(a, b)$. -/
theorem coeFn_intervalStationaryLp {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    (intervalStationaryLp hab hD hD_pos hv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      intervalStationaryDensity a b D v := by
  rw [intervalStationaryLp]
  exact MemLp.coeFn_toLp _

/-- `intervalStationaryLp` is an $L^1$ probability density on $(a, b)$. -/
theorem isLpProbDensity_intervalStationaryLp {a b : ℝ} (hab : a < b) {D v : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hv : ContinuousOn v (Set.Icc a b)) :
    IsLpProbDensity (volume.restrict (Set.Ioo a b)) (intervalStationaryLp hab hD hD_pos hv) := by
  rw [isLpProbDensity_iff_ae]
  have hcoe := coeFn_intervalStationaryLp hab hD hD_pos hv
  refine ⟨?_, ?_⟩
  · filter_upwards [hcoe] with x hx
    rw [Pi.zero_apply, hx]
    exact (intervalStationaryDensity_pos hab hD hD_pos hv x).le
  · rw [integral_congr_ae hcoe]
    exact setIntegral_Ioo_intervalStationaryDensity hab hD hD_pos hv

private lemma intervalIntegral_derivWithin_Icc_eq_sub {a b l r : ℝ} (hab : a < b)
    (hlr : l ≤ r) (hl : a ≤ l) (hr : r ≤ b) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc a b)) :
    ∫ y in l..r, derivWithin w (Set.Icc a b) y = w r - w l := by
  have hsub : Set.Icc l r ⊆ Set.Icc a b := Icc_subset_Icc hl hr
  have hw_cont : ContinuousOn w (Set.Icc a b) := hw.continuousOn
  have hw'_cont : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hcont_lr : ContinuousOn w (uIcc l r) := by
    rw [uIcc_of_le hlr]
    exact hw_cont.mono hsub
  have hderiv_lr : ∀ y ∈ Set.Ioo (min l r) (max l r),
      HasDerivWithinAt w (derivWithin w (Set.Icc a b) y) (Set.Ioi y) y := by
    rw [min_eq_left hlr, max_eq_right hlr]
    intro y hy
    have hy_ab : y ∈ Set.Ioo a b := ⟨hl.trans_lt hy.1, hy.2.trans_le hr⟩
    have hd : HasDerivAt w (derivWithin w (Set.Icc a b) y) y :=
      ((hw.differentiableOn one_ne_zero y
        (Ioo_subset_Icc_self hy_ab)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hy_ab.1 hy_ab.2)
    exact hd.hasDerivWithinAt
  have hint_lr : IntervalIntegrable (derivWithin w (Set.Icc a b)) volume l r :=
    (hw'_cont.mono (uIcc_of_le hlr ▸ hsub)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_lr hderiv_lr hint_lr

/-- Potential-drift formula on $[a, b]$: if $v = -P'$ on $[a, b]$, then
$\psi_{a,b}(x) = Z_{a,b}^{-1}\exp\bigl(-\int_a^x P'(y)/D(y)\,\mathrm{d}y\bigr)$ on $[a, b]$. -/
theorem intervalStationaryDensity_eq_of_neg_derivWithin {a b : ℝ} {D v P : ℝ → ℝ}
    (hvP : ∀ x ∈ Set.Icc a b, v x = -derivWithin P (Set.Icc a b) x)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalStationaryDensity a b D v x =
      Real.exp (-∫ y in a..x, derivWithin P (Set.Icc a b) y / D y) /
        intervalStationaryPartition a b D v := by
  rw [intervalStationaryDensity_apply, fickianStationaryWeight_apply,
    ← intervalIntegral.integral_neg]
  congr 2
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have hy_mem : y ∈ Set.Icc a b := by
    rw [uIcc_of_le hx.1] at hy
    exact ⟨hy.1, hy.2.trans hx.2⟩
  rw [hvP y hy_mem, neg_div]

/-- Constant-diffusivity Boltzmann reduction on $[a, b]$: if $P \in C^1([a, b])$, $D_0 > 0$, and
$v = -P'$ on $[a, b]$, then
$\psi_{a,b}(x) = e^{-P(x)/D_0} / \int_a^b e^{-P(z)/D_0}\,\mathrm{d}z$ for all $x \in [a, b]$. -/
theorem intervalStationaryDensity_const_diff_eq_boltzmann {a b D₀ : ℝ} (hab : a < b)
    (_hD₀ : 0 < D₀) {v P : ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (Set.Icc a b))
    (hvP : ∀ x ∈ Set.Icc a b, v x = -derivWithin P (Set.Icc a b) x)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalStationaryDensity a b (fun _ ↦ D₀) v x =
      Real.exp (-P x / D₀) / ∫ z in a..b, Real.exp (-P z / D₀) := by
  have hw_eq : ∀ z ∈ Set.Icc a b,
      fickianStationaryWeight (fun _ ↦ D₀) v a z =
        Real.exp (P a / D₀) * Real.exp (-P z / D₀) := by
    intro z hz
    rw [fickianStationaryWeight_apply]
    have hint_eq : ∫ y in a..z, v y / D₀ = (-P z / D₀) - (-P a / D₀) := by
      have hcongr : ∫ y in a..z, v y / D₀ =
          -(∫ y in a..z, derivWithin P (Set.Icc a b) y) / D₀ := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hz.1] at hy
        rw [hvP y ⟨hy.1, hy.2.trans hz.2⟩, neg_div]
      rw [hcongr, intervalIntegral_derivWithin_Icc_eq_sub hab hz.1 le_rfl hz.2 hP]
      ring
    rw [hint_eq, show -P z / D₀ - -P a / D₀ = P a / D₀ + -P z / D₀ by ring, Real.exp_add]
  have hZ_eq : intervalStationaryPartition a b (fun _ ↦ D₀) v =
      Real.exp (P a / D₀) * ∫ z in a..b, Real.exp (-P z / D₀) := by
    rw [intervalStationaryPartition_def]
    have hc : ∫ z in a..b, fickianStationaryWeight (fun _ ↦ D₀) v a z =
        ∫ z in a..b, Real.exp (P a / D₀) * Real.exp (-P z / D₀) :=
      intervalIntegral.integral_congr fun z hz ↦ hw_eq z (uIcc_of_le hab.le ▸ hz)
    rw [hc, intervalIntegral.integral_const_mul]
  rw [intervalStationaryDensity_apply, hw_eq x hx, hZ_eq,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

private lemma exists_mem_Icc_eq_zero_of_integral_mul {a b : ℝ} (hab : a ≤ b) {ψ w : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc a b)) (hψ_pos : ∀ x ∈ Set.Icc a b, 0 < ψ x)
    (hψ_mass : ∫ x in a..b, ψ x = 1) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_mean : ∫ x in a..b, w x * ψ x = 0) :
    ∃ x₀ ∈ Set.Icc a b, w x₀ = 0 := by
  have hne : (Set.Icc a b).Nonempty := nonempty_Icc.mpr hab
  rcases isCompact_Icc.exists_isMinOn hne hw_cont with ⟨xmin, hxmin_mem, hxmin⟩
  rcases isCompact_Icc.exists_isMaxOn hne hw_cont with ⟨xmax, hxmax_mem, hxmax⟩
  have hw_min_le : w xmin ≤ 0 := by
    have hle : ∫ x in a..b, w xmin * ψ x ≤ ∫ x in a..b, w x * ψ x :=
      intervalIntegral.integral_mono_on hab
        ((hψ.const_mul _).intervalIntegrable_of_Icc hab)
        ((hw_cont.mul hψ).intervalIntegrable_of_Icc hab)
        fun x hx ↦ mul_le_mul_of_nonneg_right (hxmin hx) (hψ_pos x hx).le
    rwa [intervalIntegral.integral_const_mul, hψ_mass, mul_one, hw_mean] at hle
  have hw_max_ge : 0 ≤ w xmax := by
    have hle : ∫ x in a..b, w x * ψ x ≤ ∫ x in a..b, w xmax * ψ x :=
      intervalIntegral.integral_mono_on hab
        ((hw_cont.mul hψ).intervalIntegrable_of_Icc hab)
        ((hψ.const_mul _).intervalIntegrable_of_Icc hab)
        fun x hx ↦ mul_le_mul_of_nonneg_right (hxmax hx) (hψ_pos x hx).le
    rwa [intervalIntegral.integral_const_mul, hψ_mass, mul_one, hw_mean] at hle
  have hsub : uIcc xmin xmax ⊆ Set.Icc a b :=
    Icc_subset_Icc (le_min hxmin_mem.1 hxmax_mem.1) (max_le hxmin_mem.2 hxmax_mem.2)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (w xmin) (w xmax) := ⟨hw_min_le, hw_max_ge⟩
  rcases intermediate_value_uIcc (hw_cont.mono hsub)
    (Icc_subset_uIcc hmem0) with ⟨x₀, hx₀_u, hx₀_val⟩
  exact ⟨x₀, hsub hx₀_u, hx₀_val⟩

private lemma interval_abs_le_sq_weighted_bound {a b M K : ℝ} (hab : a < b) (hM_pos : 0 < M)
    (hK_nn : 0 ≤ K) {D ψ w : ℝ → ℝ} (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hψ_pos : ∀ x ∈ Set.Icc a b, 0 < ψ x)
    (ha_cont : ContinuousOn (fun y ↦ D y * ψ y) (Set.Icc a b))
    (hainv_cont : ContinuousOn (fun y ↦ (D y * ψ y)⁻¹) (Set.Icc a b))
    (hM_eq : M = ∫ y in a..b, (D y * ψ y)⁻¹)
    (hK_eq : K = ∫ y in a..b, D y * ψ y * (derivWithin w (Set.Icc a b) y) ^ 2)
    (hw : ContDiffOn ℝ 1 w (Set.Icc a b)) {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (hx₀_zero : w x₀ = 0) (hx : x ∈ Set.Icc a b) :
    (w x) ^ 2 ≤ M * K := by
  have ha_pos : ∀ y ∈ Set.Icc a b, 0 < D y * ψ y :=
    fun y hy ↦ mul_pos (hD_pos y hy) (hψ_pos y hy)
  have hw'_cont : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  set l : ℝ := min x₀ x
  set r : ℝ := max x₀ x
  have hlr : l ≤ r := min_le_max
  have hl_ge : a ≤ l := le_min hx₀.1 hx.1
  have hr_le : r ≤ b := max_le hx₀.2 hx.2
  have hsub_lr : Set.Icc l r ⊆ Set.Icc a b := Icc_subset_Icc hl_ge hr_le
  have hftc : ∫ y in l..r, derivWithin w (Set.Icc a b) y = w r - w l :=
    intervalIntegral_derivWithin_Icc_eq_sub hab hlr hl_ge hr_le hw
  have habs_wx : |w x| = |w r - w l| := by
    rcases le_total x₀ x with hle | hle
    · simp [l, r, min_eq_left hle, max_eq_right hle, hx₀_zero]
    · simp [l, r, min_eq_right hle, max_eq_left hle, hx₀_zero]
  have habs_le_int : |w x| ≤ ∫ y in l..r, |derivWithin w (Set.Icc a b) y| := by
    rw [habs_wx, ← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hlr
  have hfor_eps : ∀ ε > 0, (w x) ^ 2 ≤ M * (K + ε) := by
    intro ε hε
    set Kε : ℝ := K + ε
    have hKε_pos : 0 < Kε := add_pos_of_nonneg_of_pos hK_nn hε
    set sM : ℝ := Real.sqrt M
    set sK : ℝ := Real.sqrt Kε
    have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
    have hsK_pos : 0 < sK := Real.sqrt_pos.mpr hKε_pos
    set f1 : ℝ → ℝ := fun y ↦ D y * ψ y * (derivWithin w (Set.Icc a b) y) ^ 2
    set f2 : ℝ → ℝ := fun y ↦ (D y * ψ y)⁻¹
    set rhsFun : ℝ → ℝ := fun y ↦ (sM / (2 * sK)) * f1 y + (sK / (2 * sM)) * f2 y
    have hf1_cont : ContinuousOn f1 (Set.Icc a b) := ha_cont.mul (hw'_cont.pow 2)
    have hrhs_cont : ContinuousOn rhsFun (Set.Icc a b) :=
      (hf1_cont.const_mul _).add (hainv_cont.const_mul _)
    have hrhs_nn : ∀ y ∈ Set.Icc a b, 0 ≤ rhsFun y := by
      intro y hy
      exact add_nonneg
        (mul_nonneg (div_nonneg hsM_pos.le (by positivity))
          (mul_nonneg (ha_pos y hy).le (sq_nonneg _)))
        (mul_nonneg (div_nonneg hsK_pos.le (by positivity))
          (inv_nonneg.mpr (ha_pos y hy).le))
    have hdom_pw : ∀ y ∈ Set.Icc l r, |derivWithin w (Set.Icc a b) y| ≤ rhsFun y := by
      intro y hy
      set ay : ℝ := D y * ψ y
      have hay_pos : 0 < ay := ha_pos y (hsub_lr hy)
      set dy : ℝ := derivWithin w (Set.Icc a b) y
      have hsq_nn : 0 ≤ (sM * ay * |dy| - sK) ^ 2 / (2 * sK * sM * ay) := by
        positivity
      have hid : rhsFun y - |dy| = (sM * ay * |dy| - sK) ^ 2 / (2 * sK * sM * ay) := by
        have hrhs_y : rhsFun y = (sM / (2 * sK)) * (ay * |dy| ^ 2) + (sK / (2 * sM)) * ay⁻¹ := by
          dsimp only [rhsFun, f1, f2, ay, dy]
          rw [sq_abs]
        rw [hrhs_y]
        have h1 : sK ≠ 0 := hsK_pos.ne'
        have h2 : sM ≠ 0 := hsM_pos.ne'
        have h3 : ay ≠ 0 := hay_pos.ne'
        field_simp [h1, h2, h3]
        ring
      linarith
    have hint_lr_le : ∫ y in l..r, |derivWithin w (Set.Icc a b) y| ≤ ∫ y in l..r, rhsFun y :=
      intervalIntegral.integral_mono_on hlr
        ((hw'_cont.abs.mono hsub_lr).intervalIntegrable_of_Icc hlr)
        ((hrhs_cont.mono hsub_lr).intervalIntegrable_of_Icc hlr) hdom_pw
    have hint_al_nn : 0 ≤ ∫ y in a..l, rhsFun y :=
      intervalIntegral.integral_nonneg hl_ge fun y hy ↦
        hrhs_nn y ⟨hy.1, hy.2.trans (hlr.trans hr_le)⟩
    have hint_rb_nn : 0 ≤ ∫ y in r..b, rhsFun y :=
      intervalIntegral.integral_nonneg hr_le fun y hy ↦
        hrhs_nn y ⟨(hl_ge.trans hlr).trans hy.1, hy.2⟩
    have hsplit1 : (∫ y in a..l, rhsFun y) + (∫ y in l..r, rhsFun y) =
        ∫ y in a..r, rhsFun y :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hrhs_cont.mono (Icc_subset_Icc_right (hlr.trans hr_le))).intervalIntegrable_of_Icc hl_ge)
        ((hrhs_cont.mono hsub_lr).intervalIntegrable_of_Icc hlr)
    have hsplit2 : (∫ y in a..r, rhsFun y) + (∫ y in r..b, rhsFun y) =
        ∫ y in a..b, rhsFun y :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hrhs_cont.mono (Icc_subset_Icc_right hr_le)).intervalIntegrable_of_Icc (hl_ge.trans hlr))
        ((hrhs_cont.mono (Icc_subset_Icc_left (hl_ge.trans hlr))).intervalIntegrable_of_Icc hr_le)
    have hint_ab_eq : ∫ y in a..b, rhsFun y =
        (sM / (2 * sK)) * K + (sK / (2 * sM)) * M := by
      dsimp only [rhsFun]
      rw [intervalIntegral.integral_add
          ((hf1_cont.const_mul _).intervalIntegrable_of_Icc hab.le)
          ((hainv_cont.const_mul _).intervalIntegrable_of_Icc hab.le),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← hK_eq, ← hM_eq]
    have hsM_sq : sM ^ 2 = M := Real.sq_sqrt hM_pos.le
    have hsK_sq : sK ^ 2 = Kε := Real.sq_sqrt hKε_pos.le
    have hrhs_bound : (sM / (2 * sK)) * K + (sK / (2 * sM)) * M ≤ sM * sK := by
      have hstep : (sM / (2 * sK)) * K ≤ (sM / (2 * sK)) * Kε :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
          (div_nonneg hsM_pos.le (mul_nonneg zero_le_two hsK_pos.le))
      have hident : (sM / (2 * sK)) * Kε + (sK / (2 * sM)) * M = sM * sK := by
        rw [← hsK_sq, ← hsM_sq]
        have h1 : sK ≠ 0 := hsK_pos.ne'
        have h2 : sM ≠ 0 := hsM_pos.ne'
        field_simp [h1, h2]
        ring
      linarith
    have habs_le : |w x| ≤ sM * sK := by linarith
    have hsq_le : |w x| ^ 2 ≤ (sM * sK) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [sq_abs, mul_pow, hsM_sq, hsK_sq] at hsq_le
    exact hsq_le
  by_contra! hgt
  have hε : 0 < ((w x) ^ 2 - M * K) / (2 * M) :=
    div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two hM_pos)
  have hbad := hfor_eps _ hε
  have hcalc : M * (K + ((w x) ^ 2 - M * K) / (2 * M)) =
      M * K + ((w x) ^ 2 - M * K) / 2 := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]
  linarith

/-- Sturm–Liouville weighted Poincaré lower bound on a compact interval $[a, b]$: for any
$w \in C^1([a, b])$ with $\int_a^b w(x)\psi(x)\,\mathrm{d}x = 0$ against a positive continuous
probability density $\psi$ and diffusivity $D > 0$,
$\int_a^b w^2\psi \le \bigl(\int_a^b (D\psi)^{-1}\bigr)\int_a^b D\psi\,(w')^2$. -/
theorem interval_weighted_poincare_le {a b : ℝ} (hab : a < b) {D ψ w : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc a b)) (hD_pos : ∀ x ∈ Set.Icc a b, 0 < D x)
    (hψ : ContinuousOn ψ (Set.Icc a b)) (hψ_pos : ∀ x ∈ Set.Icc a b, 0 < ψ x)
    (hψ_mass : ∫ x in a..b, ψ x = 1) (hw : ContDiffOn ℝ 1 w (Set.Icc a b))
    (hw_mean : ∫ x in a..b, w x * ψ x = 0) :
    ∫ x in a..b, (w x) ^ 2 * ψ x ≤
      (∫ x in a..b, (D x * ψ x)⁻¹) *
        ∫ x in a..b, D x * ψ x * (derivWithin w (Set.Icc a b) x) ^ 2 := by
  -- Step 1: Positivity of `M = ∫ (Dψ)⁻¹` and nonnegativity of `K = ∫ Dψ(w')²`
  have ha_cont : ContinuousOn (fun y ↦ D y * ψ y) (Set.Icc a b) := hD.mul hψ
  have ha_pos : ∀ y ∈ Set.Icc a b, 0 < D y * ψ y :=
    fun y hy ↦ mul_pos (hD_pos y hy) (hψ_pos y hy)
  have hainv_cont : ContinuousOn (fun y ↦ (D y * ψ y)⁻¹) (Set.Icc a b) :=
    ha_cont.inv₀ fun y hy ↦ (ha_pos y hy).ne'
  set M : ℝ := ∫ y in a..b, (D y * ψ y)⁻¹
  set K : ℝ := ∫ y in a..b, D y * ψ y * (derivWithin w (Set.Icc a b) y) ^ 2
  have hM_pos : 0 < M := by
    rcases isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hainv_cont with ⟨y₀, hy₀, hmin⟩
    have hy₀_pos : 0 < (D y₀ * ψ y₀)⁻¹ := inv_pos.mpr (ha_pos y₀ hy₀)
    have hle := intervalIntegral.integral_mono_on hab.le
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (hainv_cont.intervalIntegrable_of_Icc hab.le) fun y hy ↦ hmin hy
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hy₀_pos) hle
  have hK_nn : 0 ≤ K :=
    intervalIntegral.integral_nonneg hab.le fun y hy ↦
      mul_nonneg (ha_pos y hy).le (sq_nonneg _)
  -- Step 2: Mean-zero condition forces a root `x₀ ∈ [a, b]` with `w x₀ = 0`
  rcases exists_mem_Icc_eq_zero_of_integral_mul hab.le hψ hψ_pos hψ_mass hw.continuousOn
    hw_mean with ⟨x₀, hx₀_mem, hx₀_zero⟩
  -- Step 3: Pointwise `w(x)^2 ≤ M * K` and integration against `ψ` of unit mass
  have hpw_sq : ∀ x ∈ Set.Icc a b, (w x) ^ 2 ≤ M * K :=
    fun x hx ↦ interval_abs_le_sq_weighted_bound hab hM_pos hK_nn hD_pos hψ_pos ha_cont
      hainv_cont rfl rfl hw hx₀_mem hx₀_zero hx
  calc ∫ x in a..b, (w x) ^ 2 * ψ x
      ≤ ∫ x in a..b, (M * K) * ψ x :=
        intervalIntegral.integral_mono_on hab.le
          (((hw.continuousOn.pow 2).mul hψ).intervalIntegrable_of_Icc hab.le)
          ((hψ.const_mul (M * K)).intervalIntegrable_of_Icc hab.le)
          fun x hx ↦ mul_le_mul_of_nonneg_right (hpw_sq x hx) (hψ_pos x hx).le
    _ = M * K := by rw [intervalIntegral.integral_const_mul, hψ_mass, mul_one]

end IntervalStationary

/-! ### 3. Normalized stationary density on $\mathbb{R}$ and Feller scale divergence -/

section LineStationary

/-- Partition function
$Z = \int_{\mathbb{R}} \exp\bigl(\int_0^x \frac{v(y)}{D(y)}\,\mathrm{d}y\bigr)\,\mathrm{d}x$
on the whole real line $\mathbb{R}$. -/
@[expose] def lineStationaryPartition (D v : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, fickianStationaryWeight D v 0 x

/-- Definitional unfolding of `lineStationaryPartition`. -/
theorem lineStationaryPartition_def (D v : ℝ → ℝ) :
    lineStationaryPartition D v = ∫ x : ℝ, fickianStationaryWeight D v 0 x := rfl

/-- Normalized stationary probability density
$\psi(x) = Z^{-1}\exp\bigl(\int_0^x \frac{v(y)}{D(y)}\,\mathrm{d}y\bigr)$ on $\mathbb{R}$. -/
@[expose] def lineStationaryDensity (D v : ℝ → ℝ) (x : ℝ) : ℝ :=
  fickianStationaryWeight D v 0 x / lineStationaryPartition D v

/-- Definitional unfolding of `lineStationaryDensity`. -/
theorem lineStationaryDensity_def (D v : ℝ → ℝ) :
    lineStationaryDensity D v =
      fun x ↦ fickianStationaryWeight D v 0 x / lineStationaryPartition D v := rfl

@[simp]
lemma lineStationaryDensity_apply (D v : ℝ → ℝ) (x : ℝ) :
    lineStationaryDensity D v x =
      fickianStationaryWeight D v 0 x / lineStationaryPartition D v := rfl

/-- Strict positivity of `lineStationaryPartition` when `fickianStationaryWeight D v 0` is
integrable and $D > 0$, $v$ are continuous. -/
theorem lineStationaryPartition_pos {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v)
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) :
    0 < lineStationaryPartition D v := by
  have hsplit := integral_add_compl measurableSet_Ioc hw_int (s := Set.Ioc (0 : ℝ) 1)
  have hIoc_pos : 0 < ∫ x in Set.Ioc (0 : ℝ) 1, fickianStationaryWeight D v 0 x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalStationaryPartition_pos zero_lt_one hD.continuousOn
      (fun x _ ↦ hD_pos x) hv.continuousOn
  have hcompl_nn : 0 ≤ ∫ x in (Set.Ioc (0 : ℝ) 1)ᶜ, fickianStationaryWeight D v 0 x :=
    integral_nonneg fun x ↦ (fickianStationaryWeight_pos D v 0 x).le
  rw [lineStationaryPartition_def, ← hsplit]
  linarith

/-- Strict positivity of `lineStationaryDensity` on $\mathbb{R}$. -/
theorem lineStationaryDensity_pos {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v)
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) (x : ℝ) :
    0 < lineStationaryDensity D v x :=
  div_pos (fickianStationaryWeight_pos D v 0 x)
    (lineStationaryPartition_pos hD hD_pos hv hw_int)

/-- Integrability of `lineStationaryDensity` on $\mathbb{R}$. -/
theorem integrable_lineStationaryDensity {D v : ℝ → ℝ}
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) :
    Integrable (lineStationaryDensity D v) volume :=
  hw_int.div_const _

/-- Unit normalization $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 1$ of `lineStationaryDensity`. -/
theorem integral_lineStationaryDensity {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v)
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) :
    ∫ x : ℝ, lineStationaryDensity D v x = 1 := by
  have hZ : 0 < lineStationaryPartition D v := lineStationaryPartition_pos hD hD_pos hv hw_int
  simp only [lineStationaryDensity_apply, integral_div]
  exact div_self hZ.ne'

/-- $C^1(\mathbb{R})$ regularity of `lineStationaryDensity` under continuous $D > 0$ and $v$. -/
theorem contDiff_one_lineStationaryDensity {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) :
    ContDiff ℝ 1 (lineStationaryDensity D v) :=
  (contDiff_one_fickianStationaryWeight hD hD_pos hv 0).div_const _

/-- Zero Fickian flux $D(x)\psi'(x) - v(x)\psi(x) = 0$ on $\mathbb{R}$. -/
theorem fickianFlux_lineStationaryDensity {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v) (x : ℝ) :
    fickianFlux D v (lineStationaryDensity D v) x = 0 := by
  have hd : deriv (lineStationaryDensity D v) x =
      (v x / D x) * lineStationaryDensity D v x := by
    have h1 := ((hasDerivAt_fickianStationaryWeight hD hD_pos hv 0 x).div_const
      (lineStationaryPartition D v)).deriv
    rw [show (fun y ↦ fickianStationaryWeight D v 0 y / lineStationaryPartition D v) =
      lineStationaryDensity D v from rfl] at h1
    rw [h1, lineStationaryDensity_apply]
    ring
  rw [fickianFlux_apply, hd]
  have hne : D x ≠ 0 := (hD_pos x).ne'
  field_simp [hne]
  ring

/-- Canonical $L^1(\mathbb{R})$ representative of `lineStationaryDensity`. -/
@[expose] def lineStationaryLp {D v : ℝ → ℝ}
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr (integrable_lineStationaryDensity hw_int)).toLp
    (lineStationaryDensity D v)

/-- Almost-everywhere agreement of `lineStationaryLp` with `lineStationaryDensity` on
$\mathbb{R}$. -/
theorem coeFn_lineStationaryLp {D v : ℝ → ℝ}
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) :
    (lineStationaryLp hw_int : ℝ → ℝ) =ᵐ[volume] lineStationaryDensity D v :=
  MemLp.coeFn_toLp _

/-- `lineStationaryLp` is an $L^1$ probability density on $\mathbb{R}$. -/
theorem isLpProbDensity_lineStationaryLp {D v : ℝ → ℝ}
    (hD : Continuous D) (hD_pos : ∀ x, 0 < D x) (hv : Continuous v)
    (hw_int : Integrable (fickianStationaryWeight D v 0) volume) :
    IsLpProbDensity volume (lineStationaryLp hw_int) := by
  rw [isLpProbDensity_iff_ae]
  have hcoe := coeFn_lineStationaryLp hw_int
  refine ⟨?_, ?_⟩
  · filter_upwards [hcoe] with x hx
    rw [Pi.zero_apply, hx]
    exact (lineStationaryDensity_pos hD hD_pos hv hw_int x).le
  · rw [integral_congr_ae hcoe]
    exact integral_lineStationaryDensity hD hD_pos hv hw_int

/-- Whole-line Boltzmann reduction for constant diffusivity $D_0 > 0$ and potential drift
$v = -P'$ ($P \in C^1(\mathbb{R})$). -/
theorem lineStationaryDensity_const_diff_eq_boltzmann {D₀ : ℝ} (_hD₀ : 0 < D₀)
    {v P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hvP : ∀ x, v x = -deriv P x)
    (_hP_int : Integrable (fun z ↦ Real.exp (-P z / D₀)) volume) (x : ℝ) :
    lineStationaryDensity (fun _ ↦ D₀) v x =
      Real.exp (-P x / D₀) / ∫ z : ℝ, Real.exp (-P z / D₀) := by
  have hw_eq : ∀ z : ℝ,
      fickianStationaryWeight (fun _ ↦ D₀) v 0 z =
        Real.exp (P 0 / D₀) * Real.exp (-P z / D₀) := by
    intro z
    rw [fickianStationaryWeight_apply]
    have hderiv : ∀ y ∈ uIcc 0 z, HasDerivAt (fun y ↦ -P y / D₀) (v y / D₀) y := by
      intro y _
      have hd := ((hP.differentiable one_ne_zero y).hasDerivAt.neg).div_const D₀
      exact hd.congr_deriv (by rw [hvP y])
    have hint_v : IntervalIntegrable (fun y ↦ v y / D₀) volume 0 z :=
      ((((hP.continuous_deriv le_rfl).neg).congr fun y ↦ (hvP y).symm).div_const
        D₀).intervalIntegrable 0 z
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v
    rw [hftc, show -P z / D₀ - -P 0 / D₀ = P 0 / D₀ + -P z / D₀ by ring, Real.exp_add]
  have hZ_eq : lineStationaryPartition (fun _ ↦ D₀) v =
      Real.exp (P 0 / D₀) * ∫ z : ℝ, Real.exp (-P z / D₀) := by
    rw [lineStationaryPartition_def, show fickianStationaryWeight (fun _ ↦ D₀) v 0 =
      fun z ↦ Real.exp (P 0 / D₀) * Real.exp (-P z / D₀) from funext hw_eq,
      integral_const_mul]
  rw [lineStationaryDensity_apply, hw_eq x, hZ_eq,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Explicit Gaussian stationary density for the Ornstein–Uhlenbeck advection–diffusion dynamics
$v(x) = -\theta x$, $D(x) = D_0$ ($\theta > 0$, $D_0 > 0$). -/
theorem lineStationaryDensity_ornsteinUhlenbeck {θ D₀ : ℝ} (hθ : 0 < θ) (hD₀ : 0 < D₀) :
    Integrable (fickianStationaryWeight (fun _ ↦ D₀) (fun x ↦ -θ * x) 0) volume ∧
      ∀ x : ℝ, lineStationaryDensity (fun _ ↦ D₀) (fun x ↦ -θ * x) x =
        (Real.sqrt (2 * Real.pi * (D₀ / θ)))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * (D₀ / θ))) := by
  let P : ℝ → ℝ := fun x ↦ (θ / 2) * x ^ 2
  have hP_c1 : ContDiff ℝ 1 P := by
    dsimp only [P]
    fun_prop
  have hvP : ∀ x : ℝ, -θ * x = -deriv P x := by
    intro x
    have hd : HasDerivAt P ((θ / 2) * (2 * x)) x := by
      dsimp only [P]
      simpa using (hasDerivAt_pow 2 x).const_mul (θ / 2)
    rw [hd.deriv]
    ring
  have hb_pos : 0 < θ / (2 * D₀) := div_pos hθ (by positivity)
  have hgauss_int : Integrable (fun z : ℝ ↦ Real.exp (-(θ / (2 * D₀)) * z ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb_pos
  have hexp_eq : (fun z : ℝ ↦ Real.exp (-P z / D₀)) =
      fun z : ℝ ↦ Real.exp (-(θ / (2 * D₀)) * z ^ 2) := by
    ext z
    dsimp only [P]
    congr 1
    field_simp [hD₀.ne']
  have hP_int : Integrable (fun z : ℝ ↦ Real.exp (-P z / D₀)) volume :=
    hexp_eq ▸ hgauss_int
  have hw_eq : fickianStationaryWeight (fun _ ↦ D₀) (fun x ↦ -θ * x) 0 =
      fun z ↦ Real.exp (P 0 / D₀) * Real.exp (-P z / D₀) := by
    ext z
    rw [fickianStationaryWeight_apply]
    have hderiv : ∀ y ∈ uIcc 0 z, HasDerivAt (fun y ↦ -P y / D₀) (-θ * y / D₀) y := by
      intro y _
      have hd := ((hP_c1.differentiable one_ne_zero y).hasDerivAt.neg).div_const D₀
      exact hd.congr_deriv (by rw [hvP y])
    have hint_v : IntervalIntegrable (fun y ↦ -θ * y / D₀) volume 0 z :=
      ((continuous_const.mul continuous_id).div_const D₀).intervalIntegrable 0 z
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v
    rw [hftc, show -P z / D₀ - -P 0 / D₀ = P 0 / D₀ + -P z / D₀ by ring, Real.exp_add]
  refine ⟨hw_eq ▸ hP_int.const_mul _, fun x ↦ ?_⟩
  rw [lineStationaryDensity_const_diff_eq_boltzmann hD₀ hP_c1 hvP hP_int x, hexp_eq,
    integral_gaussian (θ / (2 * D₀))]
  have hpi : Real.pi / (θ / (2 * D₀)) = 2 * Real.pi * (D₀ / θ) := by
    field_simp [hθ.ne', hD₀.ne']
  have harg : -P x / D₀ = -(x ^ 2) / (2 * (D₀ / θ)) := by
    dsimp only [P]
    field_simp [hθ.ne', hD₀.ne']
  rw [hpi, harg, div_eq_inv_mul]

/-- Feller's non-explosion / infinite-scale condition at $\pm\infty$ for a one-dimensional
divergence-form diffusion:
$\int_0^{+\infty} (D\psi)^{-1}\,\mathrm{d}x = \infty$ and
$\int_{-\infty}^0 (D\psi)^{-1}\,\mathrm{d}x = \infty$. -/
@[expose] def HasInfiniteFickianScaleAtInfty (D ψ : ℝ → ℝ) : Prop :=
  (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((D x * ψ x)⁻¹) = ⊤) ∧
    (∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal ((D x * ψ x)⁻¹) = ⊤)

/-- Definitional unfolding of `HasInfiniteFickianScaleAtInfty`. -/
theorem hasInfiniteFickianScaleAtInfty_def (D ψ : ℝ → ℝ) :
    HasInfiniteFickianScaleAtInfty D ψ =
      ((∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((D x * ψ x)⁻¹) = ⊤) ∧
        (∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal ((D x * ψ x)⁻¹) = ⊤)) := rfl

private lemma setLIntegral_inv_mul_eq_top_of_bddAbove {s : Set ℝ}
    (hs_inf : (∫⁻ _ in s, (1 : ℝ≥0∞)) = ⊤) {D ψ : ℝ → ℝ} {Dmax : ℝ}
    (hD_pos : ∀ x, 0 < D x) (hD_le : ∀ x, D x ≤ Dmax)
    (hψ_meas : Measurable ψ) (hψ_pos : ∀ x, 0 < ψ x) (hψ_int : Integrable ψ volume) :
    (∫⁻ x in s, ENNReal.ofReal ((D x * ψ x)⁻¹)) = ⊤ := by
  have hDmax_pos : 0 < Dmax := lt_of_lt_of_le (hD_pos 0) (hD_le 0)
  have hpw : ∀ x : ℝ, (1 : ℝ≥0∞) ≤
      ENNReal.ofReal ((Dmax / 2) * ψ x) + ENNReal.ofReal ((1 / 2) * (D x * ψ x)⁻¹) := by
    intro x
    set a : ℝ := D x * ψ x
    have ha_pos : 0 < a := mul_pos (hD_pos x) (hψ_pos x)
    have ha_le : a ≤ Dmax * ψ x := mul_le_mul_of_nonneg_right (hD_le x) (hψ_pos x).le
    have hamgm : 1 ≤ (Dmax / 2) * ψ x + (1 / 2) * a⁻¹ := by
      have hsq : 0 ≤ (a - 1) ^ 2 / (2 * a) :=
        div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two ha_pos.le)
      have hid : (1 / 2) * a + (1 / 2) * a⁻¹ - 1 = (a - 1) ^ 2 / (2 * a) := by
        have hne : a ≠ 0 := ha_pos.ne'
        field_simp [hne]
        ring
      linarith
    have hnn1 : 0 ≤ (Dmax / 2) * ψ x := mul_nonneg (half_pos hDmax_pos).le (hψ_pos x).le
    have hnn2 : 0 ≤ (1 / 2) * a⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr ha_pos.le)
    rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hamgm
  have hmono : (∫⁻ _ in s, (1 : ℝ≥0∞)) ≤
      ∫⁻ x in s, (ENNReal.ofReal ((Dmax / 2) * ψ x) +
        ENNReal.ofReal ((1 / 2) * (D x * ψ x)⁻¹)) :=
    lintegral_mono hpw
  have hm1 : Measurable fun x ↦ ENNReal.ofReal ((Dmax / 2) * ψ x) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hψ_meas)
  rw [hs_inf, lintegral_add_left hm1] at hmono
  have hψ_lt_top : (∫⁻ x in s, ENNReal.ofReal ((Dmax / 2) * ψ x)) < ⊤ := by
    have hint_c : Integrable (fun x ↦ (Dmax / 2) * ψ x) volume := hψ_int.const_mul _
    refine (setLIntegral_le_lintegral s _).trans_lt ?_
    have heq : (∫⁻ x, ENNReal.ofReal ((Dmax / 2) * ψ x)) =
        ∫⁻ x, ‖(Dmax / 2) * ψ x‖ₑ := by
      refine lintegral_congr fun x ↦ ?_
      have hnn : 0 ≤ (Dmax / 2) * ψ x := mul_nonneg (half_pos hDmax_pos).le (hψ_pos x).le
      exact (Real.eNorm_eq_ofReal hnn).symm
    rw [heq]
    exact hint_c.hasFiniteIntegral
  have h2_top : (∫⁻ x in s, ENNReal.ofReal ((1 / 2) * (D x * ψ x)⁻¹)) = ⊤ := by
    by_contra hne_top
    have hlt : (∫⁻ x in s, ENNReal.ofReal ((Dmax / 2) * ψ x)) +
        (∫⁻ x in s, ENNReal.ofReal ((1 / 2) * (D x * ψ x)⁻¹)) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hψ_lt_top, lt_top_iff_ne_top.mpr hne_top⟩
    exact lt_irrefl ⊤ (lt_of_le_of_lt hmono hlt)
  have hle_orig : (∫⁻ x in s, ENNReal.ofReal ((1 / 2) * (D x * ψ x)⁻¹)) ≤
      ∫⁻ x in s, ENNReal.ofReal ((D x * ψ x)⁻¹) := by
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 ≤ (D x * ψ x)⁻¹ := inv_nonneg.mpr (mul_pos (hD_pos x) (hψ_pos x)).le
    linarith
  exact eq_top_iff.mpr (h2_top ▸ hle_orig)

/-- Sufficient criterion for Feller's non-explosion / infinite-scale condition at $\pm\infty$: if
$0 < D(x) \le D_{\max}$ on $\mathbb{R}$ and $\psi : \mathbb{R} \to (0, \infty)$ is measurable and
integrable on $\mathbb{R}$, then `HasInfiniteFickianScaleAtInfty D ψ` holds. -/
theorem hasInfiniteFickianScaleAtInfty_of_bddAbove {D ψ : ℝ → ℝ} {Dmax : ℝ}
    (hD_pos : ∀ x, 0 < D x) (hD_le : ∀ x, D x ≤ Dmax)
    (hψ_meas : Measurable ψ) (hψ_pos : ∀ x, 0 < ψ x) (hψ_int : Integrable ψ volume) :
    HasInfiniteFickianScaleAtInfty D ψ :=
  ⟨setLIntegral_inv_mul_eq_top_of_bddAbove (by rw [setLIntegral_one, Real.volume_Ioi])
      hD_pos hD_le hψ_meas hψ_pos hψ_int,
    setLIntegral_inv_mul_eq_top_of_bddAbove (by rw [setLIntegral_one, Real.volume_Iio])
      hD_pos hD_le hψ_meas hψ_pos hψ_int⟩

end LineStationary

end ProbabilityTheory
