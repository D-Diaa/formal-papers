module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Directed Polymers, the Cole–Hopf Transform, and the Kardar–Parisi–Zhang Equation

This module formalizes the exact Cole–Hopf linearization between the Kardar–Parisi–Zhang (KPZ)
growth equation and the multiplicative stochastic/random-potential heat equation (SHE), Galilean
shear covariance, the fundamental viscous parabolic profile, directed polymer quenched and annealed
free-energy bounds, and Gaussian semigroup propagation of linear tilts:

1. **Cole–Hopf transforms and PDE residuals**: `coleHopfExponent`, `coleHopfHeight`,
   `coleHopfPartition`, `kpzResidual`, `sheResidual`, and `SolvesKPZAt`/`On`, `SolvesSHEAt`/`On`.
2. **Cole–Hopf bijection and PDE residual intertwining**: two-sided inverse laws and exact
   residual intertwining yielding `SolvesKPZAt ↔ SolvesSHEAt` equivalences.
3. **Galilean shear symmetry and fundamental parabolic KPZ profile**: `kpzGalileanShear`
   covariance for $C^2(\mathbb{R}^2)$ profiles, `kpzFundamentalParabolic` on $(0, \infty) \times
   \mathbb{R}$, and `[Nontrivial]` positive/negative KPZ and SHE witnesses.
4. **Directed polymer free energies and Gaussian linear-tilt travelling wave**: mean-energy and
   quenched-to-annealed Jensen bounds, log-partition convexity, `[Nontrivial]` `Bool × Bool` gap
   witnesses, and `coleHopfGaussianPropagate` producing $\theta x + \frac{\lambda}{2}\theta^2 t$.

## Main declarations

- `ProbabilityTheory.coleHopfExponent`, `ProbabilityTheory.coleHopfExponent_def`,
  `ProbabilityTheory.coleHopfExponent_ne_zero`, `ProbabilityTheory.coleHopfHeight`,
  `ProbabilityTheory.coleHopfPartition`, `ProbabilityTheory.coleHopfPartition_pos`,
  `ProbabilityTheory.coleHopfHeight_coleHopfPartition`,
  `ProbabilityTheory.coleHopfPartition_coleHopfHeight`: Cole–Hopf exponent, height and partition
  transforms, and two-sided inverse laws.
- `ProbabilityTheory.kpzResidual`, `ProbabilityTheory.sheResidual`,
  `ProbabilityTheory.SolvesKPZAt`, `ProbabilityTheory.SolvesKPZOn`,
  `ProbabilityTheory.SolvesSHEAt`, `ProbabilityTheory.SolvesSHEOn`,
  `ProbabilityTheory.sheResidual_coleHopfPartition`,
  `ProbabilityTheory.solvesSHEAt_coleHopfPartition_iff`,
  `ProbabilityTheory.kpzResidual_coleHopfHeight`,
  `ProbabilityTheory.solvesKPZAt_coleHopfHeight_iff`: KPZ and multiplicative heat residuals,
  solution predicates, and exact Cole–Hopf PDE intertwining.
- `ProbabilityTheory.kpzGalileanShear`, `ProbabilityTheory.shearedPotential`,
  `ProbabilityTheory.kpzResidual_kpzGalileanShear`,
  `ProbabilityTheory.solvesKPZAt_kpzGalileanShear_iff`,
  `ProbabilityTheory.kpzFundamentalParabolic`,
  `ProbabilityTheory.kpzResidual_kpzFundamentalParabolic_eq_zero`,
  `ProbabilityTheory.solvesKPZAt_kpzFundamentalParabolic`,
  `ProbabilityTheory.solvesKPZOn_kpzFundamentalParabolic`,
  `ProbabilityTheory.not_solvesKPZAt_add`: Galilean shear covariance, fundamental viscous parabolic
  profile, and nontrivial positive and negative KPZ/SHE solution witnesses.
- `ProbabilityTheory.polymerPartition`, `ProbabilityTheory.quenchedPolymerFreeEnergy`,
  `ProbabilityTheory.annealedPolymerFreeEnergy`,
  `ProbabilityTheory.integral_le_quenchedPolymerFreeEnergy`,
  `ProbabilityTheory.quenchedPolymerFreeEnergy_le_annealedPolymerFreeEnergy`,
  `ProbabilityTheory.convexOn_univ_integral_log_polymerPartition`,
  `ProbabilityTheory.HasZeroPolymerAnnealedGap`,
  `ProbabilityTheory.quenchedPolymerFreeEnergy_lt_annealedPolymerFreeEnergy_bool`,
  `ProbabilityTheory.coleHopfGaussianPropagate`,
  `ProbabilityTheory.coleHopfGaussianPropagate_linear_eq`,
  `ProbabilityTheory.kpzResidual_linearTiltWave_eq_zero`,
  `ProbabilityTheory.solvesKPZAt_linearTiltWave`: directed polymer free-energy bounds, log-partition
  convexity, nontrivial strict annealed-gap witnesses, and Cole–Hopf Gaussian propagation of linear
  tilts.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Cole–Hopf transforms, KPZ and multiplicative heat residuals, and PDE solution predicates -/

section ColeHopfDefs

/-- The Cole–Hopf exponential tilting parameter $\alpha_{\mathrm{CH}}(\nu, \lambda) =
\frac{\lambda}{2\nu}$ for viscosity $\nu$ and KPZ nonlinearity $\lambda$. -/
noncomputable def coleHopfExponent (ν lam : ℝ) : ℝ :=
  lam / (2 * ν)

/-- Definitional expansion of `coleHopfExponent`. -/
lemma coleHopfExponent_def (ν lam : ℝ) : coleHopfExponent ν lam = lam / (2 * ν) := rfl

/-- For nonzero viscosity $\nu \ne 0$ and nonzero KPZ coupling $\lambda \ne 0$, the Cole–Hopf
exponent $\frac{\lambda}{2\nu}$ is nonzero. -/
theorem coleHopfExponent_ne_zero {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0) :
    coleHopfExponent ν lam ≠ 0 :=
  div_ne_zero hlam (mul_ne_zero two_ne_zero hν)

/-- The Cole–Hopf height transform $\mathcal{H}_{\nu, \lambda}(Z)(t, x) =
\frac{2\nu}{\lambda}\log Z(t, x)$ mapping a positive partition function `Z` to a KPZ height
profile. -/
noncomputable def coleHopfHeight (ν lam : ℝ) (Z : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * ν / lam * Real.log (Z t x)

/-- Function-level unfolding of `coleHopfHeight`. -/
lemma coleHopfHeight_def (ν lam : ℝ) (Z : ℝ → ℝ → ℝ) :
    coleHopfHeight ν lam Z = fun t x ↦ 2 * ν / lam * Real.log (Z t x) := rfl

/-- Pointwise evaluation formula for `coleHopfHeight`. -/
@[grind =]
lemma coleHopfHeight_apply (ν lam : ℝ) (Z : ℝ → ℝ → ℝ) (t x : ℝ) :
    coleHopfHeight ν lam Z t x = 2 * ν / lam * Real.log (Z t x) := rfl

/-- The inverse Cole–Hopf partition transform
$\mathcal{Z}_{\nu, \lambda}(h)(t, x) = \exp\bigl(\frac{\lambda}{2\nu} h(t, x)\bigr)$ mapping a
height profile `h` to a strictly positive multiplicative-heat partition function. -/
noncomputable def coleHopfPartition (ν lam : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (lam / (2 * ν) * h t x)

/-- Function-level unfolding of `coleHopfPartition`. -/
lemma coleHopfPartition_def (ν lam : ℝ) (h : ℝ → ℝ → ℝ) :
    coleHopfPartition ν lam h = fun t x ↦ Real.exp (lam / (2 * ν) * h t x) := rfl

/-- Pointwise evaluation formula for `coleHopfPartition`. -/
@[grind =]
lemma coleHopfPartition_apply (ν lam : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    coleHopfPartition ν lam h t x = Real.exp (lam / (2 * ν) * h t x) := rfl

/-- The inverse Cole–Hopf partition function $\mathcal{Z}_{\nu, \lambda}(h)(t, x)$ is strictly
positive everywhere. -/
theorem coleHopfPartition_pos (ν lam : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    0 < coleHopfPartition ν lam h t x :=
  Real.exp_pos _

/-- Left-inverse identity for the Cole–Hopf transform: when $\nu \ne 0$ and $\lambda \ne 0$,
$\mathcal{H}_{\nu, \lambda}(\mathcal{Z}_{\nu, \lambda}(h)) = h$ for every height profile `h`. -/
@[simp, grind =]
theorem coleHopfHeight_coleHopfPartition {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (h : ℝ → ℝ → ℝ) :
    coleHopfHeight ν lam (coleHopfPartition ν lam h) = h := by
  ext t x; rw [coleHopfHeight_apply, coleHopfPartition_apply, Real.log_exp]; field_simp [hν, hlam]

/-- Pointwise left-inverse identity for the Cole–Hopf transform when $\nu \ne 0$ and
$\lambda \ne 0$. -/
@[grind =]
theorem coleHopfHeight_coleHopfPartition_apply {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    coleHopfHeight ν lam (coleHopfPartition ν lam h) t x = h t x :=
  congr_fun₂ (coleHopfHeight_coleHopfPartition hν hlam h) t x

/-- Right-inverse identity for the Cole–Hopf transform on positive partition functions: when
$\nu \ne 0$, $\lambda \ne 0$, and $0 < Z(t, x)$,
$\mathcal{Z}_{\nu, \lambda}(\mathcal{H}_{\nu, \lambda}(Z))(t, x) = Z(t, x)$. -/
theorem coleHopfPartition_coleHopfHeight {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    {Z : ℝ → ℝ → ℝ} {t x : ℝ} (hZ : 0 < Z t x) :
    coleHopfPartition ν lam (coleHopfHeight ν lam Z) t x = Z t x := by
  rw [coleHopfPartition_apply, coleHopfHeight_apply]
  have halg : lam / (2 * ν) * (2 * ν / lam * Real.log (Z t x)) = Real.log (Z t x) := by
    field_simp [hν, hlam]
  rw [halg, Real.exp_log hZ]

/-- The Kardar–Parisi–Zhang (KPZ) PDE residual
$\partial_t h(t, x) - \nu\,\partial_x^2 h(t, x) - \frac{\lambda}{2}(\partial_x h(t, x))^2 -
\xi(t, x)$ at space-time point `(t, x)`. -/
noncomputable def kpzResidual (ν lam : ℝ) (ξ h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ h s x) t - ν * deriv (deriv (h t)) x - lam / 2 * (deriv (h t) x) ^ 2 - ξ t x

/-- Definitional expansion of `kpzResidual`. -/
lemma kpzResidual_def (ν lam : ℝ) (ξ h : ℝ → ℝ → ℝ) (t x : ℝ) :
    kpzResidual ν lam ξ h t x =
      deriv (fun s ↦ h s x) t - ν * deriv (deriv (h t)) x -
        lam / 2 * (deriv (h t) x) ^ 2 - ξ t x := rfl

/-- The multiplicative heat (SHE) PDE residual
$\partial_t Z(t, x) - \nu\,\partial_x^2 Z(t, x) - \frac{\lambda}{2\nu}\xi(t, x) Z(t, x)$ at
space-time point `(t, x)`. -/
noncomputable def sheResidual (ν lam : ℝ) (ξ Z : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ Z s x) t - ν * deriv (deriv (Z t)) x - lam / (2 * ν) * ξ t x * Z t x

/-- Definitional expansion of `sheResidual`. -/
lemma sheResidual_def (ν lam : ℝ) (ξ Z : ℝ → ℝ → ℝ) (t x : ℝ) :
    sheResidual ν lam ξ Z t x =
      deriv (fun s ↦ Z s x) t - ν * deriv (deriv (Z t)) x - lam / (2 * ν) * ξ t x * Z t x := rfl

/-- `SolvesKPZAt ν lam ξ h t x` states that `h` has zero KPZ residual at `(t, x)`. -/
def SolvesKPZAt (ν lam : ℝ) (ξ h : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  kpzResidual ν lam ξ h t x = 0

/-- Definitional equality for `SolvesKPZAt`. -/
lemma solvesKPZAt_def (ν lam : ℝ) (ξ h : ℝ → ℝ → ℝ) (t x : ℝ) :
    SolvesKPZAt ν lam ξ h t x = (kpzResidual ν lam ξ h t x = 0) := rfl

/-- Characterization of `SolvesKPZAt` as vanishing of `kpzResidual` at `(t, x)`. -/
@[simp, grind =]
lemma solvesKPZAt_iff {ν lam : ℝ} {ξ h : ℝ → ℝ → ℝ} {t x : ℝ} :
    SolvesKPZAt ν lam ξ h t x ↔ kpzResidual ν lam ξ h t x = 0 := Iff.rfl

/-- `SolvesKPZOn ν lam ξ h U` states that `h` satisfies the KPZ equation at every `(t, x) ∈ U`. -/
def SolvesKPZOn (ν lam : ℝ) (ξ h : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, SolvesKPZAt ν lam ξ h p.1 p.2

/-- Definitional equality for `SolvesKPZOn`. -/
lemma solvesKPZOn_def (ν lam : ℝ) (ξ h : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesKPZOn ν lam ξ h U = ∀ p ∈ U, SolvesKPZAt ν lam ξ h p.1 p.2 := rfl

/-- Characterization of `SolvesKPZOn` as vanishing of `kpzResidual` at every point of `U`. -/
@[simp, grind =]
lemma solvesKPZOn_iff {ν lam : ℝ} {ξ h : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} :
    SolvesKPZOn ν lam ξ h U ↔ ∀ p ∈ U, kpzResidual ν lam ξ h p.1 p.2 = 0 := Iff.rfl

/-- `SolvesSHEAt ν lam ξ Z t x` states that `Z` has zero multiplicative-heat residual at
`(t, x)`. -/
def SolvesSHEAt (ν lam : ℝ) (ξ Z : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  sheResidual ν lam ξ Z t x = 0

/-- Definitional equality for `SolvesSHEAt`. -/
lemma solvesSHEAt_def (ν lam : ℝ) (ξ Z : ℝ → ℝ → ℝ) (t x : ℝ) :
    SolvesSHEAt ν lam ξ Z t x = (sheResidual ν lam ξ Z t x = 0) := rfl

/-- Characterization of `SolvesSHEAt` as vanishing of `sheResidual` at `(t, x)`. -/
@[simp, grind =]
lemma solvesSHEAt_iff {ν lam : ℝ} {ξ Z : ℝ → ℝ → ℝ} {t x : ℝ} :
    SolvesSHEAt ν lam ξ Z t x ↔ sheResidual ν lam ξ Z t x = 0 := Iff.rfl

/-- `SolvesSHEOn ν lam ξ Z U` states that `Z` satisfies the multiplicative heat equation at every
`(t, x) ∈ U`. -/
def SolvesSHEOn (ν lam : ℝ) (ξ Z : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, SolvesSHEAt ν lam ξ Z p.1 p.2

/-- Definitional equality for `SolvesSHEOn`. -/
lemma solvesSHEOn_def (ν lam : ℝ) (ξ Z : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesSHEOn ν lam ξ Z U = ∀ p ∈ U, SolvesSHEAt ν lam ξ Z p.1 p.2 := rfl

/-- Characterization of `SolvesSHEOn` as vanishing of `sheResidual` at every point of `U`. -/
@[simp, grind =]
lemma solvesSHEOn_iff {ν lam : ℝ} {ξ Z : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} :
    SolvesSHEOn ν lam ξ Z U ↔ ∀ p ∈ U, sheResidual ν lam ξ Z p.1 p.2 = 0 := Iff.rfl

end ColeHopfDefs

/-! ### Exact Cole–Hopf PDE residual intertwining -/

section ColeHopfIntertwining

/-- **Forward Cole–Hopf PDE residual intertwining**: if `s ↦ h s x` is differentiable at `t`,
`h t` is differentiable on a neighborhood of `x`, and `deriv (h t)` is differentiable at `x`, then
for $\nu \ne 0$,
$\mathcal{R}^{\mathrm{SHE}}_{\nu, \lambda, \xi}(\mathcal{Z}_{\nu, \lambda}(h))(t, x) =
\frac{\lambda}{2\nu}\,\mathcal{Z}_{\nu, \lambda}(h)(t, x)\,
\mathcal{R}^{\mathrm{KPZ}}_{\nu, \lambda, \xi}(h)(t, x)$. -/
theorem sheResidual_coleHopfPartition {ν lam : ℝ} (hν : ν ≠ 0) (ξ h : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y)
    (hxx : DifferentiableAt ℝ (deriv (h t)) x) :
    sheResidual ν lam ξ (coleHopfPartition ν lam h) t x =
      lam / (2 * ν) * coleHopfPartition ν lam h t x * kpzResidual ν lam ξ h t x := by
  have hZt : HasDerivAt (fun s ↦ coleHopfPartition ν lam h s x)
      (coleHopfPartition ν lam h t x * ((lam / (2 * ν)) * deriv (fun s ↦ h s x) t)) t := by
    change HasDerivAt (fun s ↦ Real.exp ((lam / (2 * ν)) * h s x)) _ t
    exact (ht.hasDerivAt.const_mul (lam / (2 * ν))).exp
  have hZy_ev : deriv (coleHopfPartition ν lam h t) =ᶠ[𝓝 x]
      fun y ↦ coleHopfPartition ν lam h t y * ((lam / (2 * ν)) * deriv (h t) y) := by
    filter_upwards [hx] with y hy
    have hd : HasDerivAt (coleHopfPartition ν lam h t)
        (coleHopfPartition ν lam h t y * ((lam / (2 * ν)) * deriv (h t) y)) y := by
      change HasDerivAt (fun z ↦ Real.exp ((lam / (2 * ν)) * h t z)) _ y
      exact (hy.hasDerivAt.const_mul (lam / (2 * ν))).exp
    exact hd.deriv
  have hZx : HasDerivAt (coleHopfPartition ν lam h t)
      (coleHopfPartition ν lam h t x * ((lam / (2 * ν)) * deriv (h t) x)) x := by
    change HasDerivAt (fun z ↦ Real.exp ((lam / (2 * ν)) * h t z)) _ x
    exact (hx.self_of_nhds.hasDerivAt.const_mul (lam / (2 * ν))).exp
  have hZxx : HasDerivAt (deriv (coleHopfPartition ν lam h t))
      (coleHopfPartition ν lam h t x * ((lam / (2 * ν)) * deriv (h t) x) *
          ((lam / (2 * ν)) * deriv (h t) x) +
        coleHopfPartition ν lam h t x * ((lam / (2 * ν)) * deriv (deriv (h t)) x)) x := by
    rw [EventuallyEq.hasDerivAt_iff hZy_ev]
    exact hZx.mul (hxx.hasDerivAt.const_mul (lam / (2 * ν)))
  rw [sheResidual_def, kpzResidual_def, hZt.deriv, hZxx.deriv]
  field_simp [hν]; ring

/-- Pointwise equivalence between SHE for $\mathcal{Z}_{\nu, \lambda}(h)$ and KPZ for `h` when
$\nu \ne 0$ and $\lambda \ne 0$. -/
theorem solvesSHEAt_coleHopfPartition_iff {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (ξ h : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y)
    (hxx : DifferentiableAt ℝ (deriv (h t)) x) :
    SolvesSHEAt ν lam ξ (coleHopfPartition ν lam h) t x ↔ SolvesKPZAt ν lam ξ h t x := by
  rw [solvesSHEAt_iff, solvesKPZAt_iff, sheResidual_coleHopfPartition hν ξ h ht hx hxx]
  exact mul_eq_zero_iff_left
    (mul_ne_zero (coleHopfExponent_ne_zero hν hlam) (coleHopfPartition_pos ν lam h t x).ne')

/-- **Reverse Cole–Hopf PDE residual intertwining**: if `Z t` is positive and differentiable on a
neighborhood of `x`, `s ↦ Z s x` is differentiable at `t`, and `deriv (Z t)` is differentiable at
`x`, then for $\nu \ne 0$ and $\lambda \ne 0$,
$\mathcal{R}^{\mathrm{KPZ}}_{\nu, \lambda, \xi}(\mathcal{H}_{\nu, \lambda}(Z))(t, x) =
\frac{2\nu}{\lambda\, Z(t, x)}\,\mathcal{R}^{\mathrm{SHE}}_{\nu, \lambda, \xi}(Z)(t, x)$. -/
theorem kpzResidual_coleHopfHeight {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (ξ Z : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ Z s x) t)
    (hx_pos : ∀ᶠ y in 𝓝 x, 0 < Z t y)
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Z t) y)
    (hxx : DifferentiableAt ℝ (deriv (Z t)) x) :
    kpzResidual ν lam ξ (coleHopfHeight ν lam Z) t x =
      2 * ν / (lam * Z t x) * sheResidual ν lam ξ Z t x := by
  have hZ_pos : 0 < Z t x := hx_pos.self_of_nhds
  have hht : HasDerivAt (fun s ↦ coleHopfHeight ν lam Z s x)
      ((2 * ν / lam) * (deriv (fun s ↦ Z s x) t / Z t x)) t := by
    change HasDerivAt (fun s ↦ (2 * ν / lam) * Real.log (Z s x)) _ t
    exact (ht.hasDerivAt.log hZ_pos.ne').const_mul (2 * ν / lam)
  have hhy_ev : deriv (coleHopfHeight ν lam Z t) =ᶠ[𝓝 x]
      fun y ↦ (2 * ν / lam) * (deriv (Z t) y / Z t y) := by
    filter_upwards [hx_pos, hx] with y hy_pos hy
    have hd : HasDerivAt (coleHopfHeight ν lam Z t)
        ((2 * ν / lam) * (deriv (Z t) y / Z t y)) y := by
      change HasDerivAt (fun z ↦ (2 * ν / lam) * Real.log (Z t z)) _ y
      exact (hy.hasDerivAt.log hy_pos.ne').const_mul (2 * ν / lam)
    exact hd.deriv
  have hhx : deriv (coleHopfHeight ν lam Z t) x =
      (2 * ν / lam) * (deriv (Z t) x / Z t x) := hhy_ev.self_of_nhds
  have hhxx : HasDerivAt (deriv (coleHopfHeight ν lam Z t))
      ((2 * ν / lam) * ((deriv (deriv (Z t)) x * Z t x -
        deriv (Z t) x * deriv (Z t) x) / (Z t x) ^ 2)) x := by
    rw [EventuallyEq.hasDerivAt_iff hhy_ev]
    exact (hxx.hasDerivAt.fun_div hx.self_of_nhds.hasDerivAt hZ_pos.ne').const_mul (2 * ν / lam)
  rw [kpzResidual_def, sheResidual_def, hht.deriv, hhx, hhxx.deriv]
  have hZ_ne : Z t x ≠ 0 := hZ_pos.ne'
  field_simp [hν, hlam, hZ_ne]; ring

/-- Pointwise equivalence between KPZ for $\mathcal{H}_{\nu, \lambda}(Z)$ and SHE for `Z` when
$\nu \ne 0$, $\lambda \ne 0$, and `Z t` is locally positive near `x`. -/
theorem solvesKPZAt_coleHopfHeight_iff {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (ξ Z : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ Z s x) t)
    (hx_pos : ∀ᶠ y in 𝓝 x, 0 < Z t y)
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Z t) y)
    (hxx : DifferentiableAt ℝ (deriv (Z t)) x) :
    SolvesKPZAt ν lam ξ (coleHopfHeight ν lam Z) t x ↔ SolvesSHEAt ν lam ξ Z t x := by
  rw [solvesKPZAt_iff, solvesSHEAt_iff, kpzResidual_coleHopfHeight hν hlam ξ Z ht hx_pos hx hxx]
  exact mul_eq_zero_iff_left
    (div_ne_zero (mul_ne_zero two_ne_zero hν) (mul_ne_zero hlam hx_pos.self_of_nhds.ne'))

end ColeHopfIntertwining

/-! ### Galilean shear covariance, fundamental parabolic profile, and PDE witnesses -/

section GalileanAndFundamental

/-- Galilean / affine-tilt sheared KPZ height profile
$h_\theta(t, x) = h(t, x + \lambda\theta t) + \theta x + \frac{\lambda}{2}\theta^2 t$. -/
noncomputable def kpzGalileanShear (lam θ : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  h t (x + lam * θ * t) + θ * x + lam / 2 * θ ^ 2 * t

/-- Function-level unfolding of `kpzGalileanShear`. -/
lemma kpzGalileanShear_def (lam θ : ℝ) (h : ℝ → ℝ → ℝ) :
    kpzGalileanShear lam θ h =
      fun t x ↦ h t (x + lam * θ * t) + θ * x + lam / 2 * θ ^ 2 * t := rfl

/-- Pointwise evaluation formula for `kpzGalileanShear`. -/
@[grind =]
lemma kpzGalileanShear_apply (lam θ : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    kpzGalileanShear lam θ h t x = h t (x + lam * θ * t) + θ * x + lam / 2 * θ ^ 2 * t := rfl

/-- At zero tilt $\theta = 0$, `kpzGalileanShear` is the identity on height profiles. -/
@[simp, grind =]
theorem kpzGalileanShear_zero_tilt (lam : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    kpzGalileanShear lam 0 h t x = h t x := by
  simp [kpzGalileanShear_apply]

/-- Galilean-sheared space-time potential $\xi_\theta(t, x) = \xi(t, x + \lambda\theta t)$. -/
def shearedPotential (lam θ : ℝ) (ξ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ξ t (x + lam * θ * t)

/-- Function-level unfolding of `shearedPotential`. -/
lemma shearedPotential_def (lam θ : ℝ) (ξ : ℝ → ℝ → ℝ) :
    shearedPotential lam θ ξ = fun t x ↦ ξ t (x + lam * θ * t) := rfl

/-- Pointwise evaluation formula for `shearedPotential`. -/
@[simp, grind =]
lemma shearedPotential_apply (lam θ : ℝ) (ξ : ℝ → ℝ → ℝ) (t x : ℝ) :
    shearedPotential lam θ ξ t x = ξ t (x + lam * θ * t) := rfl

/-- **Galilean / affine-tilt covariance of the KPZ equation**: for every $C^2(\mathbb{R}^2)$
height profile `h`, slope $\theta \in \mathbb{R}$, and $(t, x) \in \mathbb{R}^2$,
$\mathcal{R}^{\mathrm{KPZ}}_{\nu, \lambda, \xi_\theta}(h_\theta)(t, x) =
\mathcal{R}^{\mathrm{KPZ}}_{\nu, \lambda, \xi}(h)(t, x + \lambda\theta t)$. -/
theorem kpzResidual_kpzGalileanShear (ν lam θ : ℝ) (ξ h : ℝ → ℝ → ℝ)
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (t x : ℝ) :
    kpzResidual ν lam (shearedPotential lam θ ξ) (kpzGalileanShear lam θ h) t x =
      kpzResidual ν lam ξ h t (x + lam * θ * t) := by
  set y := x + lam * θ * t
  have hh1 : ContDiff ℝ 1 (Function.uncurry h) := hh.of_le (by norm_num)
  have hdiff_F : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry h) p :=
    fun p ↦ (hh1.differentiable one_ne_zero) p
  have hslice_c2 : ContDiff ℝ 2 (h t) := by
    exact hh.comp (contDiff_const.prodMk contDiff_id)
  have hslice_d0 : Differentiable ℝ (h t) :=
    (hslice_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hdx_at (z : ℝ) :
      HasDerivAt (kpzGalileanShear lam θ h t) (deriv (h t) (z + lam * θ * t) + θ) z := by
    have hg : HasDerivAt (fun w : ℝ ↦ w + lam * θ * t) 1 z :=
      (hasDerivAt_id' z).add_const (lam * θ * t)
    have h1 : HasDerivAt (fun w : ℝ ↦ h t (w + lam * θ * t))
        (deriv (h t) (z + lam * θ * t)) z := by
      have hc := (hslice_d0 (z + lam * θ * t)).hasDerivAt.comp z hg
      simpa only [Function.comp_def, mul_one] using hc
    have h2 : HasDerivAt (fun w : ℝ ↦ θ * w + lam / 2 * θ ^ 2 * t) θ z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul θ).add_const _
    change HasDerivAt (fun w ↦ h t (w + lam * θ * t) + θ * w + lam / 2 * θ ^ 2 * t) _ z
    simpa only [add_assoc] using HasDerivAt.fun_add h1 h2
  have hdx_eq : deriv (kpzGalileanShear lam θ h t) = fun z ↦ deriv (h t) (z + lam * θ * t) + θ :=
    funext fun z ↦ (hdx_at z).deriv
  have hdxx : deriv (deriv (kpzGalileanShear lam θ h t)) x = deriv (deriv (h t)) y := by
    rw [hdx_eq]
    have hslice_d1 : DifferentiableAt ℝ (deriv (h t)) y := hslice_c2.differentiable_deriv_two y
    have hg : HasDerivAt (fun z : ℝ ↦ z + lam * θ * t) 1 x := (hasDerivAt_id' x).add_const _
    have hc : HasDerivAt (fun z : ℝ ↦ deriv (h t) (z + lam * θ * t))
        (deriv (deriv (h t)) y) x := by
      simpa only [Function.comp_def, mul_one] using hslice_d1.hasDerivAt.comp x hg
    exact (hc.add_const θ).deriv
  have hdt : deriv (fun s ↦ kpzGalileanShear lam θ h s x) t =
      deriv (fun s ↦ h s y) t + lam * θ * deriv (h t) y + lam / 2 * θ ^ 2 := by
    let L := fderiv ℝ (Function.uncurry h) (t, y)
    have hF : HasFDerivAt (Function.uncurry h) L (t, y) := (hdiff_F (t, y)).hasFDerivAt
    have h_s : HasDerivAt (fun s : ℝ ↦ h s y) (L (1, 0)) t := by
      change HasDerivAt (Function.uncurry h ∘ fun s : ℝ ↦ (s, y)) (L (1, 0)) t
      exact HasFDerivAt.comp_hasDerivAt t hF ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    have h_y : HasDerivAt (h t) (L (0, 1)) y := by
      change HasDerivAt (Function.uncurry h ∘ fun z : ℝ ↦ (t, z)) (L (0, 1)) y
      exact HasFDerivAt.comp_hasDerivAt y hF ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))
    have h_shear : HasDerivAt (fun s : ℝ ↦ h s (x + lam * θ * s)) (L (1, lam * θ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ x + lam * θ * s) (lam * θ) t := by
        simpa only [mul_assoc, mul_one] using
          ((hasDerivAt_id' t).const_mul (lam * θ)).const_add x
      change HasDerivAt (Function.uncurry h ∘ fun s : ℝ ↦ (s, x + lam * θ * s)) _ t
      exact HasFDerivAt.comp_hasDerivAt t hF ((hasDerivAt_id' t).prodMk hlin)
    have hL_decomp : L (1, lam * θ) = L (1, 0) + (lam * θ) * L (0, 1) := by
      have hp : ((1, lam * θ) : ℝ × ℝ) = (1, 0) + (lam * θ) • (0, 1) := by ext <;> simp
      rw [hp, map_add, map_smul, smul_eq_mul]
    have h_drift : HasDerivAt (fun s ↦ θ * x + lam / 2 * θ ^ 2 * s) (lam / 2 * θ ^ 2) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ (lam / 2 * θ ^ 2) * s) (lam / 2 * θ ^ 2) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (lam / 2 * θ ^ 2)
      exact hm.const_add (θ * x)
    have htot : HasDerivAt (fun s ↦ kpzGalileanShear lam θ h s x)
        (L (1, lam * θ) + lam / 2 * θ ^ 2) t := by
      change HasDerivAt (fun s ↦ h s (x + lam * θ * s) + θ * x + lam / 2 * θ ^ 2 * s) _ t
      simpa only [add_assoc] using HasDerivAt.fun_add h_shear h_drift
    rw [hL_decomp, ← h_s.deriv, ← h_y.deriv] at htot
    exact htot.deriv
  have hdx_x : deriv (kpzGalileanShear lam θ h t) x = deriv (h t) y + θ := congr_fun hdx_eq x
  rw [kpzResidual_def, kpzResidual_def, shearedPotential_apply, hdt, hdxx, hdx_x]
  dsimp only [y]; ring

/-- Galilean invariance of KPZ solutions: for $C^2(\mathbb{R}^2)$ profiles, `kpzGalileanShear`
solves KPZ with `shearedPotential` at `(t, x)` iff `h` solves KPZ at `(t, x + lam * θ * t)`. -/
theorem solvesKPZAt_kpzGalileanShear_iff (ν lam θ : ℝ) (ξ h : ℝ → ℝ → ℝ)
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (t x : ℝ) :
    SolvesKPZAt ν lam (shearedPotential lam θ ξ) (kpzGalileanShear lam θ h) t x ↔
      SolvesKPZAt ν lam ξ h t (x + lam * θ * t) := by
  rw [solvesKPZAt_iff, solvesKPZAt_iff, kpzResidual_kpzGalileanShear ν lam θ ξ h hh t x]

/-- The viscous parabolic Barenblatt / fundamental heat-kernel KPZ height profile
$h^{\mathrm{fund}}_{x_0}(t, x) = -\frac{\nu}{\lambda}\log t - \frac{(x - x_0)^2}{2\lambda t}$
centered at $x_0 \in \mathbb{R}$. -/
noncomputable def kpzFundamentalParabolic (ν lam x₀ t x : ℝ) : ℝ :=
  -(ν / lam) * Real.log t - (x - x₀) ^ 2 / (2 * lam * t)

/-- Definitional expansion of `kpzFundamentalParabolic`. -/
lemma kpzFundamentalParabolic_def (ν lam x₀ t x : ℝ) :
    kpzFundamentalParabolic ν lam x₀ t x =
      -(ν / lam) * Real.log t - (x - x₀) ^ 2 / (2 * lam * t) := rfl

private lemma hasDerivAt_kpzFundamentalParabolic_space (ν lam x₀ t y : ℝ) :
    HasDerivAt (kpzFundamentalParabolic ν lam x₀ t)
      (-(2 * (y - x₀) / (2 * lam * t))) y := by
  have hsq : HasDerivAt (fun z : ℝ ↦ (z - x₀) ^ 2) (2 * (y - x₀)) y := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
      HasDerivAt.fun_pow ((hasDerivAt_id' y).sub_const x₀) 2
  change HasDerivAt (fun z ↦ -(ν / lam) * Real.log t - (z - x₀) ^ 2 / (2 * lam * t)) _ y
  simpa only [zero_sub] using HasDerivAt.fun_sub
    (hasDerivAt_const y (-(ν / lam) * Real.log t)) (hsq.div_const (2 * lam * t))

/-- For any viscosity $\nu \in \mathbb{R}$, nonzero nonlinearity $\lambda \ne 0$, center $x_0$,
positive time $t > 0$, and spatial coordinate $x \in \mathbb{R}$, the viscous parabolic profile
`kpzFundamentalParabolic` has identically zero homogeneous KPZ residual. -/
theorem kpzResidual_kpzFundamentalParabolic_eq_zero (ν : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kpzResidual ν lam (fun _ _ ↦ 0) (kpzFundamentalParabolic ν lam x₀) t x = 0 := by
  have hdt : HasDerivAt (fun s ↦ kpzFundamentalParabolic ν lam x₀ s x)
      (-(ν / lam) * t⁻¹ - ((x - x₀) ^ 2 / (2 * lam)) * (-(t ^ 2)⁻¹)) t := by
    have h1 := (Real.hasDerivAt_log ht.ne').const_mul (-(ν / lam))
    have h2 := (hasDerivAt_inv ht.ne').const_mul ((x - x₀) ^ 2 / (2 * lam))
    have heq : (fun s ↦ kpzFundamentalParabolic ν lam x₀ s x) =
        fun s ↦ -(ν / lam) * Real.log s - ((x - x₀) ^ 2 / (2 * lam)) * s⁻¹ := by
      ext s; dsimp only [kpzFundamentalParabolic]; ring
    rw [heq]
    exact HasDerivAt.fun_sub h1 h2
  have hdx_eq : deriv (kpzFundamentalParabolic ν lam x₀ t) =
      fun y ↦ -(y - x₀) / (lam * t) := by
    ext y; rw [(hasDerivAt_kpzFundamentalParabolic_space ν lam x₀ t y).deriv]
    field_simp [hlam, ht.ne']
  have hdxx : HasDerivAt (deriv (kpzFundamentalParabolic ν lam x₀ t))
      (-(1 : ℝ) / (lam * t)) x := by
    rw [hdx_eq]
    exact (((hasDerivAt_id' x).sub_const x₀).neg).div_const (lam * t)
  rw [kpzResidual_def, hdt.deriv, hdxx.deriv, hdx_eq]
  field_simp [hlam, ht.ne']; ring

/-- `kpzFundamentalParabolic` solves the homogeneous KPZ equation at every `(t, x)` with `0 < t`
and `lam ≠ 0`. -/
theorem solvesKPZAt_kpzFundamentalParabolic (ν : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x₀ : ℝ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    SolvesKPZAt ν lam (fun _ _ ↦ 0) (kpzFundamentalParabolic ν lam x₀) t x :=
  kpzResidual_kpzFundamentalParabolic_eq_zero ν hlam x₀ ht x

/-- `kpzFundamentalParabolic` solves the homogeneous KPZ equation on the positive-time half-plane
`Set.Ioi 0 ×ˢ Set.univ`. -/
theorem solvesKPZOn_kpzFundamentalParabolic (ν : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x₀ : ℝ) :
    SolvesKPZOn ν lam (fun _ _ ↦ 0) (kpzFundamentalParabolic ν lam x₀)
      (Set.Ioi 0 ×ˢ Set.univ) :=
  fun p hp ↦ solvesKPZAt_kpzFundamentalParabolic ν hlam x₀ hp.1 p.2

/-- Negative witness for `SolvesKPZAt`: the unadjusted linear profile `(t, x) ↦ t + x` fails to
solve homogeneous KPZ whenever $\lambda \ne 2$, because its residual equals $1 - \lambda / 2 \ne 0$.
-/
theorem not_solvesKPZAt_add (ν : ℝ) {lam : ℝ} (hlam : lam ≠ 2) (t x : ℝ) :
    ¬ SolvesKPZAt ν lam (fun _ _ ↦ 0) (fun s y ↦ s + y) t x := by
  rw [solvesKPZAt_iff, kpzResidual_def]
  have hdt : deriv (fun s : ℝ ↦ s + x) t = 1 := ((hasDerivAt_id' t).add_const x).deriv
  have hdx_eq : deriv (fun y : ℝ ↦ t + y) = fun _ ↦ 1 :=
    funext fun y ↦ ((hasDerivAt_id' y).const_add t).deriv
  rw [hdt, hdx_eq, deriv_const]
  exact fun h0 ↦ hlam (by linarith)

/-- Negative witness for `SolvesKPZOn`: on any nonempty space-time set `U`, the unadjusted linear
profile `(t, x) ↦ t + x` fails to solve homogeneous KPZ whenever $\lambda \ne 2$. -/
theorem not_solvesKPZOn_add (ν : ℝ) {lam : ℝ} (hlam : lam ≠ 2) {U : Set (ℝ × ℝ)}
    (hU : U.Nonempty) :
    ¬ SolvesKPZOn ν lam (fun _ _ ↦ 0) (fun s y ↦ s + y) U :=
  let ⟨p, hp⟩ := hU
  fun h ↦ not_solvesKPZAt_add ν hlam p.1 p.2 (h p hp)

/-- Positive witness for `SolvesSHEAt` via Cole–Hopf exponentiation of the fundamental parabolic
profile for $t > 0$. -/
theorem solvesSHEAt_coleHopfPartition_fundamental {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    SolvesSHEAt ν lam (fun _ _ ↦ 0) (coleHopfPartition ν lam (kpzFundamentalParabolic ν lam x₀))
      t x := by
  have hdt : DifferentiableAt ℝ (fun s ↦ kpzFundamentalParabolic ν lam x₀ s x) t := by
    have h1 := ((Real.hasDerivAt_log ht.ne').const_mul (-(ν / lam))).differentiableAt
    have h2 := ((hasDerivAt_inv ht.ne').const_mul ((x - x₀) ^ 2 / (2 * lam))).differentiableAt
    have heq : (fun s ↦ kpzFundamentalParabolic ν lam x₀ s x) =
        fun s ↦ -(ν / lam) * Real.log s - ((x - x₀) ^ 2 / (2 * lam)) * s⁻¹ := by
      ext s; dsimp only [kpzFundamentalParabolic]; ring
    rw [heq]
    exact h1.sub h2
  have hdx_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (kpzFundamentalParabolic ν lam x₀ t) y :=
    Eventually.of_forall fun y ↦
      (hasDerivAt_kpzFundamentalParabolic_space ν lam x₀ t y).differentiableAt
  have hdxx : DifferentiableAt ℝ (deriv (kpzFundamentalParabolic ν lam x₀ t)) x := by
    have hdx_eq : deriv (kpzFundamentalParabolic ν lam x₀ t) =
        fun y ↦ -(2 * (y - x₀) / (2 * lam * t)) :=
      funext fun y ↦ (hasDerivAt_kpzFundamentalParabolic_space ν lam x₀ t y).deriv
    rw [hdx_eq]
    fun_prop
  exact (solvesSHEAt_coleHopfPartition_iff hν hlam _ _ hdt hdx_ev hdxx).mpr
    (solvesKPZAt_kpzFundamentalParabolic ν hlam x₀ ht x)

/-- Positive witness for `SolvesSHEOn`: Cole–Hopf exponentiation of `kpzFundamentalParabolic`
solves the homogeneous multiplicative heat equation on `Set.Ioi 0 ×ˢ Set.univ`. -/
theorem solvesSHEOn_coleHopfPartition_fundamental {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (x₀ : ℝ) :
    SolvesSHEOn ν lam (fun _ _ ↦ 0) (coleHopfPartition ν lam (kpzFundamentalParabolic ν lam x₀))
      (Set.Ioi 0 ×ˢ Set.univ) :=
  fun p hp ↦ solvesSHEAt_coleHopfPartition_fundamental hν hlam x₀ hp.1 p.2

/-- Negative witness for `SolvesSHEAt` on the nontrivial carrier `ℝ → ℝ → ℝ`: the affine profile
`(t, x) ↦ t + 1` has nonzero homogeneous SHE residual `1` everywhere. -/
theorem not_solvesSHEAt_time_linear (ν lam t x : ℝ) :
    ¬ SolvesSHEAt ν lam (fun _ _ ↦ 0) (fun s _ ↦ s + 1) t x := by
  rw [solvesSHEAt_iff, sheResidual_def]
  have hdt : deriv (fun s : ℝ ↦ s + 1) t = 1 := ((hasDerivAt_id' t).add_const 1).deriv
  have hdx : deriv (fun _ : ℝ ↦ t + 1) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  rw [hdt, hdx, deriv_const]
  norm_num

/-- Negative witness for `SolvesSHEOn`: on any nonempty space-time set `U`, the affine profile
`(t, x) ↦ t + 1` fails to solve the homogeneous multiplicative heat equation. -/
theorem not_solvesSHEOn_time_linear (ν lam : ℝ) {U : Set (ℝ × ℝ)} (hU : U.Nonempty) :
    ¬ SolvesSHEOn ν lam (fun _ _ ↦ 0) (fun s _ ↦ s + 1) U :=
  let ⟨p, hp⟩ := hU
  fun h ↦ not_solvesSHEAt_time_linear ν lam p.1 p.2 (h p hp)

end GalileanAndFundamental

/-! ### Directed polymer quenched and annealed free energies and Gaussian travelling wave -/

section DirectedPolymers

/-- The random directed-polymer partition function
$Z_\beta(\omega) = \int_{\Omega_P} \exp(\beta E(\omega, \gamma))\,\mathrm{d}P(\gamma)$
at inverse temperature $\beta$ in disordered environment $\omega \in \Omega_E$. -/
noncomputable def polymerPartition {ΩE ΩP : Type*} [MeasurableSpace ΩP]
    (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) (ω : ΩE) : ℝ :=
  ∫ γ, Real.exp (β * E ω γ) ∂P_path

/-- Function-level unfolding of `polymerPartition`. -/
lemma polymerPartition_def {ΩE ΩP : Type*} [MeasurableSpace ΩP]
    (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) :
    polymerPartition P_path E β = fun ω ↦ ∫ γ, Real.exp (β * E ω γ) ∂P_path := rfl

/-- Pointwise evaluation formula for `polymerPartition`. -/
@[grind =]
lemma polymerPartition_apply {ΩE ΩP : Type*} [MeasurableSpace ΩP]
    (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) (ω : ΩE) :
    polymerPartition P_path E β ω = ∫ γ, Real.exp (β * E ω γ) ∂P_path := rfl

/-- At infinite temperature ($\beta = 0$), the polymer partition function on a path probability
space is identically `1`. -/
@[simp, grind =]
theorem polymerPartition_zero {ΩE ΩP : Type*} [MeasurableSpace ΩP]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path] (E : ΩE → ΩP → ℝ) (ω : ΩE) :
    polymerPartition P_path E 0 ω = 1 := by
  simp [polymerPartition_apply]

/-- The quenched directed-polymer free energy
$F_{\mathrm{qu}}(\beta) = \beta^{-1} \int_{\Omega_E} \log Z_\beta(\omega)\,
\mathrm{d}P_{\mathrm{env}}(\omega)$. -/
noncomputable def quenchedPolymerFreeEnergy {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_env : Measure ΩE) (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) : ℝ :=
  β⁻¹ * ∫ ω, Real.log (polymerPartition P_path E β ω) ∂P_env

/-- Definitional expansion of `quenchedPolymerFreeEnergy`. -/
lemma quenchedPolymerFreeEnergy_def {ΩE ΩP : Type*} [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    (P_env : Measure ΩE) (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) :
    quenchedPolymerFreeEnergy P_env P_path E β =
      β⁻¹ * ∫ ω, Real.log (polymerPartition P_path E β ω) ∂P_env := rfl

/-- The annealed directed-polymer free energy
$F_{\mathrm{ann}}(\beta) = \beta^{-1} \log \int_{\Omega_E} Z_\beta(\omega)\,
\mathrm{d}P_{\mathrm{env}}(\omega)$. -/
noncomputable def annealedPolymerFreeEnergy {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_env : Measure ΩE) (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) : ℝ :=
  β⁻¹ * Real.log (∫ ω, polymerPartition P_path E β ω ∂P_env)

/-- Definitional expansion of `annealedPolymerFreeEnergy`. -/
lemma annealedPolymerFreeEnergy_def {ΩE ΩP : Type*} [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    (P_env : Measure ΩE) (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) :
    annealedPolymerFreeEnergy P_env P_path E β =
      β⁻¹ * Real.log (∫ ω, polymerPartition P_path E β ω ∂P_env) := rfl

private lemma polymerPartition_integrable_slice {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E))
    {M : ℝ} (hEb : ∀ ω γ, |E ω γ| ≤ M) (β : ℝ) (ω : ΩE) :
    Integrable (fun γ ↦ Real.exp (β * E ω γ)) P_path := by
  have hm : Measurable (fun γ ↦ Real.exp (β * E ω γ)) :=
    Real.measurable_exp.comp ((hEm.comp measurable_prodMk_left).const_mul β)
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|β| * M)) (ae_of_all _ fun γ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hEb ω γ) (abs_nonneg β))

private lemma polymerPartition_bounds {ΩE ΩP : Type*} [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E))
    {M : ℝ} (hEb : ∀ ω γ, |E ω γ| ≤ M) (β : ℝ) (ω : ΩE) :
    Real.exp (-(|β| * M)) ≤ polymerPartition P_path E β ω ∧
      polymerPartition P_path E β ω ≤ Real.exp (|β| * M) := by
  have hint := polymerPartition_integrable_slice P_path hEm hEb β ω
  refine ⟨?_, ?_⟩
  · have hlow (γ : ΩP) : Real.exp (-(|β| * M)) ≤ Real.exp (β * E ω γ) := by
      have h1 : |β * E ω γ| ≤ |β| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hEb ω γ) (abs_nonneg β)
      exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (β * E ω γ)])
    have hc := integral_mono (integrable_const _) hint hlow
    simpa only [polymerPartition_apply, integral_const, probReal_univ, one_smul] using hc
  · have hupp (γ : ΩP) : Real.exp (β * E ω γ) ≤ Real.exp (|β| * M) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hEb ω γ) (abs_nonneg β)))
    have hc := integral_mono hint (integrable_const _) hupp
    simpa only [polymerPartition_apply, integral_const, probReal_univ, one_smul] using hc

private lemma stronglyMeasurable_polymerPartition {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E)) (β : ℝ) :
    StronglyMeasurable (polymerPartition P_path E β) := by
  have hjoint : StronglyMeasurable (Function.uncurry fun ω γ ↦ Real.exp (β * E ω γ)) := by
    change StronglyMeasurable (fun p : ΩE × ΩP ↦ Real.exp (β * Function.uncurry E p))
    exact (Real.measurable_exp.comp (hEm.const_mul β)).stronglyMeasurable
  exact hjoint.integral_prod_right

private lemma integrable_log_polymerPartition {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_env : Measure ΩE) [IsProbabilityMeasure P_env]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E))
    {M : ℝ} (hEb : ∀ ω γ, |E ω γ| ≤ M) (β : ℝ) :
    Integrable (fun ω ↦ Real.log (polymerPartition P_path E β ω)) P_env := by
  have hsm : StronglyMeasurable (fun ω ↦ Real.log (polymerPartition P_path E β ω)) :=
    (Real.measurable_log.comp
      (stronglyMeasurable_polymerPartition P_path hEm β).measurable).stronglyMeasurable
  refine Integrable.of_bound hsm.aestronglyMeasurable (|β| * M) (ae_of_all _ fun ω ↦ ?_)
  have hb := polymerPartition_bounds P_path hEm hEb β ω
  have hpos : 0 < polymerPartition P_path E β ω := (Real.exp_pos _).trans_le hb.1
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨by have hl := Real.log_le_log (Real.exp_pos _) hb.1; rwa [Real.log_exp] at hl,
    by have hu := Real.log_le_log hpos hb.2; rwa [Real.log_exp] at hu⟩

/-- **Mean-energy lower bound for the quenched polymer free energy**: for bounded jointly
measurable path energy `E` and inverse temperature $\beta > 0$,
$\int_{\Omega_E} \int_{\Omega_P} E(\omega, \gamma)\,\mathrm{d}P_{\mathrm{path}}(\gamma)\,
\mathrm{d}P_{\mathrm{env}}(\omega) \le F_{\mathrm{qu}}(\beta)$. -/
theorem integral_le_quenchedPolymerFreeEnergy {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_env : Measure ΩE) [IsProbabilityMeasure P_env]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E))
    {M : ℝ} (hEb : ∀ ω γ, |E ω γ| ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∫ ω, (∫ γ, E ω γ ∂P_path) ∂P_env ≤ quenchedPolymerFreeEnergy P_env P_path E β := by
  have hE_slice_int (ω : ΩE) : Integrable (E ω) P_path :=
    Integrable.of_bound (hEm.comp measurable_prodMk_left).aestronglyMeasurable M
      (ae_of_all _ fun γ ↦ by simpa only [Real.norm_eq_abs] using hEb ω γ)
  have hmean_int : Integrable (fun ω ↦ ∫ γ, E ω γ ∂P_path) P_env := by
    refine Integrable.of_bound hEm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ ?_)
    calc
      ‖∫ γ, E ω γ ∂P_path‖ ≤ ∫ γ, ‖E ω γ‖ ∂P_path := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ΩP, M ∂P_path := integral_mono (hE_slice_int ω).norm (integrable_const M)
          fun γ ↦ by simpa only [Real.norm_eq_abs] using hEb ω γ
      _ = M := by simp
  have hpt (ω : ΩE) : β * (∫ γ, E ω γ ∂P_path) ≤ Real.log (polymerPartition P_path E β ω) := by
    have hj : Real.exp (∫ γ, β * E ω γ ∂P_path) ≤ polymerPartition P_path E β ω :=
      convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) ((hE_slice_int ω).const_mul β)
        (polymerPartition_integrable_slice P_path hEm hEb β ω)
    have hl := Real.log_le_log (Real.exp_pos _) hj
    rwa [Real.log_exp, integral_const_mul] at hl
  have hint_le := integral_mono (hmean_int.const_mul β)
    (integrable_log_polymerPartition P_env P_path hEm hEb β) hpt
  rw [integral_const_mul] at hint_le
  rw [quenchedPolymerFreeEnergy_def,
    ← inv_mul_cancel_left₀ hβ.ne' (∫ ω, (∫ γ, E ω γ ∂P_path) ∂P_env)]
  exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hβ.le)

/-- **Quenched-to-annealed Jensen upper bound**: for bounded jointly measurable path energy `E` and
inverse temperature $\beta > 0$, $F_{\mathrm{qu}}(\beta) \le F_{\mathrm{ann}}(\beta)$. -/
theorem quenchedPolymerFreeEnergy_le_annealedPolymerFreeEnergy {ΩE ΩP : Type*}
    [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    (P_env : Measure ΩE) [IsProbabilityMeasure P_env]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E))
    {M : ℝ} (hEb : ∀ ω γ, |E ω γ| ≤ M) {β : ℝ} (hβ : 0 < β) :
    quenchedPolymerFreeEnergy P_env P_path E β ≤ annealedPolymerFreeEnergy P_env P_path E β := by
  set c := Real.exp (-(|β| * M))
  have hc_pos : 0 < c := Real.exp_pos _
  have hZ_int : Integrable (polymerPartition P_path E β) P_env :=
    Integrable.of_bound (stronglyMeasurable_polymerPartition P_path hEm β).aestronglyMeasurable
      (Real.exp (|β| * M)) (ae_of_all _ fun ω ↦ by
        have hb := polymerPartition_bounds P_path hEm hEb β ω
        rw [Real.norm_eq_abs, abs_of_pos (hc_pos.trans_le hb.1)]
        exact hb.2)
  have hconc : ConcaveOn ℝ (Set.Ici c) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset
      (fun _ hx ↦ lt_of_lt_of_le hc_pos hx) (convex_Ici c)
  have hcont_log : ContinuousOn Real.log (Set.Ici c) :=
    Real.continuousOn_log.mono fun _ hx ↦ (lt_of_lt_of_le hc_pos hx).ne'
  have hj := hconc.le_map_integral hcont_log isClosed_Ici
    (ae_of_all _ fun ω ↦ (polymerPartition_bounds P_path hEm hEb β ω).1) hZ_int
    (integrable_log_polymerPartition P_env P_path hEm hEb β)
  rw [quenchedPolymerFreeEnergy_def, annealedPolymerFreeEnergy_def]
  exact mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hβ.le)

/-- **Convexity of the quenched polymer log-partition function**: for bounded jointly measurable
path energy `E`, $\beta \mapsto \int_{\Omega_E} \log Z_\beta(\omega)\,
\mathrm{d}P_{\mathrm{env}}(\omega)$ is convex on $\mathbb{R}$. -/
theorem convexOn_univ_integral_log_polymerPartition {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_env : Measure ΩE) [IsProbabilityMeasure P_env]
    (P_path : Measure ΩP) [IsProbabilityMeasure P_path]
    {E : ΩE → ΩP → ℝ} (hEm : Measurable (Function.uncurry E))
    {M : ℝ} (hEb : ∀ ω γ, |E ω γ| ≤ M) :
    ConvexOn ℝ Set.univ (fun β ↦ ∫ ω, Real.log (polymerPartition P_path E β ω) ∂P_env) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hpt_conv (ω : ΩE) :
      Real.log (polymerPartition P_path E (a * β₁ + b * β₂) ω) ≤
        a * Real.log (polymerPartition P_path E β₁ ω) +
          b * Real.log (polymerPartition P_path E β₂ ω) := by
    have hnorm {β : ℝ} :
        Integrable (fun γ ↦ Real.exp (β * E ω γ -
            Real.log (polymerPartition P_path E β ω))) P_path ∧
          ∫ γ, Real.exp (β * E ω γ - Real.log (polymerPartition P_path E β ω)) ∂P_path = 1 := by
      have hpos : 0 < polymerPartition P_path E β ω :=
        (Real.exp_pos _).trans_le (polymerPartition_bounds P_path hEm hEb β ω).1
      simp_rw [Real.exp_sub, div_eq_mul_inv]
      refine ⟨(polymerPartition_integrable_slice P_path hEm hEb β ω).mul_const _, ?_⟩
      rw [integral_mul_const, Real.exp_log hpos, ← polymerPartition_apply]
      exact mul_inv_cancel₀ hpos.ne'
    obtain ⟨hint₁, hnorm₁⟩ := hnorm (β := β₁)
    obtain ⟨hint₂, hnorm₂⟩ := hnorm (β := β₂)
    set L₁ := Real.log (polymerPartition P_path E β₁ ω)
    set L₂ := Real.log (polymerPartition P_path E β₂ ω)
    set C := a * L₁ + b * L₂
    have hgeom (γ : ΩP) :
        Real.exp ((a * β₁ + b * β₂) * E ω γ - C) ≤
          a * Real.exp (β₁ * E ω γ - L₁) + b * Real.exp (β₂ * E ω γ - L₂) := by
      rw [show (a * β₁ + b * β₂) * E ω γ - C =
          (β₁ * E ω γ - L₁) * a + (β₂ * E ω γ - L₂) * b by dsimp only [C]; ring,
        Real.exp_add, Real.exp_mul _ a, Real.exp_mul _ b]
      exact Real.geom_mean_le_arith_mean2_weighted ha hb
        (Real.exp_nonneg _) (Real.exp_nonneg _) hab
    have hint_combo : Integrable (fun γ ↦ Real.exp ((a * β₁ + b * β₂) * E ω γ - C)) P_path := by
      simp_rw [Real.exp_sub, div_eq_mul_inv]
      exact (polymerPartition_integrable_slice P_path hEm hEb (a * β₁ + b * β₂) ω).mul_const _
    have hle1 : ∫ γ, Real.exp ((a * β₁ + b * β₂) * E ω γ - C) ∂P_path ≤ 1 := by
      calc
        ∫ γ, Real.exp ((a * β₁ + b * β₂) * E ω γ - C) ∂P_path
          ≤ ∫ γ, (a * Real.exp (β₁ * E ω γ - L₁) +
              b * Real.exp (β₂ * E ω γ - L₂)) ∂P_path :=
            integral_mono hint_combo ((hint₁.const_mul a).add (hint₂.const_mul b)) hgeom
        _ = a * (∫ γ, Real.exp (β₁ * E ω γ - L₁) ∂P_path) +
              b * (∫ γ, Real.exp (β₂ * E ω γ - L₂) ∂P_path) := by
            rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b),
              integral_const_mul, integral_const_mul]
        _ = 1 := by rw [hnorm₁, hnorm₂, mul_one, mul_one, hab]
    have hZ_combo_pos : 0 < polymerPartition P_path E (a * β₁ + b * β₂) ω :=
      (Real.exp_pos _).trans_le (polymerPartition_bounds P_path hEm hEb (a * β₁ + b * β₂) ω).1
    have hshift_eq : ∫ γ, Real.exp ((a * β₁ + b * β₂) * E ω γ - C) ∂P_path =
        polymerPartition P_path E (a * β₁ + b * β₂) ω * Real.exp (-C) := by
      simp_rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]; exact integral_mul_const _ _
    rw [hshift_eq] at hle1
    have hlog := Real.log_le_log (mul_pos hZ_combo_pos (Real.exp_pos _)) hle1
    rw [Real.log_mul hZ_combo_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_one] at hlog
    linarith
  have hlog₁ := integrable_log_polymerPartition P_env P_path hEm hEb β₁
  have hlog₂ := integrable_log_polymerPartition P_env P_path hEm hEb β₂
  have hlog_c := integrable_log_polymerPartition P_env P_path hEm hEb (a * β₁ + b * β₂)
  simp only [smul_eq_mul]
  calc
    ∫ ω, Real.log (polymerPartition P_path E (a * β₁ + b * β₂) ω) ∂P_env
      ≤ ∫ ω, (a * Real.log (polymerPartition P_path E β₁ ω) +
          b * Real.log (polymerPartition P_path E β₂ ω)) ∂P_env :=
        integral_mono hlog_c ((hlog₁.const_mul a).add (hlog₂.const_mul b)) hpt_conv
    _ = a * (∫ ω, Real.log (polymerPartition P_path E β₁ ω) ∂P_env) +
          b * (∫ ω, Real.log (polymerPartition P_path E β₂ ω) ∂P_env) := by
        rw [integral_add (hlog₁.const_mul a) (hlog₂.const_mul b),
          integral_const_mul, integral_const_mul]

/-! ### Annealed-gap predicate and nontrivial `Bool × Bool` polymer witnesses -/

/-- `HasZeroPolymerAnnealedGap P_env P_path E β` states that the quenched and annealed directed
polymer free energies coincide at inverse temperature `β`. -/
def HasZeroPolymerAnnealedGap {ΩE ΩP : Type*} [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    (P_env : Measure ΩE) (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) : Prop :=
  quenchedPolymerFreeEnergy P_env P_path E β = annealedPolymerFreeEnergy P_env P_path E β

/-- Definitional equality for `HasZeroPolymerAnnealedGap`. -/
lemma hasZeroPolymerAnnealedGap_def {ΩE ΩP : Type*} [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    (P_env : Measure ΩE) (P_path : Measure ΩP) (E : ΩE → ΩP → ℝ) (β : ℝ) :
    HasZeroPolymerAnnealedGap P_env P_path E β =
      (quenchedPolymerFreeEnergy P_env P_path E β = annealedPolymerFreeEnergy P_env P_path E β) :=
  rfl

/-- Characterization of `HasZeroPolymerAnnealedGap` as equality between quenched and annealed
polymer free energies. -/
@[simp, grind =]
lemma hasZeroPolymerAnnealedGap_iff {ΩE ΩP : Type*} [MeasurableSpace ΩE] [MeasurableSpace ΩP]
    {P_env : Measure ΩE} {P_path : Measure ΩP} {E : ΩE → ΩP → ℝ} {β : ℝ} :
    HasZeroPolymerAnnealedGap P_env P_path E β ↔
      quenchedPolymerFreeEnergy P_env P_path E β = annealedPolymerFreeEnergy P_env P_path E β :=
  Iff.rfl

/-- Any disorder-independent path energy `(ω, γ) ↦ f γ` has zero quenched-to-annealed polymer gap
on any probability environment space. -/
theorem hasZeroPolymerAnnealedGap_of_env_indep {ΩE ΩP : Type*} [MeasurableSpace ΩE]
    [MeasurableSpace ΩP]
    (P_env : Measure ΩE) [IsProbabilityMeasure P_env]
    (P_path : Measure ΩP) (f : ΩP → ℝ) (β : ℝ) :
    HasZeroPolymerAnnealedGap P_env P_path (fun _ γ ↦ f γ) β := by
  rw [hasZeroPolymerAnnealedGap_iff, quenchedPolymerFreeEnergy_def, annealedPolymerFreeEnergy_def]
  simp only [polymerPartition_apply, integral_const, probReal_univ, one_smul]

/-- Strict quenched-below-annealed directed polymer inequality on the nontrivial environment/path
space `Bool × Bool` under uniform measures: for `E ω _ = if ω = true then 1 else -1` and any
`0 < β`, the quenched free energy vanishes while the annealed free energy is strictly positive. -/
theorem quenchedPolymerFreeEnergy_lt_annealedPolymerFreeEnergy_bool {β : ℝ} (hβ : 0 < β) :
    quenchedPolymerFreeEnergy (uniformOn (Set.univ : Set Bool))
        (uniformOn (Set.univ : Set Bool)) (fun ω _ ↦ if ω = true then (1 : ℝ) else -1) β <
      annealedPolymerFreeEnergy (uniformOn (Set.univ : Set Bool))
        (uniformOn (Set.univ : Set Bool)) (fun ω _ ↦ if ω = true then (1 : ℝ) else -1) β := by
  have hZ (ω : Bool) :
      polymerPartition (uniformOn (Set.univ : Set Bool))
        (fun b _ ↦ if b = true then (1 : ℝ) else -1) β ω =
        Real.exp (β * if ω = true then 1 else -1) := by
    rw [polymerPartition_apply, integral_const, probReal_univ, one_smul]
  have hqu : quenchedPolymerFreeEnergy (uniformOn (Set.univ : Set Bool))
      (uniformOn (Set.univ : Set Bool)) (fun ω _ ↦ if ω = true then (1 : ℝ) else -1) β = 0 := by
    rw [quenchedPolymerFreeEnergy_def]; simp_rw [hZ, Real.log_exp]
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_bool, Fintype.sum_bool,
      smul_eq_mul]
    norm_num
  have hann : annealedPolymerFreeEnergy (uniformOn (Set.univ : Set Bool))
      (uniformOn (Set.univ : Set Bool)) (fun ω _ ↦ if ω = true then (1 : ℝ) else -1) β =
        β⁻¹ * Real.log (Real.cosh β) := by
    rw [annealedPolymerFreeEnergy_def]; simp_rw [hZ]
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_bool, Fintype.sum_bool,
      smul_eq_mul]
    simp only [Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    congr 2; rw [Real.cosh_eq]; ring
  rw [hqu, hann]
  exact mul_pos (inv_pos.mpr hβ) (Real.log_pos (Real.one_lt_cosh.mpr hβ.ne'))

/-- Positive witness for `HasZeroPolymerAnnealedGap` on the `[Nontrivial]` environment/path
carrier `Bool × Bool`. -/
theorem exists_hasZeroPolymerAnnealedGap_bool :
    ∃ E : Bool → Bool → ℝ, HasZeroPolymerAnnealedGap (uniformOn (Set.univ : Set Bool))
      (uniformOn (Set.univ : Set Bool)) E 1 :=
  ⟨fun _ γ ↦ if γ = true then 1 else -1,
    hasZeroPolymerAnnealedGap_of_env_indep _ _ (fun γ ↦ if γ = true then 1 else -1) 1⟩

/-- Negative witness for `HasZeroPolymerAnnealedGap` on the `[Nontrivial]` environment/path
carrier `Bool × Bool`. -/
theorem exists_not_hasZeroPolymerAnnealedGap_bool :
    ∃ E : Bool → Bool → ℝ, ¬ HasZeroPolymerAnnealedGap (uniformOn (Set.univ : Set Bool))
      (uniformOn (Set.univ : Set Bool)) E 1 :=
  ⟨fun ω _ ↦ if ω = true then 1 else -1, fun h ↦
    (quenchedPolymerFreeEnergy_lt_annealedPolymerFreeEnergy_bool one_pos).ne
      (hasZeroPolymerAnnealedGap_iff.mp h)⟩

/-! ### Cole–Hopf heat semigroup action on linear tilts -/

/-- Cole–Hopf Gaussian heat-semigroup propagation
$\frac{2\nu}{\lambda}\log \int_{\mathbb{R}} \exp\bigl(\frac{\lambda}{2\nu} h_0(x + y)\bigr)\,
\mathrm{d}\gamma_{0, 2\nu t}(y)$ of an initial height profile `h₀ : ℝ → ℝ` at time `t` and point
`x`, using `Real.toNNReal (2 * ν * t)` as the Gaussian variance parameter. -/
noncomputable def coleHopfGaussianPropagate (ν lam t : ℝ) (h₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ν / lam * Real.log
    (∫ y, Real.exp (lam / (2 * ν) * h₀ (x + y)) ∂gaussianReal 0 (Real.toNNReal (2 * ν * t)))

/-- Definitional expansion of `coleHopfGaussianPropagate`. -/
lemma coleHopfGaussianPropagate_def (ν lam t : ℝ) (h₀ : ℝ → ℝ) (x : ℝ) :
    coleHopfGaussianPropagate ν lam t h₀ x =
      2 * ν / lam * Real.log
        (∫ y, Real.exp (lam / (2 * ν) * h₀ (x + y)) ∂gaussianReal 0 (Real.toNNReal (2 * ν * t))) :=
  rfl

/-- At time $t = 0$, `coleHopfGaussianPropagate` recovers the initial height profile `h₀` whenever
$\nu \ne 0$ and $\lambda \ne 0$. -/
@[simp, grind =]
theorem coleHopfGaussianPropagate_zero_time {ν lam : ℝ} (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (h₀ : ℝ → ℝ) (x : ℝ) :
    coleHopfGaussianPropagate ν lam 0 h₀ x = h₀ x := by
  rw [coleHopfGaussianPropagate_def]
  simp only [mul_zero, Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac, add_zero,
    Real.log_exp]
  field_simp [hν, hlam]

/-- **Cole–Hopf heat semigroup action on linear tilts**: for $\nu > 0$, $\lambda \ne 0$, $t \ge 0$,
slope $\theta \in \mathbb{R}$, and $x \in \mathbb{R}$, propagating the linear initial height
$y \mapsto \theta y$ under $\mathcal{N}(0, 2\nu t)$ produces the exact KPZ travelling wave
$\theta x + \frac{\lambda}{2}\theta^2 t$. -/
theorem coleHopfGaussianPropagate_linear_eq {ν lam t : ℝ} (hν : 0 < ν) (hlam : lam ≠ 0)
    (ht : 0 ≤ t) (θ x : ℝ) :
    coleHopfGaussianPropagate ν lam t (fun y ↦ θ * y) x = θ * x + lam / 2 * θ ^ 2 * t := by
  set α := lam / (2 * ν)
  set v : ℝ≥0 := Real.toNNReal (2 * ν * t)
  have hv_coe : (v : ℝ) = 2 * ν * t := Real.coe_toNNReal (2 * ν * t) (by positivity)
  have hsplit (y : ℝ) : Real.exp (α * (θ * (x + y))) =
      Real.exp (α * θ * x) * Real.exp ((α * θ) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmgf : ∫ y, Real.exp ((α * θ) * y) ∂gaussianReal 0 v =
      Real.exp (v * (α * θ) ^ 2 / 2) := by
    have hm := mgf_gaussianReal (μ := 0) (v := v) (p := gaussianReal 0 v) (X := id)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩ (α * θ)
    simpa only [mgf, id_eq, zero_mul, zero_add] using hm
  rw [coleHopfGaussianPropagate_def]
  simp_rw [show lam / (2 * ν) = α from rfl, show Real.toNNReal (2 * ν * t) = v from rfl, hsplit]
  rw [integral_const_mul, hmgf, ← Real.exp_add, Real.log_exp, hv_coe]
  dsimp only [α]; field_simp [hν.ne', hlam]

/-- The KPZ linear-tilt travelling wave $(t, x) \mapsto \theta x + \frac{\lambda}{2}\theta^2 t$
has zero homogeneous KPZ residual everywhere on $\mathbb{R}^2$. -/
theorem kpzResidual_linearTiltWave_eq_zero (ν lam θ t x : ℝ) :
    kpzResidual ν lam (fun _ _ ↦ 0) (fun s y ↦ θ * y + lam / 2 * θ ^ 2 * s) t x = 0 := by
  have hshear : (fun s y ↦ θ * y + lam / 2 * θ ^ 2 * s) =
      kpzGalileanShear lam θ (fun _ _ ↦ 0) := by ext s y; simp [kpzGalileanShear_apply]
  rw [hshear]
  change kpzResidual ν lam (shearedPotential lam θ (fun _ _ ↦ 0))
    (kpzGalileanShear lam θ (fun _ _ ↦ 0)) t x = 0
  rw [kpzResidual_kpzGalileanShear ν lam θ (fun _ _ ↦ 0) (fun _ _ ↦ 0) contDiff_const t x,
    kpzResidual_def]
  simp

/-- The linear-tilt travelling wave $(t, x) \mapsto \theta x + \frac{\lambda}{2}\theta^2 t$ solves
the homogeneous KPZ equation at every `(t, x) ∈ ℝ × ℝ`. -/
theorem solvesKPZAt_linearTiltWave (ν lam θ t x : ℝ) :
    SolvesKPZAt ν lam (fun _ _ ↦ 0) (fun s y ↦ θ * y + lam / 2 * θ ^ 2 * s) t x :=
  kpzResidual_linearTiltWave_eq_zero ν lam θ t x

end DirectedPolymers

end ProbabilityTheory
