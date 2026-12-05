module

public import PaperLib.Probability.Diffusion.Generator

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Semilinear Terminal Parabolic Equations, Whole-Line Comparison, and Kobylanski Linearization

This module develops the partial-differential analytical foundation for one-dimensional Markovian
backward stochastic differential equations (BSDEs): semilinear backward parabolic residuals built
from `ProbabilityTheory.itoGenerator`, classical terminal-value Cauchy solutions, subsolutions, and
supersolutions on $[0, T] \times \mathbb{R}$, exponential discount gauge covariance, whole-line
comparison and classical bounded-difference uniqueness under degenerate diffusion and linear
coefficient growth, and Kobylanski's exponential linearization for quadratic-gradient drivers
together with closed-form affine travelling waves and separating witnesses.

## Main declarations

* `ProbabilityTheory.bsdeVolGrad`, `ProbabilityTheory.bsdeSemilinearResidual`,
  `ProbabilityTheory.SolvesBSDESemilinearAt`, `ProbabilityTheory.IsClassicalBSDESolution`,
  `ProbabilityTheory.IsClassicalBSDESubsolution`, `ProbabilityTheory.IsClassicalBSDESupersolution`,
  `ProbabilityTheory.isClassicalBSDESolution_iff_sub_and_super`: BSDE volatility gradient,
  semilinear parabolic residual, and classical terminal-value solution/subsolution/supersolution
  predicates on $[0, T] \times \mathbb{R}$.
* `ProbabilityTheory.bsdeDiscountProfile`, `ProbabilityTheory.bsdeDiscountDriver`,
  `ProbabilityTheory.bsdeSemilinearResidual_bsdeDiscountProfile`,
  `ProbabilityTheory.isClassicalBSDESolution_bsdeDiscountProfile_iff`,
  `ProbabilityTheory.le_of_isClassicalBSDESubsolution_of_isClassicalBSDESupersolution`,
  `ProbabilityTheory.le_of_lipschitz_driver_bsde`,
  `ProbabilityTheory.eq_of_isClassicalBSDESolution_of_lipschitz_driver`: exponential discount gauge
  covariance, whole-line semilinear comparison, and Lipschitz classical uniqueness.
* `ProbabilityTheory.quadraticBSDEDriver`, `ProbabilityTheory.kobylanskiLinearDriver`,
  `ProbabilityTheory.kobylanskiExpTransform`, `ProbabilityTheory.kobylanskiLogTransform`,
  `ProbabilityTheory.bsdeSemilinearResidual_kobylanskiExpTransform`,
  `ProbabilityTheory.bsdeSemilinearResidual_kobylanskiLogTransform`,
  `ProbabilityTheory.isClassicalBSDESolution_quadraticBSDEDriver_iff`,
  `ProbabilityTheory.quadraticBSDEAffineWave`,
  `ProbabilityTheory.isClassicalBSDESolution_quadraticBSDEAffineWave`,
  `ProbabilityTheory.not_solvesBSDESemilinearAt_snd`: Kobylanski exponential linearization,
  exact residual/solution intertwining, affine travelling waves, and separating witnesses.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Semilinear backward parabolic residuals and classical terminal-value solutions -/

section SemilinearResidualAndSolutions

/-- Markovian BSDE volatility gradient (diffusion control field) associated with space-time
volatility $\sigma : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and profile
$u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$:
$\mathcal{Z}_\sigma(u)(t, x) = \sigma(t, x)\,\partial_x u(t, x)$. -/
noncomputable def bsdeVolGrad (σ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := σ t x * deriv (u t) x

/-- Definitional equality for `bsdeVolGrad`. -/
lemma bsdeVolGrad_def (σ u : ℝ → ℝ → ℝ) : bsdeVolGrad σ u = fun t x ↦ σ t x * deriv (u t) x := rfl

/-- Pointwise evaluation of `bsdeVolGrad` at $(t, x)$. -/
@[simp, grind =] lemma bsdeVolGrad_apply (σ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeVolGrad σ u t x = σ t x * deriv (u t) x := rfl

/-- Zero volatility yields identically zero BSDE volatility gradient. -/
@[simp] lemma bsdeVolGrad_zero_left (u : ℝ → ℝ → ℝ) : bsdeVolGrad 0 u = 0 := by ext t x; simp

/-- The zero profile has identically zero BSDE volatility gradient. -/
@[simp] lemma bsdeVolGrad_zero_right (σ : ℝ → ℝ → ℝ) : bsdeVolGrad σ 0 = 0 := by
  have hd : deriv (0 : ℝ → ℝ) = 0 := funext fun _ ↦ deriv_const _ (0 : ℝ)
  ext t x; simp [hd]

/-- Spatial constants have identically zero Markovian BSDE volatility gradient. -/
@[simp] theorem bsdeVolGrad_const (σ : ℝ → ℝ → ℝ) (c : ℝ → ℝ) :
    bsdeVolGrad σ (fun t _ ↦ c t) = 0 := by ext t x; simp [deriv_const]

/-- Scalar homogeneity of `ProbabilityTheory.bsdeVolGrad` in the profile argument. -/
theorem bsdeVolGrad_const_mul (σ : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeVolGrad σ (fun s y ↦ c * u s y) t x = c * bsdeVolGrad σ u t x := by
  rw [bsdeVolGrad_apply, bsdeVolGrad_apply, deriv_const_mul_field]; ring

/-- Scalar multiplication homogeneity of `bsdeVolGrad` in the profile argument. -/
lemma bsdeVolGrad_smul (σ : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeVolGrad σ (c • u) t x = c * bsdeVolGrad σ u t x := bsdeVolGrad_const_mul σ c u t x

/-- Negation linearity of `bsdeVolGrad` in the profile argument. -/
@[simp] theorem bsdeVolGrad_neg_right (σ u : ℝ → ℝ → ℝ) :
    bsdeVolGrad σ (-u) = -bsdeVolGrad σ u := by
  ext t x; have h := bsdeVolGrad_smul σ (-1) u t x; rwa [neg_one_smul, neg_one_mul] at h

/-- Negation linearity of `bsdeVolGrad` in the volatility argument. -/
@[simp] theorem bsdeVolGrad_neg_left (σ u : ℝ → ℝ → ℝ) :
    bsdeVolGrad (-σ) u = -bsdeVolGrad σ u := by ext t x; simp

/-- Pointwise additivity of `ProbabilityTheory.bsdeVolGrad` in the profile argument when the
spatial slices are differentiable at $x$. -/
theorem bsdeVolGrad_add (σ : ℝ → ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu₁ : DifferentiableAt ℝ (u₁ t) x) (hu₂ : DifferentiableAt ℝ (u₂ t) x) :
    bsdeVolGrad σ (u₁ + u₂) t x = bsdeVolGrad σ u₁ t x + bsdeVolGrad σ u₂ t x := by
  rw [bsdeVolGrad_apply, bsdeVolGrad_apply, bsdeVolGrad_apply]
  change σ t x * deriv (fun y ↦ u₁ t y + u₂ t y) x = _
  rw [deriv_fun_add hu₁ hu₂]; ring

/-- Pointwise subtraction linearity of `ProbabilityTheory.bsdeVolGrad` in the profile argument when
the spatial slices are differentiable at $x$. -/
theorem bsdeVolGrad_sub (σ : ℝ → ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu₁ : DifferentiableAt ℝ (u₁ t) x) (hu₂ : DifferentiableAt ℝ (u₂ t) x) :
    bsdeVolGrad σ (u₁ - u₂) t x = bsdeVolGrad σ u₁ t x - bsdeVolGrad σ u₂ t x := by
  rw [bsdeVolGrad_apply, bsdeVolGrad_apply, bsdeVolGrad_apply]
  change σ t x * deriv (fun y ↦ u₁ t y - u₂ t y) x = _
  rw [deriv_fun_sub hu₁ hu₂]; ring

/-- Semilinear BSDE parabolic residual of a space-time profile $u : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ with respect to drift $b$, volatility $\sigma$, and Markovian driver $g(t, x, y, z)$:
$\mathcal{R}_{b, \sigma, g}(u)(t, x) = \partial_t u(t, x) +
(\mathcal{A}_{b(t, \cdot), \sigma(t, \cdot)} u(t, \cdot))(x) +
g(t, x, u(t, x), \mathcal{Z}_\sigma(u)(t, x))$. -/
noncomputable def bsdeSemilinearResidual (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x +
    g t x (u t x) (bsdeVolGrad σ u t x)

/-- Definitional equality for `bsdeSemilinearResidual`. -/
lemma bsdeSemilinearResidual_def (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    bsdeSemilinearResidual b σ g u = fun t x ↦
      deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x +
        g t x (u t x) (bsdeVolGrad σ u t x) := rfl

/-- Pointwise evaluation of `bsdeSemilinearResidual` at $(t, x)$. -/
@[simp, grind =] lemma bsdeSemilinearResidual_apply (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeSemilinearResidual b σ g u t x =
      deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x +
        g t x (u t x) (bsdeVolGrad σ u t x) := rfl

/-- Residual of the identically zero profile reduces to the driver evaluated at $(0, 0)$. -/
theorem bsdeSemilinearResidual_zero_profile (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (t x : ℝ) : bsdeSemilinearResidual b σ g 0 t x = g t x 0 0 := by
  simp [bsdeSemilinearResidual_apply, deriv_const t (0 : ℝ)]

/-- Residual of a space-time constant profile $(t, x) \mapsto c$ reduces to $g(t, x, c, 0)$. -/
theorem bsdeSemilinearResidual_const (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (c t x : ℝ) : bsdeSemilinearResidual b σ g (fun _ _ ↦ c) t x = g t x c 0 := by
  simp [bsdeSemilinearResidual_apply, deriv_const]

/-- Residual under the zero driver equals $\partial_t u + \mathcal{A}_{b, \sigma} u$. -/
theorem bsdeSemilinearResidual_zero_driver (b σ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeSemilinearResidual b σ 0 u t x =
      deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x := by
  simp [bsdeSemilinearResidual_apply]

/-- Pointwise solution predicate for the semilinear BSDE parabolic equation:
`SolvesBSDESemilinearAt b σ g u t x` holds when $\mathcal{R}_{b, \sigma, g}(u)(t, x) = 0$. -/
def SolvesBSDESemilinearAt (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (t x : ℝ) : Prop := bsdeSemilinearResidual b σ g u t x = 0

/-- Definitional equality for `SolvesBSDESemilinearAt`. -/
lemma solvesBSDESemilinearAt_def (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (t x : ℝ) : SolvesBSDESemilinearAt b σ g u t x = (bsdeSemilinearResidual b σ g u t x = 0) := rfl

/-- Pointwise characterization of `SolvesBSDESemilinearAt`. -/
@[simp, grind =] lemma solvesBSDESemilinearAt_iff {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} :
    SolvesBSDESemilinearAt b σ g u t x ↔ bsdeSemilinearResidual b σ g u t x = 0 := Iff.rfl

/-- Classical terminal-value solution of the semilinear BSDE Cauchy problem on
$[0, T] \times \mathbb{R}$ with positive maturity $0 < T$ and terminal payoff $\Phi$:
joint continuity on $[0, T] \times \mathbb{R}$, spatial $C^2$ regularity and temporal
differentiability on $(0, T) \times \mathbb{R}$, vanishing semilinear residual on
$(0, T) \times \mathbb{R}$, and terminal trace $u(T, x) = \Phi(x)$ on $\mathbb{R}$. -/
def IsClassicalBSDESolution (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, bsdeSemilinearResidual b σ g u t x = 0) ∧ (∀ x, u T x = Φ x)

/-- Definitional equality for `IsClassicalBSDESolution`. -/
lemma isClassicalBSDESolution_def (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalBSDESolution b σ g Φ T u = (0 < T ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, bsdeSemilinearResidual b σ g u t x = 0) ∧
      (∀ x, u T x = Φ x)) := rfl

/-- Characterization of `IsClassicalBSDESolution`. -/
@[simp, grind =] lemma isClassicalBSDESolution_iff {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalBSDESolution b σ g Φ T u ↔ 0 < T ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, bsdeSemilinearResidual b σ g u t x = 0) ∧
      (∀ x, u T x = Φ x) := Iff.rfl

/-- Classical terminal-value subsolution of the semilinear BSDE Cauchy problem on
$[0, T] \times \mathbb{R}$ ($0 < T$): satisfies $\mathcal{R}_{b, \sigma, g}(u)(t, x) \ge 0$ on
$(0, T) \times \mathbb{R}$ and $u(T, x) \le \Phi(x)$ for all $x \in \mathbb{R}$. -/
def IsClassicalBSDESubsolution (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, 0 ≤ bsdeSemilinearResidual b σ g u t x) ∧ (∀ x, u T x ≤ Φ x)

/-- Definitional equality for `IsClassicalBSDESubsolution`. -/
lemma isClassicalBSDESubsolution_def (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalBSDESubsolution b σ g Φ T u = (0 < T ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, 0 ≤ bsdeSemilinearResidual b σ g u t x) ∧
      (∀ x, u T x ≤ Φ x)) := rfl

/-- Characterization of `IsClassicalBSDESubsolution`. -/
@[simp, grind =] lemma isClassicalBSDESubsolution_iff {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalBSDESubsolution b σ g Φ T u ↔ 0 < T ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, 0 ≤ bsdeSemilinearResidual b σ g u t x) ∧
      (∀ x, u T x ≤ Φ x) := Iff.rfl

/-- Classical terminal-value supersolution of the semilinear BSDE Cauchy problem on
$[0, T] \times \mathbb{R}$ ($0 < T$): satisfies $\mathcal{R}_{b, \sigma, g}(u)(t, x) \le 0$ on
$(0, T) \times \mathbb{R}$ and $\Phi(x) \le u(T, x)$ for all $x \in \mathbb{R}$. -/
def IsClassicalBSDESupersolution (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, bsdeSemilinearResidual b σ g u t x ≤ 0) ∧ (∀ x, Φ x ≤ u T x)

/-- Definitional equality for `IsClassicalBSDESupersolution`. -/
lemma isClassicalBSDESupersolution_def (b σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalBSDESupersolution b σ g Φ T u = (0 < T ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, bsdeSemilinearResidual b σ g u t x ≤ 0) ∧
      (∀ x, Φ x ≤ u T x)) := rfl

/-- Characterization of `IsClassicalBSDESupersolution`. -/
@[simp, grind =] lemma isClassicalBSDESupersolution_iff {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalBSDESupersolution b σ g Φ T u ↔ 0 < T ∧
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, bsdeSemilinearResidual b σ g u t x ≤ 0) ∧
      (∀ x, Φ x ≤ u T x) := Iff.rfl

namespace IsClassicalBSDESolution

variable {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

/-- The maturity horizon $T$ is strictly positive. -/
lemma horizon_pos (h : IsClassicalBSDESolution b σ g Φ T u) : 0 < T := h.1

/-- Joint continuity of $u$ on $[0, T] \times \mathbb{R}$. -/
lemma continuousOn (h : IsClassicalBSDESolution b σ g Φ T u) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := h.2.1

/-- Spatial $C^2$ regularity of $u(t, \cdot)$ for $t \in (0, T)$. -/
lemma contDiffAt_space (h : IsClassicalBSDESolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : ContDiffAt ℝ 2 (u t) x := h.2.2.1 ht x

/-- Temporal differentiability of $s \mapsto u(s, x)$ at $t \in (0, T)$. -/
lemma differentiableAt_time (h : IsClassicalBSDESolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : DifferentiableAt ℝ (fun s ↦ u s x) t := h.2.2.2.1 ht x

/-- Vanishing of the semilinear BSDE residual on $(0, T) \times \mathbb{R}$. -/
lemma residual_eq_zero (h : IsClassicalBSDESolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : bsdeSemilinearResidual b σ g u t x = 0 := h.2.2.2.2.1 ht x

/-- Pointwise semilinear PDE satisfaction on $(0, T) \times \mathbb{R}$. -/
lemma solvesAt (h : IsClassicalBSDESolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : SolvesBSDESemilinearAt b σ g u t x := h.residual_eq_zero ht x

/-- Terminal trace condition $u(T, x) = \Phi(x)$ for all $x \in \mathbb{R}$. -/
lemma terminal_eq (h : IsClassicalBSDESolution b σ g Φ T u) (x : ℝ) : u T x = Φ x := h.2.2.2.2.2 x

/-- Every classical BSDE solution is a classical BSDE subsolution. -/
lemma isSubsolution (h : IsClassicalBSDESolution b σ g Φ T u) :
    IsClassicalBSDESubsolution b σ g Φ T u :=
  ⟨h.horizon_pos, h.continuousOn, h.contDiffAt_space, h.differentiableAt_time,
    fun _ ht x ↦ (h.residual_eq_zero ht x).ge, fun x ↦ (h.terminal_eq x).le⟩

/-- Every classical BSDE solution is a classical BSDE supersolution. -/
lemma isSupersolution (h : IsClassicalBSDESolution b σ g Φ T u) :
    IsClassicalBSDESupersolution b σ g Φ T u :=
  ⟨h.horizon_pos, h.continuousOn, h.contDiffAt_space, h.differentiableAt_time,
    fun _ ht x ↦ (h.residual_eq_zero ht x).le, fun x ↦ (h.terminal_eq x).ge⟩

end IsClassicalBSDESolution

namespace IsClassicalBSDESubsolution

variable {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

/-- The maturity horizon $T$ is strictly positive. -/
lemma horizon_pos (h : IsClassicalBSDESubsolution b σ g Φ T u) : 0 < T := h.1

/-- Joint continuity of the subsolution $u$ on $[0, T] \times \mathbb{R}$. -/
lemma continuousOn (h : IsClassicalBSDESubsolution b σ g Φ T u) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := h.2.1

/-- Spatial $C^2$ regularity of $u(t, \cdot)$ for $t \in (0, T)$. -/
lemma contDiffAt_space (h : IsClassicalBSDESubsolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : ContDiffAt ℝ 2 (u t) x := h.2.2.1 ht x

/-- Temporal differentiability of $s \mapsto u(s, x)$ at $t \in (0, T)$. -/
lemma differentiableAt_time (h : IsClassicalBSDESubsolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : DifferentiableAt ℝ (fun s ↦ u s x) t := h.2.2.2.1 ht x

/-- Nonnegativity of the semilinear BSDE residual on $(0, T) \times \mathbb{R}$. -/
lemma residual_nonneg (h : IsClassicalBSDESubsolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : 0 ≤ bsdeSemilinearResidual b σ g u t x := h.2.2.2.2.1 ht x

/-- Terminal subsolution inequality $u(T, x) \le \Phi(x)$ for all $x \in \mathbb{R}$. -/
lemma terminal_le (h : IsClassicalBSDESubsolution b σ g Φ T u) (x : ℝ) : u T x ≤ Φ x :=
  h.2.2.2.2.2 x

end IsClassicalBSDESubsolution

namespace IsClassicalBSDESupersolution

variable {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

/-- The maturity horizon $T$ is strictly positive. -/
lemma horizon_pos (h : IsClassicalBSDESupersolution b σ g Φ T u) : 0 < T := h.1

/-- Joint continuity of the supersolution $u$ on $[0, T] \times \mathbb{R}$. -/
lemma continuousOn (h : IsClassicalBSDESupersolution b σ g Φ T u) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := h.2.1

/-- Spatial $C^2$ regularity of $u(t, \cdot)$ for $t \in (0, T)$. -/
lemma contDiffAt_space (h : IsClassicalBSDESupersolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : ContDiffAt ℝ 2 (u t) x := h.2.2.1 ht x

/-- Temporal differentiability of $s \mapsto u(s, x)$ at $t \in (0, T)$. -/
lemma differentiableAt_time (h : IsClassicalBSDESupersolution b σ g Φ T u) ⦃t : ℝ⦄
    (ht : t ∈ Ioo 0 T) (x : ℝ) : DifferentiableAt ℝ (fun s ↦ u s x) t := h.2.2.2.1 ht x

/-- Nonpositivity of the semilinear BSDE residual on $(0, T) \times \mathbb{R}$. -/
lemma residual_nonpos (h : IsClassicalBSDESupersolution b σ g Φ T u) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 T)
    (x : ℝ) : bsdeSemilinearResidual b σ g u t x ≤ 0 := h.2.2.2.2.1 ht x

/-- Terminal supersolution inequality $\Phi(x) \le u(T, x)$ for all $x \in \mathbb{R}$. -/
lemma terminal_ge (h : IsClassicalBSDESupersolution b σ g Φ T u) (x : ℝ) : Φ x ≤ u T x :=
  h.2.2.2.2.2 x

end IsClassicalBSDESupersolution

/-- A space-time profile is a classical terminal-value BSDE solution on $[0, T] \times \mathbb{R}$
if and only if it is simultaneously a classical subsolution and a classical supersolution. -/
theorem isClassicalBSDESolution_iff_sub_and_super {b σ : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalBSDESolution b σ g Φ T u ↔
      IsClassicalBSDESubsolution b σ g Φ T u ∧ IsClassicalBSDESupersolution b σ g Φ T u :=
  ⟨fun h ↦ ⟨h.isSubsolution, h.isSupersolution⟩, fun ⟨hsub, hsup⟩ ↦
    ⟨hsub.horizon_pos, hsub.continuousOn, hsub.contDiffAt_space, hsub.differentiableAt_time,
      fun _ ht x ↦ le_antisymm (hsup.residual_nonpos ht x) (hsub.residual_nonneg ht x),
      fun x ↦ le_antisymm (hsub.terminal_le x) (hsup.terminal_ge x)⟩⟩

end SemilinearResidualAndSolutions

/-! ### Exponential discount gauge covariance and whole-line semilinear comparison -/

section DiscountGaugeAndComparison

private lemma exp_discount_cancel (ρ T t y : ℝ) :
    Real.exp (ρ * (T - t)) * (Real.exp (-ρ * (T - t)) * y) = y := by
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : ρ * (T - t) + -ρ * (T - t) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

/-- Exponentially discounted BSDE space-time profile with discount rate $\rho \in \mathbb{R}$ and
maturity $T \in \mathbb{R}$: $u_\rho(t, x) = \exp(-\rho(T - t))\,u(t, x)$. -/
noncomputable def bsdeDiscountProfile (ρ T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-ρ * (T - t)) * u t x

/-- Definitional equality for `bsdeDiscountProfile`. -/
lemma bsdeDiscountProfile_def (ρ T : ℝ) (u : ℝ → ℝ → ℝ) :
    bsdeDiscountProfile ρ T u = fun t x ↦ Real.exp (-ρ * (T - t)) * u t x := rfl

/-- Pointwise evaluation of `bsdeDiscountProfile` at $(t, x)$. -/
@[simp, grind =] lemma bsdeDiscountProfile_apply (ρ T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeDiscountProfile ρ T u t x = Real.exp (-ρ * (T - t)) * u t x := rfl

/-- Zero discount rate leaves a BSDE profile unchanged. -/
@[simp] lemma bsdeDiscountProfile_zero_rate (T : ℝ) (u : ℝ → ℝ → ℝ) :
    bsdeDiscountProfile 0 T u = u := by ext t x; simp

/-- At maturity $t = T$, exponential discounting leaves the profile value unchanged. -/
lemma bsdeDiscountProfile_at_maturity (ρ T : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    bsdeDiscountProfile ρ T u T x = u T x := by simp

/-- Two-sided inverse law for `ProbabilityTheory.bsdeDiscountProfile`: discounting at rate $-\rho$
inverts discounting at rate $\rho$. -/
@[simp, grind =] theorem bsdeDiscountProfile_neg_cancel (ρ T : ℝ) (u : ℝ → ℝ → ℝ) :
    bsdeDiscountProfile (-ρ) T (bsdeDiscountProfile ρ T u) = u := by
  ext t x
  simpa only [bsdeDiscountProfile_apply, neg_neg] using exp_discount_cancel ρ T t (u t x)

/-- Gauge-shifted BSDE driver associated with discount rate $\rho \in \mathbb{R}$ and maturity
$T \in \mathbb{R}$:
$g_\rho(t, x, y, z) = \exp(-\rho(T - t))\,g(t, x, \exp(\rho(T - t)) y, \exp(\rho(T - t)) z)
- \rho y$. -/
noncomputable def bsdeDiscountDriver (ρ T : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) : ℝ :=
  Real.exp (-ρ * (T - t)) *
    g t x (Real.exp (ρ * (T - t)) * y) (Real.exp (ρ * (T - t)) * z) - ρ * y

/-- Definitional equality for `bsdeDiscountDriver`. -/
lemma bsdeDiscountDriver_def (ρ T : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) :
    bsdeDiscountDriver ρ T g = fun t x y z ↦ Real.exp (-ρ * (T - t)) *
      g t x (Real.exp (ρ * (T - t)) * y) (Real.exp (ρ * (T - t)) * z) - ρ * y := rfl

/-- Pointwise evaluation of `bsdeDiscountDriver` at $(t, x, y, z)$. -/
@[simp, grind =] lemma bsdeDiscountDriver_apply (ρ T : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) :
    bsdeDiscountDriver ρ T g t x y z = Real.exp (-ρ * (T - t)) *
      g t x (Real.exp (ρ * (T - t)) * y) (Real.exp (ρ * (T - t)) * z) - ρ * y := rfl

/-- Zero discount rate leaves a BSDE driver unchanged. -/
@[simp] lemma bsdeDiscountDriver_zero_rate (T : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) :
    bsdeDiscountDriver 0 T g = g := by ext t x y z; simp

/-- Two-sided inverse law for `ProbabilityTheory.bsdeDiscountDriver`: shifting by $-\rho$ inverts
shifting by $\rho$. -/
@[simp, grind =] theorem bsdeDiscountDriver_neg_cancel (ρ T : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) :
    bsdeDiscountDriver (-ρ) T (bsdeDiscountDriver ρ T g) = g := by
  ext t x y z
  rw [bsdeDiscountDriver_apply, bsdeDiscountDriver_apply, neg_neg,
    exp_discount_cancel ρ T t y, exp_discount_cancel ρ T t z, mul_sub,
    exp_discount_cancel ρ T t (g t x y z)]
  have hy : Real.exp (ρ * (T - t)) * (ρ * (Real.exp (-ρ * (T - t)) * y)) = ρ * y := by
    calc
      Real.exp (ρ * (T - t)) * (ρ * (Real.exp (-ρ * (T - t)) * y))
          = ρ * (Real.exp (ρ * (T - t)) * (Real.exp (-ρ * (T - t)) * y)) := by ring
      _ = ρ * y := by rw [exp_discount_cancel]
  rw [hy]; ring

/-- Spatial scaling covariance of `ProbabilityTheory.bsdeVolGrad` under exponential time
discounting: $\mathcal{Z}_\sigma(u_\rho)(t, x) = \exp(-\rho(T - t))\,\mathcal{Z}_\sigma(u)(t, x)$
for every profile $u$. -/
@[grind =] theorem bsdeVolGrad_bsdeDiscountProfile (ρ T : ℝ) (σ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    bsdeVolGrad σ (bsdeDiscountProfile ρ T u) t x =
      Real.exp (-ρ * (T - t)) * bsdeVolGrad σ u t x :=
  bsdeVolGrad_const_mul σ (Real.exp (-ρ * (T - t))) u t x

/-- **Exponential discount gauge covariance of the semilinear BSDE residual**: if
$s \mapsto u(s, x)$ is differentiable at $t$, then
$\mathcal{R}_{b, \sigma, g_\rho}(u_\rho)(t, x) =
\exp(-\rho(T - t))\,\mathcal{R}_{b, \sigma, g}(u)(t, x)$. -/
theorem bsdeSemilinearResidual_bsdeDiscountProfile (ρ T : ℝ) (b σ : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    bsdeSemilinearResidual b σ (bsdeDiscountDriver ρ T g) (bsdeDiscountProfile ρ T u) t x =
      Real.exp (-ρ * (T - t)) * bsdeSemilinearResidual b σ g u t x := by
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * (T - s)))
      (Real.exp (-ρ * (T - t)) * ρ) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      simpa only [zero_sub] using HasDerivAt.fun_sub (hasDerivAt_const t T) (hasDerivAt_id' t)
    have hlin : HasDerivAt (fun s : ℝ ↦ -ρ * (T - s)) ρ t := by
      simpa only [neg_mul, mul_neg, mul_one, neg_neg] using hsub.const_mul (-ρ)
    exact hlin.exp
  have hdt : HasDerivAt (fun s ↦ bsdeDiscountProfile ρ T u s x)
      (Real.exp (-ρ * (T - t)) * ρ * u t x +
        Real.exp (-ρ * (T - t)) * deriv (fun s ↦ u s x) t) t := hexp_deriv.mul ht.hasDerivAt
  have hito : itoGenerator (b t) (σ t) (bsdeDiscountProfile ρ T u t) x =
      Real.exp (-ρ * (T - t)) * itoGenerator (b t) (σ t) (u t) x :=
    itoGenerator_const_mul (b t) (σ t) (Real.exp (-ρ * (T - t))) (u t) x
  have hy := exp_discount_cancel ρ T t (u t x)
  have hz : Real.exp (ρ * (T - t)) * bsdeVolGrad σ (bsdeDiscountProfile ρ T u) t x =
      bsdeVolGrad σ u t x := by
    rw [bsdeVolGrad_bsdeDiscountProfile]; exact exp_discount_cancel ρ T t (bsdeVolGrad σ u t x)
  rw [bsdeSemilinearResidual_apply, bsdeSemilinearResidual_apply, hdt.deriv, hito,
    bsdeDiscountDriver_apply, bsdeDiscountProfile_apply, hy, hz]
  ring

private lemma isClassicalBSDESolution_bsdeDiscountProfile {ρ T : ℝ} {b σ : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalBSDESolution b σ g Φ T u) :
    IsClassicalBSDESolution b σ (bsdeDiscountDriver ρ T g) Φ T (bsdeDiscountProfile ρ T u) := by
  refine ⟨hu.horizon_pos, ?_, fun _ ht x ↦ contDiffAt_const.mul (hu.contDiffAt_space ht x),
    ?_, ?_, fun x ↦ by rw [bsdeDiscountProfile_at_maturity, hu.terminal_eq x]⟩
  · have hfac : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-ρ * (T - p.1))) := by fun_prop
    exact hfac.continuousOn.mul hu.continuousOn
  · intro t ht x
    have hexp : DifferentiableAt ℝ (fun s : ℝ ↦ Real.exp (-ρ * (T - s))) t := by fun_prop
    exact hexp.mul (hu.differentiableAt_time ht x)
  · intro t ht x
    rw [bsdeSemilinearResidual_bsdeDiscountProfile ρ T b σ g (hu.differentiableAt_time ht x),
      hu.residual_eq_zero ht x, mul_zero]

/-- Equivalence of classical terminal-value BSDE solutions under exponential discount gauge
transformation: $u$ solves the Cauchy problem for $(b, \sigma, g, \Phi)$ on $[0, T] \times
\mathbb{R}$ if and only if $u_\rho$ solves the Cauchy problem for $(b, \sigma, g_\rho, \Phi)$ on
$[0, T] \times \mathbb{R}$. -/
theorem isClassicalBSDESolution_bsdeDiscountProfile_iff (ρ T : ℝ) (b σ : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalBSDESolution b σ (bsdeDiscountDriver ρ T g) Φ T (bsdeDiscountProfile ρ T u) ↔
      IsClassicalBSDESolution b σ g Φ T u := by
  refine ⟨fun h ↦ ?_, isClassicalBSDESolution_bsdeDiscountProfile⟩
  have h' := isClassicalBSDESolution_bsdeDiscountProfile (ρ := -ρ) h
  rwa [bsdeDiscountDriver_neg_cancel, bsdeDiscountProfile_neg_cancel] at h'

private lemma deriv_time_reverse (T : ℝ) {u : ℝ → ℝ → ℝ} {τ x : ℝ}
    (hd : DifferentiableAt ℝ (fun s ↦ u s x) (T - τ)) :
    DifferentiableAt ℝ (fun s ↦ u (T - s) x) τ ∧
      deriv (fun s ↦ u (T - s) x) τ = -deriv (fun s ↦ u s x) (T - τ) := by
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) τ := by
    simpa only [zero_sub] using HasDerivAt.fun_sub (hasDerivAt_const τ T) (hasDerivAt_id' τ)
  have hc : HasDerivAt (fun s ↦ u (T - s) x) (deriv (fun s ↦ u s x) (T - τ) * (-1)) τ :=
    HasDerivAt.comp (h₂ := fun s ↦ u s x) τ hd.hasDerivAt hsub
  exact ⟨hc.differentiableAt, by rw [hc.deriv]; ring⟩

/-- **Whole-line comparison principle for semilinear terminal BSDEs**: let $u_1$ be a classical
terminal-value subsolution for $(b, \sigma, g_1, \Phi_1)$ and $u_2$ be a classical terminal-value
supersolution for $(b, \sigma, g_2, \Phi_2)$ on $[0, T] \times \mathbb{R}$ ($0 < T$) such that
$\Phi_1 \le \Phi_2$ on $\mathbb{R}$ and $u_1 - u_2$ is bounded above on $[0, T] \times \mathbb{R}$.
Suppose $\frac{1}{2}\sigma(t, x)^2 \le \Lambda(1 + x^2)$, $|b(t, x)| \le \beta(1 + |x|)$,
$g_1(t, x, u_1, \mathcal{Z}_\sigma(u_1)) \le g_2(t, x, u_1, \mathcal{Z}_\sigma(u_1))$, and along
$(u_1, u_2)$ there exist linearization coefficients $c, d$ with $c(t, x) \le \gamma$ and
$|d(t, x)| \le L_z(1 + |x|)$ bounding $g_2(t, x, u_1, \mathcal{Z}_\sigma(u_1)) -
g_2(t, x, u_2, \mathcal{Z}_\sigma(u_2)) \le c(u_1 - u_2) + d(\partial_x u_1 - \partial_x u_2)$ on
$(0, T) \times \mathbb{R}$. Then $u_1(t, x) \le u_2(t, x)$ for all $t \in [0, T]$ and
$x \in \mathbb{R}$. -/
theorem le_of_isClassicalBSDESubsolution_of_isClassicalBSDESupersolution
    {b σ : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ₁ Φ₂ : ℝ → ℝ} {T : ℝ}
    {u₁ u₂ c d : ℝ → ℝ → ℝ} {Lam β γ Lz : ℝ}
    (hu₁ : IsClassicalBSDESubsolution b σ g₁ Φ₁ T u₁)
    (hu₂ : IsClassicalBSDESupersolution b σ g₂ Φ₂ T u₂)
    (hΦ : ∀ x, Φ₁ x ≤ Φ₂ x)
    (hbdd : BddAbove (Function.uncurry (u₁ - u₂) '' (Icc 0 T ×ˢ univ)))
    (hσ : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (1 / 2 : ℝ) * σ t x ^ 2 ≤ Lam * (1 + x ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |b t x| ≤ β * (1 + |x|))
    (hg_cmp : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      g₁ t x (u₁ t x) (bsdeVolGrad σ u₁ t x) ≤ g₂ t x (u₁ t x) (bsdeVolGrad σ u₁ t x))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |d t x| ≤ Lz * (1 + |x|))
    (hg_lin : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      g₂ t x (u₁ t x) (bsdeVolGrad σ u₁ t x) - g₂ t x (u₂ t x) (bsdeVolGrad σ u₂ t x) ≤
        c t x * (u₁ t x - u₂ t x) + d t x * (deriv (u₁ t) x - deriv (u₂ t) x)) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u₁ t x ≤ u₂ t x := by
  let w₁ : ℝ → ℝ → ℝ := fun τ x ↦ u₁ (T - τ) x
  let w₂ : ℝ → ℝ → ℝ := fun τ x ↦ u₂ (T - τ) x
  let aRev : ℝ → ℝ → ℝ := fun τ x ↦ (1 / 2 : ℝ) * σ (T - τ) x ^ 2
  let bRev : ℝ → ℝ → ℝ := fun τ x ↦ b (T - τ) x + d (T - τ) x
  let cRev : ℝ → ℝ → ℝ := fun τ x ↦ c (T - τ) x
  have hIoo : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → T - τ ∈ Ioo 0 T :=
    fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hIcc : ∀ ⦃τ⦄, τ ∈ Icc 0 T → T - τ ∈ Icc 0 T :=
    fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hcont_rev {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)) :
      ContinuousOn (Function.uncurry fun τ x ↦ u (T - τ) x) (Icc 0 T ×ˢ univ) := by
    have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (T - p.1, p.2)) := by fun_prop
    exact hu.comp hmap_cont.continuousOn fun p hp ↦ ⟨hIcc hp.1, mem_univ _⟩
  have hbdd_rev : BddAbove (Function.uncurry (w₁ - w₂) '' (Icc 0 T ×ˢ univ)) := by
    refine hbdd.mono ?_; rintro _ ⟨⟨τ, x⟩, hp, rfl⟩; exact ⟨(T - τ, x), ⟨hIcc hp.1, trivial⟩, rfl⟩
  have hb_rev : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, |bRev τ x| ≤ (|β| + |Lz|) * (1 + |x|) := by
    intro τ hτ x
    have ht := hIoo hτ
    have hpos : 0 ≤ 1 + |x| := by positivity
    calc
      |b (T - τ) x + d (T - τ) x| ≤ |b (T - τ) x| + |d (T - τ) x| := abs_add_le _ _
      _ ≤ |β| * (1 + |x|) + |Lz| * (1 + |x|) := add_le_add
          ((hb ht x).trans (mul_le_mul_of_nonneg_right (le_abs_self β) hpos))
          ((hd ht x).trans (mul_le_mul_of_nonneg_right (le_abs_self Lz) hpos))
      _ = (|β| + |Lz|) * (1 + |x|) := by ring
  have hP : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ w₁ s x) τ -
          (aRev τ x * deriv (deriv (w₁ τ)) x + bRev τ x * deriv (w₁ τ) x + cRev τ x * w₁ τ x) ≤
        deriv (fun s ↦ w₂ s x) τ -
          (aRev τ x * deriv (deriv (w₂ τ)) x + bRev τ x * deriv (w₂ τ) x + cRev τ x * w₂ τ x) := by
    intro τ hτ x
    have ht := hIoo hτ
    have hd₁ := (deriv_time_reverse T (hu₁.differentiableAt_time ht x)).2
    have hd₂ := (deriv_time_reverse T (hu₂.differentiableAt_time ht x)).2
    have hr₁ := hu₁.residual_nonneg ht x
    have hr₂ := hu₂.residual_nonpos ht x
    rw [bsdeSemilinearResidual_apply, itoGenerator_apply] at hr₁ hr₂
    change deriv (fun s ↦ u₁ (T - s) x) τ - _ ≤ deriv (fun s ↦ u₂ (T - s) x) τ - _
    rw [hd₁, hd₂]; dsimp only [w₁, w₂, aRev, bRev, cRev]
    linarith [hg_cmp ht x, hg_lin ht x]
  have hinit : ∀ x, w₁ 0 x ≤ w₂ 0 x := fun x ↦ by
    dsimp only [w₁, w₂]; rw [sub_zero]
    exact (hu₁.terminal_le x).trans ((hΦ x).trans (hu₂.terminal_ge x))
  have hcmp := TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := aRev) (b := bRev) (c := cRev) (u := w₁) (v := w₂)
    (T := T) (Lam := Lam) (β := |β| + |Lz|) (γ := γ)
    (fun _ _ _ ↦ by dsimp only [aRev]; positivity)
    (fun _ hτ x ↦ hσ (hIoo hτ) x) hb_rev (fun _ hτ x ↦ hc (hIoo hτ) x)
    (hcont_rev hu₁.continuousOn) (hcont_rev hu₂.continuousOn) hbdd_rev
    (fun _ hτ x ↦ hu₁.contDiffAt_space (hIoo hτ) x)
    (fun _ hτ x ↦ hu₂.contDiffAt_space (hIoo hτ) x)
    (fun _ hτ x ↦ (deriv_time_reverse T (hu₁.differentiableAt_time (hIoo hτ) x)).1)
    (fun _ hτ x ↦ (deriv_time_reverse T (hu₂.differentiableAt_time (hIoo hτ) x)).1)
    hP hinit
  intro t ht x
  have h := hcmp (hIcc ht) x
  dsimp only [w₁, w₂] at h
  rwa [sub_sub_cancel] at h

/-- **Global $(y, z)$-Lipschitz driver comparison principle**: if $|\sigma(t, x)| \le M_\sigma(1 +
|x|)$, $|b(t, x)| \le \beta(1 + |x|)$, and $g_2$ is globally Lipschitz in $(y, z)$ on $(0, T)
\times \mathbb{R}$, then any classical subsolution $u_1$ for $(b, \sigma, g_1, \Phi_1)$ and
classical supersolution $u_2$ for $(b, \sigma, g_2, \Phi_2)$ with $\Phi_1 \le \Phi_2$,
$g_1(\cdot, u_1, \mathcal{Z}_\sigma(u_1)) \le g_2(\cdot, u_1, \mathcal{Z}_\sigma(u_1))$, and
$u_1 - u_2$ bounded above satisfy $u_1 \le u_2$ on $[0, T] \times \mathbb{R}$. -/
theorem le_of_lipschitz_driver_bsde
    {b σ : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ₁ Φ₂ : ℝ → ℝ} {T : ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} {Mσ β Ly Lz : ℝ}
    (hu₁ : IsClassicalBSDESubsolution b σ g₁ Φ₁ T u₁)
    (hu₂ : IsClassicalBSDESupersolution b σ g₂ Φ₂ T u₂)
    (hΦ : ∀ x, Φ₁ x ≤ Φ₂ x)
    (hbdd : BddAbove (Function.uncurry (u₁ - u₂) '' (Icc 0 T ×ˢ univ)))
    (hσ : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |σ t x| ≤ Mσ * (1 + |x|))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |b t x| ≤ β * (1 + |x|))
    (hg_lip : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x y₁ y₂ z₁ z₂,
      |g₂ t x y₁ z₁ - g₂ t x y₂ z₂| ≤ Ly * |y₁ - y₂| + Lz * |z₁ - z₂|)
    (hg_cmp : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      g₁ t x (u₁ t x) (bsdeVolGrad σ u₁ t x) ≤ g₂ t x (u₁ t x) (bsdeVolGrad σ u₁ t x)) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u₁ t x ≤ u₂ t x := by
  classical
  let c : ℝ → ℝ → ℝ := fun t x ↦ if 0 ≤ u₁ t x - u₂ t x then |Ly| else -|Ly|
  let d : ℝ → ℝ → ℝ := fun t x ↦
    if 0 ≤ deriv (u₁ t) x - deriv (u₂ t) x then |Lz| * |σ t x| else -(|Lz| * |σ t x|)
  have hσ_sq : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (1 / 2 : ℝ) * σ t x ^ 2 ≤ Mσ ^ 2 * (1 + x ^ 2) := by
    intro t ht x
    have hsq : σ t x ^ 2 ≤ (Mσ * (1 + |x|)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ ht x) 2
    have h2 : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc
      (1 / 2 : ℝ) * σ t x ^ 2 ≤ (1 / 2 : ℝ) * (Mσ ^ 2 * (1 + |x|) ^ 2) := by nlinarith
      _ ≤ (1 / 2 : ℝ) * (Mσ ^ 2 * (2 * (1 + x ^ 2))) := by nlinarith [sq_nonneg Mσ, h2]
      _ = Mσ ^ 2 * (1 + x ^ 2) := by ring
  have hc_le : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ |Ly| := by
    intro _ _ _; dsimp only [c]; split_ifs <;> linarith [abs_nonneg Ly]
  have hd_le : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |d t x| ≤ (|Lz| * |Mσ|) * (1 + |x|) := by
    intro t ht x
    have habs_d : |d t x| = |Lz| * |σ t x| := by dsimp only [d]; split_ifs <;> simp [abs_mul]
    rw [habs_d, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hσ ht x).trans (mul_le_mul_of_nonneg_right (le_abs_self Mσ) (by positivity)))
      (abs_nonneg Lz)
  have hlin : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      g₂ t x (u₁ t x) (bsdeVolGrad σ u₁ t x) - g₂ t x (u₂ t x) (bsdeVolGrad σ u₂ t x) ≤
        c t x * (u₁ t x - u₂ t x) + d t x * (deriv (u₁ t) x - deriv (u₂ t) x) := by
    intro t ht x
    have hcy : c t x * (u₁ t x - u₂ t x) = |Ly| * |u₁ t x - u₂ t x| := by
      dsimp only [c]; split_ifs with hy
      · rw [abs_of_nonneg hy]
      · push Not at hy; rw [abs_of_neg hy]; ring
    have hdz : d t x * (deriv (u₁ t) x - deriv (u₂ t) x) =
        |Lz| * |σ t x| * |deriv (u₁ t) x - deriv (u₂ t) x| := by
      dsimp only [d]; split_ifs with hz
      · rw [abs_of_nonneg hz]
      · push Not at hz; rw [abs_of_neg hz]; ring
    have hvol : |bsdeVolGrad σ u₁ t x - bsdeVolGrad σ u₂ t x| =
        |σ t x| * |deriv (u₁ t) x - deriv (u₂ t) x| := by
      rw [bsdeVolGrad_apply, bsdeVolGrad_apply, ← mul_sub, abs_mul]
    calc
      g₂ t x (u₁ t x) (bsdeVolGrad σ u₁ t x) - g₂ t x (u₂ t x) (bsdeVolGrad σ u₂ t x)
          ≤ |g₂ t x (u₁ t x) (bsdeVolGrad σ u₁ t x) - g₂ t x (u₂ t x) (bsdeVolGrad σ u₂ t x)| :=
            le_abs_self _
      _ ≤ Ly * |u₁ t x - u₂ t x| + Lz * |bsdeVolGrad σ u₁ t x - bsdeVolGrad σ u₂ t x| :=
            hg_lip ht x _ _ _ _
      _ ≤ |Ly| * |u₁ t x - u₂ t x| + |Lz| * |bsdeVolGrad σ u₁ t x - bsdeVolGrad σ u₂ t x| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_abs_self Ly) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (le_abs_self Lz) (abs_nonneg _))
      _ = c t x * (u₁ t x - u₂ t x) + d t x * (deriv (u₁ t) x - deriv (u₂ t) x) := by
            rw [hcy, hdz, hvol, mul_assoc]
  exact le_of_isClassicalBSDESubsolution_of_isClassicalBSDESupersolution
    hu₁ hu₂ hΦ hbdd hσ_sq hb hg_cmp hc_le hd_le hlin

/-- **Classical uniqueness for whole-line semilinear BSDEs with Lipschitz drivers**: under linear
spatial growth of $(b, \sigma)$ and global $(y, z)$-Lipschitz continuity of $g$, any two classical
terminal-value solutions $u_1, u_2$ for $(b, \sigma, g, \Phi)$ on $[0, T] \times \mathbb{R}$ whose
difference $u_1 - u_2$ is bounded above and below on $[0, T] \times \mathbb{R}$ coincide
identically on $[0, T] \times \mathbb{R}$. -/
theorem eq_of_isClassicalBSDESolution_of_lipschitz_driver
    {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} {Mσ β Ly Lz : ℝ}
    (hu₁ : IsClassicalBSDESolution b σ g Φ T u₁)
    (hu₂ : IsClassicalBSDESolution b σ g Φ T u₂)
    (hbdd_above : BddAbove (Function.uncurry (u₁ - u₂) '' (Icc 0 T ×ˢ univ)))
    (hbdd_below : BddBelow (Function.uncurry (u₁ - u₂) '' (Icc 0 T ×ˢ univ)))
    (hσ : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |σ t x| ≤ Mσ * (1 + |x|))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |b t x| ≤ β * (1 + |x|))
    (hg_lip : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x y₁ y₂ z₁ z₂,
      |g t x y₁ z₁ - g t x y₂ z₂| ≤ Ly * |y₁ - y₂| + Lz * |z₁ - z₂|) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u₁ t x = u₂ t x := by
  have hbdd_swap : BddAbove (Function.uncurry (u₂ - u₁) '' (Icc 0 T ×ˢ univ)) := by
    obtain ⟨m, hm⟩ := hbdd_below
    refine ⟨-m, fun _ ⟨⟨t, x⟩, hp, h_eq⟩ ↦ ?_⟩
    have hm' : m ≤ u₁ t x - u₂ t x := hm ⟨(t, x), hp, rfl⟩
    simp only [← h_eq, Function.uncurry_apply_pair, Pi.sub_apply]; linarith
  intro t ht x
  exact le_antisymm
    (le_of_lipschitz_driver_bsde hu₁.isSubsolution hu₂.isSupersolution (fun _ ↦ le_rfl)
      hbdd_above hσ hb hg_lip (fun _ _ _ ↦ le_rfl) ht x)
    (le_of_lipschitz_driver_bsde hu₂.isSubsolution hu₁.isSupersolution (fun _ ↦ le_rfl)
      hbdd_swap hσ hb hg_lip (fun _ _ _ ↦ le_rfl) ht x)

end DiscountGaugeAndComparison

/-! ### Kobylanski exponential linearization and affine travelling waves -/

section KobylanskiLinearization

/-- Quadratic-gradient BSDE driver with risk-sensitivity parameter $\theta \in \mathbb{R}$ and
additive running cost $c : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$:
$g_{\theta, c}(t, x, y, z) = c(t, x) + \frac{\theta}{2}\,z^2$. -/
noncomputable def quadraticBSDEDriver (θ : ℝ) (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ → ℝ → ℝ :=
  fun _ z ↦ c t x + (θ / 2) * z ^ 2

/-- Definitional equality for `quadraticBSDEDriver`. -/
lemma quadraticBSDEDriver_def (θ : ℝ) (c : ℝ → ℝ → ℝ) :
    quadraticBSDEDriver θ c = fun t x _ z ↦ c t x + (θ / 2) * z ^ 2 := rfl

/-- Pointwise evaluation of `quadraticBSDEDriver` at $(t, x, y, z)$. -/
@[simp, grind =] lemma quadraticBSDEDriver_apply (θ : ℝ) (c : ℝ → ℝ → ℝ) (t x y z : ℝ) :
    quadraticBSDEDriver θ c t x y z = c t x + (θ / 2) * z ^ 2 := rfl

/-- When $\theta = 0$, the quadratic BSDE driver reduces to the running cost $c(t, x)$. -/
lemma quadraticBSDEDriver_zero_theta (c : ℝ → ℝ → ℝ) (t x y z : ℝ) :
    quadraticBSDEDriver 0 c t x y z = c t x := by simp [quadraticBSDEDriver_apply]

/-- Linearized potential driver produced by Kobylanski's exponential transform of
`ProbabilityTheory.quadraticBSDEDriver`:
$\ell_{\theta, c}(t, x, v, w) = \theta\,c(t, x)\,v$. -/
def kobylanskiLinearDriver (θ : ℝ) (c : ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ → ℝ := fun _ ↦ θ * c t x * v

/-- Definitional equality for `kobylanskiLinearDriver`. -/
lemma kobylanskiLinearDriver_def (θ : ℝ) (c : ℝ → ℝ → ℝ) :
    kobylanskiLinearDriver θ c = fun t x v _ ↦ θ * c t x * v := rfl

/-- Pointwise evaluation of `kobylanskiLinearDriver` at $(t, x, v, w)$. -/
@[simp, grind =] lemma kobylanskiLinearDriver_apply (θ : ℝ) (c : ℝ → ℝ → ℝ) (t x v w : ℝ) :
    kobylanskiLinearDriver θ c t x v w = θ * c t x * v := rfl

/-- When $\theta = 0$, the linearized Kobylanski driver vanishes identically. -/
@[simp] lemma kobylanskiLinearDriver_zero_theta (c : ℝ → ℝ → ℝ) :
    kobylanskiLinearDriver 0 c = 0 := by ext t x v w; simp

/-- Kobylanski exponential transform $\mathcal{E}_\theta(u)(t, x) = \exp(\theta\,u(t, x))$ mapping a
quadratic-BSDE value profile $u$ to a strictly positive linear parabolic profile. -/
noncomputable def kobylanskiExpTransform (θ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (θ * u t x)

/-- Definitional equality for `kobylanskiExpTransform`. -/
lemma kobylanskiExpTransform_def (θ : ℝ) (u : ℝ → ℝ → ℝ) :
    kobylanskiExpTransform θ u = fun t x ↦ Real.exp (θ * u t x) := rfl

/-- Pointwise evaluation of `kobylanskiExpTransform` at $(t, x)$. -/
@[simp, grind =] lemma kobylanskiExpTransform_apply (θ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    kobylanskiExpTransform θ u t x = Real.exp (θ * u t x) := rfl

/-- Strict positivity $\mathcal{E}_\theta(u)(t, x) > 0$ of Kobylanski's exponential transform. -/
theorem kobylanskiExpTransform_pos (θ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    0 < kobylanskiExpTransform θ u t x := Real.exp_pos _

/-- Kobylanski logarithmic inverse transform $\mathcal{L}_\theta(v)(t, x) = \theta^{-1}\log v(t, x)$
mapping a strictly positive linear parabolic profile $v$ back to a quadratic-BSDE profile. -/
noncomputable def kobylanskiLogTransform (θ : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  θ⁻¹ * Real.log (v t x)

/-- Definitional equality for `kobylanskiLogTransform`. -/
lemma kobylanskiLogTransform_def (θ : ℝ) (v : ℝ → ℝ → ℝ) :
    kobylanskiLogTransform θ v = fun t x ↦ θ⁻¹ * Real.log (v t x) := rfl

/-- Pointwise evaluation of `kobylanskiLogTransform` at $(t, x)$. -/
@[simp, grind =] lemma kobylanskiLogTransform_apply (θ : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    kobylanskiLogTransform θ v t x = θ⁻¹ * Real.log (v t x) := rfl

/-- Characterization of `ProbabilityTheory.kobylanskiLogTransform`: for $\theta \ne 0$ and
$v(t, x) > 0$, $u = \mathcal{L}_\theta(v)(t, x)$ if and only if $\exp(\theta\,u) = v(t, x)$. -/
theorem eq_kobylanskiLogTransform_iff {θ : ℝ} (hθ : θ ≠ 0) {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (hv : 0 < v t x) {u : ℝ} :
    u = kobylanskiLogTransform θ v t x ↔ Real.exp (θ * u) = v t x := by
  rw [kobylanskiLogTransform_apply]
  exact ⟨fun hu ↦ by rw [hu, mul_inv_cancel_left₀ hθ, Real.exp_log hv],
    fun hexp ↦ by rw [← hexp, Real.log_exp, inv_mul_cancel_left₀ hθ]⟩

/-- Left-inverse law for Kobylanski's exponential linearization: for $\theta \ne 0$,
$\mathcal{L}_\theta(\mathcal{E}_\theta(u)) = u$ for every space-time profile $u$. -/
@[simp, grind =] theorem kobylanskiLogTransform_kobylanskiExpTransform {θ : ℝ} (hθ : θ ≠ 0)
    (u : ℝ → ℝ → ℝ) : kobylanskiLogTransform θ (kobylanskiExpTransform θ u) = u := by
  ext t x; rw [kobylanskiLogTransform_apply, kobylanskiExpTransform_apply, Real.log_exp,
    inv_mul_cancel_left₀ hθ]

/-- Pointwise left-inverse law $\mathcal{L}_\theta(\mathcal{E}_\theta(u))(t, x) = u(t, x)$ for
$\theta \ne 0$. -/
@[grind =] lemma kobylanskiLogTransform_kobylanskiExpTransform_apply {θ : ℝ} (hθ : θ ≠ 0)
    (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    kobylanskiLogTransform θ (kobylanskiExpTransform θ u) t x = u t x :=
  congr_fun₂ (kobylanskiLogTransform_kobylanskiExpTransform hθ u) t x

/-- Right-inverse law for Kobylanski's exponential linearization: for $\theta \ne 0$ and
$v(t, x) > 0$, $\mathcal{E}_\theta(\mathcal{L}_\theta(v))(t, x) = v(t, x)$. -/
@[grind =] theorem kobylanskiExpTransform_kobylanskiLogTransform {θ : ℝ} (hθ : θ ≠ 0)
    {v : ℝ → ℝ → ℝ} {t x : ℝ} (hv : 0 < v t x) :
    kobylanskiExpTransform θ (kobylanskiLogTransform θ v) t x = v t x :=
  (eq_kobylanskiLogTransform_iff hθ hv).mp rfl

/-- **Forward Kobylanski PDE residual intertwining**: if $s \mapsto u(s, x)$ is differentiable at
$t$ and $u(t, \cdot)$ is $C^2$ in a neighborhood of $x$, then
$\mathcal{R}_{b, \sigma, \ell_{\theta, c}}(\mathcal{E}_\theta(u))(t, x) =
\theta\,\mathcal{E}_\theta(u)(t, x)\,\mathcal{R}_{b, \sigma, g_{\theta, c}}(u)(t, x)$. -/
theorem bsdeSemilinearResidual_kobylanskiExpTransform (θ : ℝ) (b σ c u : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hx : ContDiffAt ℝ 2 (u t) x) :
    bsdeSemilinearResidual b σ (kobylanskiLinearDriver θ c) (kobylanskiExpTransform θ u) t x =
      θ * kobylanskiExpTransform θ u t x *
        bsdeSemilinearResidual b σ (quadraticBSDEDriver θ c) u t x := by
  have hx_diff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u t) y :=
    (hx.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hxx : DifferentiableAt ℝ (deriv (u t)) x :=
    (hx.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hvt : HasDerivAt (fun s ↦ kobylanskiExpTransform θ u s x)
      (Real.exp (θ * u t x) * (θ * deriv (fun s ↦ u s x) t)) t := by
    change HasDerivAt (fun s ↦ Real.exp (θ * u s x)) _ t
    exact (ht.hasDerivAt.const_mul θ).exp
  have hvy_ev : deriv (kobylanskiExpTransform θ u t) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (θ * u t y) * (θ * deriv (u t) y) := by
    filter_upwards [hx_diff_ev] with y hy
    have hd : HasDerivAt (kobylanskiExpTransform θ u t)
        (Real.exp (θ * u t y) * (θ * deriv (u t) y)) y := by
      change HasDerivAt (fun z ↦ Real.exp (θ * u t z)) _ y
      exact (hy.hasDerivAt.const_mul θ).exp
    exact hd.deriv
  have hvx : HasDerivAt (kobylanskiExpTransform θ u t)
      (Real.exp (θ * u t x) * (θ * deriv (u t) x)) x := by
    change HasDerivAt (fun z ↦ Real.exp (θ * u t z)) _ x
    exact (hx_diff_ev.self_of_nhds.hasDerivAt.const_mul θ).exp
  have hvxx : HasDerivAt (deriv (kobylanskiExpTransform θ u t))
      (Real.exp (θ * u t x) * (θ * deriv (u t) x) * (θ * deriv (u t) x) +
        Real.exp (θ * u t x) * (θ * deriv (deriv (u t)) x)) x := by
    rw [EventuallyEq.hasDerivAt_iff hvy_ev]
    exact hvx.mul (hxx.hasDerivAt.const_mul θ)
  rw [bsdeSemilinearResidual_apply, bsdeSemilinearResidual_apply, itoGenerator_apply,
    itoGenerator_apply, kobylanskiLinearDriver_apply, quadraticBSDEDriver_apply,
    bsdeVolGrad_apply, hvt.deriv, hvx.deriv, hvxx.deriv, kobylanskiExpTransform_apply]
  ring

/-- Pointwise equivalence between the linearized potential equation for $\mathcal{E}_\theta(u)$ and
the quadratic-gradient BSDE equation for $u$ when $\theta \ne 0$. -/
theorem solvesBSDESemilinearAt_kobylanskiExpTransform_iff {θ : ℝ} (hθ : θ ≠ 0)
    (b σ c u : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hx : ContDiffAt ℝ 2 (u t) x) :
    SolvesBSDESemilinearAt b σ (kobylanskiLinearDriver θ c) (kobylanskiExpTransform θ u) t x ↔
      SolvesBSDESemilinearAt b σ (quadraticBSDEDriver θ c) u t x := by
  rw [solvesBSDESemilinearAt_iff, solvesBSDESemilinearAt_iff,
    bsdeSemilinearResidual_kobylanskiExpTransform θ b σ c u ht hx]
  exact mul_eq_zero_iff_left (mul_ne_zero hθ (kobylanskiExpTransform_pos θ u t x).ne')

/-- **Reverse Kobylanski PDE residual intertwining**: if $\theta \ne 0$, $v(t, \cdot)$ is strictly
positive near $x$ and $C^2$ at $x$, and $s \mapsto v(s, x)$ is differentiable at $t$, then
$\mathcal{R}_{b, \sigma, g_{\theta, c}}(\mathcal{L}_\theta(v))(t, x) =
(\theta\,v(t, x))^{-1}\,\mathcal{R}_{b, \sigma, \ell_{\theta, c}}(v)(t, x)$. -/
theorem bsdeSemilinearResidual_kobylanskiLogTransform {θ : ℝ} (hθ : θ ≠ 0)
    (b σ c v : ℝ → ℝ → ℝ) {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hx_pos : ∀ᶠ y in 𝓝 x, 0 < v t y)
    (hx : ContDiffAt ℝ 2 (v t) x) :
    bsdeSemilinearResidual b σ (quadraticBSDEDriver θ c) (kobylanskiLogTransform θ v) t x =
      (θ * v t x)⁻¹ *
        bsdeSemilinearResidual b σ (kobylanskiLinearDriver θ c) v t x := by
  have hv_pos : 0 < v t x := hx_pos.self_of_nhds
  have hv_ne : v t x ≠ 0 := hv_pos.ne'
  have hut : DifferentiableAt ℝ (fun s ↦ kobylanskiLogTransform θ v s x) t := by
    simp only [kobylanskiLogTransform_apply]
    exact ((ht.hasDerivAt.log hv_ne).const_mul θ⁻¹).differentiableAt
  have hux : ContDiffAt ℝ 2 (kobylanskiLogTransform θ v t) x :=
    contDiffAt_const.mul ((Real.contDiffAt_log.mpr hv_ne).comp x hx)
  have h_eq_t : (fun s ↦ kobylanskiExpTransform θ (kobylanskiLogTransform θ v) s x) =ᶠ[𝓝 t]
      fun s ↦ v s x := (ht.continuousAt.eventually (Ioi_mem_nhds hv_pos)).mono fun _ hs ↦
        kobylanskiExpTransform_kobylanskiLogTransform hθ hs
  have h_eq_x : kobylanskiExpTransform θ (kobylanskiLogTransform θ v) t =ᶠ[𝓝 x] v t :=
    hx_pos.mono fun _ hy ↦ kobylanskiExpTransform_kobylanskiLogTransform hθ hy
  have hdx_ev := h_eq_x.deriv
  have hres_eq : bsdeSemilinearResidual b σ (kobylanskiLinearDriver θ c)
      (kobylanskiExpTransform θ (kobylanskiLogTransform θ v)) t x =
      bsdeSemilinearResidual b σ (kobylanskiLinearDriver θ c) v t x := by
    rw [bsdeSemilinearResidual_apply, bsdeSemilinearResidual_apply, itoGenerator_apply,
      itoGenerator_apply, kobylanskiLinearDriver_apply, kobylanskiLinearDriver_apply,
      h_eq_t.deriv_eq, hdx_ev.self_of_nhds, hdx_ev.deriv_eq,
      kobylanskiExpTransform_kobylanskiLogTransform hθ hv_pos]
  have hfwd := bsdeSemilinearResidual_kobylanskiExpTransform θ b σ c
    (kobylanskiLogTransform θ v) hut hux
  rw [hres_eq, kobylanskiExpTransform_kobylanskiLogTransform hθ hv_pos] at hfwd
  rw [hfwd, inv_mul_cancel_left₀ (mul_ne_zero hθ hv_ne)]

/-- Inverse classical solution transfer under `ProbabilityTheory.kobylanskiLogTransform`: for
$\theta \ne 0$, any classical terminal-value solution $v$ of the linearized potential equation for
$(b, \sigma, \ell_{\theta, c}, x \mapsto \exp(\theta\,\Phi(x)))$ that is strictly positive on
$[0, T] \times \mathbb{R}$ maps via $\mathcal{L}_\theta(v)$ to a classical terminal-value solution
of the quadratic-gradient BSDE Cauchy problem for $(b, \sigma, g_{\theta, c}, \Phi)$. -/
theorem isClassicalBSDESolution_kobylanskiLogTransform_of_pos {θ : ℝ} (hθ : θ ≠ 0)
    {b σ c : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsClassicalBSDESolution b σ (kobylanskiLinearDriver θ c)
      (fun x ↦ Real.exp (θ * Φ x)) T v)
    (hv_pos : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 < v t x) :
    IsClassicalBSDESolution b σ (quadraticBSDEDriver θ c) Φ T (kobylanskiLogTransform θ v) := by
  refine ⟨hv.horizon_pos,
    continuousOn_const.mul
      (Real.continuousOn_log.comp hv.continuousOn fun p hp ↦ (hv_pos hp.1 p.2).ne'),
    fun _ ht x ↦ contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr (hv_pos (Ioo_subset_Icc_self ht) x).ne').comp x
        (hv.contDiffAt_space ht x)),
    fun t ht x ↦ by
      simp only [kobylanskiLogTransform_apply]
      exact ((((hv.differentiableAt_time ht x).hasDerivAt.log
        (hv_pos (Ioo_subset_Icc_self ht) x).ne')).const_mul θ⁻¹).differentiableAt,
    fun t ht x ↦ by
      rw [bsdeSemilinearResidual_kobylanskiLogTransform hθ b σ c v
        (hv.differentiableAt_time ht x)
        (Eventually.of_forall fun y ↦ hv_pos (Ioo_subset_Icc_self ht) y)
        (hv.contDiffAt_space ht x), hv.residual_eq_zero ht x, mul_zero],
    fun x ↦ by rw [kobylanskiLogTransform_apply, hv.terminal_eq x, Real.log_exp,
      inv_mul_cancel_left₀ hθ]⟩

/-- **Equivalence of classical terminal-value solutions under Kobylanski linearization**: for
$\theta \ne 0$, a space-time profile $u$ is a classical terminal-value solution of the
quadratic-gradient BSDE Cauchy problem for $(b, \sigma, g_{\theta, c}, \Phi)$ on
$[0, T] \times \mathbb{R}$ if and only if $\mathcal{E}_\theta(u)$ is a classical terminal-value
solution of the linearized potential Cauchy problem for $(b, \sigma, \ell_{\theta, c},
x \mapsto \exp(\theta\,\Phi(x)))$ on $[0, T] \times \mathbb{R}$. -/
theorem isClassicalBSDESolution_quadraticBSDEDriver_iff {θ : ℝ} (hθ : θ ≠ 0)
    (b σ c : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalBSDESolution b σ (quadraticBSDEDriver θ c) Φ T u ↔
      IsClassicalBSDESolution b σ (kobylanskiLinearDriver θ c)
        (fun x ↦ Real.exp (θ * Φ x)) T (kobylanskiExpTransform θ u) := by
  refine ⟨fun hu ↦ ⟨hu.horizon_pos,
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu.continuousOn),
    fun _ ht x ↦ Real.contDiff_exp.contDiffAt.comp x
      (contDiffAt_const.mul (hu.contDiffAt_space ht x)),
    ?_, ?_, fun x ↦ by rw [kobylanskiExpTransform_apply, hu.terminal_eq x]⟩, fun hv ↦ ?_⟩
  · intro t ht x
    change DifferentiableAt ℝ (fun s ↦ Real.exp (θ * u s x)) t
    exact (((hu.differentiableAt_time ht x).hasDerivAt.const_mul θ).exp).differentiableAt
  · intro t ht x
    rw [bsdeSemilinearResidual_kobylanskiExpTransform θ b σ c u
      (hu.differentiableAt_time ht x) (hu.contDiffAt_space ht x),
      hu.residual_eq_zero ht x, mul_zero]
  · have h := isClassicalBSDESolution_kobylanskiLogTransform_of_pos hθ hv
      (fun t _ x ↦ kobylanskiExpTransform_pos θ u t x)
    rwa [kobylanskiLogTransform_kobylanskiExpTransform hθ u] at h

/-- Explicit backward affine travelling-wave profile for constant-coefficient quadratic-gradient
BSDEs:
$u_{\mathrm{aff}}(t, x) = \gamma_0 + \alpha x + (\alpha b_0 + c_0 +
\frac{\theta}{2}\alpha^2\sigma_0^2)(T - t)$. -/
noncomputable def quadraticBSDEAffineWave (b₀ σ₀ c₀ θ α γ₀ T t x : ℝ) : ℝ :=
  γ₀ + α * x + (α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2) * (T - t)

/-- Definitional equality for `quadraticBSDEAffineWave`. -/
lemma quadraticBSDEAffineWave_def (b₀ σ₀ c₀ θ α γ₀ T : ℝ) :
    quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T = fun t x ↦
      γ₀ + α * x + (α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2) * (T - t) := rfl

/-- Pointwise evaluation of `quadraticBSDEAffineWave` at $(t, x)$. -/
@[simp, grind =] lemma quadraticBSDEAffineWave_apply (b₀ σ₀ c₀ θ α γ₀ T t x : ℝ) :
    quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T t x =
      γ₀ + α * x + (α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2) * (T - t) := rfl

/-- Terminal trace of `quadraticBSDEAffineWave` at maturity $t = T$. -/
lemma quadraticBSDEAffineWave_at_maturity (b₀ σ₀ c₀ θ α γ₀ T x : ℝ) :
    quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T T x = γ₀ + α * x := by simp

/-- Pointwise vanishing of the quadratic-gradient BSDE residual on
`ProbabilityTheory.quadraticBSDEAffineWave` at every $(t, x) \in \mathbb{R}^2$. -/
@[grind =] theorem bsdeSemilinearResidual_quadraticBSDEAffineWave (b₀ σ₀ c₀ θ α γ₀ T t x : ℝ) :
    bsdeSemilinearResidual (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀)
      (quadraticBSDEDriver θ (fun _ _ ↦ c₀))
      (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T) t x = 0 := by
  let rate : ℝ := α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2
  have hdt : HasDerivAt (fun s : ℝ ↦ quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T s x)
      (-rate) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      simpa only [zero_sub] using HasDerivAt.fun_sub (hasDerivAt_const t T) (hasDerivAt_id' t)
    have hmul : HasDerivAt (fun s : ℝ ↦ rate * (T - s)) (-rate) t := by
      simpa only [mul_neg, mul_one] using hsub.const_mul rate
    change HasDerivAt (fun s ↦ γ₀ + α * x + rate * (T - s)) (-rate) t
    exact hmul.const_add (γ₀ + α * x)
  have hdx_eq : deriv (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T t) = fun _ ↦ α := by
    ext y
    have hm : HasDerivAt (fun z : ℝ ↦ α * z) α y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul α
    exact ((hm.const_add γ₀).add_const (rate * (T - t))).deriv
  rw [bsdeSemilinearResidual_apply, itoGenerator_apply, quadraticBSDEDriver_apply,
    bsdeVolGrad_apply, hdt.deriv, hdx_eq, deriv_const]
  dsimp only [rate]; ring

/-- For every positive horizon $0 < T$, `ProbabilityTheory.quadraticBSDEAffineWave` is a classical
terminal-value solution of the constant-coefficient quadratic-gradient BSDE Cauchy problem with
affine terminal payoff $x \mapsto \gamma_0 + \alpha x$. -/
theorem isClassicalBSDESolution_quadraticBSDEAffineWave (b₀ σ₀ c₀ θ α γ₀ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    IsClassicalBSDESolution (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀)
      (quadraticBSDEDriver θ (fun _ _ ↦ c₀)) (fun x ↦ γ₀ + α * x) T
      (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T) := by
  refine ⟨hT, ?_, ?_, ?_,
    fun t _ x ↦ bsdeSemilinearResidual_quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T t x,
    fun x ↦ quadraticBSDEAffineWave_at_maturity b₀ σ₀ c₀ θ α γ₀ T x⟩
  · have hc : Continuous (Function.uncurry (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T)) := by
      change Continuous (fun p : ℝ × ℝ ↦
        γ₀ + α * p.2 + (α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2) * (T - p.1))
      fun_prop
    exact hc.continuousOn
  · intro t _ x
    have hcd : ContDiff ℝ 2 (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T t) := by
      change ContDiff ℝ 2 (fun y : ℝ ↦
        γ₀ + α * y + (α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2) * (T - t))
      fun_prop
    exact hcd.contDiffAt
  · intro t _ x
    change DifferentiableAt ℝ (fun s ↦
      γ₀ + α * x + (α * b₀ + c₀ + (θ / 2) * α ^ 2 * σ₀ ^ 2) * (T - s)) t
    fun_prop

/-- Positive witness: `quadraticBSDEAffineWave` is a classical BSDE subsolution for $0 < T$. -/
theorem isClassicalBSDESubsolution_quadraticBSDEAffineWave (b₀ σ₀ c₀ θ α γ₀ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    IsClassicalBSDESubsolution (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀)
      (quadraticBSDEDriver θ (fun _ _ ↦ c₀)) (fun x ↦ γ₀ + α * x) T
      (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T) :=
  (isClassicalBSDESolution_quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ hT).isSubsolution

/-- Positive witness: `quadraticBSDEAffineWave` is a classical BSDE supersolution for $0 < T$. -/
theorem isClassicalBSDESupersolution_quadraticBSDEAffineWave (b₀ σ₀ c₀ θ α γ₀ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    IsClassicalBSDESupersolution (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀)
      (quadraticBSDEDriver θ (fun _ _ ↦ c₀)) (fun x ↦ γ₀ + α * x) T
      (quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ T) :=
  (isClassicalBSDESolution_quadraticBSDEAffineWave b₀ σ₀ c₀ θ α γ₀ hT).isSupersolution

/-- Separating negative witness on the nontrivial carrier $\mathbb{R} \to \mathbb{R} \to
\mathbb{R}$: the uncompensated spatial coordinate profile $(t, x) \mapsto x$ fails to solve
$\mathcal{R}_{0, 1, g_{1, 1}}(u)(t, x) = 0$ at every $(t, x) \in \mathbb{R}^2$ (its residual is
identically $\frac{3}{2}$). -/
theorem not_solvesBSDESemilinearAt_snd (t x : ℝ) :
    ¬ SolvesBSDESemilinearAt (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (quadraticBSDEDriver 1 (fun _ _ ↦ 1)) (fun _ y ↦ y) t x := by
  rw [solvesBSDESemilinearAt_iff, bsdeSemilinearResidual_apply, itoGenerator_apply,
    quadraticBSDEDriver_apply, bsdeVolGrad_apply]
  have hdx : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := funext deriv_id
  rw [deriv_const t x, hdx, deriv_const]; norm_num

/-- Separating negative witness for `ProbabilityTheory.IsClassicalBSDESolution` on $[0, T] \times
\mathbb{R}$ ($0 < T$): $(t, x) \mapsto x$ is smooth and matches terminal payoff $\mathrm{id}$, yet
is not a classical solution for $(0, 1, g_{1, 1}, \mathrm{id})$. -/
theorem not_isClassicalBSDESolution_snd {T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalBSDESolution (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (quadraticBSDEDriver 1 (fun _ _ ↦ 1)) id T (fun _ y ↦ y) := fun hsol ↦
  not_solvesBSDESemilinearAt_snd (T / 2) 0 (hsol.solvesAt ⟨by linarith, by linarith⟩ 0)

/-- Strict subsolution witness for $0 < T$: $(t, x) \mapsto x$ satisfies
`IsClassicalBSDESubsolution` for $(0, 1, g_{1, 1}, \mathrm{id})$ with residual $\frac{3}{2} > 0$. -/
theorem isClassicalBSDESubsolution_snd {T : ℝ} (hT : 0 < T) :
    IsClassicalBSDESubsolution (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (quadraticBSDEDriver 1 (fun _ _ ↦ 1)) id T (fun _ y ↦ y) := by
  refine ⟨hT, continuous_snd.continuousOn, fun _ _ _ ↦ contDiffAt_id,
    fun _ _ _ ↦ differentiableAt_const _, fun t _ x ↦ ?_, fun _ ↦ le_rfl⟩
  rw [bsdeSemilinearResidual_apply, itoGenerator_apply, quadraticBSDEDriver_apply,
    bsdeVolGrad_apply]
  have hdx : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := funext deriv_id
  rw [deriv_const t x, hdx, deriv_const]; norm_num

/-- Negative witness: constant $1$ violates the terminal inequality for
`IsClassicalBSDESubsolution` with zero terminal payoff. -/
theorem not_isClassicalBSDESubsolution_const_one (T : ℝ) :
    ¬ IsClassicalBSDESubsolution (fun _ _ ↦ 0) (fun _ _ ↦ 1) 0 0 T (fun _ _ ↦ 1) := fun hsub ↦ by
  have h0 := hsub.terminal_le 0; norm_num at h0

/-- Negative witness: nonpositive horizons $T \le 0$ fail `IsClassicalBSDESubsolution`. -/
theorem not_isClassicalBSDESubsolution_nonpos_horizon {b σ : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : T ≤ 0) :
    ¬ IsClassicalBSDESubsolution b σ g Φ T u :=
  fun hsub ↦ not_lt_of_ge hT hsub.horizon_pos

/-- Negative witness: for $0 < T$, $(t, x) \mapsto x$ has residual $\frac{3}{2} > 0$ and fails
`IsClassicalBSDESupersolution` for $(0, 1, g_{1, 1}, \mathrm{id})$. -/
theorem not_isClassicalBSDESupersolution_snd {T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalBSDESupersolution (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (quadraticBSDEDriver 1 (fun _ _ ↦ 1)) id T (fun _ y ↦ y) := fun hsup ↦ by
  have hr := hsup.residual_nonpos (t := T / 2) ⟨by linarith, by linarith⟩ 0
  rw [bsdeSemilinearResidual_apply, itoGenerator_apply, quadraticBSDEDriver_apply,
    bsdeVolGrad_apply] at hr
  have hdx : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := funext deriv_id
  rw [deriv_const (T / 2) 0, hdx, deriv_const] at hr; norm_num at hr

/-- Negative witness: nonpositive horizons $T \le 0$ fail `IsClassicalBSDESupersolution`. -/
theorem not_isClassicalBSDESupersolution_nonpos_horizon {b σ : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : T ≤ 0) :
    ¬ IsClassicalBSDESupersolution b σ g Φ T u :=
  fun hsup ↦ not_lt_of_ge hT hsup.horizon_pos

end KobylanskiLinearization

end ProbabilityTheory
