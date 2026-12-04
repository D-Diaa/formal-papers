module

public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Perelman's Entropy Functionals, Schrödinger Substitution, and Gaussian Optimality

On a smooth Riemannian manifold $(M, g)$ with Levi-Civita scalar curvature $\mathrm{Scal}_g$,
Riemannian gradient $\nabla$, Laplace–Beltrami operator $\Delta = \mathrm{div} \circ \nabla$, and
Riemannian volume measure $\mu_g$, this module develops Perelman's $\mathcal{F}$-energy,
Schrödinger quadratic form $\mathcal{Q}_g$, and localized $\mathcal{W}$-entropy together with
closed-manifold gradient Ricci soliton evaluations and strict Gaussian scale optimality on flat
inner product spaces.

## Main declarations

- `TauCeti.Manifold.weightedVolume`, `TauCeti.Manifold.perelmanFDensity`,
  `TauCeti.Manifold.perelmanFFunctional`, `TauCeti.Manifold.perelmanSchrodingerFunctional`,
  `TauCeti.Manifold.perelmanWDensity`, `TauCeti.Manifold.perelmanWFunctional`
- `TauCeti.Manifold.perelmanFFunctional_div_weightedVolume_add_const`,
  `TauCeti.Manifold.perelmanWFunctional_add_const`,
  `TauCeti.Manifold.perelmanFFunctional_neg_two_mul_log`,
  `TauCeti.Manifold.perelmanSchrodingerFunctional_exp_neg_div_two`
- `TauCeti.Manifold.integral_norm_sq_mgradient_mul_exp_neg`,
  `TauCeti.Manifold.IsGradientRicciSoliton.perelmanFFunctional_eq`,
  `TauCeti.Manifold.IsGradientRicciSoliton.perelmanWFunctional_eq`
- `TauCeti.Manifold.riemannianVolume_model_space`, `TauCeti.Manifold.gaussianConjugatePotential`,
  `TauCeti.Manifold.perelmanWFunctional_gaussianConjugatePotential`,
  `TauCeti.Manifold.perelmanWFunctional_gaussianConjugatePotential_eq_zero_iff`
-/

@[expose] public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace IsContinuousRiemannianBundle

/-- The canonical flat Riemannian metric on a real inner product space is continuous. -/
instance vectorSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ω)

end IsContinuousRiemannianBundle

namespace TauCeti.Manifold

section AmbientManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Perelman's $\mathcal{F}$-energy, Schrödinger functional, and $\mathcal{W}$-entropy -/

section WeightedVolumeAndGradient

variable [IsManifold I 1 M]

@[simp] theorem mgradient_add_const (f : M → ℝ) (c : ℝ) (x : M) :
    mgradient I (fun y ↦ f y + c) x = mgradient I f x := by
  symm; rw [eq_mgradient_iff]; intro v; rw [inner_mgradient]
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · have hadd : (fun y ↦ f y + c) = f + fun _ ↦ c := rfl
    rw [hadd, mvfderiv_add hf mdifferentiableAt_const, add_apply, mvfderiv_const, zero_apply,
      add_zero]
  · have hfc : ¬ MDifferentiableAt I 𝓘(ℝ) (fun y ↦ f y + c) x := fun h ↦
      hf ((show f = (fun y ↦ f y + c) - fun _ ↦ c by ext; simp) ▸ h.sub mdifferentiableAt_const)
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt hfc]

variable {I} in
/-- Gradient chain rule $\nabla(-2\log u)(x) = -2 u(x)^{-1}\nabla u(x)$ at a differentiability
point. -/
theorem mgradient_neg_two_mul_log {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x) :
    mgradient I (fun y ↦ -2 * Real.log (u y)) x = (-2 * (u x)⁻¹) • mgradient I u x := by
  have hsmul : (fun y ↦ -2 * Real.log (u y)) = (-2 : ℝ) • fun y ↦ Real.log (u y) := rfl
  rw [hsmul, mgradient_smul, Pi.smul_apply, mgradient_log hu, smul_smul]

variable {I} in
/-- Gradient chain rule $\nabla(e^{-f/2})(x) = -\frac{1}{2}e^{-f(x)/2}\nabla f(x)$. -/
theorem mgradient_exp_neg_div_two {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mgradient I (fun y ↦ Real.exp (-f y / 2)) x =
      (-(1 / 2 : ℝ) * Real.exp (-f x / 2)) • mgradient I f x := by
  let g : M → ℝ := fun y ↦ -(1 / 2 : ℝ) * f y
  have hlin : (fun y ↦ Real.exp (-f y / 2)) = Real.exp ∘ g :=
    funext fun y ↦ congrArg Real.exp (by dsimp [g]; ring)
  rw [hlin, mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (g x)) (mdifferentiableAt_const.mul hf)]
  have hsmul : g = (-(1 / 2 : ℝ)) • f := rfl
  rw [hsmul, mgradient_smul]; dsimp only [Pi.smul_apply, g]
  rw [smul_smul, smul_eq_mul, show -(1 / 2 : ℝ) * f x = -f x / 2 by ring, mul_comm]

section WithVolume

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **weighted volume** (partition mass) $Z_g(f) = \int_M e^{-f(x)}\,d\mu_g(x)$. -/
def weightedVolume (f : M → ℝ) : ℝ := ∫ x, Real.exp (-f x) ∂riemannianVolume I M

theorem weightedVolume_def (f : M → ℝ) :
    weightedVolume I f = ∫ x, Real.exp (-f x) ∂riemannianVolume I M := rfl

@[simp] theorem weightedVolume_const (c : ℝ) :
    weightedVolume I (fun _ : M ↦ c) = Real.exp (-c) * (riemannianVolume I M).real Set.univ := by
  rw [weightedVolume_def, integral_const, smul_eq_mul, mul_comm]

@[simp, grind =] theorem weightedVolume_zero :
    weightedVolume I (0 : M → ℝ) = (riemannianVolume I M).real Set.univ :=
  (weightedVolume_const I (M := M) 0).trans (by simp)

/-- The weighted volume $Z_g(f)$ is nonnegative for every $f : M \to \mathbb{R}$. -/
theorem weightedVolume_nonneg (f : M → ℝ) : 0 ≤ weightedVolume I f :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Shifting $f$ by a constant $c$ scales $Z_g(f)$ by $e^{-c}$. -/
@[simp] theorem weightedVolume_add_const (f : M → ℝ) (c : ℝ) :
    weightedVolume I (fun x ↦ f x + c) = Real.exp (-c) * weightedVolume I f := by
  rw [weightedVolume_def, weightedVolume_def, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [neg_add, Real.exp_add, mul_comm])

/-- Under $f = -2\log u$ for $u > 0$, $Z_g(-2\log u) = \int_M u^2\,d\mu_g$. -/
theorem weightedVolume_neg_two_mul_log {u : M → ℝ} (hu : ∀ x, 0 < u x) :
    weightedVolume I (fun x ↦ -2 * Real.log (u x)) = ∫ x, u x ^ 2 ∂riemannianVolume I M := by
  rw [weightedVolume_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show -(-2 * Real.log (u x)) = Real.log (u x) * 2 by ring, Real.exp_mul,
    Real.exp_log (hu x), Real.rpow_two]

/-- For every potential $f : M \to \mathbb{R}$, $\int_M (e^{-f/2})^2\,d\mu_g = Z_g(f)$. -/
theorem integral_sq_exp_neg_div_two (f : M → ℝ) :
    (∫ x, Real.exp (-f x / 2) ^ 2 ∂riemannianVolume I M) = weightedVolume I f := by
  rw [weightedVolume_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [sq, ← Real.exp_add, show -f x / 2 + -f x / 2 = -f x by ring]

end WithVolume

end WeightedVolumeAndGradient

/-! ### 2. Densities, functionals, shift covariance, and Schrödinger correspondence -/

section SmoothMetric

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **pointwise $\mathcal{F}$-density**
$\mathcal{E}_g(f)(x) = (\mathrm{Scal}_g(x) + \| \nabla f(x) \|^2) e^{-f(x)}$. -/
def perelmanFDensity (f : M → ℝ) (x : M) : ℝ :=
  ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2) *
    Real.exp (-f x)

theorem perelmanFDensity_def (f : M → ℝ) (x : M) :
    perelmanFDensity I f x =
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2) *
        Real.exp (-f x) := rfl

@[simp] theorem perelmanFDensity_const (c : ℝ) (x : M) :
    perelmanFDensity I (fun _ : M ↦ c) x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * Real.exp (-c) := by
  simp [perelmanFDensity_def]

@[simp, grind =] theorem perelmanFDensity_zero (x : M) :
    perelmanFDensity I (0 : M → ℝ) x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x :=
  (perelmanFDensity_const I 0 x).trans (by simp)

/-- Shifting $f$ by $c$ scales $\mathcal{E}_g(f)$ by $e^{-c}$. -/
@[simp] theorem perelmanFDensity_add_const (f : M → ℝ) (c : ℝ) (x : M) :
    perelmanFDensity I (fun y ↦ f y + c) x = Real.exp (-c) * perelmanFDensity I f x := by
  rw [perelmanFDensity_def, perelmanFDensity_def, mgradient_add_const, neg_add, Real.exp_add]; ring

/-- The **pointwise $\mathcal{W}$-density**
$\mathcal{D}_g(f, \tau)(x) = (\tau(\mathrm{Scal}_g(x) + \| \nabla f(x) \|^2) + f(x) - n)
(4\pi\tau)^{-n/2} e^{-f(x)}$ where $n = \dim_{\mathbb{R}} E$. -/
def perelmanWDensity (f : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  (τ * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2) +
      f x - (Module.finrank ℝ E : ℝ)) *
    (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)

theorem perelmanWDensity_def (f : M → ℝ) (τ : ℝ) (x : M) :
    perelmanWDensity I f τ x =
      (τ * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
          ‖mgradient I f x‖ ^ 2) + f x - (Module.finrank ℝ E : ℝ)) *
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x) := rfl

@[simp] theorem perelmanWDensity_const (c τ : ℝ) (x : M) :
    perelmanWDensity I (fun _ : M ↦ c) τ x =
      (τ * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x + c -
          (Module.finrank ℝ E : ℝ)) *
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-c) := by
  simp [perelmanWDensity_def]

@[simp, grind =] theorem perelmanWDensity_zero_left (τ : ℝ) (x : M) :
    perelmanWDensity I (0 : M → ℝ) τ x =
      (τ * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
          (Module.finrank ℝ E : ℝ)) *
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
  (perelmanWDensity_const I 0 τ x).trans (by simp)

/-- Pointwise additive shift law for $\mathcal{D}_g(f + c, \tau)$. -/
theorem perelmanWDensity_add_const (f : M → ℝ) (c τ : ℝ) (x : M) :
    perelmanWDensity I (fun y ↦ f y + c) τ x =
      Real.exp (-c) * perelmanWDensity I f τ x +
        c * Real.exp (-c) * (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-f x) := by
  rw [perelmanWDensity_def, perelmanWDensity_def, mgradient_add_const, neg_add, Real.exp_add]; ring

variable {I} in
/-- **Pointwise Schrödinger substitution ($f = -2\log u$)**: for differentiable $u$ with $u(x) > 0$,
$\mathcal{E}_g(-2\log u)(x) = 4\|\nabla u(x)\|^2 + \mathrm{Scal}_g(x)\,u(x)^2$. -/
theorem perelmanFDensity_neg_two_mul_log {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hupos : 0 < u x) :
    perelmanFDensity I (fun y ↦ -2 * Real.log (u y)) x =
      4 * ‖mgradient I u x‖ ^ 2 +
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x ^ 2 := by
  have hexp : Real.exp (-(-2 * Real.log (u x))) = u x ^ 2 := by
    rw [show -(-2 * Real.log (u x)) = Real.log (u x) * 2 by ring, Real.exp_mul,
      Real.exp_log hupos, Real.rpow_two]
  rw [perelmanFDensity_def, mgradient_neg_two_mul_log hu, hexp, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hne : u x ≠ 0 := hupos.ne'; field_simp; ring

variable {I} in
/-- **Pointwise inverse Schrödinger substitution ($u = e^{-f/2}$)**: for $f$ differentiable at $x$,
$4\|\nabla(e^{-f/2})(x)\|^2 + \mathrm{Scal}_g(x)(e^{-f(x)/2})^2 = \mathcal{E}_g(f)(x)$. -/
theorem schrodingerDensity_exp_neg_div_two {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    4 * ‖mgradient I (fun y ↦ Real.exp (-f y / 2)) x‖ ^ 2 +
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
          Real.exp (-f x / 2) ^ 2 = perelmanFDensity I f x := by
  have hsq : Real.exp (-f x / 2) ^ 2 = Real.exp (-f x) := by
    rw [sq, ← Real.exp_add, show -f x / 2 + -f x / 2 = -f x by ring]
  rw [mgradient_exp_neg_div_two hf, perelmanFDensity_def, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_pow, hsq]; ring

section IntegratedFunctionals

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Perelman's $\mathcal{F}$-functional** $\mathcal{F}_g(f) = \int_M \mathcal{E}_g(f)\,d\mu_g$. -/
def perelmanFFunctional (f : M → ℝ) : ℝ := ∫ x, perelmanFDensity I f x ∂riemannianVolume I M

theorem perelmanFFunctional_def (f : M → ℝ) :
    perelmanFFunctional I f = ∫ x, perelmanFDensity I f x ∂riemannianVolume I M := rfl

/-- Expanded integral form of Perelman's $\mathcal{F}$-functional:
$\mathcal{F}_g(f) = \int_M (\mathrm{Scal}_g + \|\nabla f\|^2) e^{-f}\,d\mu_g$. -/
theorem perelmanFFunctional_eq_integral (f : M → ℝ) :
    perelmanFFunctional I f =
      ∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
          ‖mgradient I f x‖ ^ 2) * Real.exp (-f x) ∂riemannianVolume I M := rfl

@[simp] theorem perelmanFFunctional_const (c : ℝ) :
    perelmanFFunctional I (fun _ : M ↦ c) =
      Real.exp (-c) *
        ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
          ∂riemannianVolume I M := by
  simp_rw [perelmanFFunctional_def, perelmanFDensity_const, mul_comm _ (Real.exp (-c)),
    integral_const_mul]

@[simp, grind =] theorem perelmanFFunctional_zero :
    perelmanFFunctional I (0 : M → ℝ) =
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
        ∂riemannianVolume I M :=
  (perelmanFFunctional_const I (M := M) 0).trans (by simp)

/-- Shifting $f$ by $c$ scales $\mathcal{F}_g(f)$ by $e^{-c}$. -/
@[simp] theorem perelmanFFunctional_add_const (f : M → ℝ) (c : ℝ) :
    perelmanFFunctional I (fun x ↦ f x + c) = Real.exp (-c) * perelmanFFunctional I f := by
  simp_rw [perelmanFFunctional_def, perelmanFDensity_add_const, integral_const_mul]

/-- **Normalized $\mathcal{F}$-energy shift invariance**: $\mathcal{F}_g(f) / Z_g(f)$ is invariant
under $f \mapsto f + c$. -/
theorem perelmanFFunctional_div_weightedVolume_add_const (f : M → ℝ) (c : ℝ) :
    perelmanFFunctional I (fun x ↦ f x + c) / weightedVolume I (fun x ↦ f x + c) =
      perelmanFFunctional I f / weightedVolume I f := by
  rw [perelmanFFunctional_add_const, weightedVolume_add_const,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **Perelman's Schrödinger functional**
$\mathcal{Q}_g(u) = \int_M (4\| \nabla u \|^2 + \mathrm{Scal}_g\,u^2)\,d\mu_g$. -/
def perelmanSchrodingerFunctional (u : M → ℝ) : ℝ :=
  ∫ x, (4 * ‖mgradient I u x‖ ^ 2 +
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x ^ 2)
    ∂riemannianVolume I M

theorem perelmanSchrodingerFunctional_def (u : M → ℝ) :
    perelmanSchrodingerFunctional I u =
      ∫ x, (4 * ‖mgradient I u x‖ ^ 2 +
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x ^ 2)
        ∂riemannianVolume I M := rfl

@[simp] theorem perelmanSchrodingerFunctional_const (c : ℝ) :
    perelmanSchrodingerFunctional I (fun _ : M ↦ c) =
      c ^ 2 *
        ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
          ∂riemannianVolume I M := by
  rw [perelmanSchrodingerFunctional_def]
  simp only [mgradient_const, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add]
  simp_rw [mul_comm _ (c ^ 2), integral_const_mul]

@[simp, grind =] theorem perelmanSchrodingerFunctional_zero :
    perelmanSchrodingerFunctional I (0 : M → ℝ) = 0 :=
  (perelmanSchrodingerFunctional_const I (M := M) 0).trans (by simp)

@[simp] theorem perelmanSchrodingerFunctional_neg (u : M → ℝ) :
    perelmanSchrodingerFunctional I (-u) = perelmanSchrodingerFunctional I u := by
  simp_rw [perelmanSchrodingerFunctional_def, mgradient_neg, norm_neg, Pi.neg_apply, neg_sq]

/-- **Perelman's $\mathcal{W}$-entropy**
$\mathcal{W}_g(f, \tau) = \int_M \mathcal{D}_g(f, \tau)\,d\mu_g$. -/
def perelmanWFunctional (f : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, perelmanWDensity I f τ x ∂riemannianVolume I M

theorem perelmanWFunctional_def (f : M → ℝ) (τ : ℝ) :
    perelmanWFunctional I f τ = ∫ x, perelmanWDensity I f τ x ∂riemannianVolume I M := rfl

@[simp, grind =] theorem perelmanWFunctional_zero_left (τ : ℝ) :
    perelmanWFunctional I (0 : M → ℝ) τ =
      ∫ x, (τ * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
          (Module.finrank ℝ E : ℝ)) *
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) ∂riemannianVolume I M := by
  simp_rw [perelmanWFunctional_def, perelmanWDensity_zero_left]

variable {I} in
/-- **Additive shift covariance of $\mathcal{W}_g$** under $\mu_g$-integrability. -/
theorem perelmanWFunctional_add_const {f : M → ℝ} (c : ℝ) {τ : ℝ}
    (hD : Integrable (perelmanWDensity I f τ) (riemannianVolume I M))
    (hf : Integrable (fun x ↦ Real.exp (-f x)) (riemannianVolume I M)) :
    perelmanWFunctional I (fun x ↦ f x + c) τ =
      Real.exp (-c) * perelmanWFunctional I f τ +
        c * Real.exp (-c) * (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          weightedVolume I f := by
  rw [perelmanWFunctional_def, perelmanWFunctional_def, weightedVolume_def]
  simp_rw [perelmanWDensity_add_const]
  rw [integral_add (hD.const_mul _) (hf.const_mul _), integral_const_mul, integral_const_mul]

variable {I} in
/-- **Integrated Schrödinger substitution ($f = -2\log u$)**: for differentiable $u > 0$,
$\mathcal{F}_g(-2\log u) = \mathcal{Q}_g(u)$. -/
theorem perelmanFFunctional_neg_two_mul_log {u : M → ℝ} (hu : MDifferentiable I 𝓘(ℝ) u)
    (hupos : ∀ x, 0 < u x) :
    perelmanFFunctional I (fun x ↦ -2 * Real.log (u x)) = perelmanSchrodingerFunctional I u :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    perelmanFDensity_neg_two_mul_log (hu x) (hupos x))

variable {I} in
/-- **Integrated inverse Schrödinger substitution ($u = e^{-f/2}$)**: for differentiable $f$,
$\mathcal{Q}_g(e^{-f/2}) = \mathcal{F}_g(f)$. -/
theorem perelmanSchrodingerFunctional_exp_neg_div_two {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f) :
    perelmanSchrodingerFunctional I (fun x ↦ Real.exp (-f x / 2)) = perelmanFFunctional I f :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦ schrodingerDensity_exp_neg_div_two (hf x))

end IntegratedFunctionals

end SmoothMetric

/-! ### 3. Closed-manifold drift representation and gradient Ricci soliton identities -/

section PositivityCompact

variable {I} [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem integrable_mul_exp_neg_of_compactSpace {g f : M → ℝ} (hg : Continuous g)
    (hf : Continuous f) :
    Integrable (fun x ↦ g x * Real.exp (-f x)) (riemannianVolume I M) :=
  (hg.mul (Real.continuous_exp.comp hf.neg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- On a nonempty compact Riemannian manifold, $Z_g(f) > 0$ for every continuous potential $f$. -/
theorem weightedVolume_pos_of_compactSpace [Nonempty M] {f : M → ℝ} (hf : Continuous f) :
    0 < weightedVolume I f := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact (Real.continuous_exp.comp hf.neg).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ (Real.exp_pos _).le)
    (x := x₀) (Real.exp_pos (-f x₀)).ne'

end PositivityCompact

section ClosedIdentities

variable {I} [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Closed-manifold weighted integration by parts**: on a compact smooth boundaryless manifold,
every $C^2$ potential $f$ satisfies
$\int_M \|\nabla f\|^2 e^{-f}\,d\mu_g = \int_M (\Delta f)\,e^{-f}\,d\mu_g$. -/
theorem integral_norm_sq_mgradient_mul_exp_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    (∫ x, ‖mgradient I f x‖ ^ 2 * Real.exp (-f x) ∂riemannianVolume I M) =
      ∫ x, laplaceBeltrami I f x * Real.exp (-f x) ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le one_le_two
  have hzero := integral_weightedLaplacian_eq_zero_of_compactSpace hf1 hf
  have hpt (x : M) : weightedLaplacian I f f x * Real.exp (-f x) =
      laplaceBeltrami I f x * Real.exp (-f x) - ‖mgradient I f x‖ ^ 2 * Real.exp (-f x) := by
    rw [weightedLaplacian_def, real_inner_self_eq_norm_sq, sub_mul]
  simp_rw [hpt] at hzero
  rw [integral_sub (integrable_mul_exp_neg_of_compactSpace (continuous_laplaceBeltrami hf)
    hf1.continuous) (integrable_mul_exp_neg_of_compactSpace (continuous_norm_sq_mgradient hf1)
    hf1.continuous)] at hzero; linarith

/-- **Closed-manifold soliton-trace representation of $\mathcal{F}_g$**: for $f \in C^2(M)$,
$\mathcal{F}_g(f) = \int_M (\mathrm{Scal}_g + \Delta f) e^{-f}\,d\mu_g$. -/
theorem perelmanFFunctional_eq_integral_scalarCurvature_add_laplaceBeltrami {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    perelmanFFunctional I f =
      ∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
          laplaceBeltrami I f x) * Real.exp (-f x) ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le one_le_two
  have hscal := (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
  have hs := integrable_mul_exp_neg_of_compactSpace (I := I) hscal hf1.continuous
  have hg := integrable_mul_exp_neg_of_compactSpace (I := I)
    (continuous_norm_sq_mgradient hf1) hf1.continuous
  have hl := integrable_mul_exp_neg_of_compactSpace (I := I)
    (continuous_laplaceBeltrami hf) hf1.continuous
  rw [perelmanFFunctional_eq_integral]; simp_rw [add_mul]
  rw [integral_add hs hg, integral_norm_sq_mgradient_mul_exp_neg hf, ← integral_add hs hl]

/-- **Perelman's second closed-manifold representation of $\mathcal{F}_g$**: for $f \in C^2(M)$,
$\mathcal{F}_g(f) = \int_M (\mathrm{Scal}_g + 2\Delta f - \|\nabla f\|^2) e^{-f}\,d\mu_g$. -/
theorem perelmanFFunctional_eq_integral_scalarCurvature_add_two_mul_laplaceBeltrami_sub
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    perelmanFFunctional I f =
      ∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
          2 * laplaceBeltrami I f x - ‖mgradient I f x‖ ^ 2) * Real.exp (-f x)
        ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le one_le_two
  have hscal := (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
  have h1 : Integrable (fun x ↦ ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
      laplaceBeltrami I f x) * Real.exp (-f x)) (riemannianVolume I M) :=
    integrable_mul_exp_neg_of_compactSpace (hscal.add (continuous_laplaceBeltrami hf))
      hf1.continuous
  have h2 : Integrable (fun x ↦ ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
      ‖mgradient I f x‖ ^ 2) * Real.exp (-f x)) (riemannianVolume I M) :=
    integrable_mul_exp_neg_of_compactSpace (hscal.add (continuous_norm_sq_mgradient hf1))
      hf1.continuous
  have hsub : perelmanFFunctional I f =
      2 * (∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
        laplaceBeltrami I f x) * Real.exp (-f x) ∂riemannianVolume I M) -
      ∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
        ‖mgradient I f x‖ ^ 2) * Real.exp (-f x) ∂riemannianVolume I M := by
    rw [← perelmanFFunctional_eq_integral_scalarCurvature_add_laplaceBeltrami hf,
      ← perelmanFFunctional_eq_integral]; ring
  rw [hsub, ← integral_const_mul, ← integral_sub (h1.const_mul 2) h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- **Exact $\mathcal{F}$-energy of a compact gradient Ricci soliton**:
$\mathcal{F}_g(f) = n\lambda Z_g(f)$. -/
theorem IsGradientRicciSoliton.perelmanFFunctional_eq {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) :
    perelmanFFunctional I f = (Module.finrank ℝ E : ℝ) * lam * weightedVolume I f := by
  rw [perelmanFFunctional_eq_integral_scalarCurvature_add_laplaceBeltrami
    (hsol.contMDiff.of_le (by simp))]
  simp_rw [hsol.scalarCurvature_add_laplaceBeltrami, integral_const_mul, weightedVolume_def]

/-- Sign characterization $\mathcal{F}_g(f) = 0 \iff \lambda = 0$ on a nonempty closed soliton
($n \ge 1$). -/
theorem IsGradientRicciSoliton.perelmanFFunctional_eq_zero_iff [Nonempty M] {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hdim : 1 ≤ Module.finrank ℝ E) :
    perelmanFFunctional I f = 0 ↔ lam = 0 := by
  have hZ := weightedVolume_pos_of_compactSpace (I := I) hsol.contMDiff.continuous
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  rw [hsol.perelmanFFunctional_eq, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right hZ.ne').resolve_left hn.ne', fun h ↦ Or.inl (Or.inr h)⟩

/-- Sign characterization $\mathcal{F}_g(f) > 0 \iff \lambda > 0$ on a nonempty closed soliton
($n \ge 1$). -/
theorem IsGradientRicciSoliton.perelmanFFunctional_pos_iff [Nonempty M] {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hdim : 1 ≤ Module.finrank ℝ E) :
    0 < perelmanFFunctional I f ↔ 0 < lam := by
  have hZ := weightedVolume_pos_of_compactSpace (I := I) hsol.contMDiff.continuous
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  rw [hsol.perelmanFFunctional_eq, mul_pos_iff_of_pos_right hZ, mul_pos_iff_of_pos_left hn]

/-- Sign characterization $\mathcal{F}_g(f) < 0 \iff \lambda < 0$ on a nonempty closed soliton
($n \ge 1$). -/
theorem IsGradientRicciSoliton.perelmanFFunctional_neg_iff [Nonempty M] {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hdim : 1 ≤ Module.finrank ℝ E) :
    perelmanFFunctional I f < 0 ↔ lam < 0 := by
  have hZ := weightedVolume_pos_of_compactSpace (I := I) hsol.contMDiff.continuous
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  rw [hsol.perelmanFFunctional_eq, mul_neg_iff]
  refine ⟨fun h ↦ ?_, fun hlam ↦ Or.inr ⟨mul_neg_of_pos_of_neg hn hlam, hZ⟩⟩
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · exact (mul_neg_iff.mp h1).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨hn', _⟩ ↦ by linarith)

/-- **$\mathcal{W}$-entropy of a compact shrinking gradient Ricci soliton** ($\tau > 0$,
$\lambda = (2\tau)^{-1}$). -/
theorem IsGradientRicciSoliton.perelmanWFunctional_eq {f : M → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hsol : IsGradientRicciSoliton I f (1 / (2 * τ))) :
    perelmanWFunctional I f τ =
      ∫ x, (f x - (Module.finrank ℝ E : ℝ) / 2) *
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
          ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set K : ℝ := (4 * Real.pi * τ) ^ (-n / 2)
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hsol.contMDiff.of_le (by simp)
  have hscal := (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
  have hintF : Integrable (perelmanFDensity I f) (riemannianVolume I M) :=
    integrable_mul_exp_neg_of_compactSpace (hscal.add (continuous_norm_sq_mgradient hf1))
      hf1.continuous
  have hintExp : Integrable (fun x ↦ Real.exp (-f x)) (riemannianVolume I M) := by
    simpa only [one_mul] using integrable_mul_exp_neg_of_compactSpace (I := I)
      (continuous_const (y := (1 : ℝ))) hf1.continuous
  have hintFn : Integrable (fun x ↦ ((f x - n) * K) * Real.exp (-f x)) (riemannianVolume I M) :=
    integrable_mul_exp_neg_of_compactSpace
      ((hf1.continuous.sub continuous_const).mul continuous_const) hf1.continuous
  have hpt (x : M) : perelmanWDensity I f τ x =
      (τ * K) * perelmanFDensity I f x + ((f x - n) * K) * Real.exp (-f x) := by
    rw [perelmanWDensity_def, perelmanFDensity_def]; dsimp only [K, n]; ring
  rw [perelmanWFunctional_def]; simp_rw [hpt]
  rw [integral_add (hintF.const_mul _) hintFn, integral_const_mul, ← perelmanFFunctional_def,
    hsol.perelmanFFunctional_eq]
  have hτcancel : (τ * K) * (n * (1 / (2 * τ)) * weightedVolume I f) =
      ∫ x, (n / 2 * K) * Real.exp (-f x) ∂riemannianVolume I M := by
    rw [integral_const_mul, ← weightedVolume_def]; have := hτ.ne'; field_simp
  rw [hτcancel, ← integral_add (hintExp.const_mul _) hintFn]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only [K, n]; ring)

end ClosedIdentities

end AmbientManifold

/-! ### 4. Euclidean Gaussian conjugate-heat potentials and strict scale optimality -/

section GaussianMoments

private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2)) = (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := by
  have hb0 : b ≠ 0 := hb.ne'
  let g : ℝ → ℝ := fun t ↦ -(2 * b)⁻¹ * t * Real.exp (-b * t ^ 2)
  let g' : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-b * t ^ 2) - (2 * b)⁻¹ * Real.exp (-b * t ^ 2)
  have hderiv (t : ℝ) : HasDerivAt g (g' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * b)⁻¹ * s) (-(2 * b)⁻¹) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 * b)⁻¹)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s ^ 2))
        (Real.exp (-b * t ^ 2) * (-b * (2 * t))) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (-b)).exp) using 1; ring
    convert h1.mul h2 using 1; dsimp [g']; field_simp; ring
  have htend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
    have hexp0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0))
    simpa [g, mul_assoc] using (ho.tendsto_zero_of_tendsto hexp0).const_mul (-(2 * b)⁻¹)
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) := integrable_exp_neg_mul_sq hb
  have hint_on : IntegrableOn g' (Set.Ioi 0) :=
    hint_sq.integrableOn.sub (hint_exp.integrableOn.const_mul _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun t _ ↦ hderiv t)
    hint_on htend
  have hIoi : (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2)) =
      (2 * b)⁻¹ * (Real.sqrt (Real.pi / b) / 2) := by
    simp only [g, mul_zero] at hftc; dsimp [g'] at hftc
    rw [integral_sub hint_sq.integrableOn (hint_exp.integrableOn.const_mul _), integral_const_mul,
      integral_gaussian_Ioi b] at hftc; linarith
  have hsymm : (∫ t in Set.Iic (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2) := by
    have h := (integral_comp_neg_Ioi 0 (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2))).symm
    simp only [neg_zero, neg_sq] at h; exact h
  rw [← integral_add_compl measurableSet_Ioi hint_sq, Set.compl_Ioi, hsymm, hIoi]; ring

private theorem integrable_coord_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℝ}
    (hb : 0 < b) (i : ι) :
    Integrable (fun v : ι → ℝ ↦ ∏ j, (if j = i then v j ^ 2 else 1) * Real.exp (-b * v j ^ 2)) := by
  refine Integrable.fintype_prod
    (f := fun j (t : ℝ) ↦ (if j = i then t ^ 2 else 1) * Real.exp (-b * t ^ 2)) fun j ↦ ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  · simp only [hji, ↓reduceIte, one_mul]; exact integrable_exp_neg_mul_sq hb

private theorem sum_sq_mul_exp_eq_sum_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℝ)
    (v : ι → ℝ) :
    (∑ i, v i ^ 2) * Real.exp (-b * ∑ i, v i ^ 2) =
      ∑ i, ∏ j, (if j = i then v j ^ 2 else 1) * Real.exp (-b * v j ^ 2) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j ↦ v j ^ 2)]
  simp only [Finset.mem_univ, ↓reduceIte, ← Real.exp_sum, Finset.mul_sum]

private theorem integral_sum_sq_mul_exp_neg_mul_sum_sq {ι : Type*} [Fintype ι] {b : ℝ}
    (hb : 0 < b) :
    Integrable (fun v : ι → ℝ ↦ (∑ i, v i ^ 2) * Real.exp (-b * ∑ i, v i ^ 2)) ∧
      (∫ v : ι → ℝ, (∑ i, v i ^ 2) * Real.exp (-b * ∑ i, v i ^ 2)) =
        ((Fintype.card ι : ℝ) / (2 * b)) * (Real.pi / b) ^ ((Fintype.card ι : ℝ) / 2) := by
  classical
  simp_rw [sum_sq_mul_exp_eq_sum_prod b]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_prod hb i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_prod hb i]
  have hpib : 0 ≤ Real.pi / b := (div_pos Real.pi_pos hb).le
  have hsqrt_pow : Real.sqrt (Real.pi / b) ^ Fintype.card ι =
      (Real.pi / b) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpib,
      show (1 / 2 : ℝ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) / 2 by ring]
  have heval (i : ι) :
      (∫ v : ι → ℝ, ∏ j, (if j = i then v j ^ 2 else 1) * Real.exp (-b * v j ^ 2)) =
        (2 * b)⁻¹ * (Real.pi / b) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun j (t : ℝ) ↦ (if j = i then t ^ 2 else 1) * Real.exp (-b * t ^ 2))]
    have hfactor (j : ι) :
        (∫ t : ℝ, (if j = i then t ^ 2 else 1) * Real.exp (-b * t ^ 2)) =
          (if j = i then (2 * b)⁻¹ else 1) * Real.sqrt (Real.pi / b) := by
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, integral_sq_mul_exp_neg_mul_sq hb]
      · simp only [hji, ↓reduceIte, one_mul, integral_gaussian b]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ ↦ (2 * b)⁻¹),
      Finset.prod_const, Finset.card_univ, hsqrt_pow]; simp
  simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Integrability of the radial Gaussian $y \mapsto e^{-b \|y\|^2}$ on any finite-dimensional real
inner product space for $b > 0$. -/
theorem integrable_rexp_neg_mul_sq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : E ↦ Real.exp (-b * ‖y‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := b)
    (by simpa using hb) 0 0
  refine (Complex.reCLM.integrable_comp hc).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private theorem norm_sq_mul_rexp_neg_mul_sq_norm_moment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)) volume ∧
      (∫ y : E, ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)) =
        ((Module.finrank ℝ E : ℝ) / (2 * b)) *
          (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let ι := Fin (Module.finrank ℝ E)
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  have hnorm (v : ι → ℝ) : ‖e ((MeasurableEquiv.toLp 2 (ι → ℝ)) v)‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, MeasurableEquiv.coe_toLp, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hfun : (fun v : ι → ℝ ↦ ‖e ((MeasurableEquiv.toLp 2 (ι → ℝ)) v)‖ ^ 2 *
      Real.exp (-b * ‖e ((MeasurableEquiv.toLp 2 (ι → ℝ)) v)‖ ^ 2)) =
      fun v ↦ (∑ i : ι, v i ^ 2) * Real.exp (-b * ∑ i : ι, v i ^ 2) := by
    ext v; rw [hnorm]
  obtain ⟨hint, hint_eq⟩ := integral_sum_sq_mul_exp_neg_mul_sum_sq (ι := ι) hb
  refine ⟨?_, ?_⟩
  · rw [← e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding,
      ← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
    exact hint.congr (Filter.Eventually.of_forall fun v ↦ (congrFun hfun v).symm)
  · rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding,
      ← (PiLp.volume_preserving_toLp ι).integral_comp
        (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
    change (∫ v : ι → ℝ, ‖e ((MeasurableEquiv.toLp 2 (ι → ℝ)) v)‖ ^ 2 *
      Real.exp (-b * ‖e ((MeasurableEquiv.toLp 2 (ι → ℝ)) v)‖ ^ 2)) = _
    rw [hfun, hint_eq, Fintype.card_fin]

end GaussianMoments

section PotentialDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **normalized Euclidean Gaussian conjugate-heat potential**
$f_{x_0, \sigma, \tau}(x) = \frac{\|x - x_0\|^2}{4\sigma} +
\frac{n}{2}\log(\frac{\sigma}{\tau})$ where $n = \dim_{\mathbb{R}} E$. -/
def gaussianConjugatePotential (x₀ : E) (σ τ : ℝ) (x : E) : ℝ :=
  ‖x - x₀‖ ^ 2 / (4 * σ) + (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ / τ)

theorem gaussianConjugatePotential_def (x₀ : E) (σ τ : ℝ) (x : E) :
    gaussianConjugatePotential x₀ σ τ x =
      ‖x - x₀‖ ^ 2 / (4 * σ) + (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ / τ) := rfl

@[simp] theorem gaussianConjugatePotential_self_center (x₀ : E) (σ τ : ℝ) :
    gaussianConjugatePotential x₀ σ τ x₀ =
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ / τ) := by
  simp [gaussianConjugatePotential_def]

@[simp, grind =] theorem gaussianConjugatePotential_same_scale (x₀ : E) (τ : ℝ) (x : E) :
    gaussianConjugatePotential x₀ τ τ x = ‖x - x₀‖ ^ 2 / (4 * τ) := by
  by_cases hτ : τ = 0 <;> simp [gaussianConjugatePotential_def, hτ]

private theorem gaussian_density_rewrite (x₀ : E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : E) :
    (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-gaussianConjugatePotential x₀ σ τ x) =
      (4 * Real.pi * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(4 * σ)⁻¹ * ‖x - x₀‖ ^ 2) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hστ : 0 < σ / τ := div_pos hσ hτ
  have hexp_split : Real.exp (-gaussianConjugatePotential x₀ σ τ x) =
      (σ / τ) ^ (-n / 2) * Real.exp (-(4 * σ)⁻¹ * ‖x - x₀‖ ^ 2) := by
    rw [gaussianConjugatePotential_def,
      show -(‖x - x₀‖ ^ 2 / (4 * σ) + n / 2 * Real.log (σ / τ)) =
        (-n / 2) * Real.log (σ / τ) + (-(4 * σ)⁻¹ * ‖x - x₀‖ ^ 2) by ring,
      Real.exp_add, Real.rpow_def_of_pos hστ, mul_comm (Real.log (σ / τ)) (-n / 2)]
  have hscale : (4 * Real.pi * τ) ^ (-n / 2) * (σ / τ) ^ (-n / 2) =
      (4 * Real.pi * σ) ^ (-n / 2) := by
    rw [← Real.mul_rpow (by positivity) hστ.le]; congr 1; have := hτ.ne'; field_simp
  rw [hexp_split, ← mul_assoc, hscale]

end PotentialDefs

section FlatModelSpace

open _root_.FiberBundle Riemannian.Tensor Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space equipped with its canonical flat Riemannian
metric, `riemannianVolume 𝓘(ℝ, E) E` coincides with Lebesgue–Haar `volume`. -/
@[simp] theorem riemannianVolume_model_space [MeasurableSpace E] [BorelSpace E] :
    riemannianVolume 𝓘(ℝ, E) E = (volume : Measure E) := by
  symm; rw [eq_riemannianVolume_iff]; intro α; ext s hs
  have hgram (y : E) : chartGramMatrix (I := 𝓘(ℝ, E)) α y =
      Matrix.gram ℝ (Module.finBasis ℝ E) := by
    ext i j
    rw [chartGramMatrix_apply, chartLocalFrame_eq_symmL, chartLocalFrame_eq_symmL,
      Matrix.gram_apply]; simp; rfl
  have hdens (y : E) : chartVolumeDensity (I := 𝓘(ℝ, E)) α y =
      Real.sqrt (Matrix.gram ℝ (Module.finBasis ℝ E)).det := by rw [chartVolumeDensity_def, hgram]
  rw [Measure.restrict_apply hs, chartRiemannianVolume_apply α hs, chartAt_self_eq,
    OpenPartialHomeomorph.refl_source, inter_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, inter_univ, PartialEquiv.refl_coe, image_id]
  simp_rw [hdens, setLIntegral_const]
  rw [(Module.finBasis ℝ E).volume_eq_smul_addHaar, smul_apply, smul_eq_mul]
  have hm : ‹MeasurableSpace E› = extChartAtMeasurableSpaceE :=
    BorelSpace.measurable_eq.trans extChartAtBorelSpaceE.measurable_eq.symm
  congr!

omit [FiniteDimensional ℝ E] in
/-- Smoothness of the Gaussian conjugate-heat potential $f_{x_0, \sigma, \tau}$ on $E$. -/
theorem contMDiff_gaussianConjugatePotential (x₀ : E) (σ τ : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (gaussianConjugatePotential x₀ σ τ) := by
  have hdiff : ContDiff ℝ ∞ (gaussianConjugatePotential x₀ σ τ) := by
    rw [funext (gaussianConjugatePotential_def x₀ σ τ)]
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (4 * σ)).add contDiff_const
  exact hdiff.contMDiff

/-- Riemannian gradient $\nabla f_{x_0, \sigma, \tau}(x) = (2\sigma)^{-1}(x - x_0)$ on flat $E$. -/
theorem mgradient_gaussianConjugatePotential (x₀ : E) (σ τ : ℝ) (x : E) :
    mgradient 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) x =
      (tangentSpaceCastModel 𝓘(ℝ, E) x).symm ((2 * σ)⁻¹ • (x - x₀)) := by
  have hfun : gaussianConjugatePotential x₀ σ τ =
      fun y : E ↦ ((4 * σ)⁻¹ * ‖y - x₀‖ ^ 2) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ / τ) := by
    ext y; rw [gaussianConjugatePotential_def, div_eq_inv_mul]
  rw [hfun, mgradient_add_const]; symm; rw [eq_mgradient_iff]; intro v
  have hnsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (2 • innerSL ℝ (x - x₀)) (x - x₀) := by
    rw [← fderiv_norm_sq_apply (x - x₀)]
    exact ((contDiff_norm_sq ℝ).differentiable one_ne_zero (x - x₀)).hasFDerivAt
  have hhas : HasFDerivAt (fun y : E ↦ (4 * σ)⁻¹ * ‖y - x₀‖ ^ 2)
      ((4 * σ)⁻¹ • (2 • innerSL ℝ (x - x₀))) x := by
    simpa [Function.comp_def] using
      (hnsq.comp x ((hasFDerivAt_id x).sub_const x₀)).const_mul (4 * σ)⁻¹
  rw [inner_tangentSpace_vectorSpace, mvfderiv_eq_fderiv, hhas.fderiv,
    ContinuousLinearMap.comp_apply]
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E) x
      ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm ((2 * σ)⁻¹ • (x - x₀))))
      (NormedSpace.fromTangentSpace x v) = _
  simp only [ContinuousLinearEquiv.apply_symm_apply, smul_apply, ContinuousLinearEquiv.coe_coe,
    innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]; ring

/-- Squared gradient norm $\|\nabla f_{x_0, \sigma, \tau}(x)\|^2 = \|x - x_0\|^2 / (4\sigma^2)$. -/
theorem norm_sq_mgradient_gaussianConjugatePotential (x₀ : E) (σ τ : ℝ) (x : E) :
    ‖mgradient 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) x‖ ^ 2 =
      ‖x - x₀‖ ^ 2 / (4 * σ ^ 2) := by
  rw [mgradient_gaussianConjugatePotential, norm_tangentSpace_vectorSpace]
  change ‖tangentSpaceCastModel 𝓘(ℝ, E) x _‖ ^ 2 = _
  simp only [ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Shrinking gradient Ricci soliton realization**: $f_{x_0, \tau, \tau}$ is a gradient Ricci
soliton on flat $E$ with soliton constant $\lambda = (2\tau)^{-1}$. -/
theorem isGradientRicciSoliton_gaussianConjugatePotential (x₀ : E) (τ : ℝ) :
    IsGradientRicciSoliton 𝓘(ℝ, E) (gaussianConjugatePotential x₀ τ τ) (1 / (2 * τ)) where
  contMDiff := contMDiff_gaussianConjugatePotential x₀ τ τ
  bakryEmeryRicci_eq x u v := by
    rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space x,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_add, hessian_def]
    have hm : mgradient 𝓘(ℝ, E) (gaussianConjugatePotential x₀ τ τ) =
        fun y : E ↦ (2 * τ)⁻¹ • (y - x₀) := funext (mgradient_gaussianConjugatePotential x₀ τ τ)
    have hhas : HasFDerivAt (fun y : E ↦ (2 * τ)⁻¹ • (y - x₀))
        ((2 * τ)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul (2 * τ)⁻¹
    have hconn := leviCivitaConnection_eq_fderiv_model_space (hm ▸ hhas.differentiableAt)
      (tangentSpaceCastModel 𝓘(ℝ, E) x u)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hconn
    have hfderiv : fderiv ℝ (mgradient 𝓘(ℝ, E) (gaussianConjugatePotential x₀ τ τ)) x =
        (2 * τ)⁻¹ • ContinuousLinearMap.id ℝ E := hm ▸ hhas.fderiv
    rw [inner_tangentSpace_vectorSpace]
    change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E) x _) (tangentSpaceCastModel 𝓘(ℝ, E) x v) = _
    rw [hconn, hfderiv]; simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
    change (2 * τ)⁻¹ * inner ℝ (NormedSpace.fromTangentSpace x u)
      (NormedSpace.fromTangentSpace x v) = _
    rw [← inner_tangentSpace_vectorSpace, one_div]

section GaussianEntropyIntegrals

variable [MeasurableSpace E] [BorelSpace E]

/-- **Unit mass normalization** $\int_E (4\pi\tau)^{-n/2} e^{-f_{x_0, \sigma, \tau}}\,d\mu_E = 1$
for $\sigma, \tau > 0$. -/
theorem integral_gaussianConjugatePotential_eq_one (x₀ : E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    (∫ x : E, (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-gaussianConjugatePotential x₀ σ τ x) ∂riemannianVolume 𝓘(ℝ, E) E) = 1 := by
  have hb : 0 < (4 * σ)⁻¹ := inv_pos.mpr (by positivity)
  rw [riemannianVolume_model_space]; simp_rw [gaussian_density_rewrite x₀ hσ hτ]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y : E ↦ Real.exp (-(4 * σ)⁻¹ * ‖y‖ ^ 2)) x₀,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb]
  have hpib : Real.pi / (4 * σ)⁻¹ = 4 * Real.pi * σ := by have := hσ.ne'; field_simp
  rw [hpib, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * σ),
    show -n / 2 + n / 2 = 0 by ring, Real.rpow_zero]

/-- **Closed-form Euclidean Gaussian $\mathcal{W}$-entropy** ($\sigma, \tau > 0$):
$\mathcal{W}_E(f_{x_0, \sigma, \tau}, \tau) =
\frac{n}{2}(\frac{\tau}{\sigma} - 1 - \log(\frac{\tau}{\sigma}))$. -/
theorem perelmanWFunctional_gaussianConjugatePotential (x₀ : E) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    perelmanWFunctional 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) τ =
      ((Module.finrank ℝ E : ℝ) / 2) * (τ / σ - 1 - Real.log (τ / σ)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set b : ℝ := (4 * σ)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set Kσ : ℝ := (4 * Real.pi * σ) ^ (-n / 2)
  set A : ℝ := τ / (4 * σ ^ 2) + 1 / (4 * σ)
  set B : ℝ := n / 2 * Real.log (σ / τ) - n
  have hpt (x : E) : perelmanWDensity 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) τ x =
      (Kσ * A) * (‖x - x₀‖ ^ 2 * Real.exp (-b * ‖x - x₀‖ ^ 2)) +
        (Kσ * B) * Real.exp (-b * ‖x - x₀‖ ^ 2) := by
    rw [perelmanWDensity_def, scalarCurvature_leviCivitaConnection_model_space, zero_add,
      norm_sq_mgradient_gaussianConjugatePotential, mul_assoc,
      gaussian_density_rewrite x₀ hσ hτ, gaussianConjugatePotential_def]
    dsimp only [Kσ, A, B, b, n]; ring
  obtain ⟨hint_m, hval_m⟩ := norm_sq_mul_rexp_neg_mul_sq_norm_moment (E := E) hb
  have hint1 := hint_m.comp_sub_right x₀
  have hint2 := (integrable_rexp_neg_mul_sq_norm (E := E) hb).comp_sub_right x₀
  have hKcancel : Kσ * (Real.pi / b) ^ (n / 2) = 1 := by
    have hpib : Real.pi / b = 4 * Real.pi * σ := by dsimp [b]; have := hσ.ne'; field_simp
    dsimp [Kσ]; rw [hpib, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * σ),
      show -n / 2 + n / 2 = 0 by ring, Real.rpow_zero]
  rw [perelmanWFunctional_def, riemannianVolume_model_space]; simp_rw [hpt]
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)) x₀,
    integral_sub_right_eq_self (fun y : E ↦ Real.exp (-b * ‖y‖ ^ 2)) x₀,
    hval_m, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb]
  have hnb : n / (2 * b) = 2 * n * σ := by dsimp [b]; have := hσ.ne'; field_simp; ring
  have h1 : (Kσ * A) * ((n / (2 * b)) * (Real.pi / b) ^ (n / 2)) = A * (2 * n * σ) := by
    rw [show (Kσ * A) * ((n / (2 * b)) * (Real.pi / b) ^ (n / 2)) =
      A * (n / (2 * b)) * (Kσ * (Real.pi / b) ^ (n / 2)) by ring, hKcancel, mul_one, hnb]
  have h2 : (Kσ * B) * (Real.pi / b) ^ (n / 2) = B := by
    rw [show (Kσ * B) * (Real.pi / b) ^ (n / 2) = B * (Kσ * (Real.pi / b) ^ (n / 2)) by ring,
      hKcancel, mul_one]
  have hlog : Real.log (σ / τ) = -Real.log (τ / σ) := by
    rw [Real.log_div hσ.ne' hτ.ne', Real.log_div hτ.ne' hσ.ne']; ring
  rw [h1, h2]; dsimp [A, B, n]; rw [hlog]; have := hσ.ne'; field_simp; ring

/-- **Nonnegativity of Euclidean Gaussian $\mathcal{W}$-entropy** for $\sigma, \tau > 0$. -/
theorem perelmanWFunctional_gaussianConjugatePotential_nonneg (x₀ : E) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    0 ≤ perelmanWFunctional 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) τ := by
  rw [perelmanWFunctional_gaussianConjugatePotential x₀ hσ hτ]
  exact mul_nonneg (by positivity) (by linarith [Real.log_le_sub_one_of_pos (div_pos hτ hσ)])

/-- **Strict scale optimality** ($n \ge 1$): $\mathcal{W}_E(f_{x_0, \sigma, \tau}, \tau) = 0
\iff \sigma = \tau$. -/
theorem perelmanWFunctional_gaussianConjugatePotential_eq_zero_iff_of_finrank
    (hdim : 1 ≤ Module.finrank ℝ E) (x₀ : E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    perelmanWFunctional 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) τ = 0 ↔ σ = τ := by
  rw [perelmanWFunctional_gaussianConjugatePotential x₀ hσ hτ, mul_eq_zero]
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := h.resolve_left hn.ne'
    by_contra hne
    have hdiv_ne : τ / σ ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hσ.ne').mp hd).symm
    linarith [Real.log_lt_sub_one_of_pos (div_pos hτ hσ) hdiv_ne]
  · subst h; right; rw [div_self hσ.ne', sub_self, Real.log_one, sub_zero]

/-- **Strict scale optimality** on `[Nontrivial E]`: $\mathcal{W}_E(f_{x_0, \sigma, \tau}, \tau) = 0
\iff \sigma = \tau$. -/
theorem perelmanWFunctional_gaussianConjugatePotential_eq_zero_iff [Nontrivial E]
    (x₀ : E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    perelmanWFunctional 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) τ = 0 ↔ σ = τ :=
  perelmanWFunctional_gaussianConjugatePotential_eq_zero_iff_of_finrank Module.finrank_pos
    x₀ hσ hτ

end GaussianEntropyIntegrals

/-- Explicit strict-positivity witness on `EuclideanSpace ℝ (Fin 2)` at doubled scale
$\sigma = 2\tau$ ($\tau > 0$). -/
theorem perelmanWFunctional_gaussianConjugatePotential_two_mul_pos
    (x₀ : EuclideanSpace ℝ (Fin 2)) {τ : ℝ} (hτ : 0 < τ) :
    0 < perelmanWFunctional 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (gaussianConjugatePotential x₀ (2 * τ) τ) τ := by
  have h2τ : 0 < 2 * τ := by positivity
  have hne : 2 * τ ≠ τ := by linarith
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine lt_of_le_of_ne (perelmanWFunctional_gaussianConjugatePotential_nonneg x₀ h2τ hτ)
    (Ne.symm fun h0 ↦ hne ?_)
  exact (perelmanWFunctional_gaussianConjugatePotential_eq_zero_iff_of_finrank hdim x₀ h2τ hτ).mp h0

end FlatModelSpace

end TauCeti.Manifold

end
