module

public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Algebraic and Analytic Newton and Schröder Root-Finding Operators

This module develops the analytic, algebraic, and Riemann-sphere foundations of Newton's and
Schröder's iterative root-finding operators:

1. **Analytic planar operators (`PaperLib.Complex`)**: the degree of logarithmic convexity
   $L_f(z) = f(z) f''(z) / f'(z)^2$, the Newton step $N_f(z) = z - f(z) / f'(z)$, and the Schröder
   step $S_f(z) = z - f(z) f'(z) / (f'(z)^2 - f(z) f''(z))$ on $\mathbb{C} \to \mathbb{C}$, together
   with the representation $S_f(z) = z - (1 - L_f(z))^{-1} f(z)/f'(z)$, the identity
   $N_{f / f'}(z) = S_f(z)$, and nonzero scalar invariance.
2. **Algebraic rational-function lifts (`PaperLib.Polynomial`)**: canonical rational functions
   `PaperLib.Polynomial.logConvexityRatFunc`, `PaperLib.Polynomial.newtonRatFunc`, and
   `PaperLib.Polynomial.schroderRatFunc` in `RatFunc K` over any field $K$, with the algebraic
   identity relating $S_f$ and $L_f$ and invariance under multiplication by nonzero constants.
3. **Riemann-sphere lifts and dynamics (`PaperLib.OnePoint`, `PaperLib.RatFunc`,
   `PaperLib.Polynomial`)**: continuous density uniqueness on $\widehat{\mathbb{C}} =
   \mathrm{OnePoint}\,\mathbb{C}$ off finite planar sets, the holomorphic evaluation bridge
   `PaperLib.RatFunc.toSphere` built on
   `TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`, the global holomorphic endomorphisms
   `PaperLib.Polynomial.newtonSphere` and `PaperLib.Polynomial.schroderSphere`, agreement with
   analytic planar steps off critical/denominator zeros, the root fixed-point theorem at roots of
   arbitrary multiplicity, global one-step Schröder and linear Newton convergence on single-root
   polynomials, and reduced coprime rational formulas for two-root polynomials
   $f(X) = (X - a)^m (X - b)^n$.

## Main definitions

- `PaperLib.Complex.logConvexity`, `PaperLib.Complex.newtonStep`, `PaperLib.Complex.schroderStep`:
  analytic planar logarithmic convexity, Newton, and Schröder operators on $\mathbb{C}$.
- `PaperLib.Polynomial.logConvexityRatFunc`, `PaperLib.Polynomial.newtonRatFunc`,
  `PaperLib.Polynomial.schroderRatFunc`: algebraic rational-function operators in $K(X)$.
- `PaperLib.RatFunc.toSphere`, `PaperLib.Polynomial.newtonSphere`,
  `PaperLib.Polynomial.schroderSphere`: holomorphic Riemann-sphere evaluation and global
  root-finding endomorphisms on $\widehat{\mathbb{C}}$.

## Main results

- `PaperLib.Complex.schroderStep_eq_sub_div_one_sub_logConvexity`,
  `PaperLib.Complex.newtonStep_div_deriv_eq_schroderStep`: logarithmic-convexity representation
  and Schröder's identity $N_{f / f'}(z) = S_f(z)$ on $\mathbb{C}$.
- `PaperLib.Polynomial.schroderRatFunc_eq_sub_div_one_sub_logConvexityRatFunc`,
  `PaperLib.Polynomial.logConvexityRatFunc_C_mul`, `PaperLib.Polynomial.newtonRatFunc_C_mul`,
  `PaperLib.Polynomial.schroderRatFunc_C_mul`: algebraic identity and nonzero scalar invariance in
  $K(X)$.
- `PaperLib.OnePoint.eq_of_continuous_of_eq_compl_finite`,
  `PaperLib.OnePoint.apply_eq_of_continuous_of_eq_compl_finite`: uniqueness of continuous sphere
  maps off finite subsets of $\mathbb{C}$.
- `PaperLib.RatFunc.continuous_toSphere`, `PaperLib.RatFunc.mdifferentiable_toSphere`,
  `PaperLib.RatFunc.toSphere_div_coe_of_eval_ne_zero`,
  `PaperLib.RatFunc.toSphere_div_coe_eq_infty_of_eval_eq_zero`: holomorphic Riemann-sphere
  evaluation of complex rational functions.
- `PaperLib.Polynomial.newtonSphere_coe_eq_newtonStep`,
  `PaperLib.Polynomial.schroderSphere_coe_eq_schroderStep`,
  `PaperLib.Polynomial.newtonSphere_coe_of_isRoot`,
  `PaperLib.Polynomial.schroderSphere_coe_of_isRoot`: agreement with planar steps and root
  fixed-point theorems at roots of arbitrary multiplicity.
- `PaperLib.Polynomial.newtonRatFunc_X_pow`, `PaperLib.Polynomial.schroderRatFunc_X_pow`,
  `PaperLib.Polynomial.iterate_newtonSphere_X_pow_coe`,
  `PaperLib.Polynomial.tendsto_iterate_newtonSphere_X_pow_coe`,
  `PaperLib.Polynomial.newtonRatFunc_C_mul_X_sub_C_pow`,
  `PaperLib.Polynomial.schroderRatFunc_C_mul_X_sub_C_pow`,
  `PaperLib.Polynomial.tendsto_iterate_newtonSphere_C_mul_X_sub_C_pow_coe`: single-root formulas
  and global convergence.
- `PaperLib.Polynomial.newtonRatFunc_mul_X_sub_C`,
  `PaperLib.Polynomial.isCoprime_newton_mul_X_sub_C`,
  `PaperLib.Polynomial.schroderRatFunc_pow_mul_pow`,
  `PaperLib.Polynomial.isCoprime_schroder_pow_mul_pow`,
  `PaperLib.Polynomial.schroderRatFunc_mul_X_sub_C`,
  `PaperLib.Polynomial.schroderRatFunc_X_sub_one_pow_mul_X_add_one_pow`: explicit reduced two-root
  rational formulas.

## References

- Alan F. Beardon, *Iteration of Rational Functions*, Graduate Texts in Mathematics 132,
  Springer-Verlag, New York, 1991, DOI `10.1007/978-1-4612-4422-6`, ISBN `978-0-387-97589-4`.
- John Milnor, *Dynamics in One Complex Variable*, 2nd ed., Vieweg, Braunschweig, 2000,
  DOI `10.1007/978-3-663-08092-3`, ISBN `978-3-528-13130-2`.
- Ernst Schröder, *Ueber unendlich viele Algorithmen zur Auflösung der Gleichungen*,
  Mathematische Annalen, 1870, DOI `10.1007/bf01444024`.
- Edward R. Vrscay and William J. Gilbert, *Extraneous fixed points, basin boundaries and chaotic
  dynamics for Schröder and König rational iteration functions*, Numerische Mathematik, 1988,
  DOI `10.1007/bf01401018`.
-/

public section

open Filter Function _root_.OnePoint _root_.Polynomial Set Topology
open scoped Manifold

/-! ### Part 1: Analytic Newton, Schröder, and Logarithmic-Convexity Operators on `ℂ` -/

namespace PaperLib.Complex

/-- The degree of logarithmic convexity $L_f(z) := f(z) f''(z) / f'(z)^2$ of a complex map
$f \colon \mathbb{C} \to \mathbb{C}$ at $z \in \mathbb{C}$. -/
noncomputable def logConvexity (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv (deriv f) z / deriv f z ^ 2

/-- Function-level definitional unfolding of `PaperLib.Complex.logConvexity`. -/
theorem logConvexity_def (f : ℂ → ℂ) :
    logConvexity f = fun z ↦ f z * deriv (deriv f) z / deriv f z ^ 2 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.logConvexity`. -/
theorem logConvexity_apply (f : ℂ → ℂ) (z : ℂ) :
    logConvexity f z = f z * deriv (deriv f) z / deriv f z ^ 2 := by
  rfl

/-- The planar Newton step operator $N_f(z) := z - f(z) / f'(z)$ of $f \colon \mathbb{C} \to
\mathbb{C}$ at $z \in \mathbb{C}$. -/
noncomputable def newtonStep (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z - f z / deriv f z

/-- Function-level definitional unfolding of `PaperLib.Complex.newtonStep`. -/
theorem newtonStep_def (f : ℂ → ℂ) :
    newtonStep f = fun z ↦ z - f z / deriv f z := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.newtonStep`. -/
theorem newtonStep_apply (f : ℂ → ℂ) (z : ℂ) :
    newtonStep f z = z - f z / deriv f z := by
  rfl

/-- The planar Schröder step operator
$S_f(z) := z - f(z) f'(z) / (f'(z)^2 - f(z) f''(z))$ of $f \colon \mathbb{C} \to \mathbb{C}$ at
$z \in \mathbb{C}$. -/
noncomputable def schroderStep (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z - f z * deriv f z / (deriv f z ^ 2 - f z * deriv (deriv f) z)

/-- Function-level definitional unfolding of `PaperLib.Complex.schroderStep`. -/
theorem schroderStep_def (f : ℂ → ℂ) :
    schroderStep f = fun z ↦ z - f z * deriv f z / (deriv f z ^ 2 - f z * deriv (deriv f) z) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.schroderStep`. -/
theorem schroderStep_apply (f : ℂ → ℂ) (z : ℂ) :
    schroderStep f z = z - f z * deriv f z / (deriv f z ^ 2 - f z * deriv (deriv f) z) := by
  rfl

/-- When $f'(z) \ne 0$ and $f'(z)^2 - f(z) f''(z) \ne 0$, one has $1 - L_f(z) \ne 0$. -/
theorem one_sub_logConvexity_ne_zero {f : ℂ → ℂ} {z : ℂ} (hdf : deriv f z ≠ 0)
    (hden : deriv f z ^ 2 - f z * deriv (deriv f) z ≠ 0) :
    1 - logConvexity f z ≠ 0 := by
  rw [logConvexity_apply, one_sub_div (pow_ne_zero 2 hdf)]
  exact div_ne_zero hden (pow_ne_zero 2 hdf)

/-- Expression of the Schröder step in terms of the degree of logarithmic convexity:
$S_f(z) = z - (1 / (1 - L_f(z))) \cdot (f(z) / f'(z))$ whenever $f'(z) \ne 0$ and
$f'(z)^2 - f(z) f''(z) \ne 0$. -/
theorem schroderStep_eq_sub_div_one_sub_logConvexity {f : ℂ → ℂ} {z : ℂ}
    (hdf : deriv f z ≠ 0) (hden : deriv f z ^ 2 - f z * deriv (deriv f) z ≠ 0) :
    schroderStep f z = z - (1 / (1 - logConvexity f z)) * (f z / deriv f z) := by
  rw [schroderStep_apply, logConvexity_apply]
  field_simp

/-- Complex derivative of $f / f'$ at $z$ expressed as $1 - L_f(z)$ when $f$ and $f'$ are
differentiable at $z$ and $f'(z) \ne 0$. -/
theorem deriv_div_deriv_eq_one_sub_logConvexity {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hdf' : DifferentiableAt ℂ (deriv f) z) (hdf : deriv f z ≠ 0) :
    deriv (fun w ↦ f w / deriv f w) z = 1 - logConvexity f z := by
  change deriv (f / deriv f) z = 1 - logConvexity f z
  rw [deriv_div hf hdf' hdf, logConvexity_apply]
  field_simp

/-- **Schröder's operator as Newton's method on $f / f'$**: if $f$ and $f'$ are complex
differentiable at $z$, $f'(z) \ne 0$, and $f'(z)^2 - f(z) f''(z) \ne 0$, then
$N_{f / f'}(z) = S_f(z)$. -/
theorem newtonStep_div_deriv_eq_schroderStep {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hdf' : DifferentiableAt ℂ (deriv f) z)
    (hdf : deriv f z ≠ 0) (hden : deriv f z ^ 2 - f z * deriv (deriv f) z ≠ 0) :
    newtonStep (fun w ↦ f w / deriv f w) z = schroderStep f z := by
  rw [newtonStep_apply, deriv_div_deriv_eq_one_sub_logConvexity hf hdf' hdf,
    schroderStep_eq_sub_div_one_sub_logConvexity hdf hden, one_div_mul_eq_div]

private lemma deriv_deriv_const_mul (c : ℂ) (f : ℂ → ℂ) :
    deriv (deriv fun w ↦ c * f w) = fun w ↦ c * deriv (deriv f) w := by
  have h1 : (deriv fun w ↦ c * f w) = fun w ↦ c * deriv f w :=
    funext fun w ↦ deriv_const_mul_field c
  rw [h1]
  exact funext fun w ↦ deriv_const_mul_field c

/-- Invariance of `PaperLib.Complex.logConvexity` under multiplication of $f$ by $c \ne 0$. -/
theorem logConvexity_const_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    logConvexity (fun w ↦ c * f w) z = logConvexity f z := by
  rw [logConvexity_apply, logConvexity_apply, deriv_const_mul_field, deriv_deriv_const_mul]
  have hmul : c * f z * (c * deriv (deriv f) z) = c ^ 2 * (f z * deriv (deriv f) z) := by ring
  have hpow : (c * deriv f z) ^ 2 = c ^ 2 * deriv f z ^ 2 := by ring
  rw [hmul, hpow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Invariance of `PaperLib.Complex.newtonStep` under multiplication of $f$ by $c \ne 0$. -/
theorem newtonStep_const_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    newtonStep (fun w ↦ c * f w) z = newtonStep f z := by
  rw [newtonStep_apply, newtonStep_apply, deriv_const_mul_field, mul_div_mul_left _ _ hc]

/-- Invariance of `PaperLib.Complex.schroderStep` under multiplication of $f$ by $c \ne 0$. -/
theorem schroderStep_const_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    schroderStep (fun w ↦ c * f w) z = schroderStep f z := by
  rw [schroderStep_apply, schroderStep_apply, deriv_const_mul_field, deriv_deriv_const_mul]
  have hnum : c * f z * (c * deriv f z) = c ^ 2 * (f z * deriv f z) := by ring
  have hden : (c * deriv f z) ^ 2 - c * f z * (c * deriv (deriv f) z) =
      c ^ 2 * (deriv f z ^ 2 - f z * deriv (deriv f) z) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end PaperLib.Complex

/-! ### Part 2: Algebraic Rational-Function Operators in `RatFunc K` -/

namespace PaperLib.Polynomial

section Field

variable {K : Type*} [Field K]

/-- The logarithmic convexity rational function $L_f := (f f'') / (f')^2 \in K(X)$ of a polynomial
$f \in K[X]$. -/
noncomputable def logConvexityRatFunc (f : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (f * f.derivative.derivative) /
    algebraMap K[X] (RatFunc K) (f.derivative ^ 2)

/-- Definitional unfolding of `PaperLib.Polynomial.logConvexityRatFunc`. -/
theorem logConvexityRatFunc_def (f : K[X]) :
    logConvexityRatFunc f =
      algebraMap K[X] (RatFunc K) (f * f.derivative.derivative) /
        algebraMap K[X] (RatFunc K) (f.derivative ^ 2) := by
  rfl

/-- The Newton rational function $N_f := X - f / f' \in K(X)$ of a polynomial $f \in K[X]$. -/
noncomputable def newtonRatFunc (f : K[X]) : RatFunc K :=
  _root_.RatFunc.X - algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) f.derivative

/-- Definitional unfolding of `PaperLib.Polynomial.newtonRatFunc`. -/
theorem newtonRatFunc_def (f : K[X]) :
    newtonRatFunc f =
      _root_.RatFunc.X -
        algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) f.derivative := by
  rfl

/-- The Schröder rational function $S_f := X - (f f') / ((f')^2 - f f'') \in K(X)$ of a polynomial
$f \in K[X]$. -/
noncomputable def schroderRatFunc (f : K[X]) : RatFunc K :=
  _root_.RatFunc.X -
    algebraMap K[X] (RatFunc K) (f * f.derivative) /
      algebraMap K[X] (RatFunc K) (f.derivative ^ 2 - f * f.derivative.derivative)

/-- Definitional unfolding of `PaperLib.Polynomial.schroderRatFunc`. -/
theorem schroderRatFunc_def (f : K[X]) :
    schroderRatFunc f =
      _root_.RatFunc.X -
        algebraMap K[X] (RatFunc K) (f * f.derivative) /
          algebraMap K[X] (RatFunc K) (f.derivative ^ 2 - f * f.derivative.derivative) := by
  rfl

/-- Over any field $K$, if $f' \ne 0$ and $(f')^2 - f f'' \ne 0$ in $K[X]$, then
$1 - L_f \ne 0$ in $K(X)$. -/
theorem one_sub_logConvexityRatFunc_ne_zero {f : K[X]} (hdf : f.derivative ≠ 0)
    (hden : f.derivative ^ 2 - f * f.derivative.derivative ≠ 0) :
    1 - logConvexityRatFunc f ≠ 0 := by
  have hdf_map : algebraMap K[X] (RatFunc K) (f.derivative ^ 2) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hdf)
  have hden_map :
      algebraMap K[X] (RatFunc K) (f.derivative ^ 2 - f * f.derivative.derivative) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero hden
  rw [logConvexityRatFunc_def, one_sub_div hdf_map, ← map_sub]
  exact div_ne_zero hden_map hdf_map

/-- Algebraic identity $S_f = X - (1 / (1 - L_f)) \cdot (f / f')$ in $K(X)$ when $f' \ne 0$ and
$(f')^2 - f f'' \ne 0$. -/
theorem schroderRatFunc_eq_sub_div_one_sub_logConvexityRatFunc {f : K[X]}
    (hdf : f.derivative ≠ 0)
    (hden : f.derivative ^ 2 - f * f.derivative.derivative ≠ 0) :
    schroderRatFunc f =
      _root_.RatFunc.X -
        (1 / (1 - logConvexityRatFunc f)) *
          (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) f.derivative) := by
  have hdf0 : algebraMap K[X] (RatFunc K) f.derivative ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero hdf
  have hden0 :
      algebraMap K[X] (RatFunc K) f.derivative ^ 2 -
          algebraMap K[X] (RatFunc K) f *
            algebraMap K[X] (RatFunc K) f.derivative.derivative ≠ 0 := by
    rw [← map_pow, ← map_mul, ← map_sub]
    exact _root_.RatFunc.algebraMap_ne_zero hden
  rw [schroderRatFunc_def, logConvexityRatFunc_def]
  simp only [map_mul, map_sub, map_pow]
  field_simp

/-- Nonzero constant scaling invariance of `PaperLib.Polynomial.logConvexityRatFunc`. -/
theorem logConvexityRatFunc_C_mul {c : K} (hc : c ≠ 0) (f : K[X]) :
    logConvexityRatFunc (C c * f) = logConvexityRatFunc f := by
  have hc2 : algebraMap K[X] (RatFunc K) (C c ^ 2) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr hc))
  rw [logConvexityRatFunc_def, logConvexityRatFunc_def, derivative_C_mul, derivative_C_mul]
  have hnum : C c * f * (C c * f.derivative.derivative) =
      C c ^ 2 * (f * f.derivative.derivative) := by ring
  have hden : (C c * f.derivative) ^ 2 = C c ^ 2 * f.derivative ^ 2 := by ring
  rw [hnum, hden, map_mul (algebraMap K[X] (RatFunc K)) (C c ^ 2),
    map_mul (algebraMap K[X] (RatFunc K)) (C c ^ 2), mul_div_mul_left _ _ hc2]

/-- Nonzero constant scaling invariance of `PaperLib.Polynomial.newtonRatFunc`. -/
theorem newtonRatFunc_C_mul {c : K} (hc : c ≠ 0) (f : K[X]) :
    newtonRatFunc (C c * f) = newtonRatFunc f := by
  have hc0 : algebraMap K[X] (RatFunc K) (C c) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc)
  rw [newtonRatFunc_def, newtonRatFunc_def, derivative_C_mul, map_mul, map_mul,
    mul_div_mul_left _ _ hc0]

/-- Nonzero constant scaling invariance of `PaperLib.Polynomial.schroderRatFunc`. -/
theorem schroderRatFunc_C_mul {c : K} (hc : c ≠ 0) (f : K[X]) :
    schroderRatFunc (C c * f) = schroderRatFunc f := by
  have hc2 : algebraMap K[X] (RatFunc K) (C c ^ 2) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr hc))
  rw [schroderRatFunc_def, schroderRatFunc_def, derivative_C_mul, derivative_C_mul]
  have hnum : C c * f * (C c * f.derivative) = C c ^ 2 * (f * f.derivative) := by ring
  have hden : (C c * f.derivative) ^ 2 - C c * f * (C c * f.derivative.derivative) =
      C c ^ 2 * (f.derivative ^ 2 - f * f.derivative.derivative) := by ring
  rw [hnum, hden, map_mul (algebraMap K[X] (RatFunc K)) (C c ^ 2),
    map_mul (algebraMap K[X] (RatFunc K)) (C c ^ 2), mul_div_mul_left _ _ hc2]

end Field

end PaperLib.Polynomial

/-! ### Part 3: Continuous Density Uniqueness on `OnePoint ℂ` and `RatFunc.toSphere` -/

namespace PaperLib.OnePoint

/-- **Continuous density uniqueness on the Riemann sphere**: two continuous self-maps of
$\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$ that agree at every finite point outside a
finite set $S \subset \mathbb{C}$ are equal everywhere on $\widehat{\mathbb{C}}$. -/
theorem eq_of_continuous_of_eq_compl_finite {f g : OnePoint ℂ → OnePoint ℂ}
    (hf : Continuous f) (hg : Continuous g) {S : Set ℂ} (hS : S.Finite)
    (heq : ∀ z : ℂ, z ∉ S → f (z : OnePoint ℂ) = g (z : OnePoint ℂ)) :
    f = g := by
  have hdense_C : Dense (Sᶜ : Set ℂ) := hS.countable.dense_compl ℝ
  have hdense : Dense (((↑) : ℂ → OnePoint ℂ) '' Sᶜ) :=
    _root_.OnePoint.denseRange_coe.dense_image _root_.OnePoint.continuous_coe hdense_C
  refine Continuous.ext_on hdense hf hg ?_
  rintro _ ⟨z, hz, rfl⟩
  exact heq z hz

/-- Pointwise form of `PaperLib.OnePoint.eq_of_continuous_of_eq_compl_finite`. -/
theorem apply_eq_of_continuous_of_eq_compl_finite {f g : OnePoint ℂ → OnePoint ℂ}
    (hf : Continuous f) (hg : Continuous g) {S : Set ℂ} (hS : S.Finite)
    (heq : ∀ z : ℂ, z ∉ S → f (z : OnePoint ℂ) = g (z : OnePoint ℂ)) (x : OnePoint ℂ) :
    f x = g x :=
  congrFun (eq_of_continuous_of_eq_compl_finite hf hg hS heq) x

end PaperLib.OnePoint

namespace PaperLib.RatFunc

open TauCeti.RiemannSurface.MeromorphicFunction

/-- The global holomorphic Riemann-sphere map $\widehat{r} \colon \widehat{\mathbb{C}} \to
\widehat{\mathbb{C}}$ associated to a complex rational function $r \in \mathbb{C}(X)$ via
`TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`. -/
noncomputable def toSphere (r : RatFunc ℂ) : OnePoint ℂ → OnePoint ℂ :=
  ⇑(ratFuncEquiv r)

/-- Definitional unfolding of `PaperLib.RatFunc.toSphere`. -/
theorem toSphere_def (r : RatFunc ℂ) :
    toSphere r = ⇑(ratFuncEquiv r) := by
  rfl

/-- Every rational function induces a continuous self-map of `OnePoint ℂ`. -/
theorem continuous_toSphere (r : RatFunc ℂ) : Continuous (toSphere r) :=
  (ratFuncEquiv r).continuous

/-- Every rational function induces a holomorphic endomorphism of `OnePoint ℂ`. -/
theorem mdifferentiable_toSphere (r : RatFunc ℂ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (toSphere r) :=
  (ratFuncEquiv r).mdifferentiable

/-- The zero rational function evaluates to `(0 : ℂ)` at every point of `OnePoint ℂ`. -/
@[simp, grind =]
theorem toSphere_zero (x : OnePoint ℂ) :
    toSphere (0 : RatFunc ℂ) x = ((0 : ℂ) : OnePoint ℂ) := by
  simp [toSphere_def]

/-- The unit rational function evaluates to `(1 : ℂ)` at every point of `OnePoint ℂ`. -/
@[simp, grind =]
theorem toSphere_one (x : OnePoint ℂ) :
    toSphere (1 : RatFunc ℂ) x = ((1 : ℂ) : OnePoint ℂ) := by
  simp [toSphere_def]

/-- A constant rational function `RatFunc.C c` evaluates to `(c : OnePoint ℂ)` at every point of
the Riemann sphere. -/
@[simp, grind =]
theorem toSphere_C (c : ℂ) (x : OnePoint ℂ) :
    toSphere (_root_.RatFunc.C c) x = (c : OnePoint ℂ) := by
  rw [toSphere_def, ← _root_.RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  simp

/-- The coordinate rational function `RatFunc.X` induces the identity map on `OnePoint ℂ`. -/
@[simp, grind =]
theorem toSphere_X (x : OnePoint ℂ) :
    toSphere (_root_.RatFunc.X : RatFunc ℂ) x = x := by
  simp [toSphere_def]

/-- A polynomial $p \in \mathbb{C}[X]$ embedded in $\mathbb{C}(X)$ evaluates at a finite point
$z \in \mathbb{C}$ to $(p(z) : \mathrm{OnePoint}\,\mathbb{C})$. -/
@[simp, grind =]
theorem toSphere_algebraMap_coe (p : ℂ[X]) (z : ℂ) :
    toSphere (algebraMap ℂ[X] (RatFunc ℂ) p) (z : OnePoint ℂ) = ((p.eval z : ℂ) : OnePoint ℂ) := by
  simp [toSphere_def]

/-- At any finite point $z \in \mathbb{C}$ where $q(z) \ne 0$, the rational quotient $p / q$
evaluates on the Riemann sphere to $(p(z) / q(z) : \mathrm{OnePoint}\,\mathbb{C})$. -/
theorem toSphere_div_coe_of_eval_ne_zero {p q : ℂ[X]} {z : ℂ} (hq : q.eval z ≠ 0) :
    toSphere (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) (z : OnePoint ℂ) =
      ((p.eval z / q.eval z : ℂ) : OnePoint ℂ) := by
  rw [toSphere_def, map_div₀, ratFuncEquiv_algebraMap, ratFuncEquiv_algebraMap, div_eq_mul_inv,
    mul_apply_of_eq_coe (aeval_coordinate_apply_coe p z)
      (inv_apply_of_eq_coe (aeval_coordinate_apply_coe q z) hq),
    div_eq_mul_inv]

/-- At any finite point $z \in \mathbb{C}$ where $q \ne 0$, $p(z) \ne 0$, and $q(z) = 0$, the
rational quotient $p / q$ has a pole and evaluates on the Riemann sphere to $\infty$. -/
theorem toSphere_div_coe_eq_infty_of_eval_eq_zero {p q : ℂ[X]} {z : ℂ}
    (hq₀ : q ≠ 0) (hp : p.eval z ≠ 0) (hq : q.eval z = 0) :
    toSphere (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) (z : OnePoint ℂ) =
      ∞ := by
  by_contra hfin
  set F := ratFuncEquiv (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q)
  set P := ratFuncEquiv (algebraMap ℂ[X] (RatFunc ℂ) p)
  set Q := ratFuncEquiv (algebraMap ℂ[X] (RatFunc ℂ) q)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    exact _root_.RatFunc.algebraMap_ne_zero hq₀
      (ratFuncEquiv.injective (hQ0.trans (map_zero _).symm))
  have hFQ : F * Q = P := by
    dsimp only [F, P, Q]
    rw [map_div₀, div_mul_cancel₀ _ hQ_ne]
  have hQz : Q (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    dsimp only [Q]
    rw [ratFuncEquiv_algebraMap, aeval_coordinate_apply_coe, hq]
  have hPz : P (z : OnePoint ℂ) = ((p.eval z : ℂ) : OnePoint ℂ) := by
    dsimp only [P]
    rw [ratFuncEquiv_algebraMap, aeval_coordinate_apply_coe]
  have hmul : (F * Q) (z : OnePoint ℂ) =
      ((F.finitePart (z : OnePoint ℂ) * Q.finitePart (z : OnePoint ℂ) : ℂ) : OnePoint ℂ) :=
    mul_apply hfin (by simp [hQz])
  rw [hFQ, hPz, finitePart_of_eq_coe hQz, mul_zero] at hmul
  exact hp (_root_.OnePoint.coe_injective hmul)

end PaperLib.RatFunc

/-! ### Part 4: Spherical Newton and Schröder Maps, Root Fixed Points, and Explicit Formulas -/

namespace PaperLib.Polynomial

section Sphere

/-- The global holomorphic Newton map $\widehat{N}_f \colon \widehat{\mathbb{C}} \to
\widehat{\mathbb{C}}$ of a complex polynomial $f \in \mathbb{C}[X]$. -/
noncomputable def newtonSphere (f : ℂ[X]) : OnePoint ℂ → OnePoint ℂ :=
  PaperLib.RatFunc.toSphere (newtonRatFunc f)

/-- Definitional unfolding of `PaperLib.Polynomial.newtonSphere`. -/
theorem newtonSphere_def (f : ℂ[X]) :
    newtonSphere f = PaperLib.RatFunc.toSphere (newtonRatFunc f) := by
  rfl

/-- The global holomorphic Schröder map $\widehat{S}_f \colon \widehat{\mathbb{C}} \to
\widehat{\mathbb{C}}$ of a complex polynomial $f \in \mathbb{C}[X]$. -/
noncomputable def schroderSphere (f : ℂ[X]) : OnePoint ℂ → OnePoint ℂ :=
  PaperLib.RatFunc.toSphere (schroderRatFunc f)

/-- Definitional unfolding of `PaperLib.Polynomial.schroderSphere`. -/
theorem schroderSphere_def (f : ℂ[X]) :
    schroderSphere f = PaperLib.RatFunc.toSphere (schroderRatFunc f) := by
  rfl

/-- Continuity of `PaperLib.Polynomial.newtonSphere` on `OnePoint ℂ`. -/
theorem continuous_newtonSphere (f : ℂ[X]) : Continuous (newtonSphere f) :=
  PaperLib.RatFunc.continuous_toSphere (newtonRatFunc f)

/-- Continuity of `PaperLib.Polynomial.schroderSphere` on `OnePoint ℂ`. -/
theorem continuous_schroderSphere (f : ℂ[X]) : Continuous (schroderSphere f) :=
  PaperLib.RatFunc.continuous_toSphere (schroderRatFunc f)

/-- Holomorphy of `PaperLib.Polynomial.newtonSphere` on `OnePoint ℂ`. -/
theorem mdifferentiable_newtonSphere (f : ℂ[X]) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (newtonSphere f) :=
  PaperLib.RatFunc.mdifferentiable_toSphere (newtonRatFunc f)

/-- Holomorphy of `PaperLib.Polynomial.schroderSphere` on `OnePoint ℂ`. -/
theorem mdifferentiable_schroderSphere (f : ℂ[X]) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (schroderSphere f) :=
  PaperLib.RatFunc.mdifferentiable_toSphere (schroderRatFunc f)

/-- Nonzero constant scaling invariance of `PaperLib.Polynomial.newtonSphere`. -/
theorem newtonSphere_C_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ[X]) :
    newtonSphere (C c * f) = newtonSphere f := by
  rw [newtonSphere_def, newtonSphere_def, newtonRatFunc_C_mul hc]

/-- Nonzero constant scaling invariance of `PaperLib.Polynomial.schroderSphere`. -/
theorem schroderSphere_C_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ[X]) :
    schroderSphere (C c * f) = schroderSphere f := by
  rw [schroderSphere_def, schroderSphere_def, schroderRatFunc_C_mul hc]

/-- Away from zeros of $f'$, `PaperLib.Polynomial.newtonSphere` agrees with
`PaperLib.Complex.newtonStep` on the polynomial evaluation map $w \mapsto f(w)$. -/
theorem newtonSphere_coe_eq_newtonStep {f : ℂ[X]} {z : ℂ} (hdf : f.derivative.eval z ≠ 0) :
    newtonSphere f (z : OnePoint ℂ) =
      ((PaperLib.Complex.newtonStep (fun w ↦ f.eval w) z : ℂ) : OnePoint ℂ) := by
  have hdf_poly : f.derivative ≠ 0 := fun h0 ↦ hdf (by simp [h0])
  have hrat : newtonRatFunc f =
      algebraMap ℂ[X] (RatFunc ℂ) (X * f.derivative - f) /
        algebraMap ℂ[X] (RatFunc ℂ) f.derivative := by
    rw [newtonRatFunc_def, ← _root_.RatFunc.algebraMap_X, map_sub, map_mul,
      sub_div' (_root_.RatFunc.algebraMap_ne_zero hdf_poly)]
  rw [newtonSphere_def, hrat, PaperLib.RatFunc.toSphere_div_coe_of_eval_ne_zero hdf]
  congr 1
  rw [PaperLib.Complex.newtonStep_apply, f.deriv, eval_sub, eval_mul, eval_X, sub_div' hdf]

/-- Away from zeros of $(f')^2 - f f''$, `PaperLib.Polynomial.schroderSphere` agrees with
`PaperLib.Complex.schroderStep` on the polynomial evaluation map $w \mapsto f(w)$. -/
theorem schroderSphere_coe_eq_schroderStep {f : ℂ[X]} {z : ℂ}
    (hden : (f.derivative ^ 2 - f * f.derivative.derivative).eval z ≠ 0) :
    schroderSphere f (z : OnePoint ℂ) =
      ((PaperLib.Complex.schroderStep (fun w ↦ f.eval w) z : ℂ) : OnePoint ℂ) := by
  set D : ℂ[X] := f.derivative ^ 2 - f * f.derivative.derivative
  have hD_poly : D ≠ 0 := fun h0 ↦ hden (by simp [D, h0])
  have hrat : schroderRatFunc f =
      algebraMap ℂ[X] (RatFunc ℂ) (X * D - f * f.derivative) /
        algebraMap ℂ[X] (RatFunc ℂ) D := by
    rw [schroderRatFunc_def]
    change _root_.RatFunc.X - algebraMap ℂ[X] (RatFunc ℂ) (f * f.derivative) /
        algebraMap ℂ[X] (RatFunc ℂ) D = _
    rw [← _root_.RatFunc.algebraMap_X, sub_div' (_root_.RatFunc.algebraMap_ne_zero hD_poly),
      ← map_mul, ← map_sub]
  rw [schroderSphere_def, hrat, PaperLib.RatFunc.toSphere_div_coe_of_eval_ne_zero hden]
  congr 1
  have hd1 : (deriv fun w ↦ f.eval w) = fun w ↦ f.derivative.eval w :=
    _root_.funext fun _ ↦ f.deriv
  have hd2 : deriv (deriv fun w ↦ f.eval w) z = f.derivative.derivative.eval z := by
    rw [hd1, f.derivative.deriv]
  have hD_eval :
      D.eval z = f.derivative.eval z ^ 2 - f.eval z * f.derivative.derivative.eval z := by
    simp [D]
  rw [PaperLib.Complex.schroderStep_apply, hd2, f.deriv, eval_sub, eval_mul, eval_X, eval_mul,
    ← hD_eval, sub_div' hden]

private lemma derivative_X_sub_C_pow_succ {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    ((X - C r) ^ (k + 1)).derivative = C ((k + 1 : ℕ) : R) * (X - C r) ^ k := by
  rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  simp

private lemma X_sub_C_pow_deriv_sq_sub {R : Type*} [CommRing R] {r : R} (k : ℕ) :
    (((X - C r) ^ (k + 1) : R[X]).derivative) ^ 2 -
        ((X - C r) ^ (k + 1)) * ((X - C r) ^ (k + 1)).derivative.derivative =
      C ((k + 1 : ℕ) : R) * (X - C r) ^ (2 * k) := by
  cases k with
  | zero =>
    simp [derivative_sub]
  | succ j =>
    rw [derivative_X_sub_C_pow_succ, derivative_C_mul, derivative_X_sub_C_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- **Root fixed-point theorem for Newton's method**: every root $r \in \mathbb{C}$ of a nonzero
polynomial $f \in \mathbb{C}[X]$ (of arbitrary multiplicity) is a fixed point of
`PaperLib.Polynomial.newtonSphere`. -/
theorem newtonSphere_coe_of_isRoot {f : ℂ[X]} (hf : f ≠ 0) {r : ℂ} (hr : f.IsRoot r) :
    newtonSphere f (r : OnePoint ℂ) = (r : OnePoint ℂ) := by
  obtain ⟨g, hfg, hndvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf r
  have hm_pos : 0 < f.rootMultiplicity r := (rootMultiplicity_pos hf).2 hr
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f.rootMultiplicity r = k + 1 :=
    ⟨f.rootMultiplicity r - 1, (Nat.sub_add_cancel hm_pos).symm⟩
  rw [hk] at hfg
  have hgr : g.eval r ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
  set h₁ : ℂ[X] := C ((k + 1 : ℕ) : ℂ) * g + (X - C r) * g.derivative
  have hh₁_eval : h₁.eval r ≠ 0 := by
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simpa [h₁] using mul_ne_zero hk_ne hgr
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hh₁_eval (by simp [h0])
  have hpow_ne : ((X - C r) ^ k : ℂ[X]) ≠ 0 := pow_ne_zero k (X_sub_C_ne_zero r)
  have hdf : f.derivative = (X - C r) ^ k * h₁ := by
    rw [hfg, derivative_mul, derivative_X_sub_C_pow_succ, pow_succ]
    dsimp only [h₁]
    ring
  have hf_mul : f = (X - C r) ^ k * ((X - C r) * g) := by
    rw [hfg, pow_succ]
    ring
  have hrat : newtonRatFunc f =
      algebraMap ℂ[X] (RatFunc ℂ) (X * h₁ - (X - C r) * g) /
        algebraMap ℂ[X] (RatFunc ℂ) h₁ := by
    rw [newtonRatFunc_def, hdf, hf_mul,
      map_mul (algebraMap ℂ[X] (RatFunc ℂ)) ((X - C r) ^ k),
      map_mul (algebraMap ℂ[X] (RatFunc ℂ)) ((X - C r) ^ k),
      mul_div_mul_left _ _ (_root_.RatFunc.algebraMap_ne_zero hpow_ne),
      ← _root_.RatFunc.algebraMap_X,
      sub_div' (_root_.RatFunc.algebraMap_ne_zero hh₁_ne), ← map_mul, ← map_sub]
  rw [newtonSphere_def, hrat, PaperLib.RatFunc.toSphere_div_coe_of_eval_ne_zero hh₁_eval]
  congr 1
  simp [mul_div_cancel_right₀ r hh₁_eval]

/-- **Root fixed-point theorem for Schröder's method**: every root $r \in \mathbb{C}$ of a nonzero
polynomial $f \in \mathbb{C}[X]$ (of arbitrary multiplicity) is a fixed point of
`PaperLib.Polynomial.schroderSphere`. -/
theorem schroderSphere_coe_of_isRoot {f : ℂ[X]} (hf : f ≠ 0) {r : ℂ} (hr : f.IsRoot r) :
    schroderSphere f (r : OnePoint ℂ) = (r : OnePoint ℂ) := by
  obtain ⟨g, hfg, hndvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf r
  have hm_pos : 0 < f.rootMultiplicity r := (rootMultiplicity_pos hf).2 hr
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f.rootMultiplicity r = k + 1 :=
    ⟨f.rootMultiplicity r - 1, (Nat.sub_add_cancel hm_pos).symm⟩
  rw [hk] at hfg
  have hgr : g.eval r ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
  cases k with
  | zero =>
    have hdf_eval : f.derivative.eval r = g.eval r := by
      rw [hfg, zero_add, pow_one, derivative_mul, derivative_sub, derivative_X, derivative_C]
      simp
    have hden_eval : (f.derivative ^ 2 - f * f.derivative.derivative).eval r ≠ 0 := by
      rw [eval_sub, eval_pow, eval_mul, hr.eq_zero, zero_mul, sub_zero, hdf_eval]
      exact pow_ne_zero 2 hgr
    rw [schroderSphere_coe_eq_schroderStep hden_eval]
    congr 1
    rw [PaperLib.Complex.schroderStep_apply, hr.eq_zero, zero_mul, zero_div, sub_zero]
  | succ j =>
    have hfg' : f = (X - C r) ^ (j + 2) * g := hfg
    set h₁ : ℂ[X] := C ((j + 2 : ℕ) : ℂ) * g + (X - C r) * g.derivative
    set h₂ : ℂ[X] := C ((j + 1 : ℕ) : ℂ) * h₁ + (X - C r) * h₁.derivative
    set D₀ : ℂ[X] := h₁ ^ 2 - g * h₂
    have hh₁_eval : h₁.eval r = ((j + 2 : ℕ) : ℂ) * g.eval r := by simp [h₁]
    have hh₂_eval : h₂.eval r = ((j + 1 : ℕ) : ℂ) * h₁.eval r := by simp [h₂]
    have hD₀_eval : D₀.eval r ≠ 0 := by
      have hj_ne : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heval : D₀.eval r = ((j + 2 : ℕ) : ℂ) * g.eval r ^ 2 := by
        dsimp only [D₀]
        rw [eval_sub, eval_pow, eval_mul, hh₂_eval, hh₁_eval]
        push_cast
        ring
      rw [heval]
      exact mul_ne_zero hj_ne (pow_ne_zero 2 hgr)
    have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ hD₀_eval (by simp [h0])
    have hpow_ne : ((X - C r) ^ (2 * j + 2) : ℂ[X]) ≠ 0 :=
      pow_ne_zero (2 * j + 2) (X_sub_C_ne_zero r)
    have hdf : f.derivative = (X - C r) ^ (j + 1) * h₁ := by
      rw [hfg', derivative_mul, show j + 2 = (j + 1) + 1 by omega,
        derivative_X_sub_C_pow_succ, pow_succ]
      dsimp only [h₁]
      ring
    have hddf : f.derivative.derivative = (X - C r) ^ j * h₂ := by
      rw [hdf, derivative_mul, derivative_X_sub_C_pow_succ, pow_succ]
      dsimp only [h₂]
      ring
    have hnum_eq : f * f.derivative = (X - C r) ^ (2 * j + 2) * ((X - C r) * g * h₁) := by
      rw [hdf, hfg']
      ring
    have hden_eq : f.derivative ^ 2 - f * f.derivative.derivative =
        (X - C r) ^ (2 * j + 2) * D₀ := by
      rw [hddf, hdf, hfg']
      dsimp only [D₀]
      ring
    have hrat : schroderRatFunc f =
        algebraMap ℂ[X] (RatFunc ℂ) (X * D₀ - (X - C r) * g * h₁) /
          algebraMap ℂ[X] (RatFunc ℂ) D₀ := by
      rw [schroderRatFunc_def, hnum_eq, hden_eq,
        map_mul (algebraMap ℂ[X] (RatFunc ℂ)) ((X - C r) ^ (2 * j + 2)),
        map_mul (algebraMap ℂ[X] (RatFunc ℂ)) ((X - C r) ^ (2 * j + 2)),
        mul_div_mul_left _ _ (_root_.RatFunc.algebraMap_ne_zero hpow_ne),
        ← _root_.RatFunc.algebraMap_X,
        sub_div' (_root_.RatFunc.algebraMap_ne_zero hD₀_ne), ← map_mul, ← map_sub]
    rw [schroderSphere_def, hrat, PaperLib.RatFunc.toSphere_div_coe_of_eval_ne_zero hD₀_eval]
    congr 1
    simp [mul_div_cancel_right₀ r hD₀_eval]

end Sphere

/-! ### Part 5: Single-Root Polynomials and Global Convergence -/

section SingleRoot

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- For a general single-root polynomial $f = c (X - r)^n \in K[X]$ ($c \ne 0$, $n \ge 1$) over a
characteristic-zero field, $N_f = r + ((n - 1)/n)(X - r)$ in $K(X)$. -/
theorem newtonRatFunc_C_mul_X_sub_C_pow {c r : K} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    newtonRatFunc (C c * (X - C r) ^ n : K[X]) =
      _root_.RatFunc.C r +
        _root_.RatFunc.C (((n : K) - 1) / (n : K)) * (_root_.RatFunc.X - _root_.RatFunc.C r) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hk_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk_rat : (_root_.RatFunc.C ((k + 1 : ℕ) : K) : RatFunc K) ≠ 0 := by
    rw [← _root_.RatFunc.algebraMap_C]
    exact _root_.RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hk_ne)
  have hpow_ne :
      algebraMap K[X] (RatFunc K) ((X - C r) ^ k) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero (pow_ne_zero k (X_sub_C_ne_zero r))
  have hnum : ((X - C r) ^ (k + 1) : K[X]) = (X - C r) ^ k * (X - C r) := pow_succ (X - C r) k
  have hden : ((X - C r) ^ (k + 1) : K[X]).derivative =
      (X - C r) ^ k * C ((k + 1 : ℕ) : K) := by
    rw [derivative_X_sub_C_pow_succ, mul_comm]
  rw [newtonRatFunc_C_mul hc, newtonRatFunc_def, hden, hnum,
    map_mul (algebraMap K[X] (RatFunc K)) ((X - C r) ^ k),
    map_mul (algebraMap K[X] (RatFunc K)) ((X - C r) ^ k),
    mul_div_mul_left _ _ hpow_ne, map_sub,
    _root_.RatFunc.algebraMap_X, _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_C,
    map_div₀, map_sub, map_one]
  field_simp
  ring

/-- For a general single-root polynomial $f = c (X - r)^n \in K[X]$ ($c \ne 0$, $n \ge 1$) over a
characteristic-zero field, $S_f = r$ in $K(X)$. -/
theorem schroderRatFunc_C_mul_X_sub_C_pow {c r : K} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    schroderRatFunc (C c * (X - C r) ^ n : K[X]) = _root_.RatFunc.C r := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hk_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac_ne :
      algebraMap K[X] (RatFunc K) (C ((k + 1 : ℕ) : K) * (X - C r) ^ (2 * k)) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero
      (mul_ne_zero (C_ne_zero.mpr hk_ne) (pow_ne_zero (2 * k) (X_sub_C_ne_zero r)))
  have hnum :
      ((X - C r) ^ (k + 1) : K[X]) * ((X - C r) ^ (k + 1)).derivative =
        (C ((k + 1 : ℕ) : K) * (X - C r) ^ (2 * k)) * (X - C r) := by
    rw [derivative_X_sub_C_pow_succ]
    ring
  rw [schroderRatFunc_C_mul hc, schroderRatFunc_def, X_sub_C_pow_deriv_sq_sub, hnum, map_mul,
    mul_div_cancel_left₀ _ hfac_ne, map_sub, _root_.RatFunc.algebraMap_X,
    _root_.RatFunc.algebraMap_C]
  ring

/-- For the pure monomial $X^n \in K[X]$ ($n \ge 1$) over a characteristic-zero field,
$N_{X^n} = ((n - 1)/n) X$ in $K(X)$. -/
theorem newtonRatFunc_X_pow {n : ℕ} (hn : 1 ≤ n) :
    newtonRatFunc (X ^ n : K[X]) =
      _root_.RatFunc.C (((n : K) - 1) / (n : K)) * _root_.RatFunc.X := by
  have h := newtonRatFunc_C_mul_X_sub_C_pow (K := K) one_ne_zero (r := 0) hn
  simpa using h

/-- For the pure monomial $X^n \in K[X]$ ($n \ge 1$) over a characteristic-zero field,
$S_{X^n} = 0$ in $K(X)$. -/
theorem schroderRatFunc_X_pow {n : ℕ} (hn : 1 ≤ n) :
    schroderRatFunc (X ^ n : K[X]) = 0 := by
  have h := schroderRatFunc_C_mul_X_sub_C_pow (K := K) one_ne_zero (r := 0) hn
  simpa using h

end CharZeroField

section ComplexSingleRoot

/-- Evaluation of `newtonSphere (C c * (X - C r) ^ n)` at any finite point $z \in \mathbb{C}$. -/
theorem newtonSphere_C_mul_X_sub_C_pow_coe {c r : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    newtonSphere (C c * (X - C r) ^ n : ℂ[X]) (z : OnePoint ℂ) =
      ((r + (((n : ℂ) - 1) / (n : ℂ)) * (z - r) : ℂ) : OnePoint ℂ) := by
  have hpoly :
      newtonRatFunc (C c * (X - C r) ^ n : ℂ[X]) =
        algebraMap ℂ[X] (RatFunc ℂ) (C r + C (((n : ℂ) - 1) / (n : ℂ)) * (X - C r)) := by
    rw [newtonRatFunc_C_mul_X_sub_C_pow hc hn]
    simp only [map_add, map_mul, map_sub, _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_X]
  rw [newtonSphere_def, hpoly, PaperLib.RatFunc.toSphere_algebraMap_coe]
  simp

/-- One-step convergence of `PaperLib.Polynomial.schroderSphere` on `C c * (X - C r) ^ n`
($c \ne 0$, $n \ge 1$) at every point of `OnePoint ℂ`. -/
theorem schroderSphere_C_mul_X_sub_C_pow {c r : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : OnePoint ℂ) :
    schroderSphere (C c * (X - C r) ^ n : ℂ[X]) x = (r : OnePoint ℂ) := by
  rw [schroderSphere_def, schroderRatFunc_C_mul_X_sub_C_pow hc hn, PaperLib.RatFunc.toSphere_C]

/-- One-step convergence of `PaperLib.Polynomial.schroderSphere` on `C c * (X - C r) ^ n`
($c \ne 0$, $n \ge 1$) from every finite point $z \in \mathbb{C}$. -/
theorem schroderSphere_C_mul_X_sub_C_pow_coe {c r : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    schroderSphere (C c * (X - C r) ^ n : ℂ[X]) (z : OnePoint ℂ) = (r : OnePoint ℂ) :=
  schroderSphere_C_mul_X_sub_C_pow hc hn (z : OnePoint ℂ)

/-- Closed-form iterates of `newtonSphere (C c * (X - C r) ^ n)` at any finite starting point
$z_0 \in \mathbb{C}$. -/
theorem iterate_newtonSphere_C_mul_X_sub_C_pow_coe {c r : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (z₀ : ℂ) :
    (newtonSphere (C c * (X - C r) ^ n : ℂ[X]))^[k] (z₀ : OnePoint ℂ) =
      ((r + (((n : ℂ) - 1) / (n : ℂ)) ^ k * (z₀ - r) : ℂ) : OnePoint ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, newtonSphere_C_mul_X_sub_C_pow_coe hc hn]
    congr 1
    ring

private lemma norm_nat_sub_one_div_lt_one {n : ℕ} (hn : 1 ≤ n) :
    ‖(((n : ℂ) - 1) / (n : ℂ))‖ < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hcast : (((n : ℂ) - 1) / (n : ℂ)) = ((((n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, _root_.Complex.norm_real, Real.norm_of_nonneg (div_nonneg hn_nonneg hn_pos.le),
    div_lt_one hn_pos]
  linarith

/-- Global convergence of iterates of `newtonSphere (C c * (X - C r) ^ n)` to $r$ from every
$z_0 \in \mathbb{C}$. -/
theorem tendsto_iterate_newtonSphere_C_mul_X_sub_C_pow_coe {c r : ℂ} (hc : c ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (z₀ : ℂ) :
    Tendsto (fun k ↦ (newtonSphere (C c * (X - C r) ^ n : ℂ[X]))^[k] (z₀ : OnePoint ℂ))
      atTop (𝓝 (r : OnePoint ℂ)) := by
  have heq :
      (fun k ↦ (newtonSphere (C c * (X - C r) ^ n : ℂ[X]))^[k] (z₀ : OnePoint ℂ)) =
        fun k ↦ ((r + (((n : ℂ) - 1) / (n : ℂ)) ^ k * (z₀ - r) : ℂ) : OnePoint ℂ) :=
    _root_.funext fun k ↦ iterate_newtonSphere_C_mul_X_sub_C_pow_coe hc hn k z₀
  rw [heq]
  have hpow : Tendsto (fun k : ℕ ↦ (((n : ℂ) - 1) / (n : ℂ)) ^ k) atTop (𝓝 (0 : ℂ)) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_nat_sub_one_div_lt_one hn)
  have hlim : Tendsto (fun k : ℕ ↦ r + (((n : ℂ) - 1) / (n : ℂ)) ^ k * (z₀ - r)) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.add (hpow.mul_const (z₀ - r))
  exact (_root_.OnePoint.continuous_coe.tendsto r).comp hlim

/-- Evaluation of `newtonSphere (X ^ n : ℂ[X])` at a finite point $z \in \mathbb{C}$. -/
theorem newtonSphere_X_pow_coe {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    newtonSphere (X ^ n : ℂ[X]) (z : OnePoint ℂ) =
      (((((n : ℂ) - 1) / (n : ℂ)) * z : ℂ) : OnePoint ℂ) := by
  have h := newtonSphere_C_mul_X_sub_C_pow_coe (c := 1) (r := 0) one_ne_zero hn z
  simpa using h

/-- Exact one-step convergence of `schroderSphere (X ^ n : ℂ[X])` ($n \ge 1$) at every finite point
$z \in \mathbb{C}$. -/
theorem schroderSphere_X_pow_coe {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    schroderSphere (X ^ n : ℂ[X]) (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  have h := schroderSphere_C_mul_X_sub_C_pow_coe (c := 1) (r := 0) one_ne_zero hn z
  simpa using h

/-- Closed-form iterates of `newtonSphere (X ^ n : ℂ[X])` ($n \ge 1$) on $\mathbb{C}$. -/
theorem iterate_newtonSphere_X_pow_coe {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z₀ : ℂ) :
    (newtonSphere (X ^ n : ℂ[X]))^[k] (z₀ : OnePoint ℂ) =
      ((((((n : ℂ) - 1) / (n : ℂ)) ^ k * z₀ : ℂ)) : OnePoint ℂ) := by
  have h := iterate_newtonSphere_C_mul_X_sub_C_pow_coe (c := 1) (r := 0) one_ne_zero hn k z₀
  simpa using h

/-- Global convergence of iterates of `newtonSphere (X ^ n : ℂ[X])` ($n \ge 1$) to $0$ on
`OnePoint ℂ` from every finite starting point $z_0 \in \mathbb{C}$. -/
theorem tendsto_iterate_newtonSphere_X_pow_coe {n : ℕ} (hn : 1 ≤ n) (z₀ : ℂ) :
    Tendsto (fun k ↦ (newtonSphere (X ^ n : ℂ[X]))^[k] (z₀ : OnePoint ℂ))
      atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  have h := tendsto_iterate_newtonSphere_C_mul_X_sub_C_pow_coe (c := 1) (r := 0) one_ne_zero hn z₀
  simpa using h

/-- Planar Newton step on $z \mapsto z^n$ ($n \ge 1$) equals $((n - 1) / n) z$ at all
$z \in \mathbb{C}$. -/
theorem newtonStep_pow {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    PaperLib.Complex.newtonStep (fun w : ℂ ↦ w ^ n) z = (((n : ℂ) - 1) / (n : ℂ)) * z := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [PaperLib.Complex.newtonStep_apply, deriv_pow_field, add_tsub_cancel_right]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
    rw [pow_succ]
    field_simp

/-- Closed-form planar iterates of `PaperLib.Complex.newtonStep` on $z \mapsto z^n$ ($n \ge 1$). -/
theorem iterate_newtonStep_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z₀ : ℂ) :
    (PaperLib.Complex.newtonStep (fun w : ℂ ↦ w ^ n))^[k] z₀ =
      (((n : ℂ) - 1) / (n : ℂ)) ^ k * z₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, newtonStep_pow hn]
    ring

/-- Planar convergence of `PaperLib.Complex.newtonStep` iterates on $z \mapsto z^n$ ($n \ge 1$) to
$0$ from every $z_0 \in \mathbb{C}$. -/
theorem tendsto_iterate_newtonStep_pow {n : ℕ} (hn : 1 ≤ n) (z₀ : ℂ) :
    Tendsto (fun k ↦ (PaperLib.Complex.newtonStep (fun w : ℂ ↦ w ^ n))^[k] z₀)
      atTop (𝓝 (0 : ℂ)) := by
  have heq :
      (fun k ↦ (PaperLib.Complex.newtonStep (fun w : ℂ ↦ w ^ n))^[k] z₀) =
        fun k ↦ (((n : ℂ) - 1) / (n : ℂ)) ^ k * z₀ :=
    _root_.funext fun k ↦ iterate_newtonStep_pow hn k z₀
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (norm_nat_sub_one_div_lt_one hn)).mul_const z₀

end ComplexSingleRoot

end SingleRoot

/-! ### Part 6: Explicit Reduced Rational Formulas for Two-Root Polynomials -/

section TwoRoots

section AnyField

variable {K : Type*} [Field K]

/-- Coprimality of the numerator $a b - X^2$ and denominator $a + b - 2 X$ of the quadratic Newton
rational function over any field when $a \ne b$. -/
theorem isCoprime_newton_mul_X_sub_C {a b : K} (hab : a ≠ b) :
    IsCoprime (C (a * b) - X ^ 2 : K[X]) (C (a + b) - C 2 * X) := by
  have hsq : (a - b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab)
  refine ⟨C (-4 / (a - b) ^ 2), C (1 / (a - b) ^ 2) * (C (a + b) + C 2 * X), ?_⟩
  have hbez :
      C (-4 : K) * (C (a * b) - X ^ 2) + (C (a + b) + C 2 * X) * (C (a + b) - C 2 * X) =
        C ((a - b) ^ 2) := by
    simp only [map_neg, map_ofNat, map_mul, map_add, map_pow, map_sub]
    ring
  calc
    C (-4 / (a - b) ^ 2) * (C (a * b) - X ^ 2) +
        C (1 / (a - b) ^ 2) * (C (a + b) + C 2 * X) * (C (a + b) - C 2 * X)
      = C ((a - b) ^ 2)⁻¹ *
          (C (-4 : K) * (C (a * b) - X ^ 2) + (C (a + b) + C 2 * X) * (C (a + b) - C 2 * X)) := by
        simp only [div_eq_inv_mul, map_mul, map_one]
        ring
    _ = C ((a - b) ^ 2)⁻¹ * C ((a - b) ^ 2) := by rw [hbez]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsq, map_one]

end AnyField

section CharZeroTwoRoots

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit rational formula for Newton's method on a quadratic polynomial
$(X - a)(X - b) \in K[X]$: $N_{(X - a)(X - b)} = (a b - X^2) / (a + b - 2 X)$. -/
theorem newtonRatFunc_mul_X_sub_C (a b : K) :
    newtonRatFunc ((X - C a) * (X - C b) : K[X]) =
      algebraMap K[X] (RatFunc K) (C (a * b) - X ^ 2) /
        algebraMap K[X] (RatFunc K) (C (a + b) - C 2 * X) := by
  have hlin_ne : (C (a + b) - C 2 * X : K[X]) ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : K[X] ↦ p.coeff 1) h0
    simp at hc1
  have hdf : ((X - C a) * (X - C b) : K[X]).derivative = -(C (a + b) - C 2 * X) := by
    rw [derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, mul_one, map_add,
      map_ofNat]
    ring
  have hden_ne : algebraMap K[X] (RatFunc K) (C (a + b) - C 2 * X) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero hlin_ne
  rw [newtonRatFunc_def, hdf, ← _root_.RatFunc.algebraMap_X, map_neg, div_neg, sub_neg_eq_add,
    eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne, ← map_mul, ← map_add]
  congr 1
  simp only [map_mul, map_add, map_ofNat]
  ring

private lemma deriv_sq_sub_mul_deriv_deriv_mul {R : Type*} [CommRing R] (P Q : R[X]) :
    (P * Q).derivative ^ 2 - (P * Q) * (P * Q).derivative.derivative =
      (P.derivative ^ 2 - P * P.derivative.derivative) * Q ^ 2 +
        P ^ 2 * (Q.derivative ^ 2 - Q * Q.derivative.derivative) := by
  simp only [derivative_mul, derivative_add]
  ring

/-- **Explicit reduced rational formula for Schröder's method on two-root polynomials**: for
$f = (X - a)^m (X - b)^n \in K[X]$ with $a \ne b$ and multiplicities $m, n \ge 1$ over a field $K$
of characteristic zero,
\[
  S_f = \frac{m a (X - b)^2 + n b (X - a)^2}{m (X - b)^2 + n (X - a)^2} \in K(X).
\] -/
theorem schroderRatFunc_pow_mul_pow {a b : K} (hab : a ≠ b) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    schroderRatFunc ((X - C a) ^ m * (X - C b) ^ n : K[X]) =
      algebraMap K[X] (RatFunc K)
          (C (m : K) * C a * (X - C b) ^ 2 + C (n : K) * C b * (X - C a) ^ 2) /
        algebraMap K[X] (RatFunc K)
          (C (m : K) * (X - C b) ^ 2 + C (n : K) * (X - C a) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = l + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  set P : K[X] := (X - C a) ^ (k + 1)
  set Q : K[X] := (X - C b) ^ (l + 1)
  set F : K[X] := (X - C a) ^ (2 * k) * (X - C b) ^ (2 * l)
  set Den : K[X] :=
    C ((k + 1 : ℕ) : K) * (X - C b) ^ 2 + C ((l + 1 : ℕ) : K) * (X - C a) ^ 2
  have hF_ne : F ≠ 0 := mul_ne_zero (pow_ne_zero (2 * k) (X_sub_C_ne_zero a))
    (pow_ne_zero (2 * l) (X_sub_C_ne_zero b))
  have hDen_ne : Den ≠ 0 := by
    intro h0
    have heval := congrArg (fun p : K[X] ↦ p.eval a) h0
    have hk_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hval : Den.eval a = ((k + 1 : ℕ) : K) * (a - b) ^ 2 := by simp [Den]
    rw [hval, eval_zero] at heval
    exact mul_ne_zero hk_ne (pow_ne_zero 2 (sub_ne_zero.mpr hab)) heval
  have hnum_eq :
      (P * Q) * (P * Q).derivative =
        F * ((X - C a) * (X - C b) *
          (C ((k + 1 : ℕ) : K) * (X - C b) + C ((l + 1 : ℕ) : K) * (X - C a))) := by
    dsimp only [P, Q, F]
    rw [derivative_mul, derivative_X_sub_C_pow_succ, derivative_X_sub_C_pow_succ]
    ring
  have hden_eq :
      (P * Q).derivative ^ 2 - (P * Q) * (P * Q).derivative.derivative = F * Den := by
    rw [deriv_sq_sub_mul_deriv_deriv_mul]
    dsimp only [P, Q, F, Den]
    rw [X_sub_C_pow_deriv_sq_sub, X_sub_C_pow_deriv_sq_sub]
    ring
  rw [schroderRatFunc_def, hnum_eq, hden_eq,
    map_mul (algebraMap K[X] (RatFunc K)) F,
    map_mul (algebraMap K[X] (RatFunc K)) F,
    mul_div_mul_left _ _ (_root_.RatFunc.algebraMap_ne_zero hF_ne),
    ← _root_.RatFunc.algebraMap_X,
    sub_div' (_root_.RatFunc.algebraMap_ne_zero hDen_ne), ← map_mul, ← map_sub]
  congr 2
  dsimp only [Den]
  ring

/-- Coprimality of the numerator $m a (X - b)^2 + n b (X - a)^2$ and denominator
$m (X - b)^2 + n (X - a)^2$ of the two-root Schröder rational function when $a \ne b$ and
$m, n \ge 1$. -/
theorem isCoprime_schroder_pow_mul_pow {a b : K} (hab : a ≠ b) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsCoprime
      (C (m : K) * C a * (X - C b) ^ 2 + C (n : K) * C b * (X - C a) ^ 2 : K[X])
      (C (m : K) * (X - C b) ^ 2 + C (n : K) * (X - C a) ^ 2) := by
  set Num : K[X] := C (m : K) * C a * (X - C b) ^ 2 + C (n : K) * C b * (X - C a) ^ 2
  set Den : K[X] := C (m : K) * (X - C b) ^ 2 + C (n : K) * (X - C a) ^ 2
  have hlin : IsCoprime (X - C a : K[X]) (X - C b) := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
    calc
      C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
        = C (b - a)⁻¹ * ((X - C a) - (X - C b)) := by ring
      _ = C (b - a)⁻¹ * C (b - a) := by rw [sub_sub_sub_cancel_left, ← map_sub]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hba, map_one]
  obtain ⟨U₁, V₁, hUV⟩ := hlin.pow (m := 2) (n := 2)
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hba_ne : (n : K) * (b - a) ≠ 0 := mul_ne_zero hn_ne (sub_ne_zero.mpr hab.symm)
  have hab_ne : (m : K) * (a - b) ≠ 0 := mul_ne_zero hm_ne (sub_ne_zero.mpr hab)
  have hXa : (X - C a) ^ 2 = C ((n : K) * (b - a))⁻¹ * (Num - C a * Den) := by
    have hdiff : Num - C a * Den = C ((n : K) * (b - a)) * (X - C a) ^ 2 := by
      dsimp only [Num, Den]
      simp only [map_mul, map_sub]
      ring
    rw [hdiff, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hba_ne, map_one, one_mul]
  have hXb : (X - C b) ^ 2 = C ((m : K) * (a - b))⁻¹ * (Num - C b * Den) := by
    have hdiff : Num - C b * Den = C ((m : K) * (a - b)) * (X - C b) ^ 2 := by
      dsimp only [Num, Den]
      simp only [map_mul, map_sub]
      ring
    rw [hdiff, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hab_ne, map_one, one_mul]
  refine ⟨U₁ * C ((n : K) * (b - a))⁻¹ + V₁ * C ((m : K) * (a - b))⁻¹,
    -(C a * U₁ * C ((n : K) * (b - a))⁻¹ + C b * V₁ * C ((m : K) * (a - b))⁻¹), ?_⟩
  calc
    (U₁ * C ((n : K) * (b - a))⁻¹ + V₁ * C ((m : K) * (a - b))⁻¹) * Num +
        -(C a * U₁ * C ((n : K) * (b - a))⁻¹ + C b * V₁ * C ((m : K) * (a - b))⁻¹) * Den
      = U₁ * (C ((n : K) * (b - a))⁻¹ * (Num - C a * Den)) +
          V₁ * (C ((m : K) * (a - b))⁻¹ * (Num - C b * Den)) := by ring
    _ = U₁ * (X - C a) ^ 2 + V₁ * (X - C b) ^ 2 := by rw [← hXa, ← hXb]
    _ = 1 := hUV

/-- Simple-root quadratic specialization ($m = 1, n = 1$) of
`PaperLib.Polynomial.schroderRatFunc_pow_mul_pow` for $(X - a)(X - b) \in K[X]$ ($a \ne b$). -/
theorem schroderRatFunc_mul_X_sub_C {a b : K} (hab : a ≠ b) :
    schroderRatFunc ((X - C a) * (X - C b) : K[X]) =
      algebraMap K[X] (RatFunc K)
          (X ^ 2 * C (a + b) - C (4 * a * b) * X + C (a * b * (a + b))) /
        algebraMap K[X] (RatFunc K)
          (C (a ^ 2) - C 2 * X * C (a + b) + C (b ^ 2) + C 2 * X ^ 2) := by
  have h := schroderRatFunc_pow_mul_pow hab (le_refl 1) (le_refl 1)
  rw [pow_one, pow_one] at h
  rw [h]
  congr 2
  · simp only [Nat.cast_one, map_one, one_mul, map_add, map_mul, map_ofNat]
    ring
  · simp only [Nat.cast_one, map_one, one_mul, map_add, map_pow, map_ofNat]
    ring

/-- Normalized two-root specialization ($a = 1, b = -1$) of
`PaperLib.Polynomial.schroderRatFunc_pow_mul_pow` for $(X - 1)^m (X + 1)^n \in K[X]$
($m, n \ge 1$). -/
theorem schroderRatFunc_X_sub_one_pow_mul_X_add_one_pow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    schroderRatFunc ((X - 1) ^ m * (X + 1) ^ n : K[X]) =
      algebraMap K[X] (RatFunc K)
          (C ((m : K) - (n : K)) * X ^ 2 + C (2 * ((m : K) + (n : K))) * X +
            C ((m : K) - (n : K))) /
        algebraMap K[X] (RatFunc K)
          (C ((m : K) + (n : K)) * X ^ 2 + C (2 * ((m : K) - (n : K))) * X +
            C ((m : K) + (n : K))) := by
  have h1 : (1 : K) ≠ -1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination h
    exact two_ne_zero h2
  have h := schroderRatFunc_pow_mul_pow h1 hm hn
  have hfac : ((X - C (1 : K)) ^ m * (X - C (-1 : K)) ^ n : K[X]) = (X - 1) ^ m * (X + 1) ^ n := by
    simp [sub_neg_eq_add]
  rw [← hfac, h]
  congr 2
  · simp only [map_one, map_neg, map_sub, map_add, map_mul, map_ofNat]
    ring
  · simp only [map_one, map_neg, map_sub, map_add, map_mul, map_ofNat]
    ring

end CharZeroTwoRoots

end TwoRoots

/-! ### Part 7: Intended-Domain Positive and Sharpness Benchmark Witnesses -/

section Benchmarks

/- Positive witness on a non-simple two-root polynomial $f(X) = (X - 1)^2 (X + 1) \in
\mathbb{C}[X]$: both the double root $z = 1$ (where $f(1) = f'(1) = 0$) and the simple root
$z = -1$ are fixed by `newtonSphere` and `schroderSphere`, whereas the non-root critical point
$z = -1/3$ ($f'(-1/3) = 0, f(-1/3) \ne 0$) is sent to the pole $\infty$ by `newtonSphere`. -/
example :
    let f : ℂ[X] := (X - 1) ^ 2 * (X + 1)
    newtonSphere f ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
      schroderSphere f ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
      newtonSphere f ((-1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) ∧
      schroderSphere f ((-1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) ∧
      newtonSphere f ((-1 / 3 : ℂ) : OnePoint ℂ) = ∞ := by
  intro f
  have hf_ne : f ≠ 0 := mul_ne_zero (pow_ne_zero 2 (by simpa using X_sub_C_ne_zero (1 : ℂ)))
    (by simpa [sub_neg_eq_add] using X_sub_C_ne_zero (-1 : ℂ))
  have hr1 : f.IsRoot 1 := by simp [f, IsRoot]
  have hrm1 : f.IsRoot (-1) := by simp [f, IsRoot]
  refine ⟨newtonSphere_coe_of_isRoot hf_ne hr1,
    schroderSphere_coe_of_isRoot hf_ne hr1,
    newtonSphere_coe_of_isRoot hf_ne hrm1,
    schroderSphere_coe_of_isRoot hf_ne hrm1, ?_⟩
  have hdf : f.derivative = C 3 * X ^ 2 - C 2 * X - 1 := by
    dsimp only [f]
    rw [derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_add, derivative_X, derivative_one, sub_zero, add_zero,
      mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hdf_ne : f.derivative ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : ℂ[X] ↦ p.eval 0) h0
    rw [hdf] at hev
    simp at hev
  have hrat : newtonRatFunc f =
      algebraMap ℂ[X] (RatFunc ℂ) (X * f.derivative - f) /
        algebraMap ℂ[X] (RatFunc ℂ) f.derivative := by
    rw [newtonRatFunc_def, ← _root_.RatFunc.algebraMap_X,
      sub_div' (_root_.RatFunc.algebraMap_ne_zero hdf_ne), ← map_mul, ← map_sub]
  have hq_zero : f.derivative.eval (-1 / 3 : ℂ) = 0 := by
    rw [hdf]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    norm_num
  have hp_ne : (X * f.derivative - f).eval (-1 / 3 : ℂ) ≠ 0 := by
    rw [eval_sub, eval_mul, eval_X, hq_zero, mul_zero, zero_sub, neg_ne_zero]
    dsimp only [f]
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one]
    norm_num
  rw [newtonSphere_def, hrat]
  exact PaperLib.RatFunc.toSphere_div_coe_eq_infty_of_eval_eq_zero hdf_ne hp_ne hq_zero

/- Sharpness witness for $f(X) = X^2 - 1 \in \mathbb{C}[X]$ and for totalized zero-denominator
division: at $z = 0$ ($f'(0) = 0$), `newtonSphere` has a pole $\infty$ while `schroderSphere` fixes
$0$ and has a pole at $z = \mathrm{i}$; meanwhile for $q = 0$, `(algebraMap 1 / algebraMap 0)`
evaluates to $0 \ne \infty$, showing `hq₀ : q ≠ 0` is indispensable in
`PaperLib.RatFunc.toSphere_div_coe_eq_infty_of_eval_eq_zero`. -/
example :
    let f : ℂ[X] := (X - 1) * (X + 1)
    newtonSphere f ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      schroderSphere f ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
      schroderSphere f (_root_.Complex.I : OnePoint ℂ) = ∞ ∧
      PaperLib.RatFunc.toSphere (algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) 0)
        ((0 : ℂ) : OnePoint ℂ) ≠ ∞ := by
  intro f
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  have hf_eq : f = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by simp [f, sub_neg_eq_add]
  have hN : newtonRatFunc f =
      algebraMap ℂ[X] (RatFunc ℂ) (-1 - X ^ 2) / algebraMap ℂ[X] (RatFunc ℂ) (-C 2 * X) := by
    rw [hf_eq, newtonRatFunc_mul_X_sub_C]
    congr 2 <;> simp
  have hS : schroderRatFunc f =
      algebraMap ℂ[X] (RatFunc ℂ) (C 4 * X) /
        algebraMap ℂ[X] (RatFunc ℂ) (C 2 + C 2 * X ^ 2) := by
    rw [hf_eq, schroderRatFunc_mul_X_sub_C h1]
    congr 2
    · simp only [add_neg_cancel, map_zero, mul_zero, add_zero, mul_one, mul_neg,
        neg_mul, map_neg, sub_neg_eq_add, map_ofNat]
      ring
    · simp only [one_pow, neg_sq, add_neg_cancel, map_zero, mul_zero, sub_zero, map_one,
        map_ofNat]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [newtonSphere_def, hN]
    refine PaperLib.RatFunc.toSphere_div_coe_eq_infty_of_eval_eq_zero ?_ ?_ (by simp)
    · intro h0
      have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h0
      simp at hc1
    · norm_num [eval_sub]
  · rw [schroderSphere_def, hS,
      PaperLib.RatFunc.toSphere_div_coe_of_eval_ne_zero (by norm_num)]
    simp
  · rw [schroderSphere_def, hS]
    refine PaperLib.RatFunc.toSphere_div_coe_eq_infty_of_eval_eq_zero ?_ ?_ ?_
    · intro h0
      have hc0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0
      simp at hc0
    · simp [_root_.Complex.I_ne_zero]
    · simp [_root_.Complex.I_sq]
  · simp

end Benchmarks

end PaperLib.Polynomial
