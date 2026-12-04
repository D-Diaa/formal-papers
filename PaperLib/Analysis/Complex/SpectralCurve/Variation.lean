module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Fixed-$x$ Variational Calculus and One-Variable Residue Variation on Spectral Curves

This module develops the domain-agnostic theory of the **fixed-$x$ variational operator**
$\delta_t^{(n)}$ on one-parameter families of meromorphic multidifferentials in genus-zero
coordinates and its **one-variable residue variation commutation theorem**. Iterated
$n$-variable residues, multivariable residue variation, and higher-order variational derivative
iteration are developed in `PaperLib.Analysis.Complex.SpectralCurve.IteratedResidue`.

Given a coordinate family `X : ℂ → ℂ → ℂ` (written `X t z` for deformation parameter `t` and curve
coordinate `z`) and an `n`-variable coefficient family `W : ℂ → (Fin n → ℂ) → ℂ` representing
$\omega(z_1, \dots, z_n; t) = W(t, z) \prod_{i=1}^n dX(t, z_i)$, the fixed-$x$ variational operator
is
$$\delta_t^{(n)} W(t, z) = \partial_t W(t, z) -
  \sum_{i=1}^n \frac{\partial_t X(t, z_i)}{\partial_z X(t, z_i)} \, \partial_{z_i} W(t, z),$$
with differential-form counterpart
$\delta_t^{(n)} \omega(t, z) = (\delta_t^{(n)} W(t, z)) \prod_{i=1}^n \partial_z X(t, z_i)$.

When `P : ℂ → ℂ` is independent of `t`, differentiating $P(X(t, z)) W(t, z) \partial_z X(t, z)$
with respect to `t` decomposes into an exact `z`-derivative
$\partial_z (P(X(t, z)) W(t, z) \partial_t X(t, z))$ plus the variational coefficient
$P(X(t, z)) (\delta_t^{(1)} W(t, z)) \partial_z X(t, z)$. Combining parametric circle-integral
differentiation, the classical residue theorem on a circle, and
`TauCeti.Contour.residue_deriv_eq_zero` yields the 1-variable residue variation commutation
theorem together with a nontrivial rational witness.

## Main definitions

- `PaperLib.Complex.SpectralCurve.fixedXVarOne`,
  `PaperLib.Complex.SpectralCurve.fixedXVarOneForm`,
  `PaperLib.Complex.SpectralCurve.fixedXVar`, `PaperLib.Complex.SpectralCurve.fixedXVarForm`:
  1-variable and `n`-variable fixed-$x$ variational operators and differential-form counterparts.

## Main results

- `PaperLib.Complex.SpectralCurve.fixedXVar_one_eq_fixedXVarOne`,
  `PaperLib.Complex.SpectralCurve.fixedXVarOne_self`,
  `PaperLib.Complex.SpectralCurve.fixedXVarOne_comp_base`,
  `PaperLib.Complex.SpectralCurve.fixedXVar_comp_base`: linearity, Leibniz rules,
  specialization, and base pullback identities for fixed-$x$ variations.
- `PaperLib.Complex.SpectralCurve.deriv_t_mul_eq_deriv_z_add_fixedXVarOne`,
  `PaperLib.Complex.SpectralCurve.mixed_deriv_eq_of_contDiffAt`,
  `PaperLib.Complex.SpectralCurve.deriv_t_mul_eq_deriv_z_add_fixedXVarOne_of_contDiffAt`: algebraic
  total-derivative decomposition of $\partial_t (P(X(t, z)) W(t, z) \partial_z X(t, z))$.
- `PaperLib.Complex.SpectralCurve.hasDerivAt_residue_of_meromorphicOn_closedBall`,
  `PaperLib.Complex.SpectralCurve.hasDerivAt_residue_eq_residue_fixedXVarOne`,
  `PaperLib.Complex.SpectralCurve.deriv_residue_eq_residue_fixedXVarOne`,
  `PaperLib.Complex.SpectralCurve.deriv_residue_eq_residue_fixedXVarOne_of_closedBall`: parametric
  residue-derivative commutation on isolating discs and 1-variable residue variation commutation.

## References

- Peter Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, 2010,
  DOI `10.1007/978-0-8176-4992-0`.
- Otto Forster, *Lectures on Riemann Surfaces*, Springer, 1981,
  DOI `10.1007/978-1-4612-5961-9`.
- Bertrand Eynard and Nicolas Orantin, "Invariants of algebraic curves and topological expansion",
  *Communications in Number Theory and Physics*, 2007, DOI `10.4310/cntp.2007.v1.n2.a4`.
- Petr Dunin-Barkowski, Nicolas Orantin, Sergey Shadrin, and Loek Spitz, "Identification of the
  Givental Formula with the Spectral Curve Topological Recursion Procedure",
  *Communications in Mathematical Physics*, 2014, DOI `10.1007/s00220-014-1887-2`.
- Vincent Bouchard and Bertrand Eynard, "Reconstructing WKB from topological recursion",
  *Journal de l'École polytechnique — Mathématiques*, 2017, DOI `10.5802/jep.58`.
-/

public noncomputable section

open Filter Topology Metric Set
open scoped Real

namespace PaperLib.Complex.SpectralCurve

/-! ### 1. One-Variable and `n`-Variable Fixed-$x$ Variational Operators -/

section FixedXVar

/-- The 1-variable **fixed-$x$ variational operator** $\delta_t^{(1)} W(t, z)$ along `X`:
$\partial_t W(t, z) - (\partial_t X(t, z) / \partial_z X(t, z)) \, \partial_z W(t, z)$. -/
@[expose]
def fixedXVarOne (X W : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  deriv (fun s ↦ W s z) t - (deriv (fun s ↦ X s z) t / deriv (X t) z) * deriv (W t) z

/-- Definitional formula for `fixedXVarOne`. -/
theorem fixedXVarOne_def (X W : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOne X W t z =
      deriv (fun s ↦ W s z) t - (deriv (fun s ↦ X s z) t / deriv (X t) z) * deriv (W t) z :=
  rfl

/-- The 1-variable differential-form **fixed-$x$ variational coefficient**
$(\delta_t^{(1)} W(t, z)) \, \partial_z X(t, z)$. -/
@[expose]
def fixedXVarOneForm (X W : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  fixedXVarOne X W t z * deriv (X t) z

/-- Definitional formula for `fixedXVarOneForm`. -/
theorem fixedXVarOneForm_def (X W : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOneForm X W t z = fixedXVarOne X W t z * deriv (X t) z :=
  rfl

/-- Division-free form of `fixedXVarOneForm` away from ramification points (`deriv (X t) z ≠ 0`). -/
theorem fixedXVarOneForm_eq_of_deriv_ne_zero {X W : ℂ → ℂ → ℂ} {t z : ℂ}
    (hX : deriv (X t) z ≠ 0) :
    fixedXVarOneForm X W t z =
      deriv (fun s ↦ W s z) t * deriv (X t) z - deriv (fun s ↦ X s z) t * deriv (W t) z := by
  rw [fixedXVarOneForm_def, fixedXVarOne_def, sub_mul, mul_assoc, mul_comm (deriv (W t) z),
    ← mul_assoc, div_mul_cancel₀ _ hX]

@[simp, grind =]
theorem fixedXVarOne_zero (X : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOne X (fun _ _ ↦ 0) t z = 0 := by simp [fixedXVarOne_def]

@[simp, grind =]
theorem fixedXVarOneForm_zero (X : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOneForm X (fun _ _ ↦ 0) t z = 0 := by simp [fixedXVarOneForm_def]

@[simp]
theorem fixedXVarOne_const (X : ℂ → ℂ → ℂ) (c t z : ℂ) :
    fixedXVarOne X (fun _ _ ↦ c) t z = 0 := by simp [fixedXVarOne_def]

@[simp]
theorem fixedXVarOne_const_mul (X : ℂ → ℂ → ℂ) (c : ℂ) (W : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOne X (fun s w ↦ c * W s w) t z = c * fixedXVarOne X W t z := by
  simp only [fixedXVarOne_def, deriv_const_mul_field]; ring

@[simp]
theorem fixedXVarOneForm_const_mul (X : ℂ → ℂ → ℂ) (c : ℂ) (W : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOneForm X (fun s w ↦ c * W s w) t z = c * fixedXVarOneForm X W t z := by
  rw [fixedXVarOneForm_def, fixedXVarOne_const_mul, mul_assoc, ← fixedXVarOneForm_def]

/-- Additivity of `fixedXVarOne`. -/
theorem fixedXVarOne_add {X W₁ W₂ : ℂ → ℂ → ℂ} {t z : ℂ}
    (hW₁_t : DifferentiableAt ℂ (fun s ↦ W₁ s z) t)
    (hW₂_t : DifferentiableAt ℂ (fun s ↦ W₂ s z) t)
    (hW₁_z : DifferentiableAt ℂ (W₁ t) z) (hW₂_z : DifferentiableAt ℂ (W₂ t) z) :
    fixedXVarOne X (fun s w ↦ W₁ s w + W₂ s w) t z =
      fixedXVarOne X W₁ t z + fixedXVarOne X W₂ t z := by
  simp only [fixedXVarOne_def, deriv_fun_add hW₁_t hW₂_t, deriv_fun_add hW₁_z hW₂_z]; ring

/-- Leibniz product rule for the 1-variable fixed-$x$ variational operator `fixedXVarOne`. -/
theorem fixedXVarOne_mul {X W₁ W₂ : ℂ → ℂ → ℂ} {t z : ℂ}
    (hW₁_t : DifferentiableAt ℂ (fun s ↦ W₁ s z) t)
    (hW₂_t : DifferentiableAt ℂ (fun s ↦ W₂ s z) t)
    (hW₁_z : DifferentiableAt ℂ (W₁ t) z) (hW₂_z : DifferentiableAt ℂ (W₂ t) z) :
    fixedXVarOne X (fun s w ↦ W₁ s w * W₂ s w) t z =
      fixedXVarOne X W₁ t z * W₂ t z + W₁ t z * fixedXVarOne X W₂ t z := by
  simp only [fixedXVarOne_def, deriv_fun_mul hW₁_t hW₂_t, deriv_fun_mul hW₁_z hW₂_z]; ring

/-- The coordinate function `X` has vanishing fixed-$x$ variation ($\delta_t^{(1)} x = 0$) at any
non-ramified point (`deriv (X t) z ≠ 0`). -/
@[simp]
theorem fixedXVarOne_self {X : ℂ → ℂ → ℂ} {t z : ℂ} (hXz : deriv (X t) z ≠ 0) :
    fixedXVarOne X X t z = 0 := by
  rw [fixedXVarOne_def, div_mul_cancel₀ _ hXz, sub_self]

/-- Pulling back a base-curve family `f : ℂ → ℂ → ℂ` along `X` intertwines `fixedXVarOne` with the
partial `t`-derivative holding `x = X t z` fixed:
$\delta_t^{(1)} (f(t, X(t, z))) = (\partial_t f)(t, X(t, z))$. -/
theorem fixedXVarOne_comp_base {X f : ℂ → ℂ → ℂ} {t z : ℂ}
    (hf : DifferentiableAt ℂ (Function.uncurry f) (t, X t z))
    (hXt : DifferentiableAt ℂ (fun s ↦ X s z) t)
    (hXz : deriv (X t) z ≠ 0) :
    fixedXVarOne X (fun s w ↦ f s (X s w)) t z = deriv (fun s ↦ f s (X t z)) t := by
  have hXz_diff : DifferentiableAt ℂ (X t) z := differentiableAt_of_deriv_ne_zero hXz
  have hft : HasDerivAt (fun s ↦ f s (X t z))
      (fderiv ℂ (Function.uncurry f) (t, X t z) (1, 0)) t :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (X t z))) rfl
  have hfx : HasDerivAt (f t)
      (fderiv ℂ (Function.uncurry f) (t, X t z) (0, 1)) (X t z) :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (X t z)
      ((hasDerivAt_const (X t z) t).prodMk (hasDerivAt_id' (X t z))) rfl
  have hcomp_t : HasDerivAt (fun s ↦ f s (X s z))
      (fderiv ℂ (Function.uncurry f) (t, X t z) (1, deriv (fun s ↦ X s z) t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk hXt.hasDerivAt) rfl
  have hsplit : (1, deriv (fun s ↦ X s z) t) =
      (1, (0 : ℂ)) + deriv (fun s ↦ X s z) t • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  have hlin : fderiv ℂ (Function.uncurry f) (t, X t z) (1, deriv (fun s ↦ X s z) t) =
      deriv (fun s ↦ f s (X t z)) t + deriv (fun s ↦ X s z) t * deriv (f t) (X t z) := by
    rw [hsplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul,
      hft.deriv, hfx.deriv]
  have hcomp_z : deriv (fun w ↦ f t (X t w)) z = deriv (f t) (X t z) * deriv (X t) z := by
    have hcz : HasDerivAt (fun w ↦ f t (X t w))
        (fderiv ℂ (Function.uncurry f) (t, X t z) (0, 1) * deriv (X t) z) z :=
      hfx.comp z hXz_diff.hasDerivAt
    rw [hcz.deriv, hfx.deriv]
  rw [fixedXVarOne_def, hcomp_t.deriv, hlin, hcomp_z]
  field_simp [hXz]; ring

/-- A `t`-independent function `P : ℂ → ℂ` pulled back along `X` has zero fixed-$x$ variation. -/
theorem fixedXVarOne_comp_const {X : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {t z : ℂ}
    (hP : DifferentiableAt ℂ P (X t z))
    (hXt : DifferentiableAt ℂ (fun s ↦ X s z) t)
    (hXz : deriv (X t) z ≠ 0) :
    fixedXVarOne X (fun s w ↦ P (X s w)) t z = 0 := by
  have hXz_diff : DifferentiableAt ℂ (X t) z := differentiableAt_of_deriv_ne_zero hXz
  have hcomp_t : HasDerivAt (fun s ↦ P (X s z)) (deriv P (X t z) * deriv (fun s ↦ X s z) t) t :=
    hP.hasDerivAt.comp t hXt.hasDerivAt
  have hcomp_z : HasDerivAt (fun w ↦ P (X t w)) (deriv P (X t z) * deriv (X t) z) z :=
    hP.hasDerivAt.comp z hXz_diff.hasDerivAt
  rw [fixedXVarOne_def, hcomp_t.deriv, hcomp_z.deriv]
  field_simp [hXz]; ring

/-- The `n`-variable **fixed-$x$ variational operator** $\delta_t^{(n)} W(t, z)$ on `n`-variable
coefficient families `W : ℂ → (Fin n → ℂ) → ℂ` along a coordinate family `X : ℂ → ℂ → ℂ`. -/
@[expose]
def fixedXVar (X : ℂ → ℂ → ℂ) (n : ℕ) (W : ℂ → (Fin n → ℂ) → ℂ) (t : ℂ) (z : Fin n → ℂ) : ℂ :=
  deriv (fun s ↦ W s z) t -
    ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
      deriv (fun w ↦ W t (Function.update z i w)) (z i)

/-- Definitional formula for `fixedXVar`. -/
theorem fixedXVar_def (X : ℂ → ℂ → ℂ) (n : ℕ) (W : ℂ → (Fin n → ℂ) → ℂ) (t : ℂ)
    (z : Fin n → ℂ) :
    fixedXVar X n W t z =
      deriv (fun s ↦ W s z) t -
        ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
          deriv (fun w ↦ W t (Function.update z i w)) (z i) :=
  rfl

/-- The `n`-variable differential-form **fixed-$x$ variational operator**
$\delta_t^{(n)} \omega(t, z) = (\delta_t^{(n)} W(t, z)) \prod_{i=1}^n \partial_z X(t, z_i)$. -/
@[expose]
def fixedXVarForm (X : ℂ → ℂ → ℂ) (n : ℕ) (W : ℂ → (Fin n → ℂ) → ℂ) (t : ℂ)
    (z : Fin n → ℂ) : ℂ :=
  fixedXVar X n W t z * ∏ i : Fin n, deriv (X t) (z i)

/-- Definitional formula for `fixedXVarForm`. -/
theorem fixedXVarForm_def (X : ℂ → ℂ → ℂ) (n : ℕ) (W : ℂ → (Fin n → ℂ) → ℂ) (t : ℂ)
    (z : Fin n → ℂ) :
    fixedXVarForm X n W t z = fixedXVar X n W t z * ∏ i : Fin n, deriv (X t) (z i) :=
  rfl

@[simp, grind =]
theorem fixedXVar_zero_vars (X : ℂ → ℂ → ℂ) (W : ℂ → (Fin 0 → ℂ) → ℂ) (t : ℂ) (z : Fin 0 → ℂ) :
    fixedXVar X 0 W t z = deriv (fun s ↦ W s z) t := by simp [fixedXVar_def]

@[simp, grind =]
theorem fixedXVarForm_zero_vars (X : ℂ → ℂ → ℂ) (W : ℂ → (Fin 0 → ℂ) → ℂ) (t : ℂ)
    (z : Fin 0 → ℂ) :
    fixedXVarForm X 0 W t z = deriv (fun s ↦ W s z) t := by simp [fixedXVarForm_def]

/-- Bridge between the `n = 1` case of `fixedXVar` and `fixedXVarOne`. -/
theorem fixedXVar_one_eq_fixedXVarOne (X : ℂ → ℂ → ℂ) (W : ℂ → (Fin 1 → ℂ) → ℂ) (t : ℂ)
    (z : Fin 1 → ℂ) :
    fixedXVar X 1 W t z = fixedXVarOne X (fun s w ↦ W s (fun _ ↦ w)) t (z 0) := by
  rw [fixedXVar_def, fixedXVarOne_def, Fin.sum_univ_one]
  have h1 : (fun s ↦ W s (fun _ ↦ z 0)) = fun s ↦ W s z := by
    ext s; congr 1; ext i; rw [Subsingleton.elim i 0]
  have h2 : (fun w ↦ W t (Function.update z 0 w)) = fun w ↦ W t (fun _ ↦ w) := by
    ext w; congr 1; ext i; rw [Subsingleton.elim i 0, Function.update_self]
  rw [h1, h2]

/-- Bridge between `fixedXVarOne` and `fixedXVar X 1` on `fun _ ↦ z`. -/
theorem fixedXVarOne_eq_fixedXVar_one (X W : ℂ → ℂ → ℂ) (t z : ℂ) :
    fixedXVarOne X W t z = fixedXVar X 1 (fun s u ↦ W s (u 0)) t (fun _ ↦ z) :=
  (fixedXVar_one_eq_fixedXVarOne X (fun s u ↦ W s (u 0)) t (fun _ ↦ z)).symm

/-- Bridge between the `n = 1` case of `fixedXVarForm` and `fixedXVarOneForm`. -/
theorem fixedXVarForm_one_eq_fixedXVarOneForm (X : ℂ → ℂ → ℂ) (W : ℂ → (Fin 1 → ℂ) → ℂ) (t : ℂ)
    (z : Fin 1 → ℂ) :
    fixedXVarForm X 1 W t z = fixedXVarOneForm X (fun s w ↦ W s (fun _ ↦ w)) t (z 0) := by
  rw [fixedXVarForm_def, fixedXVar_one_eq_fixedXVarOne, Fin.prod_univ_one, fixedXVarOneForm_def]

@[simp, grind =]
theorem fixedXVar_zero (X : ℂ → ℂ → ℂ) (n : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    fixedXVar X n (fun _ _ ↦ 0) t z = 0 := by simp [fixedXVar_def]

@[simp, grind =]
theorem fixedXVarForm_zero (X : ℂ → ℂ → ℂ) (n : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    fixedXVarForm X n (fun _ _ ↦ 0) t z = 0 := by simp [fixedXVarForm_def]

@[simp]
theorem fixedXVar_const (X : ℂ → ℂ → ℂ) (n : ℕ) (c t : ℂ) (z : Fin n → ℂ) :
    fixedXVar X n (fun _ _ ↦ c) t z = 0 := by simp [fixedXVar_def]

@[simp]
theorem fixedXVar_const_mul (X : ℂ → ℂ → ℂ) (n : ℕ) (c : ℂ) (W : ℂ → (Fin n → ℂ) → ℂ)
    (t : ℂ) (z : Fin n → ℂ) :
    fixedXVar X n (fun s u ↦ c * W s u) t z = c * fixedXVar X n W t z := by
  simp only [fixedXVar_def, deriv_const_mul_field]
  rw [mul_sub, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

@[simp]
theorem fixedXVarForm_const_mul (X : ℂ → ℂ → ℂ) (n : ℕ) (c : ℂ) (W : ℂ → (Fin n → ℂ) → ℂ)
    (t : ℂ) (z : Fin n → ℂ) :
    fixedXVarForm X n (fun s u ↦ c * W s u) t z = c * fixedXVarForm X n W t z := by
  rw [fixedXVarForm_def, fixedXVar_const_mul, mul_assoc, ← fixedXVarForm_def]

/-- Additivity of `fixedXVar`. -/
theorem fixedXVar_add {X : ℂ → ℂ → ℂ} {n : ℕ} {W₁ W₂ : ℂ → (Fin n → ℂ) → ℂ} {t : ℂ}
    {z : Fin n → ℂ}
    (hW₁_t : DifferentiableAt ℂ (fun s ↦ W₁ s z) t)
    (hW₂_t : DifferentiableAt ℂ (fun s ↦ W₂ s z) t)
    (hW₁_z : ∀ i : Fin n, DifferentiableAt ℂ (fun w ↦ W₁ t (Function.update z i w)) (z i))
    (hW₂_z : ∀ i : Fin n, DifferentiableAt ℂ (fun w ↦ W₂ t (Function.update z i w)) (z i)) :
    fixedXVar X n (fun s u ↦ W₁ s u + W₂ s u) t z =
      fixedXVar X n W₁ t z + fixedXVar X n W₂ t z := by
  simp only [fixedXVar_def, deriv_fun_add hW₁_t hW₂_t]
  have hsum : ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
        deriv (fun w ↦ W₁ t (Function.update z i w) + W₂ t (Function.update z i w)) (z i) =
      (∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
        deriv (fun w ↦ W₁ t (Function.update z i w)) (z i)) +
      (∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
        deriv (fun w ↦ W₂ t (Function.update z i w)) (z i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_fun_add (hW₁_z i) (hW₂_z i), mul_add]
  rw [hsum]; ring

/-- Leibniz product rule for the `n`-variable fixed-$x$ variational operator `fixedXVar`. -/
theorem fixedXVar_mul {X : ℂ → ℂ → ℂ} {n : ℕ} {W₁ W₂ : ℂ → (Fin n → ℂ) → ℂ} {t : ℂ}
    {z : Fin n → ℂ}
    (hW₁_t : DifferentiableAt ℂ (fun s ↦ W₁ s z) t)
    (hW₂_t : DifferentiableAt ℂ (fun s ↦ W₂ s z) t)
    (hW₁_z : ∀ i : Fin n, DifferentiableAt ℂ (fun w ↦ W₁ t (Function.update z i w)) (z i))
    (hW₂_z : ∀ i : Fin n, DifferentiableAt ℂ (fun w ↦ W₂ t (Function.update z i w)) (z i)) :
    fixedXVar X n (fun s u ↦ W₁ s u * W₂ s u) t z =
      fixedXVar X n W₁ t z * W₂ t z + W₁ t z * fixedXVar X n W₂ t z := by
  simp only [fixedXVar_def, deriv_fun_mul hW₁_t hW₂_t]
  have hsum : ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
        deriv (fun w ↦ W₁ t (Function.update z i w) * W₂ t (Function.update z i w)) (z i) =
      (∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
        deriv (fun w ↦ W₁ t (Function.update z i w)) (z i)) * W₂ t z +
      W₁ t z * (∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (fun w ↦ X t w) (z i)) *
        deriv (fun w ↦ W₂ t (Function.update z i w)) (z i)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_fun_mul (hW₁_z i) (hW₂_z i), Function.update_eq_self]; ring
  rw [hsum]; ring

/-- Recursive decomposition of `fixedXVar X (n + 1)` into `fixedXVarOne` in the head variable `z 0`
and the directional terms in the tail variables `Fin.tail z`. -/
theorem fixedXVar_succ (X : ℂ → ℂ → ℂ) (n : ℕ) (W : ℂ → (Fin (n + 1) → ℂ) → ℂ)
    (t : ℂ) (z : Fin (n + 1) → ℂ) :
    fixedXVar X (n + 1) W t z =
      fixedXVarOne X (fun s w ↦ W s (Fin.cons w (Fin.tail z))) t (z 0) -
        ∑ i : Fin n, (deriv (fun s ↦ X s (z i.succ)) t / deriv (X t) (z i.succ)) *
          deriv (fun w ↦ W t (Function.update z i.succ w)) (z i.succ) := by
  rw [fixedXVar_def, Fin.sum_univ_succ, fixedXVarOne_def]
  have hcons : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
  have hupd0 : (fun w ↦ W t (Function.update z 0 w)) =
      fun w ↦ W t (Fin.cons w (Fin.tail z)) := by
    ext w; congr 1; ext j
    exact Fin.cases (by simp) (fun i ↦ by simp [Fin.tail]) j
  simp only [hcons, hupd0]; ring

/-- `n`-variable base pullback law: for `f : ℂ → (Fin n → ℂ) → ℂ` differentiable at
`(t, fun i ↦ X t (z i))`, pulling `f` back along `X` in all `n` slots intertwines `fixedXVar` with
the partial `t`-derivative holding `x_i = X t (z i)` fixed:
$\delta_t^{(n)} (f(t, X(t, z_1), \dots, X(t, z_n))) =
(\partial_t f)(t, X(t, z_1), \dots, X(t, z_n))$. -/
theorem fixedXVar_comp_base {X : ℂ → ℂ → ℂ} {n : ℕ} {f : ℂ → (Fin n → ℂ) → ℂ} {t : ℂ}
    {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ (Function.uncurry f) (t, fun i ↦ X t (z i)))
    (hXt : ∀ i : Fin n, DifferentiableAt ℂ (fun s ↦ X s (z i)) t)
    (hXz : ∀ i : Fin n, deriv (X t) (z i) ≠ 0) :
    fixedXVar X n (fun s u ↦ f s (fun i ↦ X s (u i))) t z =
      deriv (fun s ↦ f s (fun i ↦ X t (z i))) t := by
  set x₀ : Fin n → ℂ := fun i ↦ X t (z i)
  set L := fderiv ℂ (Function.uncurry f) (t, x₀)
  have hft : HasDerivAt (fun s ↦ f s x₀) (L (1, 0)) t :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x₀)) rfl
  have hXvec : HasDerivAt (fun s ↦ (fun i : Fin n ↦ X s (z i)))
      (fun i ↦ deriv (fun s ↦ X s (z i)) t) t :=
    hasDerivAt_pi.mpr fun i ↦ (hXt i).hasDerivAt
  have hcomp_t : HasDerivAt (fun s ↦ f s (fun i ↦ X s (z i)))
      (L (1, fun i ↦ deriv (fun s ↦ X s (z i)) t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk hXvec) rfl
  have hzi : ∀ i : Fin n,
      deriv (fun w ↦ f t (fun j ↦ X t (Function.update z i w j))) (z i) =
        deriv (X t) (z i) * L (0, Pi.single i 1) := by
    intro i
    have hXz_diff : DifferentiableAt ℂ (X t) (z i) := differentiableAt_of_deriv_ne_zero (hXz i)
    have hvec_i : HasDerivAt (fun w ↦ (fun j : Fin n ↦ X t (Function.update z i w j)))
        (deriv (X t) (z i) • Pi.single i (1 : ℂ)) (z i) := by
      refine hasDerivAt_pi.mpr fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simpa [Function.update_self, Pi.single_eq_same] using hXz_diff.hasDerivAt
      · have hconst : (fun w ↦ X t (Function.update z i w j)) = fun _ ↦ X t (z j) := by
          ext w; rw [Function.update_of_ne hji]
        rw [hconst]
        simpa [Pi.single_eq_of_ne hji] using hasDerivAt_const (z i) (X t (z j))
    have hcomp_i : HasDerivAt (fun w ↦ f t (fun j ↦ X t (Function.update z i w j)))
        (L (0, deriv (X t) (z i) • Pi.single i (1 : ℂ))) (z i) :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq (z i) ((hasDerivAt_const (z i) t).prodMk hvec_i)
        (by simp [x₀])
    have hsmul : ((0 : ℂ), deriv (X t) (z i) • Pi.single i (1 : ℂ)) =
        deriv (X t) (z i) • ((0 : ℂ), Pi.single i (1 : ℂ)) := by ext <;> simp
    rw [hcomp_i.deriv, hsmul, L.map_smul, smul_eq_mul]
  have hvec_decomp : (1, fun i : Fin n ↦ deriv (fun s ↦ X s (z i)) t) =
      ((1 : ℂ), (0 : Fin n → ℂ)) +
        ∑ i : Fin n, deriv (fun s ↦ X s (z i)) t • ((0 : ℂ), Pi.single i (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext i; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [fixedXVar_def, hcomp_t.deriv, hvec_decomp, L.map_add, map_sum, hft.deriv]
  have hsum_eq :
      (∑ i : Fin n, L (deriv (fun s ↦ X s (z i)) t • ((0 : ℂ), Pi.single i (1 : ℂ)))) =
      ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (X t) (z i)) *
        deriv (fun w ↦ f t (fun j ↦ X t (Function.update z i w j))) (z i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, hzi i]
    field_simp [hXz i]
  rw [hsum_eq, add_sub_cancel_right]

end FixedXVar

/-! ### 2. Algebraic Total-Derivative Identity for One-Forms -/

section TotalDerivative

/-- **Total-derivative decomposition of a 1-parameter family of weighted 1-forms**
(the algebraic core of the residue variation formula). For `P : ℂ → ℂ` independent of `t`,
differentiating $P(X(t, z)) \, W(t, z) \, \partial_z X(t, z)$ with respect to `t` yields the exact
`z`-derivative $\partial_z (P(X(t, z)) \, W(t, z) \, \partial_t X(t, z))$ plus the fixed-$x$
variational coefficient $P(X(t, z)) \, (\delta_t^{(1)} W(t, z)) \, \partial_z X(t, z)$, whenever
the mixed partials of `X` commute at `(t, z)`. -/
theorem deriv_t_mul_eq_deriv_z_add_fixedXVarOne {X W : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {t z : ℂ}
    (hP : DifferentiableAt ℂ P (X t z))
    (hXt : DifferentiableAt ℂ (fun s ↦ X s z) t)
    (hXz_ne : deriv (X t) z ≠ 0)
    (hWt : DifferentiableAt ℂ (fun s ↦ W s z) t)
    (hWz : DifferentiableAt ℂ (W t) z)
    (hdX_t : DifferentiableAt ℂ (fun s ↦ deriv (X s) z) t)
    (hdX_z : DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t) z)
    (hmixed : deriv (fun s ↦ deriv (X s) z) t = deriv (fun w ↦ deriv (fun s ↦ X s w) t) z) :
    deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t =
      deriv (fun w ↦ P (X t w) * W t w * deriv (fun s ↦ X s w) t) z +
        P (X t z) * fixedXVarOne X W t z * deriv (X t) z := by
  have hXz : DifferentiableAt ℂ (X t) z := differentiableAt_of_deriv_ne_zero hXz_ne
  have hPX_t : HasDerivAt (fun s ↦ P (X s z)) (deriv P (X t z) * deriv (fun s ↦ X s z) t) t :=
    hP.hasDerivAt.comp t hXt.hasDerivAt
  have hPX_z : HasDerivAt (fun w ↦ P (X t w)) (deriv P (X t z) * deriv (X t) z) z :=
    hP.hasDerivAt.comp z hXz.hasDerivAt
  have hlhs : deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t =
      (deriv P (X t z) * deriv (fun s ↦ X s z) t * W t z +
        P (X t z) * deriv (fun s ↦ W s z) t) * deriv (X t) z +
      P (X t z) * W t z * deriv (fun s ↦ deriv (X s) z) t :=
    ((hPX_t.mul hWt.hasDerivAt).mul hdX_t.hasDerivAt).deriv
  have hrhs_z : deriv (fun w ↦ P (X t w) * W t w * deriv (fun s ↦ X s w) t) z =
      (deriv P (X t z) * deriv (X t) z * W t z +
        P (X t z) * deriv (W t) z) * deriv (fun s ↦ X s z) t +
      P (X t z) * W t z * deriv (fun w ↦ deriv (fun s ↦ X s w) t) z :=
    ((hPX_z.mul hWz.hasDerivAt).mul hdX_z.hasDerivAt).deriv
  have hvar : P (X t z) * fixedXVarOne X W t z * deriv (X t) z =
      P (X t z) *
        (deriv (fun s ↦ W s z) t * deriv (X t) z - deriv (fun s ↦ X s z) t * deriv (W t) z) := by
    rw [mul_assoc, ← fixedXVarOneForm_def, fixedXVarOneForm_eq_of_deriv_ne_zero hXz_ne]
  rw [hlhs, hrhs_z, hmixed, hvar]
  ring

/-- Equality of mixed complex partial derivatives
$\partial_t \partial_z X = \partial_z \partial_t X$ at `(t, z)` for any two-variable family
`X : ℂ → ℂ → ℂ` that is `C²` in `(t, z)` at `(t, z)`. -/
theorem mixed_deriv_eq_of_contDiffAt {X : ℂ → ℂ → ℂ} {t z : ℂ}
    (hX : ContDiffAt ℂ 2 (Function.uncurry X) (t, z)) :
    (DifferentiableAt ℂ (fun s ↦ deriv (X s) z) t ∧
      DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t) z) ∧
      deriv (fun s ↦ deriv (X s) z) t = deriv (fun w ↦ deriv (fun s ↦ X s w) t) z := by
  have hsymm : IsSymmSndFDerivAt ℂ (Function.uncurry X) (t, z) :=
    hX.isSymmSndFDerivAt (by simp)
  obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, htzV⟩ := _root_.mem_nhds_iff.mp hU_mem
  have hF_V : ∀ p ∈ V, ContDiffAt ℂ 2 (Function.uncurry X) p :=
    fun p hp ↦ (hU_cd.mono hVU p hp).contDiffAt (hV_open.mem_nhds hp)
  have hdf : ContDiffAt ℂ 1 (fderiv ℂ (Function.uncurry X)) (t, z) := hX.fderiv_right le_rfl
  have hdXz_eq : (fun s ↦ deriv (X s) z) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℂ (Function.uncurry X) (s, z) (0, 1) := by
    filter_upwards [((continuousAt_id.prodMk continuousAt_const).tendsto).eventually
      (hV_open.mem_nhds htzV)] with s hs
    exact (((hF_V (s, z) hs).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z s).prodMk (hasDerivAt_id' z))).deriv
  have hdXt_eq : (fun w ↦ deriv (fun s ↦ X s w) t) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℂ (Function.uncurry X) (t, w) (1, 0) := by
    filter_upwards [((continuousAt_const.prodMk continuousAt_id).tendsto).eventually
      (hV_open.mem_nhds htzV)] with w hw
    exact (((hF_V (t, w) hw).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w)) rfl).deriv
  set ev01 : (ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))
  set ev10 : (ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))
  have hdf_diff : DifferentiableAt ℂ (fderiv ℂ (Function.uncurry X)) (t, z) :=
    hdf.differentiableAt one_ne_zero
  have h1' : HasDerivAt (fun s ↦ deriv (X s) z)
      (fderiv ℂ (fderiv ℂ (Function.uncurry X)) (t, z) (1, 0) (0, 1)) t :=
    ((ev01.hasFDerivAt.comp (t, z) hdf_diff.hasFDerivAt).comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)) rfl).congr_of_eventuallyEq hdXz_eq
  have h2' : HasDerivAt (fun w ↦ deriv (fun s ↦ X s w) t)
      (fderiv ℂ (fderiv ℂ (Function.uncurry X)) (t, z) (0, 1) (1, 0)) z :=
    ((ev10.hasFDerivAt.comp (t, z) hdf_diff.hasFDerivAt).comp_hasDerivAt_of_eq z
      ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z)) rfl).congr_of_eventuallyEq hdXt_eq
  exact ⟨⟨h1'.differentiableAt, h2'.differentiableAt⟩,
    by rw [h1'.deriv, h2'.deriv, hsymm.eq (1, 0) (0, 1)]⟩

/-- `C²` version of `deriv_t_mul_eq_deriv_z_add_fixedXVarOne`, discharging the mixed-partial
hypothesis automatically from `ContDiffAt ℂ 2 (Function.uncurry X) (t, z)`. -/
theorem deriv_t_mul_eq_deriv_z_add_fixedXVarOne_of_contDiffAt
    {X W : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {t z : ℂ}
    (hP : DifferentiableAt ℂ P (X t z))
    (hX : ContDiffAt ℂ 2 (Function.uncurry X) (t, z))
    (hXz_ne : deriv (X t) z ≠ 0)
    (hWt : DifferentiableAt ℂ (fun s ↦ W s z) t)
    (hWz : DifferentiableAt ℂ (W t) z) :
    deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t =
      deriv (fun w ↦ P (X t w) * W t w * deriv (fun s ↦ X s w) t) z +
        P (X t z) * fixedXVarOne X W t z * deriv (X t) z := by
  have hX_diff : DifferentiableAt ℂ (Function.uncurry X) (t, z) := hX.differentiableAt two_ne_zero
  have hXt : DifferentiableAt ℂ (fun s ↦ X s z) t :=
    (hX_diff.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)) rfl).differentiableAt
  obtain ⟨⟨hdX_t, hdX_z⟩, hmixed⟩ := mixed_deriv_eq_of_contDiffAt hX
  exact deriv_t_mul_eq_deriv_z_add_fixedXVarOne hP hXt hXz_ne hWt hWz hdX_t hdX_z hmixed

end TotalDerivative

/-! ### 3. Analytic Residue Variation Commutation -/

section ResidueVariationOne

/-- **Parametric differentiation of `TauCeti.Contour.residue` via an isolating circle.**
Suppose `F : ℂ → ℂ → ℂ` satisfies around `(t₀, z₀)` for some radius `R > 0`:
1. For `s` near `t₀`, `F s` is meromorphic on `closedBall z₀ R` with no poles outside `{z₀}`;
2. On the boundary circle `sphere z₀ R`, `(s, z) ↦ F s z` is jointly analytic at `(t₀, z)`;
3. `z ↦ deriv (fun s ↦ F s z) t₀` is meromorphic on `closedBall z₀ R` with no poles outside `{z₀}`.

Then `s ↦ TauCeti.Contour.residue (F s) z₀` has complex derivative
`TauCeti.Contour.residue (fun z ↦ deriv (fun s ↦ F s z) t₀) z₀` at `t₀`. -/
theorem hasDerivAt_residue_of_meromorphicOn_closedBall
    {F : ℂ → ℂ → ℂ} {t₀ z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF_mero : ∀ᶠ s in 𝓝 t₀, MeromorphicOn (F s) (closedBall z₀ R))
    (hF_poles : ∀ᶠ s in 𝓝 t₀, ∀ z ∈ closedBall z₀ R, z ≠ z₀ → 0 ≤ meromorphicOrderAt (F s) z)
    (hF_sphere : ∀ z ∈ sphere z₀ R, AnalyticAt ℂ (Function.uncurry F) (t₀, z))
    (hdF_mero : MeromorphicOn (fun z ↦ deriv (fun s ↦ F s z) t₀) (closedBall z₀ R))
    (hdF_poles : ∀ z ∈ closedBall z₀ R, z ≠ z₀ →
      0 ≤ meromorphicOrderAt (fun w ↦ deriv (fun s ↦ F s w) t₀) z) :
    HasDerivAt (fun s ↦ TauCeti.Contour.residue (F s) z₀)
      (TauCeti.Contour.residue (fun z ↦ deriv (fun s ↦ F s z) t₀) z₀) t₀ := by
  have hcover : ∀ z, ∃ r > 0,
      z ∈ sphere z₀ R → AnalyticOnNhd ℂ (Function.uncurry F) (ball (t₀, z) r) := by
    intro z
    by_cases hz : z ∈ sphere z₀ R
    · obtain ⟨r, hr, han⟩ := (hF_sphere z hz).exists_ball_analyticOnNhd
      exact ⟨r, hr, fun _ ↦ han⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
  choose rad hrad_pos hrad_an using hcover
  have hsp_compact : IsCompact (sphere z₀ R) := isCompact_sphere z₀ R
  obtain ⟨pts, hpts_sub, hpts_cov⟩ := hsp_compact.elim_nhds_subcover
    (fun z ↦ ball z (rad z / 2)) (fun z _ ↦ ball_mem_nhds z (half_pos (hrad_pos z)))
  have hδ_ex : ∃ δ > 0, ∀ p ∈ pts, δ < rad p / 2 := by
    rcases pts.eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨1, one_pos, by simp [h_emp]⟩
    · refine ⟨(pts.inf' h_ne fun p ↦ rad p / 2) / 2, ?_, fun p hp ↦ ?_⟩
      · have hpos : 0 < pts.inf' h_ne fun p ↦ rad p / 2 :=
          (Finset.lt_inf'_iff h_ne).mpr fun p _ ↦ half_pos (hrad_pos p)
        linarith
      · have hle : (pts.inf' h_ne fun q ↦ rad q / 2) ≤ rad p / 2 := Finset.inf'_le _ hp
        have hpos : 0 < rad p / 2 := half_pos (hrad_pos p)
        linarith
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_ex
  have han_prod : ∀ s ∈ closedBall t₀ δ, ∀ z ∈ sphere z₀ R,
      AnalyticAt ℂ (Function.uncurry F) (s, z) := by
    intro s hs z hz
    obtain ⟨p, hp_pts, hzp⟩ := mem_iUnion₂.mp (hpts_cov hz)
    refine hrad_an p (hpts_sub p hp_pts) (s, z) ?_
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_closedBall.mp hs).trans_lt
      ((hδ_lt p hp_pts).trans (half_lt_self (hrad_pos p))))
      ((mem_ball.mp hzp).trans (half_lt_self (hrad_pos p)))
  set F' : ℂ → ℂ → ℂ := fun s z ↦ deriv (fun u ↦ F u z) s
  have hF'_eq : ∀ s ∈ closedBall t₀ δ, ∀ z ∈ sphere z₀ R,
      HasDerivAt (fun u ↦ F u z) (fderiv ℂ (Function.uncurry F) (s, z) (1, 0)) s := fun s hs z hz ↦
    (han_prod s hs z hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z)) rfl
  have hF'_cont : ContinuousOn (Function.uncurry F') (closedBall t₀ δ ×ˢ sphere z₀ R) := by
    refine (ContinuousOn.congr ?_ fun q hq ↦ (hF'_eq q.1 hq.1 q.2 hq.2).deriv)
    intro q hq
    have hcd : ContDiffAt ℂ 1 (fderiv ℂ (Function.uncurry F)) q :=
      ((han_prod q.1 hq.1 q.2 hq.2).contDiffAt (n := 2)).fderiv_right le_rfl
    exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).continuous.continuousAt.comp
      hcd.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ δ).prod hsp_compact).exists_bound_of_continuousOn
    hF'_cont
  have habsR : sphere z₀ |R| = sphere z₀ R := by rw [abs_of_pos hR]
  have hF_cont_s : ∀ s ∈ closedBall t₀ δ, ContinuousOn (F s) (sphere z₀ R) := fun s hs z hz ↦
    ((han_prod s hs z hz).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hF_meas : ∀ᶠ s in 𝓝 t₀, MeasureTheory.AEStronglyMeasurable
      (fun θ : ℝ ↦ F s (circleMap z₀ R θ))
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    filter_upwards [closedBall_mem_nhds t₀ hδ_pos] with s hs
    exact ((hF_cont_s s hs).comp_continuous (continuous_circleMap z₀ R)
      fun θ ↦ circleMap_mem_sphere z₀ hR.le θ).aestronglyMeasurable
  have hF0_int : CircleIntegrable (F t₀) z₀ R :=
    (hF_cont_s t₀ (mem_closedBall_self hδ_pos.le)).circleIntegrable hR.le
  have hF'0_cont : ContinuousOn (F' t₀) (sphere z₀ R) := fun z hz ↦
    ((hF'_cont (t₀, z) ⟨mem_closedBall_self hδ_pos.le, hz⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id)
      fun w hw ↦ ⟨mem_closedBall_self hδ_pos.le, hw⟩)
  have hF'0_meas : MeasureTheory.AEStronglyMeasurable
      (fun θ : ℝ ↦ F' t₀ (circleMap z₀ R θ))
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    (hF'0_cont.comp_continuous (continuous_circleMap z₀ R)
      fun θ ↦ circleMap_mem_sphere z₀ hR.le θ).aestronglyMeasurable
  have hderiv_circ : HasDerivAt (fun s ↦ ∮ z in C(z₀, R), F s z)
      (∮ z in C(z₀, R), F' t₀ z) t₀ := by
    refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
      (s := closedBall t₀ δ) (bound := fun _ ↦ M)
      (closedBall_mem_nhds t₀ hδ_pos) hF_meas hF0_int hF'0_meas ?_
      (circleIntegrable_const M z₀ R) ?_).2
    · intro z hz s hs; rw [habsR] at hz; exact hM (s, z) ⟨hs, hz⟩
    · intro z hz s hs; rw [habsR] at hz
      exact (hF'_eq s hs z hz).congr_deriv (hF'_eq s hs z hz).deriv.symm
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hS_sub : (({z₀} : Finset ℂ) : Set ℂ) ⊆ ball z₀ R := by simp [mem_ball_self hR]
  have hres_single : ∀ {g : ℂ → ℂ}, MeromorphicOn g (closedBall z₀ R) →
      (∀ z ∈ closedBall z₀ R, z ≠ z₀ → 0 ≤ meromorphicOrderAt g z) →
      TauCeti.Contour.residue g z₀ =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, R), g z) := by
    intro g hg_mero hg_poles
    have hthm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      hR {z₀} hg_mero hS_sub fun z hz hneg ↦ by
        by_contra hne
        exact not_lt_of_ge (hg_poles z hz (Finset.notMem_singleton.mp hne)) hneg
    rw [Finset.sum_singleton] at hthm
    rw [hthm, inv_mul_cancel_left₀ h2piI_ne]
  have hres_eq : (fun s ↦ TauCeti.Contour.residue (F s) z₀) =ᶠ[𝓝 t₀]
      fun s ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, R), F s z) := by
    filter_upwards [hF_mero, hF_poles] with s hs_mero hs_poles
    exact hres_single hs_mero hs_poles
  rw [hres_single hdF_mero hdF_poles]
  exact (hderiv_circ.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr_of_eventuallyEq hres_eq

/-- **1-variable Residue Variation Commutation (`HasDerivAt` form, factored commutation).** -/
theorem hasDerivAt_residue_eq_residue_fixedXVarOne
    {X W : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {t₀ z₀ : ℂ}
    (hcomm : HasDerivAt
      (fun s ↦ TauCeti.Contour.residue (fun z ↦ P (X s z) * W s z * deriv (X s) z) z₀)
      (TauCeti.Contour.residue
        (fun z ↦ deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t₀) z₀) t₀)
    (hG_mero : MeromorphicAt (fun z ↦ P (X t₀ z) * W t₀ z * deriv (fun s ↦ X s z) t₀) z₀)
    (hvar_mero : MeromorphicAt (fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z) z₀)
    (hloc : ∀ᶠ z in 𝓝[≠] z₀,
      DifferentiableAt ℂ P (X t₀ z) ∧
      DifferentiableAt ℂ (fun s ↦ X s z) t₀ ∧
      deriv (X t₀) z ≠ 0 ∧
      DifferentiableAt ℂ (fun s ↦ W s z) t₀ ∧
      DifferentiableAt ℂ (W t₀) z ∧
      DifferentiableAt ℂ (fun s ↦ deriv (X s) z) t₀ ∧
      DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t₀) z ∧
      deriv (fun s ↦ deriv (X s) z) t₀ = deriv (fun w ↦ deriv (fun s ↦ X s w) t₀) z) :
    HasDerivAt
      (fun s ↦ TauCeti.Contour.residue (fun z ↦ P (X s z) * W s z * deriv (X s) z) z₀)
      (TauCeti.Contour.residue
        (fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z) z₀) t₀ := by
  set G : ℂ → ℂ := fun z ↦ P (X t₀ z) * W t₀ z * deriv (fun s ↦ X s z) t₀
  set V : ℂ → ℂ := fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z
  have hgerm : (fun z ↦ deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t₀) =ᶠ[𝓝[≠] z₀]
      deriv G + V := by
    filter_upwards [hloc] with z ⟨hP, hXt, hXz_ne, hWt, hWz, hdX_t, hdX_z, hmixed⟩
    exact deriv_t_mul_eq_deriv_z_add_fixedXVarOne hP hXt hXz_ne hWt hWz hdX_t hdX_z hmixed
  have hres : TauCeti.Contour.residue
      (fun z ↦ deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t₀) z₀ =
      TauCeti.Contour.residue V z₀ := by
    rw [TauCeti.Contour.residue_congr_nhdsNE hgerm,
      TauCeti.Contour.residue_add hG_mero.deriv hvar_mero,
      TauCeti.Contour.residue_deriv_eq_zero hG_mero, zero_add]
  rwa [← hres]

/-- **1-variable Residue Variation Commutation (`deriv` form, factored commutation).** -/
theorem deriv_residue_eq_residue_fixedXVarOne
    {X W : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {t₀ z₀ : ℂ}
    (hcomm : HasDerivAt
      (fun s ↦ TauCeti.Contour.residue (fun z ↦ P (X s z) * W s z * deriv (X s) z) z₀)
      (TauCeti.Contour.residue
        (fun z ↦ deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t₀) z₀) t₀)
    (hG_mero : MeromorphicAt (fun z ↦ P (X t₀ z) * W t₀ z * deriv (fun s ↦ X s z) t₀) z₀)
    (hvar_mero : MeromorphicAt (fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z) z₀)
    (hloc : ∀ᶠ z in 𝓝[≠] z₀,
      DifferentiableAt ℂ P (X t₀ z) ∧
      DifferentiableAt ℂ (fun s ↦ X s z) t₀ ∧
      deriv (X t₀) z ≠ 0 ∧
      DifferentiableAt ℂ (fun s ↦ W s z) t₀ ∧
      DifferentiableAt ℂ (W t₀) z ∧
      DifferentiableAt ℂ (fun s ↦ deriv (X s) z) t₀ ∧
      DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t₀) z ∧
      deriv (fun s ↦ deriv (X s) z) t₀ = deriv (fun w ↦ deriv (fun s ↦ X s w) t₀) z) :
    deriv (fun s ↦ TauCeti.Contour.residue (fun z ↦ P (X s z) * W s z * deriv (X s) z) z₀) t₀ =
      TauCeti.Contour.residue
        (fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z) z₀ :=
  (hasDerivAt_residue_eq_residue_fixedXVarOne hcomm hG_mero hvar_mero hloc).deriv

/-- **1-variable Analytic Residue Variation Commutation on an Isolating Disc.**
When `z₀` is isolated in `closedBall z₀ R` (`R > 0`) as the sole pole of
$F(s, z) = P(X(s, z)) \, W(s, z) \, \partial_z X(s, z)$ for `s` near `t₀` and `(s, z) ↦ F(s, z)`
is jointly analytic on `sphere z₀ R`, `d/dt` commutes past `residue` and turns $W$ into
$\delta_t^{(1)} W$. -/
theorem deriv_residue_eq_residue_fixedXVarOne_of_closedBall
    {X W : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {t₀ z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF_mero : ∀ᶠ s in 𝓝 t₀,
      MeromorphicOn (fun z ↦ P (X s z) * W s z * deriv (X s) z) (closedBall z₀ R))
    (hF_poles : ∀ᶠ s in 𝓝 t₀, ∀ z ∈ closedBall z₀ R, z ≠ z₀ →
      0 ≤ meromorphicOrderAt (fun w ↦ P (X s w) * W s w * deriv (X s) w) z)
    (hF_sphere : ∀ z ∈ sphere z₀ R,
      AnalyticAt ℂ (fun q : ℂ × ℂ ↦ P (X q.1 q.2) * W q.1 q.2 * deriv (X q.1) q.2) (t₀, z))
    (hdF_mero : MeromorphicOn
      (fun z ↦ deriv (fun s ↦ P (X s z) * W s z * deriv (X s) z) t₀) (closedBall z₀ R))
    (hdF_poles : ∀ z ∈ closedBall z₀ R, z ≠ z₀ →
      0 ≤ meromorphicOrderAt (fun w ↦ deriv (fun s ↦ P (X s w) * W s w * deriv (X s) w) t₀) z)
    (hG_mero : MeromorphicAt (fun z ↦ P (X t₀ z) * W t₀ z * deriv (fun s ↦ X s z) t₀) z₀)
    (hvar_mero : MeromorphicAt (fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z) z₀)
    (hloc : ∀ᶠ z in 𝓝[≠] z₀,
      DifferentiableAt ℂ P (X t₀ z) ∧
      DifferentiableAt ℂ (fun s ↦ X s z) t₀ ∧
      deriv (X t₀) z ≠ 0 ∧
      DifferentiableAt ℂ (fun s ↦ W s z) t₀ ∧
      DifferentiableAt ℂ (W t₀) z ∧
      DifferentiableAt ℂ (fun s ↦ deriv (X s) z) t₀ ∧
      DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t₀) z ∧
      deriv (fun s ↦ deriv (X s) z) t₀ = deriv (fun w ↦ deriv (fun s ↦ X s w) t₀) z) :
    deriv (fun s ↦ TauCeti.Contour.residue (fun z ↦ P (X s z) * W s z * deriv (X s) z) z₀) t₀ =
      TauCeti.Contour.residue
        (fun z ↦ P (X t₀ z) * fixedXVarOne X W t₀ z * deriv (X t₀) z) z₀ :=
  deriv_residue_eq_residue_fixedXVarOne
    (hasDerivAt_residue_of_meromorphicOn_closedBall
      (F := fun s z ↦ P (X s z) * W s z * deriv (X s) z) hR hF_mero hF_poles hF_sphere
      hdF_mero hdF_poles)
    hG_mero hvar_mero hloc

end ResidueVariationOne

/-! ### 4. Nontrivial Concrete Witness -/

section ConcreteWitness

/-- Concrete 1-parameter rational coordinate family $X(t, z) = (1 + t z) / z = z^{-1} + t$,
modeling a genus-zero puncture at `z = 0` where $X(t, 0) = \infty$. -/
private def witnessX (t z : ℂ) : ℂ :=
  (1 + t * z) / z

private theorem witnessX_def (t z : ℂ) : witnessX t z = (1 + t * z) / z :=
  rfl

/-- Concrete 1-parameter coefficient family $W(t, z) = z^2$ (for which $\partial_t W = 0$ yet
$\delta_t^{(1)} W(t, z) = 2 z^3 \neq 0$). -/
private def witnessW (_t z : ℂ) : ℂ :=
  z ^ 2

private theorem witnessW_def (t z : ℂ) : witnessW t z = z ^ 2 :=
  rfl

/-- Away from `z = 0`, `deriv (witnessX t) z = -(1 / z ^ 2)`. -/
private theorem deriv_witnessX_z {t z : ℂ} (hz : z ≠ 0) :
    deriv (witnessX t) z = -(1 / z ^ 2) := by
  have heq : witnessX t =ᶠ[𝓝 z] fun w ↦ w⁻¹ + t := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [witnessX_def]; field_simp [hw]
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun w : ℂ ↦ w⁻¹ + t) (-(z ^ 2)⁻¹) z :=
    (hasDerivAt_inv hz).add_const t
  rw [hd.deriv, one_div]

/-- Away from `z = 0`, `deriv (fun s ↦ witnessX s z) t = 1`. -/
private theorem deriv_witnessX_t {t z : ℂ} (hz : z ≠ 0) :
    deriv (fun s ↦ witnessX s z) t = 1 := by
  have heq : (fun s ↦ witnessX s z) = fun s ↦ s + z⁻¹ := by
    ext s; rw [witnessX_def]; field_simp [hz]; ring
  rw [heq]
  exact ((hasDerivAt_id' t).add_const z⁻¹).deriv

/-- Explicit evaluation of $\delta_t^{(1)} W(t, z) = 2 z^3$ for `z ≠ 0`. -/
private theorem fixedXVarOne_witness {t z : ℂ} (hz : z ≠ 0) :
    fixedXVarOne witnessX witnessW t z = 2 * z ^ 3 := by
  have hdW_t : deriv (fun s ↦ witnessW s z) t = 0 := by simp [witnessW_def]
  have hdW_z : deriv (witnessW t) z = 2 * z := by
    have hd : HasDerivAt (witnessW t) ((2 : ℕ) * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
    rw [hd.deriv]; norm_num
  rw [fixedXVarOne_def, hdW_t, deriv_witnessX_t hz, deriv_witnessX_z hz, hdW_z]
  field_simp [hz]; ring

/-- Explicit evaluation of the variational 1-form coefficient $\delta_t^{(1)} \omega(t, z) = -2 z$
for `z ≠ 0`. -/
private theorem fixedXVarOneForm_witness {t z : ℂ} (hz : z ≠ 0) :
    fixedXVarOneForm witnessX witnessW t z = -2 * z := by
  rw [fixedXVarOneForm_def, fixedXVarOne_witness hz, deriv_witnessX_z hz]
  field_simp [hz]

/-- Explicit residue of $X(t, z)^3 \, W(t, z) \, \partial_z X(t, z)$ at `z = 0` for
$P = \mathrm{Polynomial.X}^3$:
$\mathrm{Res}_{z=0} (X(t, z)^3 \, W(t, z) \, \partial_z X(t, z)) = -3 t^2$. -/
private theorem residue_witness_eq (t : ℂ) :
    TauCeti.Contour.residue
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX t z) *
        witnessW t z * deriv (witnessX t) z) 0 = -3 * t ^ 2 := by
  have hgerm :
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX t z) *
        witnessW t z * deriv (witnessX t) z) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun _ ↦ -t ^ 3) +
        ((fun z ↦ (-1 : ℂ) / (z - 0) ^ (2 + 1)) +
          ((fun z ↦ (-3 * t) / (z - 0) ^ (1 + 1)) +
            (fun z ↦ (-3 * t ^ 2) * (z - 0)⁻¹))) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ 0 := hz
    rw [Polynomial.eval_pow, Polynomial.eval_X, witnessX_def, witnessW_def, deriv_witnessX_z hzne]
    simp only [Pi.add_apply, sub_zero]
    field_simp [hzne]; ring
  have han : AnalyticAt ℂ (fun _ : ℂ ↦ -t ^ 3) 0 := analyticAt_const
  have hp3 : MeromorphicAt (fun z : ℂ ↦ (-1 : ℂ) / (z - 0) ^ (2 + 1)) 0 :=
    analyticAt_const.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).meromorphicAt.pow 3)
  have hp2 : MeromorphicAt (fun z : ℂ ↦ (-3 * t) / (z - 0) ^ (1 + 1)) 0 :=
    analyticAt_const.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).meromorphicAt.pow 2)
  have hp1 : MeromorphicAt (fun z : ℂ ↦ (-3 * t ^ 2) * (z - 0)⁻¹) 0 :=
    analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv 0)
  rw [TauCeti.Contour.residue_congr_nhdsNE hgerm,
    TauCeti.Contour.residue_add han.meromorphicAt (hp3.add (hp2.add hp1)),
    TauCeti.Contour.residue_eq_zero_of_analyticAt han, zero_add,
    TauCeti.Contour.residue_add hp3 (hp2.add hp1),
    TauCeti.Contour.residue_const_div_sub_pow,
    TauCeti.Contour.residue_add hp2 hp1,
    TauCeti.Contour.residue_const_div_sub_pow,
    TauCeti.Contour.residue_const_mul_sub_inv]
  simp

/-- Explicit residue of the variational 1-form $X(t, z)^3 \, \delta_t^{(1)} \omega(t, z)$ at
`z = 0` for $P = \mathrm{Polynomial.X}^3$:
$\mathrm{Res}_{z=0} (X(t, z)^3 \, \delta_t^{(1)} \omega(t, z)) = -6 t$. -/
private theorem residue_fixedXVarOneForm_witness_eq (t : ℂ) :
    TauCeti.Contour.residue
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX t z) *
        fixedXVarOne witnessX witnessW t z * deriv (witnessX t) z) 0 = -6 * t := by
  have hgerm :
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX t z) *
        fixedXVarOne witnessX witnessW t z * deriv (witnessX t) z) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z ↦ -6 * t ^ 2 - 2 * t ^ 3 * z) +
        ((fun z ↦ (-2 : ℂ) / (z - 0) ^ (1 + 1)) + (fun z ↦ (-6 * t) * (z - 0)⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ 0 := hz
    rw [Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← fixedXVarOneForm_def,
      fixedXVarOneForm_witness hzne, witnessX_def]
    simp only [Pi.add_apply, sub_zero]
    field_simp [hzne]; ring
  have han : AnalyticAt ℂ (fun z : ℂ ↦ -6 * t ^ 2 - 2 * t ^ 3 * z) 0 :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hp2 : MeromorphicAt (fun z : ℂ ↦ (-2 : ℂ) / (z - 0) ^ (1 + 1)) 0 :=
    analyticAt_const.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).meromorphicAt.pow 2)
  have hp1 : MeromorphicAt (fun z : ℂ ↦ (-6 * t) * (z - 0)⁻¹) 0 :=
    analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv 0)
  rw [TauCeti.Contour.residue_congr_nhdsNE hgerm,
    TauCeti.Contour.residue_add han.meromorphicAt (hp2.add hp1),
    TauCeti.Contour.residue_eq_zero_of_analyticAt han, zero_add,
    TauCeti.Contour.residue_add hp2 hp1,
    TauCeti.Contour.residue_const_div_sub_pow,
    TauCeti.Contour.residue_const_mul_sub_inv]
  simp

/-- **Concrete witness verification of Residue Variation Commutation**: for
$X(t, z) = (1 + t z)/z$, $W(t, z) = z^2$, and $P(x) = x^3$, both
$\frac{d}{dt} \mathrm{Res}_{z=0} (X^3 W \, dX)$ and
$\mathrm{Res}_{z=0} (X^3 \, \delta_t^{(1)} \omega)$ evaluate explicitly to `-6 * t`. -/
private theorem deriv_residue_witness_eq (t : ℂ) :
    deriv (fun s ↦ TauCeti.Contour.residue
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX s z) *
        witnessW s z * deriv (witnessX s) z) 0) t =
    TauCeti.Contour.residue
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX t z) *
        fixedXVarOne witnessX witnessW t z * deriv (witnessX t) z) 0 := by
  have hfn : (fun s ↦ TauCeti.Contour.residue
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX s z) *
        witnessW s z * deriv (witnessX s) z) 0) = fun s ↦ -3 * s ^ 2 := by
    ext s; exact residue_witness_eq s
  rw [hfn, residue_fixedXVarOneForm_witness_eq]
  have hd : HasDerivAt (fun s : ℂ ↦ -3 * s ^ 2) (-3 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul (-3)
  rw [hd.deriv]; ring

/-- Non-vanishing of the concrete residue variation witness at every `t ≠ 0` (e.g. `t = 1` gives
`-6 ≠ 0`), confirming non-vacuity of the residue variation identity even when $\partial_t W = 0$. -/
private theorem residue_fixedXVarOneForm_witness_ne_zero {t : ℂ} (ht : t ≠ 0) :
    TauCeti.Contour.residue
      (fun z ↦ (Polynomial.X ^ 3 : Polynomial ℂ).eval (witnessX t z) *
        fixedXVarOne witnessX witnessW t z * deriv (witnessX t) z) 0 ≠ 0 := by
  rw [residue_fixedXVarOneForm_witness_eq]
  exact mul_ne_zero (by norm_num) ht

end ConcreteWitness

end PaperLib.Complex.SpectralCurve
