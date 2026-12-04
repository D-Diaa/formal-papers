module

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact

import PaperLib.Dynamics.DifferenceEquation.GraphTransformCircle
import PaperLib.Dynamics.DifferenceEquation.PolarNormalForm
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Supercritical Neimark–Sacker Bifurcation for Planar Discrete-Time Systems

This module formalizes the normal-form first Lyapunov coefficient and the supercritical
Neimark–Sacker (torus) bifurcation theorem for one-parameter families of planar discrete-time
dynamical systems $p_{n+1} = F(\mu, p_n)$ at a non-hyperbolic fixed point with simple complex
conjugate multipliers $\mu_0 = \alpha_0 + i \beta_0$ on the unit circle ($|\mu_0| = 1$,
$\beta_0 > 0$) satisfying the $1$–$4$ non-resonance condition $\mu_0^m \ne 1$ ($1 \le m \le 4$),
positive radial crossing speed $d'(0) > 0$, and negative first Lyapunov coefficient $a_1(0) < 0$.

## Main declarations

- `Dynamics.neimarkSackerG20`, `Dynamics.neimarkSackerG11`, `Dynamics.neimarkSackerG02`,
  `Dynamics.neimarkSackerG21`, `Dynamics.neimarkSackerFirstLyapunovCoeff`: coordinate-free
  second- and third-order normal-form coefficients and the first Lyapunov coefficient $a_1(0)$
  expressed via `iteratedFDeriv ℝ 2` and `iteratedFDeriv ℝ 3` at $(0, 0)$, with unfolding lemmas
  `neimarkSackerG20_def`, `neimarkSackerG11_def`, `neimarkSackerG02_def`,
  `neimarkSackerG21_def`, `neimarkSackerFirstLyapunovCoeff_def`, and
  `neimarkSackerFirstLyapunovCoeff_eq_of_partials`.
- `Dynamics.neimarkSacker_supercritical_circle`: unconditional theorem (proved under standard Lean
  axioms via `Dynamics.ns_supercritical_polar_reduction` and
  `Dynamics.ns_supercritical_circle_of_normalForm`) establishing the bifurcation of a
  forward-invariant, locally attracting closed curve $\Gamma_\mu \simeq S^1$ around $(0, 0)$ for
  $\mu \in (0, \mu_1)$ whenever $d'(0) > 0$ and $a_1(0) < 0$.
- `Dynamics.neimarkSacker_supercritical_circle_conj`: coordinate-changed corollary for
  parameter-dependent families $G(\gamma, p)$ along an equilibrium branch $E(\gamma)$ conjugated by
  a continuous linear equivalence $M : (\mathbb{R} \times \mathbb{R}) \simeqL[\mathbb{R}]
  (\mathbb{R} \times \mathbb{R})$.
- `Dynamics.exists_invariant_circle_radial_neimarkSacker`,
  `Dynamics.not_invariant_circle_of_zero_transversality`,
  `Dynamics.not_bounded_invariant_set_of_linear_rotation`: theorems under standard Lean axioms
  proving invariant-circle formation and attraction for the radial model normal form, together with
  sharpness counterexamples showing that both transversality ($d'(0) > 0$) and cubic nonlinearity
  ($a_1(0) < 0$) are indispensable.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Dynamics

/-! ### 1. Normal-Form Quadratic and Cubic Coefficients and First Lyapunov Coefficient -/

section FirstLyapunovCoeff

/-- Complex quadratic normal-form coefficient $g_{20}$ of a planar map $f : \mathbb{R}^2 \to
\mathbb{R}^2$ at $(0, 0)$ in complex coordinates $z = X + i Y$:
$$g_{20} = \frac{1}{8}\bigl((F_{XX} - F_{YY} + 2 G_{XY}) + i(G_{XX} - G_{YY} - 2 F_{XY})\bigr).$$
-/
noncomputable def neimarkSackerG20 (f : ℝ × ℝ → ℝ × ℝ) : ℂ :=
  let d2 := iteratedFDeriv ℝ 2 f (0, 0)
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let fXX : ℝ := (d2 ![e1, e1]).1
  let fXY : ℝ := (d2 ![e1, e2]).1
  let fYY : ℝ := (d2 ![e2, e2]).1
  let gXX : ℝ := (d2 ![e1, e1]).2
  let gXY : ℝ := (d2 ![e1, e2]).2
  let gYY : ℝ := (d2 ![e2, e2]).2
  (((fXX - fYY + 2 * gXY) / 8 : ℝ) : ℂ) +
    Complex.I * (((gXX - gYY - 2 * fXY) / 8 : ℝ) : ℂ)

/-- Unfolding lemma for `Dynamics.neimarkSackerG20`. -/
theorem neimarkSackerG20_def (f : ℝ × ℝ → ℝ × ℝ) :
    neimarkSackerG20 f =
      let d2 := iteratedFDeriv ℝ 2 f (0, 0)
      let fXX : ℝ := (d2 ![(1, 0), (1, 0)]).1
      let fXY : ℝ := (d2 ![(1, 0), (0, 1)]).1
      let fYY : ℝ := (d2 ![(0, 1), (0, 1)]).1
      let gXX : ℝ := (d2 ![(1, 0), (1, 0)]).2
      let gXY : ℝ := (d2 ![(1, 0), (0, 1)]).2
      let gYY : ℝ := (d2 ![(0, 1), (0, 1)]).2
      (((fXX - fYY + 2 * gXY) / 8 : ℝ) : ℂ) +
        Complex.I * (((gXX - gYY - 2 * fXY) / 8 : ℝ) : ℂ) :=
  rfl

/-- Complex quadratic normal-form coefficient $g_{11}$ of a planar map $f : \mathbb{R}^2 \to
\mathbb{R}^2$ at $(0, 0)$ in complex coordinates $z = X + i Y$:
$$g_{11} = \frac{1}{4}\bigl((F_{XX} + F_{YY}) + i(G_{XX} + G_{YY})\bigr).$$ -/
noncomputable def neimarkSackerG11 (f : ℝ × ℝ → ℝ × ℝ) : ℂ :=
  let d2 := iteratedFDeriv ℝ 2 f (0, 0)
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let fXX : ℝ := (d2 ![e1, e1]).1
  let fYY : ℝ := (d2 ![e2, e2]).1
  let gXX : ℝ := (d2 ![e1, e1]).2
  let gYY : ℝ := (d2 ![e2, e2]).2
  (((fXX + fYY) / 4 : ℝ) : ℂ) + Complex.I * (((gXX + gYY) / 4 : ℝ) : ℂ)

/-- Unfolding lemma for `Dynamics.neimarkSackerG11`. -/
theorem neimarkSackerG11_def (f : ℝ × ℝ → ℝ × ℝ) :
    neimarkSackerG11 f =
      let d2 := iteratedFDeriv ℝ 2 f (0, 0)
      let fXX : ℝ := (d2 ![(1, 0), (1, 0)]).1
      let fYY : ℝ := (d2 ![(0, 1), (0, 1)]).1
      let gXX : ℝ := (d2 ![(1, 0), (1, 0)]).2
      let gYY : ℝ := (d2 ![(0, 1), (0, 1)]).2
      (((fXX + fYY) / 4 : ℝ) : ℂ) + Complex.I * (((gXX + gYY) / 4 : ℝ) : ℂ) :=
  rfl

/-- Complex quadratic normal-form coefficient $g_{02}$ of a planar map $f : \mathbb{R}^2 \to
\mathbb{R}^2$ at $(0, 0)$ in complex coordinates $z = X + i Y$:
$$g_{02} = \frac{1}{8}\bigl((F_{XX} - F_{YY} - 2 G_{XY}) + i(G_{XX} - G_{YY} + 2 F_{XY})\bigr).$$
-/
noncomputable def neimarkSackerG02 (f : ℝ × ℝ → ℝ × ℝ) : ℂ :=
  let d2 := iteratedFDeriv ℝ 2 f (0, 0)
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let fXX : ℝ := (d2 ![e1, e1]).1
  let fXY : ℝ := (d2 ![e1, e2]).1
  let fYY : ℝ := (d2 ![e2, e2]).1
  let gXX : ℝ := (d2 ![e1, e1]).2
  let gXY : ℝ := (d2 ![e1, e2]).2
  let gYY : ℝ := (d2 ![e2, e2]).2
  (((fXX - fYY - 2 * gXY) / 8 : ℝ) : ℂ) +
    Complex.I * (((gXX - gYY + 2 * fXY) / 8 : ℝ) : ℂ)

/-- Unfolding lemma for `Dynamics.neimarkSackerG02`. -/
theorem neimarkSackerG02_def (f : ℝ × ℝ → ℝ × ℝ) :
    neimarkSackerG02 f =
      let d2 := iteratedFDeriv ℝ 2 f (0, 0)
      let fXX : ℝ := (d2 ![(1, 0), (1, 0)]).1
      let fXY : ℝ := (d2 ![(1, 0), (0, 1)]).1
      let fYY : ℝ := (d2 ![(0, 1), (0, 1)]).1
      let gXX : ℝ := (d2 ![(1, 0), (1, 0)]).2
      let gXY : ℝ := (d2 ![(1, 0), (0, 1)]).2
      let gYY : ℝ := (d2 ![(0, 1), (0, 1)]).2
      (((fXX - fYY - 2 * gXY) / 8 : ℝ) : ℂ) +
        Complex.I * (((gXX - gYY + 2 * fXY) / 8 : ℝ) : ℂ) :=
  rfl

/-- Complex cubic normal-form coefficient $g_{21}$ of a planar map $f : \mathbb{R}^2 \to
\mathbb{R}^2$ at $(0, 0)$ in complex coordinates $z = X + i Y$:
$$g_{21} = \frac{1}{16}\bigl((F_{XXX} + F_{XYY} + G_{XXY} + G_{YYY}) +
  i(G_{XXX} + G_{XYY} - F_{XXY} - F_{YYY})\bigr).$$ -/
noncomputable def neimarkSackerG21 (f : ℝ × ℝ → ℝ × ℝ) : ℂ :=
  let d3 := iteratedFDeriv ℝ 3 f (0, 0)
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let fXXX : ℝ := (d3 ![e1, e1, e1]).1
  let fXXY : ℝ := (d3 ![e1, e1, e2]).1
  let fXYY : ℝ := (d3 ![e1, e2, e2]).1
  let fYYY : ℝ := (d3 ![e2, e2, e2]).1
  let gXXX : ℝ := (d3 ![e1, e1, e1]).2
  let gXXY : ℝ := (d3 ![e1, e1, e2]).2
  let gXYY : ℝ := (d3 ![e1, e2, e2]).2
  let gYYY : ℝ := (d3 ![e2, e2, e2]).2
  (((fXXX + fXYY + gXXY + gYYY) / 16 : ℝ) : ℂ) +
    Complex.I * (((gXXX + gXYY - fXXY - fYYY) / 16 : ℝ) : ℂ)

/-- Unfolding lemma for `Dynamics.neimarkSackerG21`. -/
theorem neimarkSackerG21_def (f : ℝ × ℝ → ℝ × ℝ) :
    neimarkSackerG21 f =
      let d3 := iteratedFDeriv ℝ 3 f (0, 0)
      let fXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).1
      let fXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).1
      let fXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).1
      let fYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).1
      let gXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).2
      let gXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).2
      let gXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).2
      let gYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).2
      (((fXXX + fXYY + gXXY + gYYY) / 16 : ℝ) : ℂ) +
        Complex.I * (((gXXX + gXYY - fXXY - fYYY) / 16 : ℝ) : ℂ) :=
  rfl

/-- First Lyapunov coefficient $a_1(0)$ of a planar map $f : \mathbb{R}^2 \to \mathbb{R}^2$ at
$(0, 0)$ whose linear part is the rotation $\begin{pmatrix} \alpha_0 & -\beta_0 \\ \beta_0 &
\alpha_0 \end{pmatrix}$ with critical eigenvalue $\mu_0 = \alpha_0 + i \beta_0$ on $z = X + i Y$:
$$a_1(0) = -\mathrm{Re}\!\left(\frac{(1 - 2\mu_0)\bar{\mu}_0^2}{1 - \mu_0} g_{11} g_{20}\right)
  - \frac{1}{2}\|g_{11}\|^2 - \|g_{02}\|^2 + \mathrm{Re}(\bar{\mu}_0 g_{21}).$$ -/
noncomputable def neimarkSackerFirstLyapunovCoeff
    (α₀ β₀ : ℝ) (f : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  let μ₀ : ℂ := ⟨α₀, β₀⟩
  let μ₀Conj : ℂ := ⟨α₀, -β₀⟩
  let g20 : ℂ := neimarkSackerG20 f
  let g11 : ℂ := neimarkSackerG11 f
  let g02 : ℂ := neimarkSackerG02 f
  let g21 : ℂ := neimarkSackerG21 f
  (0 - (((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20).re) -
    (1 / 2 : ℝ) * Complex.normSq g11 - Complex.normSq g02 + (μ₀Conj * g21).re)

/-- Unfolding lemma for `Dynamics.neimarkSackerFirstLyapunovCoeff`. -/
theorem neimarkSackerFirstLyapunovCoeff_def (α₀ β₀ : ℝ) (f : ℝ × ℝ → ℝ × ℝ) :
    neimarkSackerFirstLyapunovCoeff α₀ β₀ f =
      let μ₀ : ℂ := ⟨α₀, β₀⟩
      let μ₀Conj : ℂ := ⟨α₀, -β₀⟩
      (0 - (((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) *
          neimarkSackerG11 f * neimarkSackerG20 f).re) -
        (1 / 2 : ℝ) * Complex.normSq (neimarkSackerG11 f) -
        Complex.normSq (neimarkSackerG02 f) +
        (μ₀Conj * neimarkSackerG21 f).re) := by
  unfold neimarkSackerFirstLyapunovCoeff
  dsimp only

private lemma iteratedFDeriv_zero_fun_apply (k : ℕ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ k (0 : ℝ × ℝ → ℝ × ℝ) x = 0 := by
  induction k generalizing x with
  | zero =>
    refine ContinuousMultilinearMap.ext fun m => ?_
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hfun : iteratedFDeriv ℝ k (0 : ℝ × ℝ → ℝ × ℝ) = 0 := funext ih
    refine ContinuousMultilinearMap.ext fun m => ?_
    rw [iteratedFDeriv_succ_apply_left, hfun, fderiv_zero]
    simp

@[simp, grind =]
theorem neimarkSackerG20_zero : neimarkSackerG20 0 = 0 := by
  simp [neimarkSackerG20_def, iteratedFDeriv_zero_fun_apply]

@[simp, grind =]
theorem neimarkSackerG11_zero : neimarkSackerG11 0 = 0 := by
  simp [neimarkSackerG11_def, iteratedFDeriv_zero_fun_apply]

@[simp, grind =]
theorem neimarkSackerG02_zero : neimarkSackerG02 0 = 0 := by
  simp [neimarkSackerG02_def, iteratedFDeriv_zero_fun_apply]

@[simp, grind =]
theorem neimarkSackerG21_zero : neimarkSackerG21 0 = 0 := by
  simp [neimarkSackerG21_def, iteratedFDeriv_zero_fun_apply]

@[simp, grind =]
theorem neimarkSackerFirstLyapunovCoeff_zero (α₀ β₀ : ℝ) :
    neimarkSackerFirstLyapunovCoeff α₀ β₀ 0 = 0 := by
  simp [neimarkSackerFirstLyapunovCoeff_def]

/-- Explicit evaluation of `Dynamics.neimarkSackerFirstLyapunovCoeff` from the second- and
third-order directional derivatives of $f$ along the standard basis vectors $(1, 0)$ and $(0, 1)$
at $(0, 0)$. -/
theorem neimarkSackerFirstLyapunovCoeff_eq_of_partials
    (α₀ β₀ : ℝ) {f : ℝ × ℝ → ℝ × ℝ}
    {fXX fXY fYY gXX gXY gYY fXXX fXXY fXYY fYYY gXXX gXXY gXYY gYYY : ℝ}
    (hfXX : (iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (1, 0)]).1 = fXX)
    (hfXY : (iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (0, 1)]).1 = fXY)
    (hfYY : (iteratedFDeriv ℝ 2 f (0, 0) ![(0, 1), (0, 1)]).1 = fYY)
    (hgXX : (iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (1, 0)]).2 = gXX)
    (hgXY : (iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (0, 1)]).2 = gXY)
    (hgYY : (iteratedFDeriv ℝ 2 f (0, 0) ![(0, 1), (0, 1)]).2 = gYY)
    (hfXXX : (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (1, 0)]).1 = fXXX)
    (hfXXY : (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (0, 1)]).1 = fXXY)
    (hfXYY : (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (0, 1), (0, 1)]).1 = fXYY)
    (hfYYY : (iteratedFDeriv ℝ 3 f (0, 0) ![(0, 1), (0, 1), (0, 1)]).1 = fYYY)
    (hgXXX : (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (1, 0)]).2 = gXXX)
    (hgXXY : (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (0, 1)]).2 = gXXY)
    (hgXYY : (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (0, 1), (0, 1)]).2 = gXYY)
    (hgYYY : (iteratedFDeriv ℝ 3 f (0, 0) ![(0, 1), (0, 1), (0, 1)]).2 = gYYY) :
    neimarkSackerFirstLyapunovCoeff α₀ β₀ f =
      let μ₀ : ℂ := ⟨α₀, β₀⟩
      let μ₀Conj : ℂ := ⟨α₀, -β₀⟩
      let g20 : ℂ := (((fXX - fYY + 2 * gXY) / 8 : ℝ) : ℂ) +
        Complex.I * (((gXX - gYY - 2 * fXY) / 8 : ℝ) : ℂ)
      let g11 : ℂ := (((fXX + fYY) / 4 : ℝ) : ℂ) +
        Complex.I * (((gXX + gYY) / 4 : ℝ) : ℂ)
      let g02 : ℂ := (((fXX - fYY - 2 * gXY) / 8 : ℝ) : ℂ) +
        Complex.I * (((gXX - gYY + 2 * fXY) / 8 : ℝ) : ℂ)
      let g21 : ℂ := (((fXXX + fXYY + gXXY + gYYY) / 16 : ℝ) : ℂ) +
        Complex.I * (((gXXX + gXYY - fXXY - fYYY) / 16 : ℝ) : ℂ)
      (0 - (((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20).re) -
        (1 / 2 : ℝ) * Complex.normSq g11 - Complex.normSq g02 + (μ₀Conj * g21).re) := by
  rw [neimarkSackerFirstLyapunovCoeff_def, neimarkSackerG20_def, neimarkSackerG11_def,
    neimarkSackerG02_def, neimarkSackerG21_def]
  dsimp only
  rw [hfXX, hfXY, hfYY, hgXX, hgXY, hgYY, hfXXX, hfXXY, hfXYY, hfYYY, hgXXX, hgXXY, hgXYY, hgYYY]

end FirstLyapunovCoeff

/-! ### 2. Supercritical Neimark–Sacker Bifurcation Theorem and Conjugacy Corollary -/

section NeimarkSackerTheorem

/-- **Supercritical Neimark–Sacker Bifurcation Theorem** (Yu. I. Neimark, *On some cases of
periodic motions depending on parameters*, Dokl. Akad. Nauk SSSR **129** (1959), 736–739;
R. J. Sacker, *On invariant surfaces and bifurcation of periodic solutions of ordinary
differential equations*, Comm. Pure Appl. Math. **18** (1965), 717–732; Yu. A. Kuznetsov,
*Elements of Applied Bifurcation Theory*, 2nd ed., Springer, 1998, Theorem 4.5, pp. 122–126;
C. Robinson, *Dynamical Systems*, 2nd ed., CRC Press, 1999, Theorem VII.7.10, p. 308;
S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems and Chaos*, 2nd ed., Springer,
2003, Theorem 21.1.3, p. 512):

Let $F : \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}^2$ be a $C^5$ one-parameter family of
planar maps on $(-r_\mu, r_\mu) \times B((0, 0), r_x)$ fixing $(0, 0)$ for all $\mu$ such that:
1. the Jacobian determinant $\det D_2 F(\mu, (0, 0)) = d(\mu)^2$ is the square of a $C^2$
   modulus function $d$ with $d(0) = 1$ and positive radial crossing speed $d'(0) > 0$;
2. at $\mu = 0$, $D_2 F(0, (0, 0)) = \begin{pmatrix} \alpha_0 & -\beta_0 \\ \beta_0 &
   \alpha_0 \end{pmatrix}$ with $\alpha_0^2 + \beta_0^2 = 1$, $\beta_0 > 0$, and the critical
   eigenvalue $\mu_0 = \alpha_0 + i \beta_0$ satisfies the $1$–$4$ non-resonance condition
   $\mu_0^m \ne 1$ for $1 \le m \le 4$;
3. the first Lyapunov coefficient satisfies $a_1(0) < 0$ (supercriticality).

Then there exist $\mu_1 \in (0, r_\mu)$ and $r_0 \in (0, r_x)$ such that for every
$\mu \in (0, \mu_1)$, the map $F(\mu, \cdot)$ admits a closed invariant curve $\Gamma \subseteq
B((0, 0), r_0) \setminus \{(0, 0)\}$ homeomorphic to the unit circle $S^1$ that is forward
invariant under $F(\mu, \cdot)$ and locally attracting in $B((0, 0), r_0) \setminus \{(0, 0)\}$.
-/
theorem neimarkSacker_supercritical_circle
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℝ → ℝ} {α₀ β₀ r_μ r_x : ℝ}
    (hr_μ : 0 < r_μ) (hr_x : 0 < r_x)
    (hF_smooth : ContDiffOn ℝ 5 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    (hF_fix : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, F μ (0, 0) = (0, 0))
    (hd_smooth : ContDiffOn ℝ 2 d (Metric.ball (0 : ℝ) r_μ))
    (hd_zero : d 0 = 1)
    (hd_trans : 0 < deriv d 0)
    (hdet : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ,
      (fderiv ℝ (F μ) (0, 0) (1, 0)).1 * (fderiv ℝ (F μ) (0, 0) (0, 1)).2 -
        (fderiv ℝ (F μ) (0, 0) (0, 1)).1 * (fderiv ℝ (F μ) (0, 0) (1, 0)).2 =
          (d μ) ^ 2)
    (hβ₀ : 0 < β₀)
    (hunit : α₀ ^ 2 + β₀ ^ 2 = 1)
    (hrot : ∀ v : ℝ × ℝ,
      fderiv ℝ (F 0) (0, 0) v = (α₀ * v.1 - β₀ * v.2, β₀ * v.1 + α₀ * v.2))
    (hnonres : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (⟨α₀, β₀⟩ : ℂ) ^ m ≠ 1)
    (hlyap : neimarkSackerFirstLyapunovCoeff α₀ β₀ (F 0) < 0) :
    ∃ μ₁ ∈ Set.Ioo (0 : ℝ) r_μ, ∃ r₀ ∈ Set.Ioo (0 : ℝ) r_x,
      ∀ μ ∈ Set.Ioo (0 : ℝ) μ₁,
        ∃ Γ : Set (ℝ × ℝ),
          Γ ⊆ Metric.ball ((0, 0) : ℝ × ℝ) r₀ \ {(0, 0)} ∧
          Nonempty (Γ ≃ₜ Metric.sphere (0 : ℂ) 1) ∧
          Set.MapsTo (F μ) Γ Γ ∧
          ∃ δ > 0, ∀ p ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀ \ {(0, 0)},
            Metric.infDist p Γ < δ →
              Filter.Tendsto (fun n : ℕ ↦ Metric.infDist ((F μ)^[n] p) Γ)
                Filter.atTop (nhds 0) := by
  obtain ⟨r_p, hr_p, r₀, hr₀, R₀, hR₀, M, hM, α_min, hα_min, α_max, hα_le, D₁, hD₁,
    c_lo, hc_lo, c_hi, hc_hi, C_ε, hC_ε, d₁, lam, T, E, χ, χ_inv, hred⟩ :=
    ns_supercritical_polar_reduction hr_μ hr_x hF_smooth hF_fix hd_smooth hd_zero hd_trans
      hdet hβ₀ hunit hrot hnonres
      (by
        simpa only [neimarkSackerFirstLyapunovCoeff, neimarkSackerG20, neimarkSackerG11,
          neimarkSackerG02, neimarkSackerG21] using hlyap)
  obtain ⟨ε₀, hε₀, c_in, hc_in, c_out, hc_out, _, hc_out_le, hcircle⟩ :=
    ns_supercritical_circle_of_normalForm hR₀ hM hα_min hα_le hD₁
  let μ₁ : ℝ := min r_p (ε₀ / (C_ε + 1))
  have hμ₁_pos : 0 < μ₁ := lt_min hr_p.1 (div_pos hε₀ (by positivity))
  have hμ₁_lt : μ₁ < r_μ := lt_of_le_of_lt (min_le_left _ _) hr_p.2
  refine ⟨μ₁, ⟨hμ₁_pos, hμ₁_lt⟩, r₀, hr₀, fun μ hμ ↦ ?_⟩
  have hμ_rp : μ ∈ Set.Ioo (0 : ℝ) r_p := ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩
  have hμ_bound : μ < ε₀ / (C_ε + 1) := lt_of_lt_of_le hμ.2 (min_le_right _ _)
  obtain ⟨hε_pos, hε_le, hre_lo, hre_hi, hnorm_d₁, hT_eq, hE_bd, hE_lip,
    hχ_inv_cont, _, hχ_inv_0, hχ_inv_ball, hχ_inv_χ, hχ_bilip, hχ_inv_bilip⟩ :=
    hred μ hμ_rp
  set ε : ℝ := ‖lam μ‖ - 1
  have hε_lt : ε < ε₀ := by
    have h1 : C_ε * μ < (C_ε + 1) * (ε₀ / (C_ε + 1)) := by
      have hlt1 : C_ε * μ < (C_ε + 1) * μ := by nlinarith [hμ.1]
      have hlt2 : (C_ε + 1) * μ < (C_ε + 1) * (ε₀ / (C_ε + 1)) :=
        mul_lt_mul_of_pos_left hμ_bound (by positivity)
      exact hlt1.trans hlt2
    have h2 : (C_ε + 1) * (ε₀ / (C_ε + 1)) = ε₀ :=
      mul_div_cancel₀ ε₀ (by positivity)
    linarith
  have hlam_norm : ‖lam μ‖ = 1 + ε := by dsimp [ε]; ring
  have hT_eq' : T μ = fun w ↦ lam μ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w + E μ w :=
    funext hT_eq
  obtain ⟨Γ_w, hΓw_sub, ⟨hΓw_homeo⟩, hΓw_maps, δ_w, hδ_w, hΓw_attr⟩ :=
    hcircle (lam μ) d₁ (E μ) ε hε_pos hε_lt hlam_norm hre_lo hre_hi hnorm_d₁ hE_bd hE_lip
  rw [← hT_eq'] at hΓw_maps hΓw_attr
  have hann_sub : Metric.closedBall (0 : ℂ) (c_out * Real.sqrt ε) \
      Metric.ball (0 : ℂ) (c_in * Real.sqrt ε) ⊆ Metric.closedBall (0 : ℂ) R₀ := by
    intro w hw
    rw [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : Real.sqrt ε ≤ Real.sqrt ε₀ := Real.sqrt_le_sqrt hε_lt.le
    exact hw.1.trans ((mul_le_mul_of_nonneg_left hsq hc_out.le).trans hc_out_le)
  have hann_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) (c_out * Real.sqrt ε) \
      Metric.ball (0 : ℂ) (c_in * Real.sqrt ε), w ≠ 0 := by
    intro w hw hw0
    have hball := hw.2
    rw [hw0, Metric.mem_ball, dist_zero_right, norm_zero] at hball
    exact hball (mul_pos hc_in (Real.sqrt_pos.mpr hε_pos))
  let Γ : Set (ℝ × ℝ) := χ_inv μ '' Γ_w
  refine ⟨Γ, ?_, ?_, ?_, c_lo * δ_w, mul_pos hc_lo hδ_w, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R₀ := hann_sub (hΓw_sub hw)
    refine ⟨(hχ_inv_ball w hwR).1, fun h0 ↦ hann_ne w (hΓw_sub hw) ?_⟩
    rw [Set.mem_singleton_iff] at h0
    have h0R : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R₀ := Metric.mem_closedBall_self hR₀.le
    calc w = χ μ (χ_inv μ w) := (hχ_inv_ball w hwR).2.1.symm
      _ = χ μ (0, 0) := by rw [h0]
      _ = χ μ (χ_inv μ 0) := by rw [hχ_inv_0]
      _ = 0 := (hχ_inv_ball 0 h0R).2.1
  · have : CompactSpace Γ_w := Homeomorph.compactSpace hΓw_homeo.symm
    let e : Γ_w ≃ Γ :=
      { toFun := fun w ↦ ⟨χ_inv μ w.1, w.1, w.2, rfl⟩
        invFun := fun p ↦ ⟨χ μ p.1, by
          rcases p.2 with ⟨w, hw, hpw⟩
          rw [← hpw, (hχ_inv_ball w (hann_sub (hΓw_sub hw))).2.1]
          exact hw⟩
        left_inv := fun w ↦ Subtype.ext (hχ_inv_ball w.1 (hann_sub (hΓw_sub w.2))).2.1
        right_inv := fun p ↦ Subtype.ext (by
          rcases p.2 with ⟨w, hw, hpw⟩
          dsimp only
          rw [← hpw]
          exact hχ_inv_χ _ (hχ_inv_ball w (hann_sub (hΓw_sub hw))).1) }
    have he_cont : Continuous e :=
      (hχ_inv_cont.comp continuous_subtype_val).subtype_mk _
    exact ⟨he_cont.homeoOfEquivCompactToT2.symm.trans hΓw_homeo⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨T μ w, hΓw_maps hw, (hχ_inv_ball w (hann_sub (hΓw_sub hw))).2.2.symm⟩
  · intro p hp hdist
    have hΓw_ne : Γ_w.Nonempty := by
      obtain ⟨s⟩ : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
      exact ⟨(hΓw_homeo.symm s).1, (hΓw_homeo.symm s).2⟩
    have hΓ_ne : Γ.Nonempty := hΓw_ne.image _
    obtain ⟨q, hq_mem, hq_dist⟩ := (Metric.infDist_lt_iff hΓ_ne).mp hdist
    rcases hq_mem with ⟨w_q, hwq_mem, rfl⟩
    have hwq_R0 : w_q ∈ Metric.closedBall (0 : ℂ) R₀ := hann_sub (hΓw_sub hwq_mem)
    have hq_ball : χ_inv μ w_q ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀ := (hχ_inv_ball w_q hwq_R0).1
    have hχq : χ μ (χ_inv μ w_q) = w_q := (hχ_inv_ball w_q hwq_R0).2.1
    have hdist_w : Metric.infDist (χ μ p) Γ_w < δ_w := by
      have h1 : c_lo * ‖χ μ p - w_q‖ ≤ ‖p - χ_inv μ w_q‖ := by
        simpa only [hχq] using (hχ_bilip p hp.1 (χ_inv μ w_q) hq_ball).1
      have h2 : c_lo * dist (χ μ p) w_q < c_lo * δ_w := by
        rw [dist_eq_norm] at hq_dist ⊢
        exact h1.trans_lt hq_dist
      exact (Metric.infDist_le_dist_of_mem hwq_mem).trans_lt (lt_of_mul_lt_mul_left h2 hc_lo.le)
    obtain ⟨hT_orb, hT_tend⟩ := hΓw_attr (χ μ p) hdist_w
    have hiter : ∀ n : ℕ, (F μ)^[n] p = χ_inv μ ((T μ)^[n] (χ μ p)) := by
      intro n
      induction n with
      | zero => exact (hχ_inv_χ p hp.1).symm
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact (hχ_inv_ball _ (hann_sub (hT_orb n))).2.2
    have hinf_le : ∀ n : ℕ,
        Metric.infDist ((F μ)^[n] p) Γ ≤ c_hi * Metric.infDist ((T μ)^[n] (χ μ p)) Γ_w := by
      intro n
      rw [hiter n]
      have hc_hi_nn : 0 ≤ c_hi := le_trans hc_lo.le hc_hi
      have hle_each : ∀ w : Γ_w,
          Metric.infDist (χ_inv μ ((T μ)^[n] (χ μ p))) Γ ≤
            c_hi * dist ((T μ)^[n] (χ μ p)) (w : ℂ) := by
        intro w
        have hw_mem : χ_inv μ (w : ℂ) ∈ Γ := ⟨w, w.2, rfl⟩
        have hw_R0 : (w : ℂ) ∈ Metric.closedBall (0 : ℂ) R₀ := hann_sub (hΓw_sub w.2)
        have hTn_R0 : (T μ)^[n] (χ μ p) ∈ Metric.closedBall (0 : ℂ) R₀ := hann_sub (hT_orb n)
        calc Metric.infDist (χ_inv μ ((T μ)^[n] (χ μ p))) Γ
            ≤ dist (χ_inv μ ((T μ)^[n] (χ μ p))) (χ_inv μ (w : ℂ)) :=
              Metric.infDist_le_dist_of_mem hw_mem
          _ = ‖χ_inv μ ((T μ)^[n] (χ μ p)) - χ_inv μ (w : ℂ)‖ := dist_eq_norm _ _
          _ ≤ c_hi * ‖(T μ)^[n] (χ μ p) - (w : ℂ)‖ := (hχ_inv_bilip _ hTn_R0 _ hw_R0).2
          _ = c_hi * dist ((T μ)^[n] (χ μ p)) (w : ℂ) := by rw [dist_eq_norm]
      have : Nonempty Γ_w := hΓw_ne.to_subtype
      conv_rhs => rw [Metric.infDist_eq_iInf]
      exact (le_ciInf hle_each).trans (Real.mul_iInf_of_nonneg hc_hi_nn _).symm.le
    have hlim_mul : Filter.Tendsto (fun n : ℕ ↦ c_hi * Metric.infDist ((T μ)^[n] (χ μ p)) Γ_w)
        Filter.atTop (nhds 0) := by
      simpa using hT_tend.const_mul c_hi
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hinf_le hlim_mul

private def affineConjHomeomorph (e₀ : ℝ × ℝ) (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := e₀ + M q
  invFun p := M.symm (p - e₀)
  left_inv q := by simp
  right_inv p := by simp
  continuous_toFun := continuous_const.add M.continuous
  continuous_invFun := M.symm.continuous.comp (continuous_id.sub continuous_const)

private lemma affineConjHomeomorph_apply (e₀ : ℝ × ℝ) (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (q : ℝ × ℝ) :
    affineConjHomeomorph e₀ M q = e₀ + M q :=
  rfl

private lemma affineConjHomeomorph_symm_apply (e₀ : ℝ × ℝ) (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ) :
    (affineConjHomeomorph e₀ M).symm p = M.symm (p - e₀) :=
  rfl

private def homeomorphSetImage (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (Γ : Set (ℝ × ℝ)) :
    Γ ≃ₜ (φ '' Γ) where
  toFun x := ⟨φ x.1, x.1, x.2, rfl⟩
  invFun y := ⟨φ.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma semiconj_affineConjHomeomorph
    {G F : ℝ × ℝ → ℝ × ℝ} {e₀ : ℝ × ℝ} {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hF : ∀ q : ℝ × ℝ, F q = M.symm (G (e₀ + M q) - e₀)) :
    Function.Semiconj (affineConjHomeomorph e₀ M) F G := by
  intro q
  simp only [affineConjHomeomorph_apply, hF q, ContinuousLinearEquiv.apply_symm_apply,
    add_sub_cancel]

private lemma infDist_affineConj_le
    (e₀ : ℝ × ℝ) (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (z : ℝ × ℝ) (Γ : Set (ℝ × ℝ))
    (hΓ : Γ.Nonempty) :
    Metric.infDist (affineConjHomeomorph e₀ M z) (affineConjHomeomorph e₀ M '' Γ) ≤
      (‖(M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) * Metric.infDist z Γ := by
  let L : ℝ := ‖(M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
  have hL : 0 < L := by positivity
  have hle_each : ∀ w : Γ,
      Metric.infDist (affineConjHomeomorph e₀ M z) (affineConjHomeomorph e₀ M '' Γ) ≤
        L * dist z (w : ℝ × ℝ) := by
    intro w
    have hmem : affineConjHomeomorph e₀ M (w : ℝ × ℝ) ∈ affineConjHomeomorph e₀ M '' Γ :=
      ⟨w, w.2, rfl⟩
    calc Metric.infDist (affineConjHomeomorph e₀ M z) (affineConjHomeomorph e₀ M '' Γ)
        ≤ dist (affineConjHomeomorph e₀ M z) (affineConjHomeomorph e₀ M (w : ℝ × ℝ)) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = ‖(e₀ + M z) - (e₀ + M (w : ℝ × ℝ))‖ := dist_eq_norm _ _
      _ = ‖(M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z - (w : ℝ × ℝ))‖ := by
          rw [add_sub_add_left_eq_sub, ← map_sub]
          rfl
      _ ≤ L * ‖z - (w : ℝ × ℝ)‖ :=
          ((M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans (by nlinarith [norm_nonneg (z - w)])
      _ = L * dist z (w : ℝ × ℝ) := by rw [dist_eq_norm]
  have : Nonempty Γ := hΓ.to_subtype
  conv_rhs => rw [Metric.infDist_eq_iInf]
  exact (le_ciInf hle_each).trans (Real.mul_iInf_of_nonneg hL.le _).symm.le

private lemma infDist_affineConj_symm_le
    (e₀ : ℝ × ℝ) (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ) (Γ : Set (ℝ × ℝ))
    (hΓ : Γ.Nonempty) :
    Metric.infDist ((affineConjHomeomorph e₀ M).symm p) Γ ≤
      (‖(M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) *
        Metric.infDist p (affineConjHomeomorph e₀ M '' Γ) := by
  let φ := affineConjHomeomorph e₀ M
  let L : ℝ := ‖(M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
  have hL : 0 < L := by positivity
  have hle_each : ∀ y : (φ '' Γ),
      Metric.infDist (φ.symm p) Γ ≤ L * dist p (y : ℝ × ℝ) := by
    rintro ⟨y, w, hw, rfl⟩
    calc Metric.infDist (φ.symm p) Γ
        ≤ dist (φ.symm p) w := Metric.infDist_le_dist_of_mem hw
      _ = dist (φ.symm p) (φ.symm (φ w)) := by rw [φ.symm_apply_apply]
      _ = ‖M.symm (p - e₀) - M.symm ((e₀ + M w) - e₀)‖ := by
          simp only [φ, affineConjHomeomorph_symm_apply, affineConjHomeomorph_apply, dist_eq_norm]
      _ = ‖(M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (p - (e₀ + M w))‖ := by
          rw [← map_sub]
          have hsub : p - e₀ - (e₀ + M w - e₀) = p - (e₀ + M w) := by abel
          rw [hsub]
          rfl
      _ ≤ L * ‖p - (e₀ + M w)‖ :=
          ((M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
            (by nlinarith [norm_nonneg (p - (e₀ + M w))])
      _ = L * dist p (φ w) := by simp [φ, affineConjHomeomorph_apply, dist_eq_norm]
  have : Nonempty (φ '' Γ) := (hΓ.image φ).to_subtype
  conv_rhs => rw [Metric.infDist_eq_iInf]
  exact (le_ciInf hle_each).trans (Real.mul_iInf_of_nonneg hL.le _).symm.le

/-- **Affine-Conjugated Supercritical Neimark–Sacker Bifurcation Corollary**:
if a one-parameter family of planar maps $G(\gamma, p)$ along an equilibrium branch $E(\gamma)$ at
critical parameter $\gamma_0$ reduces under the affine change of variables $p = E(\gamma_0 + \mu)
+ M q$ ($M : (\mathbb{R} \times \mathbb{R}) \simeqL[\mathbb{R}] (\mathbb{R} \times \mathbb{R})$)
to a normal-form family $F(\mu, q) = M^{-1}(G(\gamma_0 + \mu, E(\gamma_0 + \mu) + M q) -
E(\gamma_0 + \mu))$ satisfying the hypotheses of `Dynamics.neimarkSacker_supercritical_circle`,
then for every $\gamma \in (\gamma_0, \gamma_0 + \mu_1)$, $G(\gamma, \cdot)$ admits a closed
invariant curve $\Gamma' \subseteq B(E(\gamma), r_1) \setminus \{E(\gamma)\}$ homeomorphic to
$S^1$ that is forward invariant under $G(\gamma, \cdot)$ and locally attracting. -/
theorem neimarkSacker_supercritical_circle_conj
    {G : ℝ → ℝ × ℝ → ℝ × ℝ} {E : ℝ → ℝ × ℝ} {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {γ₀ : ℝ} {d : ℝ → ℝ} {α₀ β₀ r_μ r_x : ℝ}
    (hr_μ : 0 < r_μ) (hr_x : 0 < r_x)
    (hF_smooth : ContDiffOn ℝ 5
      (fun p : ℝ × (ℝ × ℝ) ↦
        M.symm (G (γ₀ + p.1) (E (γ₀ + p.1) + M p.2) - E (γ₀ + p.1)))
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    (hG_fix : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, G (γ₀ + μ) (E (γ₀ + μ)) = E (γ₀ + μ))
    (hd_smooth : ContDiffOn ℝ 2 d (Metric.ball (0 : ℝ) r_μ))
    (hd_zero : d 0 = 1)
    (hd_trans : 0 < deriv d 0)
    (hdet : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ,
      let Fμ : ℝ × ℝ → ℝ × ℝ := fun q ↦ M.symm (G (γ₀ + μ) (E (γ₀ + μ) + M q) - E (γ₀ + μ))
      (fderiv ℝ Fμ (0, 0) (1, 0)).1 * (fderiv ℝ Fμ (0, 0) (0, 1)).2 -
        (fderiv ℝ Fμ (0, 0) (0, 1)).1 * (fderiv ℝ Fμ (0, 0) (1, 0)).2 =
          (d μ) ^ 2)
    (hβ₀ : 0 < β₀)
    (hunit : α₀ ^ 2 + β₀ ^ 2 = 1)
    (hrot : ∀ v : ℝ × ℝ,
      fderiv ℝ (fun q ↦ M.symm (G γ₀ (E γ₀ + M q) - E γ₀)) (0, 0) v =
        (α₀ * v.1 - β₀ * v.2, β₀ * v.1 + α₀ * v.2))
    (hnonres : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (⟨α₀, β₀⟩ : ℂ) ^ m ≠ 1)
    (hlyap : neimarkSackerFirstLyapunovCoeff α₀ β₀
      (fun q ↦ M.symm (G γ₀ (E γ₀ + M q) - E γ₀)) < 0) :
    ∃ μ₁ ∈ Set.Ioo (0 : ℝ) r_μ, ∃ r₁ > (0 : ℝ),
      ∀ γ ∈ Set.Ioo γ₀ (γ₀ + μ₁),
        ∃ Γ' : Set (ℝ × ℝ),
          Γ' ⊆ Metric.ball (E γ) r₁ \ {E γ} ∧
          Nonempty (Γ' ≃ₜ Metric.sphere (0 : ℂ) 1) ∧
          Set.MapsTo (G γ) Γ' Γ' ∧
          ∃ δ' > 0, ∀ p ∈ Metric.ball (E γ) r₁ \ {E γ},
            Metric.infDist p Γ' < δ' →
              Filter.Tendsto (fun n : ℕ ↦ Metric.infDist ((G γ)^[n] p) Γ')
                Filter.atTop (nhds 0) := by
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun μ q ↦ M.symm (G (γ₀ + μ) (E (γ₀ + μ) + M q) - E (γ₀ + μ))
  have hF_fix : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, F μ (0, 0) = (0, 0) := by
    intro μ hμ
    dsimp only [F]
    have hM0 : M (0, 0) = 0 := map_zero M
    rw [hM0, add_zero, hG_fix μ hμ, sub_self, map_zero]
    rfl
  have hF0 : F 0 = fun q ↦ M.symm (G γ₀ (E γ₀ + M q) - E γ₀) := by
    ext q <;> simp [F]
  obtain ⟨μ₁, hμ₁, r₀, hr₀, hNS⟩ := neimarkSacker_supercritical_circle
    hr_μ hr_x hF_smooth hF_fix hd_smooth hd_zero hd_trans hdet hβ₀ hunit
    (by rw [hF0]; exact hrot) hnonres (by rw [hF0]; exact hlyap)
  let L₁ : ℝ := ‖(M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
  let L₂ : ℝ := ‖(M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
  have hL₁ : 0 < L₁ := by positivity
  have hL₂ : 0 < L₂ := by positivity
  refine ⟨μ₁, hμ₁, L₁ * r₀, mul_pos hL₁ hr₀.1, fun γ hγ ↦ ?_⟩
  let μ : ℝ := γ - γ₀
  have hμ : μ ∈ Set.Ioo (0 : ℝ) μ₁ := ⟨sub_pos.mpr hγ.1, sub_lt_iff_lt_add'.mpr hγ.2⟩
  have hγ_eq : γ₀ + μ = γ := add_sub_cancel γ₀ γ
  obtain ⟨Γ, hΓ_sub, ⟨hΓ_homeo⟩, hΓ_inv, δ, hδ, hΓ_attr⟩ := hNS μ hμ
  let φ := affineConjHomeomorph (E γ) M
  have hΓ_ne : Γ.Nonempty := by
    obtain ⟨w⟩ : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
    exact ⟨(hΓ_homeo.symm w).1, (hΓ_homeo.symm w).2⟩
  have hΓ_compact : IsCompact Γ :=
    isCompact_iff_compactSpace.mpr (Homeomorph.compactSpace hΓ_homeo.symm)
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
    hΓ_compact.exists_isMaxOn hΓ_ne continuous_norm.continuousOn
  have hw₀_lt : ‖w₀‖ < r₀ := by
    have hb : ‖w₀ - (0, 0)‖ < r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hΓ_sub hw₀_mem).1
    have h0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
    rwa [h0, sub_zero] at hb
  have hsemiconj : Function.Semiconj φ (F μ) (G γ) :=
    semiconj_affineConjHomeomorph (fun q ↦ by dsimp only [F]; rw [hγ_eq])
  let δ' : ℝ := min (δ / L₂) ((r₀ - ‖w₀‖) / (2 * L₂))
  have hδ' : 0 < δ' :=
    lt_min (div_pos hδ hL₂) (div_pos (sub_pos.mpr hw₀_lt) (by positivity))
  have hφ_inv : Set.MapsTo (G γ) (φ '' Γ) (φ '' Γ) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨F μ q, hΓ_inv hq, hsemiconj q⟩
  refine ⟨φ '' Γ, ?_, ⟨(homeomorphSetImage φ Γ).symm.trans hΓ_homeo⟩,
    hφ_inv, δ', hδ', ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hq_ball, hq_ne⟩ := hΓ_sub hq
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hq_ball ⊢
      have h0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
      rw [h0, sub_zero] at hq_ball
      have hnorm : ‖φ q - E γ‖ ≤ L₁ * ‖q‖ := by
        simp only [φ, affineConjHomeomorph_apply, add_sub_cancel_left]
        exact ((M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm q).trans
          (by nlinarith [norm_nonneg q])
      exact lt_of_le_of_lt hnorm (mul_lt_mul_of_pos_left hq_ball hL₁)
    · intro hEq
      apply hq_ne
      rw [Set.mem_singleton_iff]
      have hEq' : E γ + M q = E γ := hEq
      have h0 : M q = 0 := by
        have : E γ + M q = E γ + 0 := by simpa using hEq'
        exact add_left_cancel this
      exact M.injective (h0.trans (map_zero M).symm)
  · intro p hp hdist
    let q : ℝ × ℝ := φ.symm p
    have hq_mem : q ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀ \ {(0, 0)} := by
      obtain ⟨_, hp_ne⟩ := hp
      refine ⟨?_, ?_⟩
      · have hdist_lt : Metric.infDist p (φ '' Γ) < (r₀ - ‖w₀‖) / (2 * L₂) :=
          lt_of_lt_of_le hdist (min_le_right _ _)
        obtain ⟨y, hy_mem, hy_dist⟩ :=
          (Metric.infDist_lt_iff (hΓ_ne.image φ)).mp hdist_lt
        rcases hy_mem with ⟨w, hw_mem, rfl⟩
        have hqw_eq : q - w = M.symm (p - (E γ + M w)) := by
          have hsub : p - (E γ + M w) = (p - E γ) - M w := by abel
          simp only [q, φ, affineConjHomeomorph_symm_apply, hsub, map_sub,
            ContinuousLinearEquiv.symm_apply_apply]
        have hqw : ‖q - w‖ ≤ L₂ * dist p (φ w) := by
          calc ‖q - w‖ = ‖(M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (p - (E γ + M w))‖ := by
                rw [hqw_eq]
                rfl
            _ ≤ L₂ * ‖p - (E γ + M w)‖ :=
                ((M.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
                  (by nlinarith [norm_nonneg (p - (E γ + M w))])
            _ = L₂ * dist p (φ w) := by simp [φ, affineConjHomeomorph_apply, dist_eq_norm]
        have hw_le : ‖w‖ ≤ ‖w₀‖ := hw₀_max hw_mem
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖q - (0, 0)‖ ≤ ‖w‖ + ‖q - w‖ := by
          have hq0 : q - (0, 0) = w + (q - w) := by ext <;> simp
          rw [hq0]
          exact norm_add_le w (q - w)
        have hqw_lt : L₂ * dist p (φ w) < (r₀ - ‖w₀‖) / 2 := by
          have : L₂ * dist p (φ w) < L₂ * ((r₀ - ‖w₀‖) / (2 * L₂)) :=
            mul_lt_mul_of_pos_left hy_dist hL₂
          have hcancel : L₂ * ((r₀ - ‖w₀‖) / (2 * L₂)) = (r₀ - ‖w₀‖) / 2 := by
            field_simp [hL₂.ne']
          linarith
        linarith
      · intro hq0
        apply hp_ne
        rw [Set.mem_singleton_iff]
        have hq0' : M.symm (p - E γ) = 0 := hq0
        have hsub0 : p - E γ = 0 := M.symm.injective (hq0'.trans (map_zero M.symm).symm)
        exact sub_eq_zero.mp hsub0
    have hq_dist : Metric.infDist q Γ < δ := by
      have hdist_lt : Metric.infDist p (φ '' Γ) < δ / L₂ :=
        lt_of_lt_of_le hdist (min_le_left _ _)
      calc Metric.infDist q Γ ≤ L₂ * Metric.infDist p (φ '' Γ) :=
            infDist_affineConj_symm_le (E γ) M p Γ hΓ_ne
        _ < L₂ * (δ / L₂) := mul_lt_mul_of_pos_left hdist_lt hL₂
        _ = δ := mul_div_cancel₀ δ hL₂.ne'
    have hlim_q := hΓ_attr q hq_mem hq_dist
    have hlim_mul : Filter.Tendsto (fun n : ℕ ↦ L₁ * Metric.infDist ((F μ)^[n] q) Γ)
        Filter.atTop (nhds 0) := by
      simpa using hlim_q.const_mul L₁
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_) hlim_mul
    have hiter : (G γ)^[n] p = φ ((F μ)^[n] q) := by
      have hp_eq : p = φ q := (φ.apply_symm_apply p).symm
      rw [hp_eq]
      exact (hsemiconj.iterate_right n q).symm
    rw [hiter]
    exact infDist_affineConj_le (E γ) M ((F μ)^[n] q) Γ hΓ_ne

end NeimarkSackerTheorem

/-! ### 3. Unmarked Base-Case Realization and Sharpness Counterexamples (Standard Lean Axioms) -/

section RadialWitnesses

private def radialNormalForm (α₀ β₀ μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r2 := p.1 ^ 2 + p.2 ^ 2
  ((1 + μ - r2) * (α₀ * p.1 - β₀ * p.2), (1 + μ - r2) * (β₀ * p.1 + α₀ * p.2))

private lemma radialNormalForm_radius_sq {α₀ β₀ : ℝ} (hunit : α₀ ^ 2 + β₀ ^ 2 = 1)
    (μ : ℝ) (p : ℝ × ℝ) :
    (radialNormalForm α₀ β₀ μ p).1 ^ 2 + (radialNormalForm α₀ β₀ μ p).2 ^ 2 =
      (1 + μ - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
  dsimp only [radialNormalForm]
  linear_combination ((1 + μ - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) * hunit

private lemma one_add_sub_radius_pos {μ u : ℝ} (hμ0 : 0 < μ) (hu1 : u < 1) :
    0 < 1 + μ - u := by
  linarith

private lemma radial_scalar_step_gap {μ u umin : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (humin0 : 0 < umin) (humin_le : umin ≤ u) (hu1 : u < 1) :
    let u' := (1 + μ - u) ^ 2 * u
    |u' - μ| ≤ (1 - min umin (1 / 2)) * |u - μ| := by
  intro u'
  have hfac : u' - μ = (u - μ) * (u ^ 2 - (2 + μ) * u + 1) := by
    dsimp only [u']
    ring
  rw [hfac, abs_mul]
  have hbound : |u ^ 2 - (2 + μ) * u + 1| ≤ 1 - min umin (1 / 2) := by
    rw [abs_le]
    have hmin1 : min umin (1 / 2) ≤ umin := min_le_left _ _
    have hmin2 : min umin (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hu0 : 0 < u := lt_of_lt_of_le humin0 humin_le
    constructor <;> nlinarith
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- **Unmarked radial normal-form realization (standard Lean axioms)**: for any rotation
parameters $(\alpha_0, \beta_0)$ with $\alpha_0^2 + \beta_0^2 = 1$ and $\mu \in (0, 1/2)$, the
canonical cubic normal-form map
$$F_{\mathrm{rad}}(\mu, (X, Y)) = \bigl((1 + \mu - (X^2 + Y^2))(\alpha_0 X - \beta_0 Y),\
  (1 + \mu - (X^2 + Y^2))(\beta_0 X + \alpha_0 Y)\bigr)$$
leaves the circle $\Gamma_\mu = \{p : \mathbb{R} \times \mathbb{R} \mid p.1^2 + p.2^2 = \mu\}$
nonempty and forward invariant, and attracts the squared radius of every nonzero point in the
open unit disk to $\mu$. -/
theorem exists_invariant_circle_radial_neimarkSacker
    {α₀ β₀ μ : ℝ} (hunit : α₀ ^ 2 + β₀ ^ 2 = 1) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
      let r2 := p.1 ^ 2 + p.2 ^ 2
      ((1 + μ - r2) * (α₀ * p.1 - β₀ * p.2), (1 + μ - r2) * (β₀ * p.1 + α₀ * p.2))
    let Γ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = μ}
    Γ.Nonempty ∧
      Set.MapsTo F Γ Γ ∧
      ∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
        Filter.Tendsto (fun n : ℕ ↦ ((F^[n] p).1 ^ 2 + (F^[n] p).2 ^ 2))
          Filter.atTop (nhds μ) := by
  intro F Γ
  have hF_eq : F = radialNormalForm α₀ β₀ μ := rfl
  refine ⟨⟨(Real.sqrt μ, 0), by simp [Γ, Real.sq_sqrt hμ0.le]⟩, ?_, ?_⟩
  · intro p hp
    change (F p).1 ^ 2 + (F p).2 ^ 2 = μ
    rw [hF_eq, radialNormalForm_radius_sq hunit μ p, hp]
    ring
  · intro p hp0 hp1
    let umin : ℝ := min (p.1 ^ 2 + p.2 ^ 2) (μ ^ 3)
    have humin0 : 0 < umin := lt_min hp0 (pow_pos hμ0 3)
    have humin_le_μ : umin ≤ μ := (min_le_right _ _).trans (by nlinarith [sq_pos_of_pos hμ0])
    have humin1 : umin < 1 := lt_of_le_of_lt humin_le_μ (by linarith)
    let q : ℝ := 1 - min umin (1 / 2)
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      have : min umin (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
      linarith
    have hq1 : q < 1 := by
      dsimp only [q]
      have : 0 < min umin (1 / 2) := lt_min humin0 (by norm_num)
      linarith
    let u : ℕ → ℝ := fun n ↦ (F^[n] p).1 ^ 2 + (F^[n] p).2 ^ 2
    have hu_step : ∀ n : ℕ, u (n + 1) = (1 + μ - u n) ^ 2 * u n := by
      intro n
      dsimp only [u]
      rw [Function.iterate_succ_apply', hF_eq, radialNormalForm_radius_sq hunit]
    have hu_inv : ∀ n : ℕ, umin ≤ u n ∧ u n < 1 := by
      intro n
      induction n with
      | zero => exact ⟨min_le_left _ _, hp1⟩
      | succ n ih =>
        rw [hu_step n]
        have hpos : 0 < 1 + μ - u n := one_add_sub_radius_pos hμ0 ih.2
        have hun_pos : 0 < u n := lt_of_lt_of_le humin0 ih.1
        have hgap := radial_scalar_step_gap hμ0 hμ1 humin0 ih.1 ih.2
        dsimp only at hgap
        have habs : |(1 + μ - u n) ^ 2 * u n - μ| ≤ |u n - μ| :=
          hgap.trans (mul_le_of_le_one_left (abs_nonneg _) hq1.le)
        rw [abs_le] at habs
        refine ⟨?_, ?_⟩
        · rcases le_or_gt (u n) μ with hle | hgt
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs
            have : u n ≤ (1 + μ - u n) ^ 2 * u n := by linarith [habs.1]
            exact ih.1.trans this
          · have h1 : μ < 1 + μ - u n := by linarith [ih.2]
            have h2 : μ ^ 3 ≤ (1 + μ - u n) ^ 2 * u n := by
              nlinarith [sq_pos_of_pos hμ0, sq_pos_of_pos (sub_pos.mpr h1)]
            exact (min_le_right _ _).trans h2
        · have hamgm : 27 * ((1 + μ - u n) ^ 2 * u n) ≤ 4 * (1 + μ) ^ 3 := by
            have hsq : 0 ≤ (1 + μ - 3 * u n) ^ 2 * (4 * (1 + μ) - 3 * u n) :=
              mul_nonneg (sq_nonneg _) (by linarith [ih.2])
            linarith
          have hcube : 4 * (1 + μ) ^ 3 < 27 := by
            nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + μ)]
          linarith
    have hu_decay : ∀ n : ℕ, |u n - μ| ≤ q ^ n * |u 0 - μ| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hu_step n]
        have hstep : |(1 + μ - u n) ^ 2 * u n - μ| ≤ q * |u n - μ| :=
          radial_scalar_step_gap hμ0 hμ1 humin0 (hu_inv n).1 (hu_inv n).2
        calc |(1 + μ - u n) ^ 2 * u n - μ|
            ≤ q * |u n - μ| := hstep
          _ ≤ q * (q ^ n * |u 0 - μ|) := mul_le_mul_of_nonneg_left ih hq0
          _ = q ^ (n + 1) * |u 0 - μ| := by rw [pow_succ']; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ q ^ n * |u 0 - μ|) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |u 0 - μ|
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hu_decay n) hlim

/-- **Sharpness counterexample for transversality (standard Lean axioms)**: if the radial
crossing speed vanishes ($d(\mu) \equiv 1$, $d'(0) = 0$), as in the $\mu$-independent cubic map
$F_0((X, Y)) = ((1 - (X^2 + Y^2))(\alpha_0 X - \beta_0 Y),\ (1 - (X^2 + Y^2))(\beta_0 X +
\alpha_0 Y))$, then every orbit in the open unit disk converges to $(0, 0)$, so no
forward-invariant subset bounded away from $(0, 0)$ can exist inside the unit disk. -/
theorem not_invariant_circle_of_zero_transversality
    {α₀ β₀ : ℝ} (hunit : α₀ ^ 2 + β₀ ^ 2 = 1) :
    let F₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦
      let r2 := p.1 ^ 2 + p.2 ^ 2
      ((1 - r2) * (α₀ * p.1 - β₀ * p.2), (1 - r2) * (β₀ * p.1 + α₀ * p.2))
    ∀ (Γ : Set (ℝ × ℝ)) (r₁ : ℝ), 0 < r₁ →
      Γ ⊆ {p : ℝ × ℝ | r₁ ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} →
      Set.MapsTo F₀ Γ Γ → Γ = ∅ := by
  intro F₀ Γ r₁ hr₁ hΓ_sub hΓ_inv
  have hF₀_eq : F₀ = radialNormalForm α₀ β₀ 0 := by
    ext p <;> simp [F₀, radialNormalForm]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨hr₁_le, hp_lt1⟩ := hΓ_sub hp
  have hp_nn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
  let c : ℝ := 1 - r₁
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hc1 : c < 1 := by dsimp only [c]; linarith
  let u : ℕ → ℝ := fun n ↦ (F₀^[n] p).1 ^ 2 + (F₀^[n] p).2 ^ 2
  have horbit_mem : ∀ n : ℕ, F₀^[n] p ∈ Γ := fun n ↦ hΓ_inv.iterate n hp
  have hu_step : ∀ n : ℕ, u (n + 1) ≤ c * u n := by
    intro n
    have hn_sub := hΓ_sub (horbit_mem n)
    have hstep_eq : u (n + 1) = (1 + 0 - u n) ^ 2 * u n := by
      dsimp only [u]
      rw [Function.iterate_succ_apply', hF₀_eq, radialNormalForm_radius_sq hunit 0]
    rw [hstep_eq]
    have h1 : 1 + 0 - u n ≤ 1 := by dsimp only [u]; linarith [hn_sub.1]
    have h2 : 0 ≤ 1 + 0 - u n := by dsimp only [u]; linarith [hn_sub.2]
    have hle_c : 1 + 0 - u n ≤ c := by dsimp only [c, u]; linarith [hn_sub.1]
    have hsq : (1 + 0 - u n) ^ 2 ≤ c := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (by dsimp only [u]; positivity)
  have hu_pow : ∀ n : ℕ, u n ≤ c ^ n * u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc u (n + 1) ≤ c * u n := hu_step n
        _ ≤ c * (c ^ n * u 0) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (n + 1) * u 0 := by rw [pow_succ']; ring
  have hlim : Filter.Tendsto (fun n : ℕ ↦ c ^ n * u 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (u 0)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (r₁ / 2) (half_pos hr₁)
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hc0 N) (by dsimp only [u]; exact hp_nn))] at hN0
  have hN_ge : r₁ ≤ u N := (hΓ_sub (horbit_mem N)).1
  linarith [hu_pow N]

/-- **Sharpness counterexample for cubic nonlinearity (standard Lean axioms)**: if the cubic
nonlinearity vanishes ($a_1(0) = 0$), as in the linear rotation family
$F_{\mathrm{lin}}(\mu, (X, Y)) = ((1 + \mu)(\alpha_0 X - \beta_0 Y),\ (1 + \mu)(\beta_0 X +
\alpha_0 Y))$, then for every $\mu > 0$ every nonzero orbit escapes to infinity, so no bounded
nonempty subset of $\mathbb{R}^2 \setminus \{(0, 0)\}$ can be forward invariant. -/
theorem not_bounded_invariant_set_of_linear_rotation
    {α₀ β₀ μ : ℝ} (hunit : α₀ ^ 2 + β₀ ^ 2 = 1) (hμ : 0 < μ) :
    let Flin : ℝ × ℝ → ℝ × ℝ := fun p ↦
      ((1 + μ) * (α₀ * p.1 - β₀ * p.2), (1 + μ) * (β₀ * p.1 + α₀ * p.2))
    ∀ (Γ : Set (ℝ × ℝ)) (R : ℝ),
      Γ ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R} →
      Set.MapsTo Flin Γ Γ → Γ ⊆ {(0, 0)} := by
  intro Flin Γ R hΓ_sub hΓ_inv p hp
  rw [Set.mem_singleton_iff]
  by_contra hp_ne
  have hp_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 ↦ hp_ne (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  let q : ℝ := (1 + μ) ^ 2
  have hq : 1 < q := by dsimp only [q]; nlinarith
  let u : ℕ → ℝ := fun n ↦ (Flin^[n] p).1 ^ 2 + (Flin^[n] p).2 ^ 2
  have hu_iter : ∀ n : ℕ, u n = q ^ n * u 0 := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hstep : u (n + 1) = q * u n := by
        dsimp only [u, Flin, q]
        rw [Function.iterate_succ_apply']
        linear_combination ((1 + μ) ^ 2 * ((Flin^[n] p).1 ^ 2 + (Flin^[n] p).2 ^ 2)) * hunit
      rw [hstep, ih, pow_succ']
      ring
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (R / u 0)).exists
  have hN_gt : R < u N := by
    rw [hu_iter N]
    exact (div_lt_iff₀ hp_pos).mp hN
  have hN_le : u N ≤ R := hΓ_sub (hΓ_inv.iterate N hp)
  linarith

end RadialWitnesses

end Dynamics

end
