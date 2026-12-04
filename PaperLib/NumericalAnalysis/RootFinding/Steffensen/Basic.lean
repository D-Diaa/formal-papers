module

public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Derivative-Free Steffensen Solvers, Memory Acceleration, and Polyak Steps

Derivative-free Steffensen divided-difference root-finding and system-solving operators on
$\mathbb{R}$ and $\mathbb{R}^k$:

- **Scalar $g$-modified Steffensen scheme (`PaperLib.NumericalAnalysis.steffensenDerivEst`,
  `PaperLib.NumericalAnalysis.steffensenStep`, `PaperLib.NumericalAnalysis.steffensenIter`)**:
  divided-difference
  slope `dslope f x (x + g (f x))` avoiding division-by-zero degeneracy at roots via `deriv f x`,
  off-root quotient identity, root-limit derivative recovery, affine one-step exactness, and
  iterated fixed-point trajectories.
- **Constant-parameter and memory-accelerated schemes
  (`PaperLib.NumericalAnalysis.unifiedSteffensenKernel`,
  `PaperLib.NumericalAnalysis.constGammaSteffensenStep`,
  `PaperLib.NumericalAnalysis.accelSteffensenNext`,
  `PaperLib.NumericalAnalysis.accelSteffensenState`,
  `PaperLib.NumericalAnalysis.accelSteffensenIter`,
  `PaperLib.NumericalAnalysis.accelSteffensenGamma`)**: unified kernel $K_g(u, v) = g(u v)$,
  constant-gain
  step $g(y) = \gamma y$, two-state memory iteration $(x_{n+1}, \gamma_{n+1}) =
  (x_n - f(x_n)/\Gamma_n, -1/\Gamma_n)$, and root preservation under simple-root regularity.
- **Multidimensional Jacobian, system solver, and Polyak–Steffensen step
  (`PaperLib.NumericalAnalysis.steffensenPartialEst`,
  `PaperLib.NumericalAnalysis.steffensenJacobian`,
  `PaperLib.NumericalAnalysis.steffensenSystemStep`,
  `PaperLib.NumericalAnalysis.steffensenSystemIter`,
  `PaperLib.NumericalAnalysis.steffensenSystemEvalCount`,
  `PaperLib.NumericalAnalysis.steffensenGradEst`,
  `PaperLib.NumericalAnalysis.polyakSteffensenStep`,
  `PaperLib.NumericalAnalysis.polyakSteffensenIter`)**:
  coordinate divided-difference Jacobian matching `NumericalAnalysis.jacobianMatrix` at
  differentiable roots, $k^2 + k$ scalar component evaluation count, one-step exactness on
  invertible affine systems, derivative-free gradient estimate, and one-step hyperplane root
  projection for `PaperLib.NumericalAnalysis.polyakSteffensenStep`.

## Main declarations

- **Scalar Steffensen**: `PaperLib.NumericalAnalysis.steffensenDerivEst`,
  `PaperLib.NumericalAnalysis.steffensenDerivEst_def`,
  `PaperLib.NumericalAnalysis.steffensenDerivEst_id`,
  `PaperLib.NumericalAnalysis.steffensenDerivEst_of_ne`,
  `PaperLib.NumericalAnalysis.steffensenDerivEst_of_root`,
  `PaperLib.NumericalAnalysis.steffensenDerivEst_const_mul`,
  `PaperLib.NumericalAnalysis.steffensenDerivEst_affine`,
  `PaperLib.NumericalAnalysis.steffensenStep`, `PaperLib.NumericalAnalysis.steffensenStep_def`,
  `PaperLib.NumericalAnalysis.steffensenStep_of_root`,
  `PaperLib.NumericalAnalysis.steffensenStep_affine`,
  `PaperLib.NumericalAnalysis.steffensenIter`, `PaperLib.NumericalAnalysis.steffensenIter_def`,
  `PaperLib.NumericalAnalysis.steffensenIter_zero`,
  `PaperLib.NumericalAnalysis.steffensenIter_succ`,
  `PaperLib.NumericalAnalysis.steffensenIter_of_root`.
- **Constant-gain and memory-accelerated Steffensen**:
  `PaperLib.NumericalAnalysis.unifiedSteffensenKernel`,
  `PaperLib.NumericalAnalysis.unifiedSteffensenKernel_def`,
  `PaperLib.NumericalAnalysis.unifiedSteffensenKernel_apply`,
  `PaperLib.NumericalAnalysis.constGammaSteffensenStep`,
  `PaperLib.NumericalAnalysis.constGammaSteffensenStep_def`,
  `PaperLib.NumericalAnalysis.constGammaSteffensenStep_eq_unified`,
  `PaperLib.NumericalAnalysis.constGammaSteffensenStep_of_root`,
  `PaperLib.NumericalAnalysis.constGammaSteffensenStep_affine`,
  `PaperLib.NumericalAnalysis.accelSteffensenNext`,
  `PaperLib.NumericalAnalysis.accelSteffensenNext_def`,
  `PaperLib.NumericalAnalysis.accelSteffensenState`,
  `PaperLib.NumericalAnalysis.accelSteffensenState_def`,
  `PaperLib.NumericalAnalysis.accelSteffensenState_zero`,
  `PaperLib.NumericalAnalysis.accelSteffensenState_succ`,
  `PaperLib.NumericalAnalysis.accelSteffensenIter`,
  `PaperLib.NumericalAnalysis.accelSteffensenIter_def`,
  `PaperLib.NumericalAnalysis.accelSteffensenGamma`,
  `PaperLib.NumericalAnalysis.accelSteffensenGamma_def`,
  `PaperLib.NumericalAnalysis.accelSteffensenIter_zero`,
  `PaperLib.NumericalAnalysis.accelSteffensenGamma_zero`,
  `PaperLib.NumericalAnalysis.accelSteffensenIter_succ`,
  `PaperLib.NumericalAnalysis.accelSteffensenIter_succ_eq_steffensenStep`,
  `PaperLib.NumericalAnalysis.accelSteffensenGamma_succ`,
  `PaperLib.NumericalAnalysis.accelSteffensenState_of_root`,
  `PaperLib.NumericalAnalysis.accelSteffensenGamma_of_root_succ`.
- **Multidimensional systems and Polyak–Steffensen**:
  `PaperLib.NumericalAnalysis.steffensenPartialEst`,
  `PaperLib.NumericalAnalysis.steffensenPartialEst_def`,
  `PaperLib.NumericalAnalysis.steffensenPartialEst_of_ne`,
  `PaperLib.NumericalAnalysis.steffensenPartialEst_of_root`,
  `PaperLib.NumericalAnalysis.steffensenJacobian`,
  `PaperLib.NumericalAnalysis.steffensenJacobian_def`,
  `PaperLib.NumericalAnalysis.steffensenJacobian_apply`,
  `PaperLib.NumericalAnalysis.steffensenJacobian_eq_jacobian_of_root`,
  `PaperLib.NumericalAnalysis.steffensenJacobian_linear`,
  `PaperLib.NumericalAnalysis.steffensenSystemStep`,
  `PaperLib.NumericalAnalysis.steffensenSystemStep_def`,
  `PaperLib.NumericalAnalysis.steffensenSystemStep_of_root`,
  `PaperLib.NumericalAnalysis.steffensenSystemStep_linear`,
  `PaperLib.NumericalAnalysis.steffensenSystemIter`,
  `PaperLib.NumericalAnalysis.steffensenSystemIter_def`,
  `PaperLib.NumericalAnalysis.steffensenSystemIter_zero`,
  `PaperLib.NumericalAnalysis.steffensenSystemIter_succ`,
  `PaperLib.NumericalAnalysis.steffensenSystemIter_of_root`,
  `PaperLib.NumericalAnalysis.steffensenSystemEvalCount`,
  `PaperLib.NumericalAnalysis.steffensenSystemEvalCount_def`,
  `PaperLib.NumericalAnalysis.steffensenSystemEvalCount_eq_mul_add_one`,
  `PaperLib.NumericalAnalysis.steffensenGradEst`,
  `PaperLib.NumericalAnalysis.steffensenGradEst_def`,
  `PaperLib.NumericalAnalysis.steffensenGradEst_apply`,
  `PaperLib.NumericalAnalysis.steffensenGradEst_of_ne`,
  `PaperLib.NumericalAnalysis.steffensenGradEst_of_root`,
  `PaperLib.NumericalAnalysis.steffensenGradEst_linear`,
  `PaperLib.NumericalAnalysis.polyakSteffensenStep`,
  `PaperLib.NumericalAnalysis.polyakSteffensenStep_def`,
  `PaperLib.NumericalAnalysis.polyakSteffensenStep_of_root`,
  `PaperLib.NumericalAnalysis.polyakSteffensenStep_linear`,
  `PaperLib.NumericalAnalysis.polyakSteffensenIter`,
  `PaperLib.NumericalAnalysis.polyakSteffensenIter_def`,
  `PaperLib.NumericalAnalysis.polyakSteffensenIter_zero`,
  `PaperLib.NumericalAnalysis.polyakSteffensenIter_succ`,
  `PaperLib.NumericalAnalysis.polyakSteffensenIter_of_root`.
-/

public section

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis (jacobianMatrix jacobianMatrix_apply)
open scoped Matrix

private lemma dslope_add_of_ne {φ : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0) :
    dslope φ x (x + h) = (φ (x + h) - φ x) / h := by
  have hne : x + h ≠ x := by
    intro heq
    exact hh (add_left_cancel (heq.trans (add_zero x).symm))
  rw [dslope_of_ne _ hne, slope_def_field, add_sub_cancel_left]

private lemma dslope_affine (a b x h : ℝ) :
    dslope (fun t : ℝ ↦ a * t + b) x (x + h) = a := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [add_zero, dslope_same]
    simp
  · rw [dslope_add_of_ne hh]
    have hnum : a * (x + h) + b - (a * x + b) = a * h := by ring
    rw [hnum, mul_div_cancel_right₀ a hh]

private lemma dslope_linear_update {k : ℕ} (c : Fin k → ℝ) (d : ℝ) (x : Fin k → ℝ)
    (j : Fin k) (h : ℝ) :
    dslope (fun t ↦ (∑ i : Fin k, c i * Function.update x j t i) - d) (x j) (x j + h) =
      c j := by
  have hfun : (fun t ↦ (∑ i : Fin k, c i * Function.update x j t i) - d) =
      fun t ↦ c j * t + ((∑ i ∈ Finset.univ.erase j, c i * x i) - d) := by
    ext t
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i * Function.update x j t i)
      (Finset.mem_univ j), Function.update_self]
    have hsum : ∑ i ∈ Finset.univ.erase j, c i * Function.update x j t i =
        ∑ i ∈ Finset.univ.erase j, c i * x i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum]
    ring
  rw [hfun]
  exact dslope_affine (c j) ((∑ i ∈ Finset.univ.erase j, c i * x i) - d) (x j) h

section ScalarSteffensen

/-- Divided-difference derivative estimate $\mathrm{dslope}(f, x, x + g(f(x)))$ for the
scalar $g$-modified Steffensen method, agreeing with $f'(x)$ when $g(f(x)) = 0$. -/
noncomputable def steffensenDerivEst (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  dslope f x (x + g (f x))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenDerivEst`. -/
lemma steffensenDerivEst_def (f g : ℝ → ℝ) (x : ℝ) :
    steffensenDerivEst f g x = dslope f x (x + g (f x)) := by rfl

/-- On the identity map `id`, `PaperLib.NumericalAnalysis.steffensenDerivEst` evaluates identically
to $1$ for any perturbation function $g$. -/
@[simp, grind =]
theorem steffensenDerivEst_id (g : ℝ → ℝ) (x : ℝ) :
    steffensenDerivEst id g x = 1 := by
  rw [steffensenDerivEst_def]
  have hid : (id : ℝ → ℝ) = fun t ↦ 1 * t + 0 := by
    ext t
    simp
  rw [hid]
  exact dslope_affine 1 0 x (g (1 * x + 0))

/-- Off-diagonal quotient representation $(f(x + g(f(x))) - f(x)) / g(f(x))$ whenever
$g(f(x)) \ne 0$. -/
theorem steffensenDerivEst_of_ne {f g : ℝ → ℝ} {x : ℝ} (h : g (f x) ≠ 0) :
    steffensenDerivEst f g x = (f (x + g (f x)) - f x) / g (f x) :=
  dslope_add_of_ne h

/-- At a root $f(x) = 0$ with $g(0) = 0$, `PaperLib.NumericalAnalysis.steffensenDerivEst` recovers
the classical derivative $f'(x)$. -/
theorem steffensenDerivEst_of_root {f g : ℝ → ℝ} {x : ℝ}
    (hfx : f x = 0) (hg0 : g 0 = 0) :
    steffensenDerivEst f g x = deriv f x := by
  rw [steffensenDerivEst_def, hfx, hg0, add_zero, dslope_same]

/-- Quotient formula for `PaperLib.NumericalAnalysis.steffensenDerivEst` under linear gain
$g(y) = \gamma y$ when $\gamma \ne 0$ and $f(x) \ne 0$. -/
theorem steffensenDerivEst_const_mul {f : ℝ → ℝ} {γ x : ℝ}
    (hγ : γ ≠ 0) (hfx : f x ≠ 0) :
    steffensenDerivEst f (fun y ↦ γ * y) x = (f (x + γ * f x) - f x) / (γ * f x) :=
  steffensenDerivEst_of_ne (mul_ne_zero hγ hfx)

/-- On any affine function $t \mapsto a t + b$, `PaperLib.NumericalAnalysis.steffensenDerivEst`
equals the exact slope $a$ for every perturbation function $g$. -/
@[simp]
theorem steffensenDerivEst_affine (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    steffensenDerivEst (fun t ↦ a * t + b) g x = a :=
  dslope_affine a b x (g (a * x + b))

/-- One step of the scalar $g$-modified Steffensen root-finding iteration:
$x - f(x) / \Gamma(x)$. -/
noncomputable def steffensenStep (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / steffensenDerivEst f g x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenStep`. -/
lemma steffensenStep_def (f g : ℝ → ℝ) (x : ℝ) :
    steffensenStep f g x = x - f x / steffensenDerivEst f g x := by rfl

/-- Any root $f(x) = 0$ is a fixed point of `PaperLib.NumericalAnalysis.steffensenStep`. -/
@[simp, grind =]
theorem steffensenStep_of_root {f g : ℝ → ℝ} {x : ℝ} (hfx : f x = 0) :
    steffensenStep f g x = x := by
  rw [steffensenStep_def, hfx, zero_div, sub_zero]

/-- One-step exact root recovery of `PaperLib.NumericalAnalysis.steffensenStep` on any non-constant
affine map $t \mapsto a t + b$ ($a \ne 0$). -/
theorem steffensenStep_affine {a b : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) (x : ℝ) :
    steffensenStep (fun t ↦ a * t + b) g x = -b / a := by
  rw [steffensenStep_def, steffensenDerivEst_affine]
  field_simp
  ring

/-- Iterated trajectory of the scalar $g$-modified Steffensen method starting at $x_0$. -/
noncomputable def steffensenIter (f g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (steffensenStep f g)^[n] x₀

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenIter`. -/
lemma steffensenIter_def (f g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    steffensenIter f g x₀ n = (steffensenStep f g)^[n] x₀ := by rfl

/-- Initial iterate $x_0$ of `PaperLib.NumericalAnalysis.steffensenIter`. -/
@[simp, grind =]
theorem steffensenIter_zero (f g : ℝ → ℝ) (x₀ : ℝ) :
    steffensenIter f g x₀ 0 = x₀ := by rfl

/-- Recursive step identity for `PaperLib.NumericalAnalysis.steffensenIter`. -/
@[simp, grind =]
theorem steffensenIter_succ (f g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    steffensenIter f g x₀ (n + 1) = steffensenStep f g (steffensenIter f g x₀ n) :=
  Function.iterate_succ_apply' (steffensenStep f g) n x₀

/-- Starting at a root $f(x_0) = 0$, all iterates of `PaperLib.NumericalAnalysis.steffensenIter`
remain stationary at $x_0$. -/
theorem steffensenIter_of_root {f g : ℝ → ℝ} {x₀ : ℝ} (hfx : f x₀ = 0) (n : ℕ) :
    steffensenIter f g x₀ n = x₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [steffensenIter_succ, ih, steffensenStep_of_root hfx]

end ScalarSteffensen

section AcceleratedSteffensen

/-- Unified two-argument perturbation kernel $K_g(u, v) = g(u v)$ parameterizing both
constant-gain and memory-accelerated Steffensen schemes. -/
def unifiedSteffensenKernel (g : ℝ → ℝ) (u v : ℝ) : ℝ := g (u * v)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.unifiedSteffensenKernel`. -/
lemma unifiedSteffensenKernel_def (g : ℝ → ℝ) (u v : ℝ) :
    unifiedSteffensenKernel g u v = g (u * v) := by rfl

/-- Pointwise evaluation of `PaperLib.NumericalAnalysis.unifiedSteffensenKernel`. -/
@[simp, grind =]
lemma unifiedSteffensenKernel_apply (g : ℝ → ℝ) (u v : ℝ) :
    unifiedSteffensenKernel g u v = g (u * v) := by rfl

/-- Constant-gain Steffensen step with perturbation $g(y) = \gamma y$. -/
noncomputable def constGammaSteffensenStep (f : ℝ → ℝ) (γ x : ℝ) : ℝ :=
  steffensenStep f (fun y ↦ γ * y) x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.constGammaSteffensenStep`. -/
lemma constGammaSteffensenStep_def (f : ℝ → ℝ) (γ x : ℝ) :
    constGammaSteffensenStep f γ x = steffensenStep f (fun y ↦ γ * y) x := by rfl

/-- Representation of `PaperLib.NumericalAnalysis.constGammaSteffensenStep` via
`PaperLib.NumericalAnalysis.unifiedSteffensenKernel` with identity outer map. -/
theorem constGammaSteffensenStep_eq_unified (f : ℝ → ℝ) (γ x : ℝ) :
    constGammaSteffensenStep f γ x =
      steffensenStep f (unifiedSteffensenKernel id γ) x := by rfl

/-- Any root $f(x) = 0$ is fixed by `PaperLib.NumericalAnalysis.constGammaSteffensenStep`. -/
@[simp, grind =]
theorem constGammaSteffensenStep_of_root {f : ℝ → ℝ} (γ : ℝ) {x : ℝ} (hfx : f x = 0) :
    constGammaSteffensenStep f γ x = x :=
  steffensenStep_of_root hfx

/-- One-step exactness of `PaperLib.NumericalAnalysis.constGammaSteffensenStep` on non-constant
affine functions $t \mapsto a t + b$ ($a \ne 0$). -/
theorem constGammaSteffensenStep_affine {a b : ℝ} (ha : a ≠ 0) (γ x : ℝ) :
    constGammaSteffensenStep (fun t ↦ a * t + b) γ x = -b / a :=
  steffensenStep_affine ha (fun y ↦ γ * y) x

/-- One state transition $(x, \gamma) \mapsto (x - f(x)/\Gamma, -1/\Gamma)$ of the
memory-accelerated Steffensen iteration with
$\Gamma = \mathrm{dslope}(f, x, x + g(\gamma f(x)))$. -/
noncomputable def accelSteffensenNext (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let Γ := steffensenDerivEst f (unifiedSteffensenKernel g p.2) p.1
  (p.1 - f p.1 / Γ, -1 / Γ)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.accelSteffensenNext`. -/
lemma accelSteffensenNext_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    accelSteffensenNext f g p =
      let Γ := steffensenDerivEst f (unifiedSteffensenKernel g p.2) p.1
      (p.1 - f p.1 / Γ, -1 / Γ) := by rfl

/-- Full state $(x_n, \gamma_n)$ at step $n$ of the memory-accelerated Steffensen scheme. -/
noncomputable def accelSteffensenState (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) : ℝ × ℝ :=
  (accelSteffensenNext f g)^[n] (x₀, γ₀)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.accelSteffensenState`. -/
lemma accelSteffensenState_def (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenState f g x₀ γ₀ n = (accelSteffensenNext f g)^[n] (x₀, γ₀) := by rfl

/-- Initial state $(x_0, \gamma_0)$ of `PaperLib.NumericalAnalysis.accelSteffensenState`. -/
@[simp, grind =]
theorem accelSteffensenState_zero (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) :
    accelSteffensenState f g x₀ γ₀ 0 = (x₀, γ₀) := by rfl

/-- Recursive transition identity for `PaperLib.NumericalAnalysis.accelSteffensenState`. -/
@[simp, grind =]
theorem accelSteffensenState_succ (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenState f g x₀ γ₀ (n + 1) =
      accelSteffensenNext f g (accelSteffensenState f g x₀ γ₀ n) :=
  Function.iterate_succ_apply' (accelSteffensenNext f g) n (x₀, γ₀)

/-- Primary iterate $x_n$ extracted from `PaperLib.NumericalAnalysis.accelSteffensenState`. -/
noncomputable def accelSteffensenIter (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) : ℝ :=
  (accelSteffensenState f g x₀ γ₀ n).1

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.accelSteffensenIter`. -/
lemma accelSteffensenIter_def (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenIter f g x₀ γ₀ n = (accelSteffensenState f g x₀ γ₀ n).1 := by rfl

/-- Memory gain parameter $\gamma_n$ extracted from
`PaperLib.NumericalAnalysis.accelSteffensenState`. -/
noncomputable def accelSteffensenGamma (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) : ℝ :=
  (accelSteffensenState f g x₀ γ₀ n).2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.accelSteffensenGamma`. -/
lemma accelSteffensenGamma_def (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenGamma f g x₀ γ₀ n = (accelSteffensenState f g x₀ γ₀ n).2 := by rfl

/-- Initial primary iterate $x_0$ of `PaperLib.NumericalAnalysis.accelSteffensenIter`. -/
@[simp, grind =]
theorem accelSteffensenIter_zero (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) :
    accelSteffensenIter f g x₀ γ₀ 0 = x₀ := by rfl

/-- Initial memory gain $\gamma_0$ of `PaperLib.NumericalAnalysis.accelSteffensenGamma`. -/
@[simp, grind =]
theorem accelSteffensenGamma_zero (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) :
    accelSteffensenGamma f g x₀ γ₀ 0 = γ₀ := by rfl

/-- Recursive update formula for the primary iterate $x_{n+1}$ of
`PaperLib.NumericalAnalysis.accelSteffensenIter`. -/
theorem accelSteffensenIter_succ (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenIter f g x₀ γ₀ (n + 1) =
      accelSteffensenIter f g x₀ γ₀ n -
        f (accelSteffensenIter f g x₀ γ₀ n) /
          steffensenDerivEst f
            (unifiedSteffensenKernel g (accelSteffensenGamma f g x₀ γ₀ n))
            (accelSteffensenIter f g x₀ γ₀ n) := by
  rw [accelSteffensenIter_def, accelSteffensenState_succ, accelSteffensenNext_def]
  rfl

/-- Equivalence between the primary update of `PaperLib.NumericalAnalysis.accelSteffensenIter` and
`PaperLib.NumericalAnalysis.steffensenStep` with kernel `unifiedSteffensenKernel g γ_n`. -/
theorem accelSteffensenIter_succ_eq_steffensenStep (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenIter f g x₀ γ₀ (n + 1) =
      steffensenStep f
        (unifiedSteffensenKernel g (accelSteffensenGamma f g x₀ γ₀ n))
        (accelSteffensenIter f g x₀ γ₀ n) := by
  rw [accelSteffensenIter_succ, steffensenStep_def]

/-- Recursive update formula for the memory gain $\gamma_{n+1} = -1/\Gamma_n$ of
`PaperLib.NumericalAnalysis.accelSteffensenGamma`. -/
theorem accelSteffensenGamma_succ (f g : ℝ → ℝ) (x₀ γ₀ : ℝ) (n : ℕ) :
    accelSteffensenGamma f g x₀ γ₀ (n + 1) =
      -1 / steffensenDerivEst f
        (unifiedSteffensenKernel g (accelSteffensenGamma f g x₀ γ₀ n))
        (accelSteffensenIter f g x₀ γ₀ n) := by
  rw [accelSteffensenGamma_def, accelSteffensenState_succ, accelSteffensenNext_def]
  rfl

/-- Starting at a simple root $f(x_0) = 0$ ($f'(x_0) \ne 0$) with $g(0) = 0$, the primary
iterates of `PaperLib.NumericalAnalysis.accelSteffensenIter` remain stationary at $x_0$ for all $n$.
-/
theorem accelSteffensenState_of_root {f g : ℝ → ℝ} {x₀ γ₀ : ℝ}
    (hfx : f x₀ = 0) (hg0 : g 0 = 0) (hdfx : deriv f x₀ ≠ 0) (n : ℕ) :
    accelSteffensenIter f g x₀ γ₀ n = x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [accelSteffensenIter_succ, ih]
    have hker : unifiedSteffensenKernel g (accelSteffensenGamma f g x₀ γ₀ n) 0 = 0 := by
      simp [hg0]
    have hdiv : f x₀ / deriv f x₀ = 0 := (div_eq_iff hdfx).2 (by simp [hfx])
    rw [steffensenDerivEst_of_root hfx hker, hdiv, sub_zero]

/-- At a simple root $f(x_0) = 0$ ($f'(x_0) \ne 0$) with $g(0) = 0$, every updated memory gain
$\gamma_{n+1}$ equals $-1 / f'(x_0)$. -/
theorem accelSteffensenGamma_of_root_succ {f g : ℝ → ℝ} {x₀ γ₀ : ℝ}
    (hfx : f x₀ = 0) (hg0 : g 0 = 0) (hdfx : deriv f x₀ ≠ 0) (n : ℕ) :
    accelSteffensenGamma f g x₀ γ₀ (n + 1) = -1 / deriv f x₀ := by
  rw [accelSteffensenGamma_succ, accelSteffensenState_of_root hfx hg0 hdfx n]
  have hker : unifiedSteffensenKernel g (accelSteffensenGamma f g x₀ γ₀ n) 0 = 0 := by
    simp [hg0]
  rw [steffensenDerivEst_of_root hfx hker]

end AcceleratedSteffensen

section MultidimensionalSteffensen

/-- Coordinate divided-difference partial derivative estimate of $f_i$ with respect to $x_j$
at step size $g(f_i(x))$: $\mathrm{dslope}(t \mapsto f_i(\mathrm{update}(x, j, t)), x_j,
x_j + g(f_i(x)))$. -/
noncomputable def steffensenPartialEst {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (i j : Fin k) (x : Fin k → ℝ) : ℝ :=
  dslope (fun t ↦ f (Function.update x j t) i) (x j) (x j + g (f x i))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenPartialEst`. -/
lemma steffensenPartialEst_def {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (i j : Fin k) (x : Fin k → ℝ) :
    steffensenPartialEst f g i j x =
      dslope (fun t ↦ f (Function.update x j t) i) (x j) (x j + g (f x i)) := by rfl

/-- Off-diagonal quotient formula for `PaperLib.NumericalAnalysis.steffensenPartialEst` whenever
$g(f_i(x)) \ne 0$. -/
theorem steffensenPartialEst_of_ne {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {g : ℝ → ℝ} {i j : Fin k} {x : Fin k → ℝ} (h : g (f x i) ≠ 0) :
    steffensenPartialEst f g i j x =
      (f (Function.update x j (x j + g (f x i))) i - f x i) / g (f x i) := by
  rw [steffensenPartialEst_def, dslope_add_of_ne h, Function.update_eq_self]

/-- At a root $f(x) = 0$ with $g(0) = 0$, `PaperLib.NumericalAnalysis.steffensenPartialEst` equals
the coordinate partial derivative $\partial_j f_i(x)$. -/
theorem steffensenPartialEst_of_root {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {g : ℝ → ℝ} {i j : Fin k} {x : Fin k → ℝ} (hfx : f x = 0) (hg0 : g 0 = 0) :
    steffensenPartialEst f g i j x = deriv (fun t ↦ f (Function.update x j t) i) (x j) := by
  have hfxi : f x i = 0 := congr_fun hfx i
  rw [steffensenPartialEst_def, hfxi, hg0, add_zero, dslope_same]

/-- Derivative-free Steffensen Jacobian matrix with $(i, j)$-entry
`steffensenPartialEst f g i j x`. -/
noncomputable def steffensenJacobian {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ steffensenPartialEst f g i j x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenJacobian`. -/
lemma steffensenJacobian_def {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x : Fin k → ℝ) :
    steffensenJacobian f g x = Matrix.of fun i j ↦ steffensenPartialEst f g i j x := by rfl

/-- Entrywise evaluation of `PaperLib.NumericalAnalysis.steffensenJacobian`. -/
@[simp, grind =]
lemma steffensenJacobian_apply {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x : Fin k → ℝ) (i j : Fin k) :
    steffensenJacobian f g x i j = steffensenPartialEst f g i j x := by rfl

/-- At a differentiable root $f(x) = 0$ with $g(0) = 0$,
`PaperLib.NumericalAnalysis.steffensenJacobian` coincides with the exact coordinate Jacobian
`NumericalAnalysis.jacobianMatrix`. -/
theorem steffensenJacobian_eq_jacobian_of_root {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {g : ℝ → ℝ} {x : Fin k → ℝ} (hf : DifferentiableAt ℝ f x)
    (hfx : f x = 0) (hg0 : g 0 = 0) :
    steffensenJacobian f g x = jacobianMatrix f x := by
  ext i j
  rw [steffensenJacobian_apply, steffensenPartialEst_of_root hfx hg0, jacobianMatrix_apply]
  have h1 : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa using hf.hasFDerivAt
  have h2 : HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) :=
    hasDerivAt_update x j (x j)
  have hproj : HasFDerivAt (fun v : Fin k → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) i)
      (f (Function.update x j (x j))) :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) i |>.hasFDerivAt
  exact (hproj.comp_hasDerivAt (x j) (h1.comp_hasDerivAt (x j) h2)).deriv

/-- On an affine system $y \mapsto A y - b$, `PaperLib.NumericalAnalysis.steffensenJacobian` equals
$A$ identically for every point $x$ and perturbation $g$. -/
theorem steffensenJacobian_linear {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (g : ℝ → ℝ) (x : Fin k → ℝ) :
    steffensenJacobian (fun y : Fin k → ℝ ↦ A *ᵥ y - b) g x = A := by
  ext i j
  rw [steffensenJacobian_apply, steffensenPartialEst_def]
  simpa [Matrix.mulVec_eq_sum, mul_comm] using
    dslope_linear_update (A i) (b i) x j (g ((A *ᵥ x - b) i))

/-- One Newton–Steffensen step $x - J_g(x)^{-1} f(x)$ for nonlinear systems on $\mathbb{R}^k$. -/
noncomputable def steffensenSystemStep {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x : Fin k → ℝ) : Fin k → ℝ :=
  x - (steffensenJacobian f g x)⁻¹ *ᵥ f x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenSystemStep`. -/
lemma steffensenSystemStep_def {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x : Fin k → ℝ) :
    steffensenSystemStep f g x = x - (steffensenJacobian f g x)⁻¹ *ᵥ f x := by rfl

/-- Any root $f(x) = 0$ is fixed by `PaperLib.NumericalAnalysis.steffensenSystemStep`. -/
@[simp, grind =]
theorem steffensenSystemStep_of_root {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {g : ℝ → ℝ} {x : Fin k → ℝ} (hfx : f x = 0) :
    steffensenSystemStep f g x = x := by
  rw [steffensenSystemStep_def, hfx, Matrix.mulVec_zero, sub_zero]

/-- One-step exactness of `PaperLib.NumericalAnalysis.steffensenSystemStep` on any invertible affine
system $y \mapsto A y - b$ ($\det A \in \mathbb{R}^\times$). -/
theorem steffensenSystemStep_linear {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A.det) (b : Fin k → ℝ) (g : ℝ → ℝ) (x : Fin k → ℝ) :
    steffensenSystemStep (fun y : Fin k → ℝ ↦ A *ᵥ y - b) g x = A⁻¹ *ᵥ b := by
  rw [steffensenSystemStep_def, steffensenJacobian_linear, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  abel

/-- Iterated trajectory of `PaperLib.NumericalAnalysis.steffensenSystemStep` starting at $x_0$. -/
noncomputable def steffensenSystemIter {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) (n : ℕ) : Fin k → ℝ :=
  (steffensenSystemStep f g)^[n] x₀

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenSystemIter`. -/
lemma steffensenSystemIter_def {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) (n : ℕ) :
    steffensenSystemIter f g x₀ n = (steffensenSystemStep f g)^[n] x₀ := by rfl

/-- Initial iterate $x_0$ of `PaperLib.NumericalAnalysis.steffensenSystemIter`. -/
@[simp, grind =]
theorem steffensenSystemIter_zero {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) :
    steffensenSystemIter f g x₀ 0 = x₀ := by rfl

/-- Recursive step identity for `PaperLib.NumericalAnalysis.steffensenSystemIter`. -/
@[simp, grind =]
theorem steffensenSystemIter_succ {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) (n : ℕ) :
    steffensenSystemIter f g x₀ (n + 1) =
      steffensenSystemStep f g (steffensenSystemIter f g x₀ n) :=
  Function.iterate_succ_apply' (steffensenSystemStep f g) n x₀

/-- Starting at a root $f(x_0) = 0$, all iterates of
`PaperLib.NumericalAnalysis.steffensenSystemIter` remain stationary at $x_0$. -/
theorem steffensenSystemIter_of_root {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {g : ℝ → ℝ} {x₀ : Fin k → ℝ} (hfx : f x₀ = 0) (n : ℕ) :
    steffensenSystemIter f g x₀ n = x₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [steffensenSystemIter_succ, ih, steffensenSystemStep_of_root hfx]

/-- Scalar component evaluation count $k^2 + k$ per iteration of the $k$-dimensional
coordinate-difference Steffensen system solver ($k$ base components plus $k^2$ perturbed
components). -/
def steffensenSystemEvalCount (k : ℕ) : ℕ := k ^ 2 + k

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenSystemEvalCount`. -/
lemma steffensenSystemEvalCount_def (k : ℕ) :
    steffensenSystemEvalCount k = k ^ 2 + k := by rfl

/-- Factored evaluation count $k(k + 1)$ per multidimensional Steffensen step. -/
theorem steffensenSystemEvalCount_eq_mul_add_one (k : ℕ) :
    steffensenSystemEvalCount k = k * (k + 1) := by
  rw [steffensenSystemEvalCount_def]
  ring

/-- Derivative-free Steffensen gradient estimate of a scalar field $f : \mathbb{R}^k \to \mathbb{R}$
with $j$-th component
$\mathrm{dslope}(t \mapsto f(\mathrm{update}(x, j, t)), x_j, x_j + g(f(x)))$. -/
noncomputable def steffensenGradEst {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ dslope (fun t ↦ f (Function.update x j t)) (x j) (x j + g (f x))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.steffensenGradEst`. -/
lemma steffensenGradEst_def {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x : Fin k → ℝ) :
    steffensenGradEst f g x =
      fun j ↦ dslope (fun t ↦ f (Function.update x j t)) (x j) (x j + g (f x)) := by rfl

/-- Componentwise evaluation of `PaperLib.NumericalAnalysis.steffensenGradEst`. -/
@[simp, grind =]
lemma steffensenGradEst_apply {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) :
    steffensenGradEst f g x j =
      dslope (fun t ↦ f (Function.update x j t)) (x j) (x j + g (f x)) := by rfl

/-- Off-diagonal quotient representation of `PaperLib.NumericalAnalysis.steffensenGradEst` whenever
$g(f(x)) \ne 0$. -/
theorem steffensenGradEst_of_ne {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {g : ℝ → ℝ} {x : Fin k → ℝ} (h : g (f x) ≠ 0) :
    steffensenGradEst f g x =
      fun j ↦ (f (Function.update x j (x j + g (f x))) - f x) / g (f x) := by
  ext j
  rw [steffensenGradEst_apply, dslope_add_of_ne h, Function.update_eq_self]

/-- At a root $f(x) = 0$ with $g(0) = 0$, `PaperLib.NumericalAnalysis.steffensenGradEst` recovers
the coordinate partial derivatives of $f$. -/
theorem steffensenGradEst_of_root {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {g : ℝ → ℝ} {x : Fin k → ℝ} (hfx : f x = 0) (hg0 : g 0 = 0) :
    steffensenGradEst f g x =
      fun j ↦ deriv (fun t ↦ f (Function.update x j t)) (x j) := by
  ext j
  rw [steffensenGradEst_apply, hfx, hg0, add_zero, dslope_same]

/-- On any affine functional $y \mapsto \sum_j a_j y_j - b$,
`PaperLib.NumericalAnalysis.steffensenGradEst` equals $a$ identically for every $x$ and $g$. -/
@[simp]
theorem steffensenGradEst_linear {k : ℕ} (a : Fin k → ℝ) (b : ℝ)
    (g : ℝ → ℝ) (x : Fin k → ℝ) :
    steffensenGradEst (fun y : Fin k → ℝ ↦ (∑ j : Fin k, a j * y j) - b) g x = a := by
  ext j
  rw [steffensenGradEst_apply]
  exact dslope_linear_update a b x j (g ((∑ i : Fin k, a i * x i) - b))

/-- Derivative-free Polyak–Steffensen step
$x - \frac{f(x)}{\|\nabla_g f(x)\|_2^2} \nabla_g f(x)$ for scalar equations on $\mathbb{R}^k$. -/
noncomputable def polyakSteffensenStep {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x : Fin k → ℝ) : Fin k → ℝ :=
  x - (f x / ∑ j : Fin k, (steffensenGradEst f g x j) ^ 2) • steffensenGradEst f g x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.polyakSteffensenStep`. -/
lemma polyakSteffensenStep_def {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x : Fin k → ℝ) :
    polyakSteffensenStep f g x =
      x - (f x / ∑ j : Fin k, (steffensenGradEst f g x j) ^ 2) •
        steffensenGradEst f g x := by rfl

/-- Any root $f(x) = 0$ is fixed by `PaperLib.NumericalAnalysis.polyakSteffensenStep`. -/
@[simp, grind =]
theorem polyakSteffensenStep_of_root {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {g : ℝ → ℝ} {x : Fin k → ℝ} (hfx : f x = 0) :
    polyakSteffensenStep f g x = x := by
  rw [polyakSteffensenStep_def, hfx, zero_div, zero_smul, sub_zero]

/-- One-step hyperplane root projection: for any nontrivial affine functional
$f(y) = \sum_j a_j y_j - b$ with $\sum_j a_j^2 \ne 0$, one
`PaperLib.NumericalAnalysis.polyakSteffensenStep`
lands on the exact zero hyperplane $f(x_1) = 0$. -/
theorem polyakSteffensenStep_linear {k : ℕ} (a : Fin k → ℝ) (b : ℝ)
    (ha : ∑ j : Fin k, a j ^ 2 ≠ 0) (g : ℝ → ℝ) (x : Fin k → ℝ) :
    (∑ j : Fin k,
      a j * polyakSteffensenStep (fun y : Fin k → ℝ ↦ (∑ i : Fin k, a i * y i) - b) g x j) -
      b = 0 := by
  rw [polyakSteffensenStep_def, steffensenGradEst_linear]
  have hsum : ∑ j : Fin k,
      a j * (x j - (((∑ i : Fin k, a i * x i) - b) / ∑ i : Fin k, a i ^ 2) * a j) =
      (∑ j : Fin k, a j * x j) -
        (((∑ i : Fin k, a i * x i) - b) / ∑ i : Fin k, a i ^ 2) * ∑ j : Fin k, a j ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  change (∑ j : Fin k,
      a j * (x j - (((∑ i : Fin k, a i * x i) - b) / ∑ i : Fin k, a i ^ 2) * a j)) -
      b = 0
  rw [hsum, div_mul_cancel₀ _ ha]
  ring

/-- Iterated trajectory of `PaperLib.NumericalAnalysis.polyakSteffensenStep` starting at $x_0$. -/
noncomputable def polyakSteffensenIter {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) (n : ℕ) : Fin k → ℝ :=
  (polyakSteffensenStep f g)^[n] x₀

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.polyakSteffensenIter`. -/
lemma polyakSteffensenIter_def {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) (n : ℕ) :
    polyakSteffensenIter f g x₀ n = (polyakSteffensenStep f g)^[n] x₀ := by rfl

/-- Initial iterate $x_0$ of `PaperLib.NumericalAnalysis.polyakSteffensenIter`. -/
@[simp, grind =]
theorem polyakSteffensenIter_zero {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) :
    polyakSteffensenIter f g x₀ 0 = x₀ := by rfl

/-- Recursive step identity for `PaperLib.NumericalAnalysis.polyakSteffensenIter`. -/
@[simp, grind =]
theorem polyakSteffensenIter_succ {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (g : ℝ → ℝ) (x₀ : Fin k → ℝ) (n : ℕ) :
    polyakSteffensenIter f g x₀ (n + 1) =
      polyakSteffensenStep f g (polyakSteffensenIter f g x₀ n) :=
  Function.iterate_succ_apply' (polyakSteffensenStep f g) n x₀

/-- Starting at a root $f(x_0) = 0$, all iterates of
`PaperLib.NumericalAnalysis.polyakSteffensenIter` remain stationary at $x_0$. -/
theorem polyakSteffensenIter_of_root {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {g : ℝ → ℝ} {x₀ : Fin k → ℝ} (hfx : f x₀ = 0) (n : ℕ) :
    polyakSteffensenIter f g x₀ n = x₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [polyakSteffensenIter_succ, ih, polyakSteffensenStep_of_root hfx]

end MultidimensionalSteffensen

section Witnesses

/-- Concrete scalar quadratic witness: for $f(x) = x^2 - 2$ and classical Steffensen
perturbation $g = \mathrm{id}$ starting at $x_0 = 2$, the divided-difference slope is $6$,
one step yields $x_1 = 5 / 3$, and the residual strictly contracts from $2$ to $7 / 9$. -/
private theorem steffensenStep_quadratic_witness :
    steffensenDerivEst (fun x : ℝ ↦ x ^ 2 - 2) id 2 = 6 ∧
      steffensenStep (fun x : ℝ ↦ x ^ 2 - 2) id 2 = 5 / 3 ∧
      |(5 / 3 : ℝ) ^ 2 - 2| < |(2 : ℝ) ^ 2 - 2| := by
  have hne : id ((2 : ℝ) ^ 2 - 2) ≠ 0 := by norm_num
  have hderiv : steffensenDerivEst (fun x : ℝ ↦ x ^ 2 - 2) id 2 = 6 := by
    rw [steffensenDerivEst_of_ne (f := fun x : ℝ ↦ x ^ 2 - 2) hne]
    norm_num
  refine ⟨hderiv, ?_, ?_⟩
  · rw [steffensenStep_def, hderiv]
    norm_num
  · norm_num

/-- Concrete planar witness on $\mathbb{R}^2$: for the affine functional
$f(x) = 3 x_0 + 4 x_1 - 10$ starting at the origin, one
`PaperLib.NumericalAnalysis.polyakSteffensenStep`
projects orthogonally to $(6/5, 8/5)$ and annihilates $f$ in one step. -/
private theorem polyakSteffensenStep_planar_witness :
    polyakSteffensenStep
      (fun y : Fin 2 → ℝ ↦ (∑ i : Fin 2, (![3, 4] : Fin 2 → ℝ) i * y i) - 10)
      id ![0, 0] = ![6 / 5, 8 / 5] ∧
      (∑ i : Fin 2, (![3, 4] : Fin 2 → ℝ) i *
        polyakSteffensenStep
          (fun y : Fin 2 → ℝ ↦ (∑ j : Fin 2, (![3, 4] : Fin 2 → ℝ) j * y j) - 10)
          id ![0, 0] i) - 10 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [polyakSteffensenStep_def, steffensenGradEst_linear]
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  · refine polyakSteffensenStep_linear ![3, 4] 10 ?_ id ![0, 0]
    norm_num [Fin.sum_univ_two]

/-- Concrete planar system witness on $\mathbb{R}^2$: for the nonsingular $2 \times 2$ linear
system with matrix `!![2, 1; 1, 3]` and right-hand side `![5, 5]` starting at $(0, 0)$, one
`PaperLib.NumericalAnalysis.steffensenSystemStep` recovers the exact root $(2, 1)$. -/
private theorem steffensenSystemStep_planar_witness :
    steffensenSystemStep
      (fun y : Fin 2 → ℝ ↦ !![2, 1; 1, 3] *ᵥ y - ![5, 5]) id ![0, 0] = ![2, 1] := by
  have hA : IsUnit (!![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    refine Ne.isUnit ?_
    norm_num [Matrix.det_fin_two]
  rw [steffensenSystemStep_linear hA]
  have hb : (![5, 5] : Fin 2 → ℝ) = !![2, 1; 1, 3] *ᵥ ![2, 1] := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

end Witnesses

end PaperLib.NumericalAnalysis
