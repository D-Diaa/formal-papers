/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Pointwise
import TauCeti.Analysis.Calculus.Gradient

/-!
# Similarity Variables and Blow-Up Carriers for Semilinear Heat Equations

Foundational definitions, parabolic transformation laws, local Hölder seminorms, and explicit
spatially homogeneous ODE blow-up witnesses for subcritical perturbed semilinear heat equations
$$\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$$
on $\mathbb{R}^n \times (0, T)$ under standard Lean axioms:

* the Sobolev-subcritical exponent predicate `IsSobolevSubcritical`, the self-similar ODE blow-up
  constant `blowUpKappa` ($\kappa = (p - 1)^{-1/(p - 1)}$), and the $C^1$ subpower perturbation
  class `IsSubpowerPerturbation`,
* classical slab solutions `IsClassicalPerturbedHeatSolution`, the spatial supremum functional
  `spatialSupNorm`, finite-time $L^\infty$ blow-up `IsFiniteTimeBlowUp`, and localized blow-up
  points `IsBlowUpPoint`,
* the Giga–Kohn similarity profile `similarityProfile` centered at $(b, T)$, its logarithmic time
  change of variables `similarityProfile_neg_log`, spatial shift invariance
  `similarityProfile_shift`, the rescaled similarity PDE `similarityProfile_pde`, and the
  divergence-form weight identity with `TauCeti.PDE.ouGaussian`,
* the local $C^{k, \gamma}(K)$ norm `ckHolderNormOn` on compact subsets $K \subseteq \mathbb{R}^n$
  together with positive homogeneity, subadditivity, and $C^{k + 1}$ mean-value domination on
  convex compact sets,
* the explicit spatially homogeneous blow-up solution `homogeneousKappaBlowUp` for $g = 0$,
  verifying joint satisfiability of `IsClassicalPerturbedHeatSolution`, `IsFiniteTimeBlowUp`,
  `IsBlowUpPoint` at every $b \in \mathbb{R}^n$, and constant similarity profile $\kappa$.

## Main declarations

* `SemilinearHeat.IsSobolevSubcritical`, `SemilinearHeat.isSobolevSubcritical_of_le_two`,
  `SemilinearHeat.isSobolevSubcritical_iff_of_three_le`.
* `SemilinearHeat.blowUpKappa`, `SemilinearHeat.blowUpKappa_pos`,
  `SemilinearHeat.blowUpKappa_rpow_sub_one`, `SemilinearHeat.blowUpKappa_rpow`.
* `SemilinearHeat.IsSubpowerPerturbation`, `SemilinearHeat.isSubpowerPerturbation_zero`,
  `SemilinearHeat.isSubpowerPerturbation_const`.
* `SemilinearHeat.IsClassicalPerturbedHeatSolution`, `SemilinearHeat.spatialSupNorm`,
  `SemilinearHeat.IsFiniteTimeBlowUp`, `SemilinearHeat.IsBlowUpPoint`.
* `SemilinearHeat.similarityProfile`, `SemilinearHeat.similarityProfile_neg_log`,
  `SemilinearHeat.similarityProfile_shift`, `SemilinearHeat.similarityProfile_pde`,
  `SemilinearHeat.gradient_ouGaussian`, `SemilinearHeat.ouGaussian_mul_laplacian_sub_drift`,
  `SemilinearHeat.ouGaussian_mul_deriv_similarityProfile`.
* `SemilinearHeat.ckHolderNormOn`, `SemilinearHeat.ckHolderNormOn_zero_fun`,
  `SemilinearHeat.ckHolderNormOn_const_mul`, `SemilinearHeat.ckHolderNormOn_add_le`,
  `SemilinearHeat.ckHolderNormOn_le_of_contDiff_succ`.
* `SemilinearHeat.homogeneousKappaBlowUp`,
  `SemilinearHeat.isClassicalPerturbedHeatSolution_homogeneousKappaBlowUp`,
  `SemilinearHeat.isFiniteTimeBlowUp_homogeneousKappaBlowUp`,
  `SemilinearHeat.isBlowUpPoint_homogeneousKappaBlowUp`,
  `SemilinearHeat.similarityProfile_homogeneousKappaBlowUp`.
-/

public section

namespace SemilinearHeat

open Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff Gradient Pointwise RealInnerProductSpace Topology

/-! ### Part 1: Subcritical Exponent, ODE Blow-Up Constant, and Subpower Perturbations -/

/-- Sobolev subcriticality of a power nonlinearity $|u|^{p - 1} u$ in spatial dimension $n$:
$1 < p$ and $(n - 2) p < n + 2$. -/
def IsSobolevSubcritical (n : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ ((n : ℝ) - 2) * p < (n : ℝ) + 2

/-- Unapplied propositional equality for `IsSobolevSubcritical`. -/
theorem isSobolevSubcritical_def (n : ℕ) (p : ℝ) :
    IsSobolevSubcritical n p = (1 < p ∧ ((n : ℝ) - 2) * p < (n : ℝ) + 2) := by rfl

@[simp]
theorem isSobolevSubcritical_iff {n : ℕ} {p : ℝ} :
    IsSobolevSubcritical n p ↔ 1 < p ∧ ((n : ℝ) - 2) * p < (n : ℝ) + 2 := by rfl

/-- Every Sobolev-subcritical exponent satisfies $1 < p$. -/
theorem IsSobolevSubcritical.one_lt {n : ℕ} {p : ℝ} (h : IsSobolevSubcritical n p) : 1 < p := h.1

/-- Every Sobolev-subcritical exponent satisfies $(n - 2) p < n + 2$. -/
theorem IsSobolevSubcritical.mul_lt {n : ℕ} {p : ℝ} (h : IsSobolevSubcritical n p) :
    ((n : ℝ) - 2) * p < (n : ℝ) + 2 := h.2

/-- In spatial dimensions $n \le 2$, every superlinear exponent $p > 1$ is Sobolev-subcritical. -/
theorem isSobolevSubcritical_of_le_two {n : ℕ} {p : ℝ} (hn : n ≤ 2) (hp : 1 < p) :
    IsSobolevSubcritical n p := by
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  exact ⟨hp, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- Characterization of `IsSobolevSubcritical` for dimensions $n \le 2$. -/
theorem isSobolevSubcritical_iff_of_le_two {n : ℕ} {p : ℝ} (hn : n ≤ 2) :
    IsSobolevSubcritical n p ↔ 1 < p :=
  ⟨IsSobolevSubcritical.one_lt, isSobolevSubcritical_of_le_two hn⟩

/-- Characterization of `IsSobolevSubcritical` in dimensions $n \ge 3$ via the Sobolev critical
exponent $(n + 2) / (n - 2)$. -/
theorem isSobolevSubcritical_iff_of_three_le {n : ℕ} {p : ℝ} (hn : 3 ≤ n) :
    IsSobolevSubcritical n p ↔ 1 < p ∧ p < ((n : ℝ) + 2) / ((n : ℝ) - 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [isSobolevSubcritical_iff, lt_div_iff₀ (by linarith), mul_comm p]

/-- The spatially homogeneous ODE blow-up profile constant $\kappa(p) = (p - 1)^{-1 / (p - 1)}$. -/
noncomputable def blowUpKappa (p : ℝ) : ℝ :=
  (p - 1) ^ (-(1 / (p - 1)))

/-- Defining formula for `blowUpKappa`. -/
theorem blowUpKappa_def (p : ℝ) : blowUpKappa p = (p - 1) ^ (-(1 / (p - 1))) := by rfl

/-- For $p > 1$, the ODE blow-up constant $\kappa(p)$ is strictly positive. -/
theorem blowUpKappa_pos {p : ℝ} (hp : 1 < p) : 0 < blowUpKappa p := by
  rw [blowUpKappa_def]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hp) _

/-- For $p > 1$, the ODE blow-up constant $\kappa(p)$ is nonnegative. -/
theorem blowUpKappa_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ blowUpKappa p := (blowUpKappa_pos hp).le

/-- For $p > 1$, the ODE blow-up constant $\kappa(p)$ is nonzero. -/
theorem blowUpKappa_ne_zero {p : ℝ} (hp : 1 < p) : blowUpKappa p ≠ 0 := (blowUpKappa_pos hp).ne'

/-- Fundamental algebraic identity $\kappa(p)^{p - 1} = 1 / (p - 1)$ for $p > 1$. -/
theorem blowUpKappa_rpow_sub_one {p : ℝ} (hp : 1 < p) :
    blowUpKappa p ^ (p - 1) = 1 / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [blowUpKappa_def, ← Real.rpow_mul hp1.le]
  have hexp : -(1 / (p - 1)) * (p - 1) = -1 := by field_simp [hp1.ne']
  rw [hexp, Real.rpow_neg_one, one_div]

/-- Equilibrium identity $\kappa(p)^p = \kappa(p) / (p - 1)$ for $p > 1$. -/
theorem blowUpKappa_rpow {p : ℝ} (hp : 1 < p) :
    blowUpKappa p ^ p = blowUpKappa p / (p - 1) := by
  calc
    blowUpKappa p ^ p = blowUpKappa p ^ ((p - 1) + 1) := by congr 1; ring
    _ = blowUpKappa p ^ (p - 1) * blowUpKappa p ^ (1 : ℝ) :=
      Real.rpow_add (blowUpKappa_pos hp) _ _
    _ = blowUpKappa p / (p - 1) := by rw [blowUpKappa_rpow_sub_one hp, Real.rpow_one]; ring

/-- Signed power equilibrium $|\kappa(p)|^{p - 1} \kappa(p) = \kappa(p) / (p - 1)$ for $p > 1$. -/
theorem abs_blowUpKappa_rpow_sub_one_mul {p : ℝ} (hp : 1 < p) :
    |blowUpKappa p| ^ (p - 1) * blowUpKappa p = blowUpKappa p / (p - 1) := by
  rw [abs_of_pos (blowUpKappa_pos hp), blowUpKappa_rpow_sub_one hp]; ring

/-- Subpower $C^1$ perturbation condition relative to $|z|^p$: $g \in C^1(\mathbb{R})$ and for
every $\varepsilon > 0$ there exists $C > 0$ such that $|g(z)| \le \varepsilon |z|^p + C$ for all
$z \in \mathbb{R}$. -/
def IsSubpowerPerturbation (p : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ∀ ε > 0, ∃ C > 0, ∀ z : ℝ, |g z| ≤ ε * |z| ^ p + C

/-- Unapplied propositional equality for `IsSubpowerPerturbation`. -/
theorem isSubpowerPerturbation_def (p : ℝ) (g : ℝ → ℝ) :
    IsSubpowerPerturbation p g =
      (ContDiff ℝ 1 g ∧ ∀ ε > 0, ∃ C > 0, ∀ z : ℝ, |g z| ≤ ε * |z| ^ p + C) := by rfl

@[simp]
theorem isSubpowerPerturbation_iff {p : ℝ} {g : ℝ → ℝ} :
    IsSubpowerPerturbation p g ↔
      ContDiff ℝ 1 g ∧ ∀ ε > 0, ∃ C > 0, ∀ z : ℝ, |g z| ≤ ε * |z| ^ p + C := by rfl

/-- A subpower perturbation is $C^1$ on $\mathbb{R}$. -/
theorem IsSubpowerPerturbation.contDiff {p : ℝ} {g : ℝ → ℝ}
    (hg : IsSubpowerPerturbation p g) : ContDiff ℝ 1 g := hg.1

/-- A subpower perturbation is continuous on $\mathbb{R}$. -/
theorem IsSubpowerPerturbation.continuous {p : ℝ} {g : ℝ → ℝ}
    (hg : IsSubpowerPerturbation p g) : Continuous g := hg.1.continuous

/-- Subpower growth estimate for any $\varepsilon > 0$. -/
theorem IsSubpowerPerturbation.bound {p : ℝ} {g : ℝ → ℝ}
    (hg : IsSubpowerPerturbation p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℝ, |g z| ≤ ε * |z| ^ p + C := hg.2 ε hε

/-- The identically zero perturbation satisfies `IsSubpowerPerturbation p 0` for every $p$. -/
theorem isSubpowerPerturbation_zero (p : ℝ) : IsSubpowerPerturbation p 0 := by
  refine ⟨contDiff_const, fun ε hε ↦ ⟨1, one_pos, fun z ↦ ?_⟩⟩
  simp only [Pi.zero_apply, abs_zero]
  nlinarith [Real.rpow_nonneg (abs_nonneg z) p]

/-- Every constant function $z \mapsto c$ satisfies `IsSubpowerPerturbation p`. -/
theorem isSubpowerPerturbation_const (p c : ℝ) : IsSubpowerPerturbation p (fun _ ↦ c) := by
  refine ⟨contDiff_const, fun ε hε ↦ ⟨|c| + 1, by positivity, fun z ↦ ?_⟩⟩
  nlinarith [Real.rpow_nonneg (abs_nonneg z) p]

/-! ### Part 2: Classical Perturbed Semilinear Heat Solutions and Blow-Up Carriers -/

/-- Classical solution on $\mathbb{R}^n \times [0, T)$ of the perturbed semilinear heat equation
$\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$, bounded on $\mathbb{R}^n \times [0, t_1]$ for
every $t_1 < T$ with uniformly bounded spatial derivatives up to order $2$ and time derivative on
compact interior time subintervals $[t_0, t_1] \subset (0, T)$. -/
structure IsClassicalPerturbedHeatSolution {n : ℕ} (p : ℝ) (g : ℝ → ℝ) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  /-- Positivity of the maximal slab time $T > 0$. -/
  T_pos : 0 < T
  /-- Joint continuity of $(x, t) \mapsto u(x, t)$ on $\mathbb{R}^n \times [0, T)$. -/
  continuousOn_slab : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T)
  /-- Spatial $C^2$ regularity at every interior time $t \in (0, T)$. -/
  contDiff_space : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t)
  /-- Pointwise differentiability in time at every $(x, t) \in \mathbb{R}^n \times (0, T)$. -/
  differentiableAt_time :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun τ ↦ u x τ) t
  /-- Uniform $L^\infty$ bound on $\mathbb{R}^n \times [0, t_1]$ for every $t_1 \in [0, T)$. -/
  bdd_on_subintervals :
    ∀ t₁ ∈ Set.Ico 0 T, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), |u x t| ≤ M
  /-- Uniform bounds on $\nabla_x u$, $D_x^2 u$, and $\partial_t u$ on
  $\mathbb{R}^n \times [t_0, t_1]$ for $0 < t_0 \le t_1 < T$. -/
  bdd_derivs_on_compact_time :
    ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → t₁ < T →
      ∃ M ≥ 0, ∀ t ∈ Set.Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖∇ (fun z ↦ u z t) x‖ ≤ M ∧
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x‖ ≤ M ∧
          |deriv (fun τ ↦ u x τ) t| ≤ M
  /-- Pointwise validity of $\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$ on
  $\mathbb{R}^n \times (0, T)$. -/
  pde_eq :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo 0 T,
      deriv (fun τ ↦ u x τ) t =
        Δ (fun z ↦ u z t) x + |u x t| ^ (p - 1) * u x t + g (u x t)

/-- Spatial supremum norm $\sup_{x \in \mathbb{R}^n} |f(x)|$ of a scalar function on
$\mathbb{R}^n$. -/
noncomputable def spatialSupNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

/-- Defining formula for `spatialSupNorm`. -/
theorem spatialSupNorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialSupNorm f = sSup (Set.range fun x ↦ |f x|) := by rfl

/-- `spatialSupNorm` is always nonnegative. -/
theorem spatialSupNorm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ spatialSupNorm f := by
  rw [spatialSupNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg (f x))

@[simp]
theorem spatialSupNorm_const {n : ℕ} (c : ℝ) :
    spatialSupNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = |c| := by
  rw [spatialSupNorm_def, Set.range_const, csSup_singleton]

@[simp]
theorem spatialSupNorm_zero (n : ℕ) :
    spatialSupNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  change spatialSupNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0
  rw [spatialSupNorm_const, abs_zero]

/-- Pointwise domination by `spatialSupNorm` when $|f|$ is bounded above on $\mathbb{R}^n$. -/
theorem le_spatialSupNorm_of_bdd {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x|)) (x : EuclideanSpace ℝ (Fin n)) :
    |f x| ≤ spatialSupNorm f := by
  rw [spatialSupNorm_def]; exact le_csSup hbdd (Set.mem_range_self x)

/-- Upper bound on `spatialSupNorm` from a uniform pointwise bound on $|f|$. -/
theorem spatialSupNorm_le_of_forall_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : spatialSupNorm f ≤ M := by
  rw [spatialSupNorm_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hM x)

/-- Least-upper-bound characterization of `spatialSupNorm` for bounded functions on
$\mathbb{R}^n$. -/
theorem spatialSupNorm_le_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x|)) {M : ℝ} :
    spatialSupNorm f ≤ M ↔ ∀ x, |f x| ≤ M := by
  rw [spatialSupNorm_def, csSup_le_iff hbdd (Set.range_nonempty _)]; simp

/-- At every slab time $t \in [0, T)$, $|u(\cdot, t)|$ is bounded above on $\mathbb{R}^n$. -/
theorem IsClassicalPerturbedHeatSolution.bddAbove_abs {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    BddAbove (Set.range fun x ↦ |u x t|) := by
  rcases hu.bdd_on_subintervals t ht with ⟨M, _, hM⟩
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM t ⟨ht.1, le_rfl⟩ x⟩

/-- Pointwise bound $|u(x, t)| \le \|u(\cdot, t)\|_{L^\infty(\mathbb{R}^n)}$ for a classical
solution at $t \in [0, T)$. -/
theorem IsClassicalPerturbedHeatSolution.le_spatialSupNorm {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u) {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n)) :
    |u x t| ≤ spatialSupNorm (fun z ↦ u z t) :=
  le_spatialSupNorm_of_bdd (hu.bddAbove_abs ht) x

/-- Supremum characterization of `spatialSupNorm` for a classical solution at $t \in [0, T)$. -/
theorem IsClassicalPerturbedHeatSolution.spatialSupNorm_le_iff {n : ℕ} {p : ℝ} {g : ℝ → ℝ}
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u) {t : ℝ} (ht : t ∈ Set.Ico 0 T) {M : ℝ} :
    spatialSupNorm (fun z ↦ u z t) ≤ M ↔ ∀ x, |u x t| ≤ M :=
  SemilinearHeat.spatialSupNorm_le_iff (hu.bddAbove_abs ht)

/-- Finite-time $L^\infty(\mathbb{R}^n)$ blow-up at $T > 0$:
$\lim_{t \to T^-} \|u(\cdot, t)\|_{L^\infty(\mathbb{R}^n)} = +\infty$. -/
def IsFiniteTimeBlowUp {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  0 < T ∧ Filter.Tendsto (fun t ↦ spatialSupNorm (fun x ↦ u x t)) (𝓝[<] T) Filter.atTop

/-- Unapplied propositional equality for `IsFiniteTimeBlowUp`. -/
theorem isFiniteTimeBlowUp_def {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsFiniteTimeBlowUp T u =
      (0 < T ∧ Filter.Tendsto (fun t ↦ spatialSupNorm (fun x ↦ u x t)) (𝓝[<] T) Filter.atTop) := by
  rfl

@[simp]
theorem isFiniteTimeBlowUp_iff {n : ℕ} {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsFiniteTimeBlowUp T u ↔
      0 < T ∧ Filter.Tendsto (fun t ↦ spatialSupNorm (fun x ↦ u x t)) (𝓝[<] T) Filter.atTop := by
  rfl

/-- Positivity of the blow-up time $T$. -/
theorem IsFiniteTimeBlowUp.T_pos {n : ℕ} {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h : IsFiniteTimeBlowUp T u) : 0 < T := h.1

/-- Divergence of `spatialSupNorm` as $t \to T^-$. -/
theorem IsFiniteTimeBlowUp.tendsto {n : ℕ} {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h : IsFiniteTimeBlowUp T u) :
    Filter.Tendsto (fun t ↦ spatialSupNorm (fun x ↦ u x t)) (𝓝[<] T) Filter.atTop := h.2

/-- Blow-up point $b \in \mathbb{R}^n$ at time $T$: existence of a sequence
$(x_k, t_k) \in \mathbb{R}^n \times [0, T)$ with $x_k \to b$, $t_k \to T$, and
$|u(x_k, t_k)| \to +\infty$. -/
def IsBlowUpPoint {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (x_seq : ℕ → EuclideanSpace ℝ (Fin n)) (t_seq : ℕ → ℝ),
    (∀ k, t_seq k ∈ Set.Ico 0 T) ∧
      Filter.Tendsto x_seq Filter.atTop (𝓝 b) ∧
      Filter.Tendsto t_seq Filter.atTop (𝓝 T) ∧
      Filter.Tendsto (fun k ↦ |u (x_seq k) (t_seq k)|) Filter.atTop Filter.atTop

/-- Unapplied propositional equality for `IsBlowUpPoint`. -/
theorem isBlowUpPoint_def {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsBlowUpPoint T u b =
      ∃ (x_seq : ℕ → EuclideanSpace ℝ (Fin n)) (t_seq : ℕ → ℝ),
        (∀ k, t_seq k ∈ Set.Ico 0 T) ∧
          Filter.Tendsto x_seq Filter.atTop (𝓝 b) ∧
          Filter.Tendsto t_seq Filter.atTop (𝓝 T) ∧
          Filter.Tendsto (fun k ↦ |u (x_seq k) (t_seq k)|) Filter.atTop Filter.atTop := by rfl

@[simp]
theorem isBlowUpPoint_iff {n : ℕ} {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n)} :
    IsBlowUpPoint T u b ↔
      ∃ (x_seq : ℕ → EuclideanSpace ℝ (Fin n)) (t_seq : ℕ → ℝ),
        (∀ k, t_seq k ∈ Set.Ico 0 T) ∧
          Filter.Tendsto x_seq Filter.atTop (𝓝 b) ∧
          Filter.Tendsto t_seq Filter.atTop (𝓝 T) ∧
          Filter.Tendsto (fun k ↦ |u (x_seq k) (t_seq k)|) Filter.atTop Filter.atTop := by rfl

/-! ### Part 3: Similarity Variables, PDE Transformation, and Ornstein–Uhlenbeck Drift Form -/

/-- Giga–Kohn similarity profile centered at $(b, T)$:
$$w_b(y, s) = e^{-s / (p - 1)} u\bigl(b + e^{-s / 2} y,\, T - e^{-s}\bigr).$$ -/
noncomputable def similarityProfile {n : ℕ} (p T : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  Real.exp (-s / (p - 1)) * u (b + Real.exp (-s / 2) • y) (T - Real.exp (-s))

/-- Unapplied defining formula for `similarityProfile`. -/
theorem similarityProfile_def {n : ℕ} (p T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    similarityProfile p T u =
      fun b y s ↦ Real.exp (-s / (p - 1)) * u (b + Real.exp (-s / 2) • y) (T - Real.exp (-s)) := by
  rfl

@[simp]
theorem similarityProfile_apply {n : ℕ} (p T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    similarityProfile p T u b y s =
      Real.exp (-s / (p - 1)) * u (b + Real.exp (-s / 2) • y) (T - Real.exp (-s)) := by rfl

/-- For $T > 0$, the logarithmic time threshold $s > -\log T$ maps $s$ into the open slab interval
$T - e^{-s} \in (0, T)$. -/
theorem sub_exp_neg_mem_Ioo {T s : ℝ} (hT : 0 < T) (hs : -Real.log T < s) :
    T - Real.exp (-s) ∈ Set.Ioo 0 T := by
  have hlt : Real.exp (-s) < T := by
    rw [← Real.exp_log hT]; exact Real.exp_lt_exp.mpr (by linarith)
  exact ⟨sub_pos.mpr hlt, sub_lt_self T (Real.exp_pos (-s))⟩

/-- Expression of `similarityProfile` in original time $t < T$ at $s = -\log(T - t)$:
$$w_b\bigl(y, -\log(T - t)\bigr)
  = (T - t)^{1 / (p - 1)} u\bigl(b + \sqrt{T - t}\, y,\, t\bigr).$$ -/
theorem similarityProfile_neg_log {n : ℕ} {p T t : ℝ} (hp : 1 < p) (ht : t < T)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    similarityProfile p T u b y (-Real.log (T - t)) =
      (T - t) ^ (1 / (p - 1)) * u (b + Real.sqrt (T - t) • y) t := by
  have hd : 0 < T - t := sub_pos.mpr ht
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [similarityProfile_apply]
  have htime : T - Real.exp (- -Real.log (T - t)) = t := by rw [neg_neg, Real.exp_log hd]; ring
  have hspace : Real.exp (- -Real.log (T - t) / 2) = Real.sqrt (T - t) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd]; ring_nf
  have hamp : Real.exp (- -Real.log (T - t) / (p - 1)) = (T - t) ^ (1 / (p - 1)) := by
    apply Real.rpow_left_injOn hp1.ne' (Real.exp_pos _).le (Real.rpow_nonneg hd.le _)
    dsimp only
    rw [← Real.exp_mul, ← Real.rpow_mul hd.le]
    have h1 : (- -Real.log (T - t) / (p - 1)) * (p - 1) = Real.log (T - t) := by
      field_simp [hp1.ne']
    rw [h1, one_div_mul_cancel hp1.ne', Real.exp_log hd, Real.rpow_one]
  rw [htime, hspace, hamp]

/-- Spatial center-shift identity $w_b(y, s) = w_{b + e^{-s/2} y}(0, s)$. -/
theorem similarityProfile_shift {n : ℕ} (p T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    similarityProfile p T u b y s =
      similarityProfile p T u (b + Real.exp (-s / 2) • y) 0 s := by
  simp [similarityProfile_apply]

private lemma tendsto_sum_nhds_zero {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_clm_le_sum_stdBasis {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ≤
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        |L (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)| := by
  let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  refine ContinuousLinearMap.opNorm_le_bound L
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) fun z ↦ ?_
  have hz : ∑ i, (e.repr z).ofLp i • e i = z := e.sum_repr z
  calc
    ‖L z‖ = |L (∑ i, (e.repr z).ofLp i • e i)| := by rw [hz, Real.norm_eq_abs]
    _ = |∑ i, (e.repr z).ofLp i * L (e i)| := by simp [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i, |(e.repr z).ofLp i| * |L (e i)| := by
      have habs := Finset.abs_sum_le_sum_abs (fun i ↦ (e.repr z).ofLp i * L (e i)) Finset.univ
      simpa only [abs_mul] using habs
    _ ≤ ∑ i, ‖z‖ * |L (e i)| := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by rw [e.repr_apply_apply]; simpa [e.norm_eq_one i] using abs_real_inner_le_norm (e i) z)
      (abs_nonneg _)
    _ = (∑ i, |L (e i)|) * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma taylor_space_sub_fderiv_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (x v : EuclideanSpace ℝ (Fin n)) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ M * ‖v‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hd2f : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f z - fderiv ℝ f x z
  have hdG : ∀ z ∈ segment ℝ x (x + v), DifferentiableAt ℝ G z :=
    fun z _ ↦ hdf.differentiableAt.sub (fderiv ℝ f x).differentiableAt
  have hbound : ∀ z ∈ segment ℝ x (x + v), ‖fderiv ℝ G z‖ ≤ M * ‖v‖ := by
    intro z hz
    have hfderivG : HasFDerivAt G (fderiv ℝ f z - fderiv ℝ f x) z :=
      hdf.differentiableAt.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
    rw [hfderivG.fderiv]
    have hmv : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖z - x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hd2f w)
        (fun w _ ↦ hM w) convex_univ (mem_univ x) (mem_univ z)
    have hseg : ‖z - x‖ ≤ ‖v‖ := by
      rcases hz with ⟨a, b, _, hb, hab, rfl⟩
      have hzx : a • x + b • (x + v) - x = b • v := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
      rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      nlinarith [norm_nonneg v]
    exact hmv.trans (mul_le_mul_of_nonneg_left hseg hM0)
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le hdG hbound
    (convex_segment x (x + v)) (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  have hGdiff : G (x + v) - G x = f (x + v) - f x - fderiv ℝ f x v := by
    simp only [G, map_add]; ring
  rw [hGdiff, Real.norm_eq_abs, add_sub_cancel_left] at hdiff
  simpa [sq, mul_assoc] using hdiff

private lemma tendsto_fderiv_space_of_classical {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) :
    Filter.Tendsto
      (fun t ↦ ‖fderiv ℝ (fun w ↦ u w t) x₀ - fderiv ℝ (fun w ↦ u w t₀) x₀‖)
      (𝓝 t₀) (𝓝 0) := by
  have ht0_pos : 0 < t₀ := ht₀.1
  have ht0_lt : t₀ < T := ht₀.2
  let t_a : ℝ := t₀ / 2
  let t_b : ℝ := (t₀ + T) / 2
  have hta0 : 0 < t_a := by dsimp [t_a]; linarith
  have htat0 : t_a < t₀ := by dsimp [t_a]; linarith
  have ht0tb : t₀ < t_b := by dsimp [t_b]; linarith
  have htbT : t_b < T := by dsimp [t_b]; linarith
  rcases hu.bdd_derivs_on_compact_time t_a t_b hta0 (htat0.le.trans ht0tb.le) htbT with
    ⟨M, hM0, hM⟩
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto
        (fun t ↦ |fderiv ℝ (fun w ↦ u w t) x₀ v - fderiv ℝ (fun w ↦ u w t₀) x₀ v|)
        (𝓝 t₀) (𝓝 0) := by
    intro v
    rw [Metric.tendsto_nhds]
    intro ε hε
    let h : ℝ := ε / (4 * (M * ‖v‖ ^ 2 + 1))
    have hh : 0 < h := by dsimp [h]; positivity
    have hMh : M * ‖v‖ ^ 2 * h ≤ ε / 4 := by
      have hden : 0 < 4 * (M * ‖v‖ ^ 2 + 1) := by positivity
      have heq : M * ‖v‖ ^ 2 * h = M * ‖v‖ ^ 2 * ε / (4 * (M * ‖v‖ ^ 2 + 1)) := by
        dsimp [h]; ring
      rw [heq, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]; nlinarith
    let q : ℝ → ℝ := fun t ↦ (u (x₀ + h • v) t - u x₀ t) / h
    have hq_cont : ContinuousAt q t₀ :=
      (((hu.differentiableAt_time (x₀ + h • v) t₀ ht₀).continuousAt.sub
        (hu.differentiableAt_time x₀ t₀ ht₀).continuousAt).div_const h)
    filter_upwards [Icc_mem_nhds htat0 ht0tb,
      hq_cont.tendsto (Metric.ball_mem_nhds (q t₀) (half_pos hε))] with t htIcc hqt
    have hqt' : |q t - q t₀| < ε / 2 := by simpa [Real.dist_eq] using hqt
    have htIoo : t ∈ Set.Ioo 0 T := ⟨hta0.trans_le htIcc.1, htIcc.2.trans_lt htbT⟩
    have hrem : ∀ τ ∈ Set.Icc t_a t_b, τ ∈ Set.Ioo 0 T →
        |q τ - fderiv ℝ (fun w ↦ u w τ) x₀ v| ≤ M * ‖v‖ ^ 2 * h := by
      intro τ hτIcc hτIoo
      have htay := taylor_space_sub_fderiv_le (hu.contDiff_space τ hτIoo) hM0
        (fun z ↦ (hM τ hτIcc z).2.1) x₀ (h • v)
      have hnorm : ‖h • v‖ ^ 2 = h ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow]
      rw [map_smul, smul_eq_mul, hnorm] at htay
      have hdiv : q τ - fderiv ℝ (fun w ↦ u w τ) x₀ v =
          (u (x₀ + h • v) τ - u x₀ τ - h * fderiv ℝ (fun w ↦ u w τ) x₀ v) / h := by
        dsimp [q]; field_simp [hh.ne']
      rw [hdiv, abs_div, abs_of_pos hh, div_le_iff₀ hh]; nlinarith
    have h1 := hrem t htIcc htIoo
    have h2 := hrem t₀ ⟨htat0.le, ht0tb.le⟩ ht₀
    rw [Real.dist_eq, sub_zero, abs_abs]
    have hsplit : fderiv ℝ (fun w ↦ u w t) x₀ v - fderiv ℝ (fun w ↦ u w t₀) x₀ v =
        (-(q t - fderiv ℝ (fun w ↦ u w t) x₀ v) + (q t - q t₀)) +
          (q t₀ - fderiv ℝ (fun w ↦ u w t₀) x₀ v) := by ring
    have htri1 := abs_add_le (-(q t - fderiv ℝ (fun w ↦ u w t) x₀ v) + (q t - q t₀))
      (q t₀ - fderiv ℝ (fun w ↦ u w t₀) x₀ v)
    have htri2 := abs_add_le (-(q t - fderiv ℝ (fun w ↦ u w t) x₀ v)) (q t - q t₀)
    rw [abs_neg] at htri2
    rw [hsplit]
    linarith
  let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_clm_le_sum_stdBasis _)
    (tendsto_sum_nhds_zero Finset.univ fun i _ ↦ hcoord (e i))

private lemma hasDerivAt_comp_of_classical {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    {xc : ℝ → EuclideanSpace ℝ (Fin n)} {tc : ℝ → ℝ}
    {x' : EuclideanSpace ℝ (Fin n)} {t' s : ℝ}
    (hxc : HasDerivAt xc x' s) (htc : HasDerivAt tc t' s)
    (hts : tc s ∈ Set.Ioo 0 T) :
    HasDerivAt (fun σ ↦ u (xc σ) (tc σ))
      (⟪∇ (fun w ↦ u w (tc s)) (xc s), x'⟫_ℝ + deriv (fun τ ↦ u (xc s) τ) (tc s) * t') s := by
  let x₀ := xc s
  let t₀ := tc s
  let L₀ := fderiv ℝ (fun w ↦ u w t₀) x₀
  have ht0_pos : 0 < t₀ := hts.1
  have ht0_lt : t₀ < T := hts.2
  let t_a : ℝ := t₀ / 2
  let t_b : ℝ := (t₀ + T) / 2
  have hta0 : 0 < t_a := by dsimp [t_a]; linarith
  have htat0 : t_a < t₀ := by dsimp [t_a]; linarith
  have ht0tb : t₀ < t_b := by dsimp [t_b]; linarith
  have htbT : t_b < T := by dsimp [t_b]; linarith
  rcases hu.bdd_derivs_on_compact_time t_a t_b hta0 (htat0.le.trans ht0tb.le) htbT with
    ⟨M, hM0, hM⟩
  let R : ℝ → ℝ := fun σ ↦ u (xc σ) (tc σ) - u x₀ (tc σ) - L₀ (xc σ - x₀)
  have hR : HasDerivAt R 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    have hR0 : R s = 0 := by simp [R, x₀]
    simp only [hR0, smul_zero, sub_zero]
    let φ : ℝ → ℝ := fun σ ↦ M * ‖xc σ - x₀‖ + ‖fderiv ℝ (fun w ↦ u w (tc σ)) x₀ - L₀‖
    have hφ0 : Filter.Tendsto φ (𝓝 s) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun σ ↦ M * ‖xc σ - x₀‖) (𝓝 s) (𝓝 0) := by
        simpa [x₀] using (hxc.continuousAt.tendsto.sub_const x₀).norm.const_mul M
      have h2 : Filter.Tendsto (fun σ ↦ ‖fderiv ℝ (fun w ↦ u w (tc σ)) x₀ - L₀‖) (𝓝 s) (𝓝 0) :=
        (tendsto_fderiv_space_of_classical hu x₀ hts).comp htc.continuousAt.tendsto
      simpa [φ] using h1.add h2
    have hbound : ∀ᶠ σ in 𝓝 s, ‖R σ‖ ≤ 1 * ‖φ σ * ‖xc σ - x₀‖‖ := by
      filter_upwards [htc.continuousAt.tendsto (Icc_mem_nhds htat0 ht0tb)] with σ hσIcc
      have hσIoo : tc σ ∈ Set.Ioo 0 T := ⟨hta0.trans_le hσIcc.1, hσIcc.2.trans_lt htbT⟩
      have htay := taylor_space_sub_fderiv_le (hu.contDiff_space (tc σ) hσIoo) hM0
        (fun z ↦ (hM (tc σ) hσIcc z).2.1) x₀ (xc σ - x₀)
      rw [add_sub_cancel] at htay
      have hsplit : R σ =
          (u (xc σ) (tc σ) - u x₀ (tc σ) - fderiv ℝ (fun w ↦ u w (tc σ)) x₀ (xc σ - x₀)) +
            (fderiv ℝ (fun w ↦ u w (tc σ)) x₀ - L₀) (xc σ - x₀) := by
        dsimp [R]; rw [sub_apply]; ring
      have hφ_nonneg : 0 ≤ φ σ * ‖xc σ - x₀‖ := by dsimp [φ]; positivity
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ_nonneg, hsplit]
      refine (abs_add_le _ _).trans ?_
      have hop : |(fderiv ℝ (fun w ↦ u w (tc σ)) x₀ - L₀) (xc σ - x₀)| ≤
          ‖fderiv ℝ (fun w ↦ u w (tc σ)) x₀ - L₀‖ * ‖xc σ - x₀‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      dsimp [φ]
      nlinarith
    have hxo : (fun σ ↦ xc σ - x₀) =O[𝓝 s] (fun σ ↦ σ - s) :=
      hxc.differentiableAt.hasFDerivAt.isBigO_sub
    have hsmall : (fun σ ↦ φ σ * ‖xc σ - x₀‖) =o[𝓝 s] (fun σ ↦ σ - s) := by
      have hφo : φ =o[𝓝 s] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa [Asymptotics.isLittleO_one_iff] using hφ0
      simpa [one_mul] using hφo.mul_isBigO hxo.norm_left
    exact (Asymptotics.IsBigO.of_bound 1 hbound).trans_isLittleO hsmall
  have hlin : HasDerivAt (fun σ ↦ L₀ (xc σ - x₀)) (L₀ x') s :=
    L₀.hasFDerivAt.comp_hasDerivAt s (hxc.sub_const x₀)
  have htime : HasDerivAt (fun σ ↦ u x₀ (tc σ)) (deriv (fun τ ↦ u x₀ τ) t₀ * t') s :=
    (hu.differentiableAt_time x₀ t₀ hts).hasDerivAt.comp s htc
  have hgrad : L₀ x' = ⟪∇ (fun w ↦ u w t₀) x₀, x'⟫_ℝ := by
    have hd : DifferentiableAt ℝ (fun w ↦ u w t₀) x₀ :=
      ((hu.contDiff_space t₀ hts).differentiable (by decide)).differentiableAt
    have huniq := congrArg (fun G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ G x')
      (hd.hasGradientAt.hasFDerivAt.unique hd.hasFDerivAt).symm
    simp [L₀] at huniq ⊢
  have hsum := (hR.add hlin).add htime
  rw [zero_add, hgrad] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ ↦ by dsimp [R, x₀]; ring)

private lemma gradient_const_mul_comp_add_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (α β : ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z ↦ α * f (b + β • z)) y = (α * β) • ∇ f (b + β • y) := by
  have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := hasFDerivAt_id y
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ b + β • z)
      (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hid.const_smul β).const_add b
  have hcomp : HasFDerivAt (fun z ↦ f (b + β • z))
      ((fderiv ℝ f (b + β • y)).comp (β • ContinuousLinearMap.id ℝ _)) y :=
    (hf (b + β • y)).hasFDerivAt.comp y hinner
  have hmul : HasFDerivAt (fun z ↦ α * f (b + β • z))
      (α • ((fderiv ℝ f (b + β • y)).comp (β • ContinuousLinearMap.id ℝ _))) y :=
    hcomp.const_mul α
  refine ((hasGradientAt_iff_hasFDerivAt.mpr ?_).unique
    hmul.differentiableAt.hasGradientAt).symm
  refine hmul.congr_fderiv ?_
  ext v
  have hg := (hf (b + β • y)).hasGradientAt.hasFDerivAt.unique (hf (b + β • y)).hasFDerivAt
  have hfv : fderiv ℝ f (b + β • y) v = ⟪∇ f (b + β • y), v⟫_ℝ :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hg.symm
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, toDual_apply_apply, hfv]
  ring

private lemma laplacian_const_mul_comp_add_smul {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    Δ (fun z ↦ α * f (b + β • z)) y = α * β ^ 2 * Δ f (b + β • y) := by
  have hsmul : (fun z ↦ α * f (b + β • z)) = α • fun z ↦ f (β • z + b) := by
    funext z; simp [add_comm b, smul_eq_mul]
  rw [hsmul]
  have hlin : Δ (α • fun z ↦ f (β • z + b)) y = α * Δ (fun z ↦ f (β • z + b)) y := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ (α • fun z ↦ f (β • z + b)) =
        α • fderiv ℝ (fun w ↦ f (β • w + b)) := fderiv_const_smul_field α
    have hf2 : fderiv ℝ (fderiv ℝ (α • fun z ↦ f (β • z + b))) y =
        α • fderiv ℝ (fderiv ℝ (fun w ↦ f (β • w + b))) y := by
      rw [hf1, fderiv_const_smul_field α]; rfl
    rw [hf2, map_smul, smul_eq_mul]
  rw [hlin]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f (x + b)
  have h1 : Δ (fun z ↦ g (β • z)) y = β ^ 2 • Δ g (β • y) :=
    congrFun (TauCeti.laplacian_comp_smul_right β g) y
  have h2 : Δ g (β • y) = Δ f (β • y + b) :=
    congrFun (TauCeti.laplacian_comp_add_right f b) (β • y)
  change α * Δ (fun z ↦ g (β • z)) y = α * β ^ 2 * Δ f (b + β • y)
  rw [h1, h2, add_comm (β • y) b, smul_eq_mul]; ring

/-- Spatial $C^2$ regularity of `similarityProfile` at every $s > -\log T$. -/
theorem similarityProfile_contDiff_space {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : -Real.log T < s) :
    ContDiff ℝ 2 (fun z ↦ similarityProfile p T u b z s) := by
  have ht : T - Real.exp (-s) ∈ Set.Ioo 0 T := sub_exp_neg_mem_Ioo hu.T_pos hs
  have haff : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ b + Real.exp (-s / 2) • z) :=
    contDiff_const.add (contDiff_id.const_smul (Real.exp (-s / 2)))
  have hcomp : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-s / (p - 1)) * u (b + Real.exp (-s / 2) • z) (T - Real.exp (-s))) :=
    contDiff_const.mul ((hu.contDiff_space _ ht).comp haff)
  simpa only [similarityProfile_apply] using hcomp

/-- Exact rescaled similarity PDE transformation: if $u$ is a classical solution of
$\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$ on $\mathbb{R}^n \times [0, T)$ and $p > 1$,
then for every $b, y \in \mathbb{R}^n$ and every $s > -\log T$, $w_b(\cdot, s) \in C^2$,
$w_b(y, \cdot)$ is differentiable at $s$, and
$$\partial_s w_b = \Delta_y w_b - \frac{1}{2} \langle y, \nabla_y w_b \rangle
  - \frac{w_b}{p - 1} + |w_b|^{p - 1} w_b + e^{-p s / (p - 1)} g\bigl(e^{s / (p - 1)} w_b\bigr).$$
-/
theorem similarityProfile_pde {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u) (hp : 1 < p)
    (b y : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : -Real.log T < s) :
    ContDiff ℝ 2 (fun z ↦ similarityProfile p T u b z s) ∧
      DifferentiableAt ℝ (similarityProfile p T u b y) s ∧
      deriv (similarityProfile p T u b y) s =
        Δ (fun z ↦ similarityProfile p T u b z s) y -
          (1 / 2 : ℝ) * ⟪y, ∇ (fun z ↦ similarityProfile p T u b z s) y⟫_ℝ -
          similarityProfile p T u b y s / (p - 1) +
          |similarityProfile p T u b y s| ^ (p - 1) * similarityProfile p T u b y s +
          Real.exp (-p * s / (p - 1)) *
            g (Real.exp (s / (p - 1)) * similarityProfile p T u b y s) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let α : ℝ := Real.exp (-s / (p - 1))
  let β : ℝ := Real.exp (-s / 2)
  let t₀ : ℝ := T - Real.exp (-s)
  let x₀ : EuclideanSpace ℝ (Fin n) := b + β • y
  have ht₀ : t₀ ∈ Set.Ioo 0 T := sub_exp_neg_mem_Ioo hu.T_pos hs
  have hid_s : HasDerivAt (fun σ : ℝ ↦ σ) 1 s := hasDerivAt_id s
  have hα_deriv : HasDerivAt (fun σ : ℝ ↦ Real.exp (-σ / (p - 1)))
      (α * (-1 / (p - 1))) s := by
    have hlin : HasDerivAt (fun σ : ℝ ↦ -σ / (p - 1)) (-1 / (p - 1)) s := by
      simpa [neg_div] using hid_s.neg.div_const (p - 1)
    exact (Real.hasDerivAt_exp (-s / (p - 1))).comp s hlin
  have hβ_deriv : HasDerivAt (fun σ : ℝ ↦ Real.exp (-σ / 2)) (β * (-1 / 2)) s := by
    have hlin : HasDerivAt (fun σ : ℝ ↦ -σ / 2) (-1 / 2) s := by
      simpa [neg_div] using hid_s.neg.div_const 2
    exact (Real.hasDerivAt_exp (-s / 2)).comp s hlin
  have hxc : HasDerivAt (fun σ : ℝ ↦ b + Real.exp (-σ / 2) • y) ((β * (-1 / 2)) • y) s :=
    (hβ_deriv.smul_const y).const_add b
  have htc : HasDerivAt (fun σ : ℝ ↦ T - Real.exp (-σ)) (Real.exp (-s)) s := by
    have hexp : HasDerivAt (fun σ : ℝ ↦ Real.exp (-σ)) (Real.exp (-s) * (-1)) s :=
      (Real.hasDerivAt_exp (-s)).comp s hid_s.neg
    exact (hexp.const_sub T).congr_deriv (by ring)
  have hu_comp := hasDerivAt_comp_of_classical hu hxc htc ht₀
  have hw_deriv : HasDerivAt (similarityProfile p T u b y)
      (α * (-1 / (p - 1)) * u x₀ t₀ +
        α * (⟪∇ (fun w ↦ u w t₀) x₀, (β * (-1 / 2)) • y⟫_ℝ +
          deriv (fun τ ↦ u x₀ τ) t₀ * Real.exp (-s))) s :=
    (hα_deriv.mul hu_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun σ ↦ by simp [similarityProfile_apply])
  refine ⟨similarityProfile_contDiff_space hu b hs, hw_deriv.differentiableAt, ?_⟩
  rw [hw_deriv.deriv, hu.pde_eq x₀ t₀ ht₀]
  have hdf_space : Differentiable ℝ (fun z ↦ u z t₀) :=
    (hu.contDiff_space t₀ ht₀).differentiable (by decide)
  have hw_fn : (fun z ↦ similarityProfile p T u b z s) = fun z ↦ α * u (b + β • z) t₀ := by
    funext z; simp [similarityProfile_apply, α, β, t₀]
  have hgrad_w : ∇ (fun z ↦ similarityProfile p T u b z s) y =
      (α * β) • ∇ (fun w ↦ u w t₀) x₀ := by
    rw [hw_fn]; exact gradient_const_mul_comp_add_smul hdf_space α β b y
  have hlap_w : Δ (fun z ↦ similarityProfile p T u b z s) y =
      α * Real.exp (-s) * Δ (fun w ↦ u w t₀) x₀ := by
    have hβ_sq : β ^ 2 = Real.exp (-s) := by dsimp [β]; rw [sq, ← Real.exp_add]; ring_nf
    rw [hw_fn, laplacian_const_mul_comp_add_smul (fun w ↦ u w t₀) α β b y, hβ_sq]
  have hw_val : similarityProfile p T u b y s = α * u x₀ t₀ := by
    simp [similarityProfile_apply, α, β, x₀, t₀]
  have hpow_w : |similarityProfile p T u b y s| ^ (p - 1) * similarityProfile p T u b y s =
      α * Real.exp (-s) * (|u x₀ t₀| ^ (p - 1) * u x₀ t₀) := by
    have hα_pos : 0 < α := Real.exp_pos _
    have hα_rpow : α ^ (p - 1) = Real.exp (-s) := by
      dsimp [α]; rw [← Real.exp_mul]; congr 1; field_simp [hp1.ne']
    rw [hw_val, abs_mul, abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (abs_nonneg _), hα_rpow]; ring
  have hg_arg : Real.exp (s / (p - 1)) * similarityProfile p T u b y s = u x₀ t₀ := by
    rw [hw_val]
    have hexp1 : Real.exp (s / (p - 1)) * α = 1 := by
      dsimp [α]; rw [← Real.exp_add]
      have h0 : s / (p - 1) + -s / (p - 1) = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      Real.exp (s / (p - 1)) * (α * u x₀ t₀) = (Real.exp (s / (p - 1)) * α) * u x₀ t₀ := by ring
      _ = u x₀ t₀ := by rw [hexp1, one_mul]
  have hg_coeff : Real.exp (-p * s / (p - 1)) = α * Real.exp (-s) := by
    dsimp [α]; rw [← Real.exp_add]; congr 1; field_simp [hp1.ne']; ring
  have hinner_drift : ⟪y, ∇ (fun z ↦ similarityProfile p T u b z s) y⟫_ℝ =
      α * β * ⟪∇ (fun w ↦ u w t₀) x₀, y⟫_ℝ := by
    rw [hgrad_w, real_inner_smul_right, real_inner_comm]
  have hinner_lhs : ⟪∇ (fun w ↦ u w t₀) x₀, (β * (-1 / 2)) • y⟫_ℝ =
      -(1 / 2 : ℝ) * β * ⟪∇ (fun w ↦ u w t₀) x₀, y⟫_ℝ := by
    rw [real_inner_smul_right]; ring
  rw [hlap_w, hinner_drift, hinner_lhs, hpow_w, hg_arg, hg_coeff, hw_val]
  ring

/-- Pointwise time differentiability of `similarityProfile` for $s > -\log T$. -/
theorem similarityProfile_differentiableAt_time {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u) (hp : 1 < p)
    (b y : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : -Real.log T < s) :
    DifferentiableAt ℝ (similarityProfile p T u b y) s :=
  (similarityProfile_pde hu hp b y hs).2.1

/-- Spatial gradient identity $\nabla \rho(y) = -\frac{1}{2} \rho(y) y$ for the normalized
Ornstein–Uhlenbeck Gaussian $\rho = \text{`TauCeti.PDE.ouGaussian`}$. -/
theorem gradient_ouGaussian (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (TauCeti.PDE.ouGaussian n) y = (-(TauCeti.PDE.ouGaussian n y / 2)) • y := by
  let c : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (-1 / 2 : ℝ) / 2 * ‖z‖ ^ 2 + 0
  have hfun : TauCeti.PDE.ouGaussian n = fun z ↦ c * Real.exp (q z) := by
    funext z; rw [TauCeti.PDE.ouGaussian_def]; dsimp [c, q]; congr 2; ring
  have hφ : HasDerivAt (fun r : ℝ ↦ c * Real.exp r) (c * Real.exp (q y)) (q y) := by
    simpa [mul_one] using (Real.hasDerivAt_exp (q y)).const_mul c
  have hquad : HasGradientAt q ((-1 / 2 : ℝ) • y) y :=
    TauCeti.hasGradientAt_mul_norm_sq_add (-1 / 2) 0 y
  have hgrad := (hφ.comp_hasGradientAt hquad).gradient
  change ∇ (TauCeti.PDE.ouGaussian n) y = _
  rw [hfun]
  change ∇ ((fun r : ℝ ↦ c * Real.exp r) ∘ q) y = _
  rw [hgrad, smul_smul]
  congr 1
  dsimp only
  ring

/-- Ornstein–Uhlenbeck divergence-form identity: multiplying the similarity drift-diffusion
operator $\Delta w - \frac{1}{2} \langle y, \nabla w \rangle$ by $\rho(y) = \text{`ouGaussian`}$
yields $\rho(y) \Delta w(y) + \langle \nabla \rho(y), \nabla w(y) \rangle$. -/
theorem ouGaussian_mul_laplacian_sub_drift {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.ouGaussian n y * (Δ w y - (1 / 2 : ℝ) * ⟪y, ∇ w y⟫_ℝ) =
      TauCeti.PDE.ouGaussian n y * Δ w y +
        ⟪∇ (TauCeti.PDE.ouGaussian n) y, ∇ w y⟫_ℝ := by
  rw [gradient_ouGaussian, real_inner_smul_left]; ring

/-- Gaussian-weighted similarity PDE identity pairing `similarityProfile_pde` with
`TauCeti.PDE.ouGaussian`. -/
theorem ouGaussian_mul_deriv_similarityProfile {n : ℕ} {p : ℝ} {g : ℝ → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u) (hp : 1 < p)
    (b y : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : -Real.log T < s) :
    TauCeti.PDE.ouGaussian n y * deriv (similarityProfile p T u b y) s =
      TauCeti.PDE.ouGaussian n y * Δ (fun z ↦ similarityProfile p T u b z s) y +
        ⟪∇ (TauCeti.PDE.ouGaussian n) y, ∇ (fun z ↦ similarityProfile p T u b z s) y⟫_ℝ +
        TauCeti.PDE.ouGaussian n y *
          (-similarityProfile p T u b y s / (p - 1) +
            |similarityProfile p T u b y s| ^ (p - 1) * similarityProfile p T u b y s +
            Real.exp (-p * s / (p - 1)) *
              g (Real.exp (s / (p - 1)) * similarityProfile p T u b y s)) := by
  rw [(similarityProfile_pde hu hp b y hs).2.2]
  have hdr := ouGaussian_mul_laplacian_sub_drift (fun z ↦ similarityProfile p T u b z s) y
  calc
    TauCeti.PDE.ouGaussian n y *
        (Δ (fun z ↦ similarityProfile p T u b z s) y -
          (1 / 2 : ℝ) * ⟪y, ∇ (fun z ↦ similarityProfile p T u b z s) y⟫_ℝ -
          similarityProfile p T u b y s / (p - 1) +
          |similarityProfile p T u b y s| ^ (p - 1) * similarityProfile p T u b y s +
          Real.exp (-p * s / (p - 1)) *
            g (Real.exp (s / (p - 1)) * similarityProfile p T u b y s))
      = TauCeti.PDE.ouGaussian n y *
          (Δ (fun z ↦ similarityProfile p T u b z s) y -
            (1 / 2 : ℝ) * ⟪y, ∇ (fun z ↦ similarityProfile p T u b z s) y⟫_ℝ) +
        TauCeti.PDE.ouGaussian n y *
          (-similarityProfile p T u b y s / (p - 1) +
            |similarityProfile p T u b y s| ^ (p - 1) * similarityProfile p T u b y s +
            Real.exp (-p * s / (p - 1)) *
              g (Real.exp (s / (p - 1)) * similarityProfile p T u b y s)) := by ring
    _ = _ := by rw [hdr]

/-! ### Part 4: Local $C^{k, \gamma}(K)$ Norm on Compact Sets -/

/-- Local $C^{k, \gamma}(K)$ norm on $K \subseteq \mathbb{R}^n$:
$$\sum_{j = 0}^k \sup_{y \in K} \|D^j f(y)\|
  + \sup_{(y_1, y_2) \in K \times K} \frac{\|D^k f(y_1) - D^k f(y_2)\|}{|y_1 - y_2|^\gamma}.$$ -/
noncomputable def ckHolderNormOn {n : ℕ} (k : ℕ) (γ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)) +
    sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) '' (K ×ˢ K))

/-- Unapplied defining formula for `ckHolderNormOn`. -/
theorem ckHolderNormOn_def {n : ℕ} (k : ℕ) (γ : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    ckHolderNormOn k γ K = fun f ↦
      (∑ j ∈ Finset.range (k + 1), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)) +
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) ''
            (K ×ˢ K)) := by rfl

@[simp]
theorem ckHolderNormOn_apply {n : ℕ} (k : ℕ) (γ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ckHolderNormOn k γ K f =
      (∑ j ∈ Finset.range (k + 1), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)) +
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) ''
            (K ×ˢ K)) := by rfl

/-- `ckHolderNormOn` is nonnegative for every $k, \gamma, K, f$. -/
theorem ckHolderNormOn_nonneg {n : ℕ} (k : ℕ) (γ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ ckHolderNormOn k γ K f := by
  rw [ckHolderNormOn_apply]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ?_
  · apply Real.sSup_nonneg
    rintro _ ⟨y, _, rfl⟩
    exact norm_nonneg _
  · apply Real.sSup_nonneg
    rintro _ ⟨p, _, rfl⟩
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg γ)

/-- `ckHolderNormOn` vanishes on the identically zero function. -/
theorem ckHolderNormOn_zero_fun {n : ℕ} (k : ℕ) (γ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    ckHolderNormOn k γ K 0 = 0 := by
  have hzero_it : ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      iteratedFDeriv ℝ m (0 : EuclideanSpace ℝ (Fin n) → ℝ) y = 0 := by
    intro m y
    have h0 : (0 : EuclideanSpace ℝ (Fin n) → ℝ) = (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (zero_smul ℝ _).symm
    have hc : ContDiffAt ℝ m (0 : EuclideanSpace ℝ (Fin n) → ℝ) y := contDiff_const.contDiffAt
    calc
      iteratedFDeriv ℝ m (0 : EuclideanSpace ℝ (Fin n) → ℝ) y
        = iteratedFDeriv ℝ m ((0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n) → ℝ)) y := by rw [← h0]
      _ = (0 : ℝ) • iteratedFDeriv ℝ m (0 : EuclideanSpace ℝ (Fin n) → ℝ) y :=
          iteratedFDeriv_const_smul_apply hc
      _ = 0 := zero_smul ℝ _
  refine le_antisymm ?_ (ckHolderNormOn_nonneg k γ K 0)
  rw [ckHolderNormOn_apply]
  have h1 : (∑ j ∈ Finset.range (k + 1),
      sSup ((fun y ↦ ‖iteratedFDeriv ℝ j (0 : EuclideanSpace ℝ (Fin n) → ℝ) y‖) '' K)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ Real.sSup_le (by rintro _ ⟨y, _, rfl⟩; simp [hzero_it]) le_rfl
  have h2 : sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → ℝ) p.1 -
        iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → ℝ) p.2‖ / dist p.1 p.2 ^ γ) ''
        (K ×ˢ K)) ≤ 0 :=
    Real.sSup_le (by rintro _ ⟨p, _, rfl⟩; simp [hzero_it]) le_rfl
  linarith

/-- Positive scalar homogeneity of `ckHolderNormOn` for $f \in C^k(\mathbb{R}^n)$. -/
theorem ckHolderNormOn_const_mul {n : ℕ} (k : ℕ) (γ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ k f) :
    ckHolderNormOn k γ K (fun y ↦ c * f y) = |c| * ckHolderNormOn k γ K f := by
  have hit : ∀ j ≤ k, ∀ y : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ j (fun z ↦ c * f z) y = c • iteratedFDeriv ℝ j f y := fun j hj y ↦
    iteratedFDeriv_const_smul_apply (a := c) ((hf.of_le (by exact_mod_cast hj)).contDiffAt)
  rw [ckHolderNormOn_apply, ckHolderNormOn_apply, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have himg : ((fun y ↦ ‖iteratedFDeriv ℝ j (fun z ↦ c * f z) y‖) '' K) =
        (|c| • ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)) := by
      ext r
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨‖iteratedFDeriv ℝ j f y‖, ⟨y, hy, rfl⟩, ?_⟩
        dsimp only; rw [hit j hjk y, norm_smul, Real.norm_eq_abs, smul_eq_mul]
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        dsimp only; rw [hit j hjk y, norm_smul, Real.norm_eq_abs, smul_eq_mul]
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  · have himg : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ k (fun z ↦ c * f z) p.1 -
          iteratedFDeriv ℝ k (fun z ↦ c * f z) p.2‖ / dist p.1 p.2 ^ γ) '' (K ×ˢ K)) =
        (|c| • ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) ''
            (K ×ˢ K))) := by
      ext r
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ,
          ⟨p, hp, rfl⟩, ?_⟩
        dsimp only
        rw [hit k le_rfl p.1, hit k le_rfl p.2, ← smul_sub, norm_smul, Real.norm_eq_abs,
          smul_eq_mul, mul_div_assoc]
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        dsimp only
        rw [hit k le_rfl p.1, hit k le_rfl p.2, ← smul_sub, norm_smul, Real.norm_eq_abs,
          smul_eq_mul, mul_div_assoc]
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

private lemma holderQuotient_le_of_convex {n : ℕ} {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKconv : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hp : p ∈ K ×ˢ K) :
    ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ ≤
      sSup ((fun y ↦ ‖iteratedFDeriv ℝ (k + 1) f y‖) '' K) +
        2 * sSup ((fun y ↦ ‖iteratedFDeriv ℝ k f y‖) '' K) := by
  let Mk := sSup ((fun y ↦ ‖iteratedFDeriv ℝ k f y‖) '' K)
  let Msucc := sSup ((fun y ↦ ‖iteratedFDeriv ℝ (k + 1) f y‖) '' K)
  have hMk_bdd : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k f y‖) '' K) :=
    (hK.image ((hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_succ k)).norm)).bddAbove
  have hMs_bdd : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ (k + 1) f y‖) '' K) :=
    (hK.image ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).norm)).bddAbove
  have hMk_le : ∀ y ∈ K, ‖iteratedFDeriv ℝ k f y‖ ≤ Mk := fun y hy ↦ le_csSup hMk_bdd ⟨y, hy, rfl⟩
  have hMs_le : ∀ y ∈ K, ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ Msucc :=
    fun y hy ↦ le_csSup hMs_bdd ⟨y, hy, rfl⟩
  have hMk0 : 0 ≤ Mk := (norm_nonneg _).trans (hMk_le p.1 hp.1)
  have hMs0 : 0 ≤ Msucc := (norm_nonneg _).trans (hMs_le p.1 hp.1)
  by_cases hd0 : dist p.1 p.2 = 0
  · rw [dist_eq_zero.mp hd0, sub_self, norm_zero, zero_div]; linarith
  · have hdpos : 0 < dist p.1 p.2 := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    by_cases hd1 : dist p.1 p.2 ≤ 1
    · have hdiff_k : ∀ y ∈ K, DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y := fun y _ ↦
        hf.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hder_k : ∀ y ∈ K, ‖fderiv ℝ (iteratedFDeriv ℝ k f) y‖ ≤ Msucc := fun y hy ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact hMs_le y hy
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_k hder_k hKconv hp.2 hp.1
      rw [← dist_eq_norm p.1 p.2] at hmv
      have hrpow : dist p.1 p.2 ≤ dist p.1 p.2 ^ γ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdpos hd1 hγ1
      have hdiv : ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ ≤
          Msucc := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hdpos γ)]
        exact hmv.trans (mul_le_mul_of_nonneg_left hrpow hMs0)
      linarith
    · push Not at hd1
      have hrpow1 : 1 ≤ dist p.1 p.2 ^ γ := Real.one_le_rpow hd1.le hγ0
      have htri : ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ ≤ 2 * Mk := by
        have := norm_sub_le (iteratedFDeriv ℝ k f p.1) (iteratedFDeriv ℝ k f p.2)
        linarith [hMk_le p.1 hp.1, hMk_le p.2 hp.2]
      have hdiv : ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ ≤
          2 * Mk := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hdpos γ)]
        nlinarith
      linarith

private lemma bddAbove_holderQuotient_of_isCompact {n : ℕ} {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) ''
        (K ×ˢ K)) := by
  rcases hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) with ⟨R, hKR⟩
  let R' : ℝ := max R 1
  have hKB : K ⊆ Metric.closedBall 0 R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  refine ⟨sSup ((fun y ↦ ‖iteratedFDeriv ℝ (k + 1) f y‖) '' Metric.closedBall 0 R') +
    2 * sSup ((fun y ↦ ‖iteratedFDeriv ℝ k f y‖) '' Metric.closedBall 0 R'), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact holderQuotient_le_of_convex hγ0 hγ1 (isCompact_closedBall 0 R')
    (convex_closedBall 0 R') hf ⟨hKB hp.1, hKB hp.2⟩

/-- Triangle inequality for `ckHolderNormOn` on any compact subset $K \subseteq \mathbb{R}^n$
for $C^{k + 1}$ functions and $0 \le \gamma \le 1$. -/
theorem ckHolderNormOn_add_le {n : ℕ} {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) (hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) g) :
    ckHolderNormOn k γ K (f + g) ≤ ckHolderNormOn k γ K f + ckHolderNormOn k γ K g := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [ckHolderNormOn_apply]
  · rw [ckHolderNormOn_apply, ckHolderNormOn_apply, ckHolderNormOn_apply]
    have hsum_le : ∑ j ∈ Finset.range (k + 1),
          sSup ((fun y ↦ ‖iteratedFDeriv ℝ j (f + g) y‖) '' K) ≤
        (∑ j ∈ Finset.range (k + 1), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)) +
          ∑ j ∈ Finset.range (k + 1), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j g y‖) '' K) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≤ k + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ k)
      have hbf : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K) :=
        (hK.image ((hf.continuous_iteratedFDeriv (by exact_mod_cast hjk)).norm)).bddAbove
      have hbg : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ j g y‖) '' K) :=
        (hK.image ((hg.continuous_iteratedFDeriv (by exact_mod_cast hjk)).norm)).bddAbove
      refine csSup_le (hKne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [iteratedFDeriv_add_apply ((hf.of_le (by exact_mod_cast hjk)).contDiffAt)
        ((hg.of_le (by exact_mod_cast hjk)).contDiffAt)]
      exact (norm_add_le _ _).trans
        (add_le_add (le_csSup hbf ⟨y, hy, rfl⟩) (le_csSup hbg ⟨y, hy, rfl⟩))
    have hhold_le : sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖iteratedFDeriv ℝ k (f + g) p.1 - iteratedFDeriv ℝ k (f + g) p.2‖ / dist p.1 p.2 ^ γ) ''
            (K ×ˢ K)) ≤
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) ''
            (K ×ˢ K)) +
          sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖iteratedFDeriv ℝ k g p.1 - iteratedFDeriv ℝ k g p.2‖ / dist p.1 p.2 ^ γ) ''
              (K ×ˢ K)) := by
      have hbf := bddAbove_holderQuotient_of_isCompact hγ0 hγ1 hK hf
      have hbg := bddAbove_holderQuotient_of_isCompact hγ0 hγ1 hK hg
      refine csSup_le ((hKne.prod hKne).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      have hjk : k ≤ k + 1 := Nat.le_succ k
      have hp1 := iteratedFDeriv_add_apply (x := p.1)
        ((hf.of_le (by exact_mod_cast hjk)).contDiffAt)
        ((hg.of_le (by exact_mod_cast hjk)).contDiffAt)
      have hp2 := iteratedFDeriv_add_apply (x := p.2)
        ((hf.of_le (by exact_mod_cast hjk)).contDiffAt)
        ((hg.of_le (by exact_mod_cast hjk)).contDiffAt)
      rw [hp1, hp2, add_sub_add_comm]
      exact (div_le_div_of_nonneg_right (norm_add_le _ _)
        (Real.rpow_nonneg dist_nonneg γ)).trans
        ((add_div _ _ _).le.trans (add_le_add (le_csSup hbf ⟨p, hp, rfl⟩)
          (le_csSup hbg ⟨p, hp, rfl⟩)))
    linarith

/-- On any nonempty convex compact set $K \subseteq \mathbb{R}^n$ and any $0 \le \gamma \le 1$,
every $f \in C^{k + 1}(\mathbb{R}^n)$ satisfies
$$\|f\|_{C^{k, \gamma}(K)} \le 3 \sum_{j = 0}^{k + 1} \sup_{y \in K} \|D^j f(y)\|.$$ -/
theorem ckHolderNormOn_le_of_contDiff_succ {n : ℕ} {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hKne : K.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) :
    ckHolderNormOn k γ K f ≤
      3 * ∑ j ∈ Finset.range (k + 2), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K) := by
  let S : ℕ → ℝ := fun j ↦ sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)
  have hS_nonneg : ∀ j, 0 ≤ S j := fun j ↦
    Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _)
  have hhold : sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) ''
        (K ×ˢ K)) ≤ S (k + 1) + 2 * S k :=
    csSup_le ((hKne.prod hKne).image _) (by
      rintro _ ⟨p, hp, rfl⟩; exact holderQuotient_le_of_convex hγ0 hγ1 hK hKconv hf hp)
  rw [ckHolderNormOn_apply]
  change (∑ j ∈ Finset.range (k + 1), S j) + _ ≤ 3 * ∑ j ∈ Finset.range (k + 2), S j
  rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range k) ↦ hS_nonneg j,
    hS_nonneg k, hS_nonneg (k + 1)]

/-- Specialization of `ckHolderNormOn_le_of_contDiff_succ` to Euclidean closed balls
$\overline{B}_R(x_0)$ ($R \ge 0$). -/
theorem ckHolderNormOn_closedBall_le_of_contDiff_succ {n : ℕ} {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) :
    ckHolderNormOn k γ (Metric.closedBall x₀ R) f ≤
      3 * ∑ j ∈ Finset.range (k + 2),
        sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' Metric.closedBall x₀ R) :=
  ckHolderNormOn_le_of_contDiff_succ hγ0 hγ1 (isCompact_closedBall x₀ R)
    (convex_closedBall x₀ R) ⟨x₀, Metric.mem_closedBall_self hR⟩ hf

/-! ### Part 5: Unconditional Spatially Homogeneous ODE Blow-Up Witness ($g = 0$) -/

/-- Explicit spatially homogeneous ODE blow-up solution for $\partial_t u = \Delta u + |u|^{p-1} u$
($g = 0$): $u(x, t) = \kappa(p) (T - t)^{-1 / (p - 1)}$ for $t < T$, extended by $0$ for
$t \ge T$. -/
noncomputable def homogeneousKappaBlowUp {n : ℕ} (p T : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
  fun _ t ↦ if t < T then blowUpKappa p * (T - t) ^ (-(1 / (p - 1))) else 0

/-- Unapplied defining formula for `homogeneousKappaBlowUp`. -/
theorem homogeneousKappaBlowUp_def {n : ℕ} (p T : ℝ) :
    homogeneousKappaBlowUp (n := n) p T =
      fun _ t ↦ if t < T then blowUpKappa p * (T - t) ^ (-(1 / (p - 1))) else 0 := by rfl

@[simp]
theorem homogeneousKappaBlowUp_apply {n : ℕ} (p T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homogeneousKappaBlowUp p T x t =
      if t < T then blowUpKappa p * (T - t) ^ (-(1 / (p - 1))) else 0 := by rfl

/-- Evaluation of `homogeneousKappaBlowUp` before the blow-up time $t < T$. -/
theorem homogeneousKappaBlowUp_of_lt {n : ℕ} (p : ℝ) {T t : ℝ} (ht : t < T)
    (x : EuclideanSpace ℝ (Fin n)) :
    homogeneousKappaBlowUp p T x t = blowUpKappa p * (T - t) ^ (-(1 / (p - 1))) := by simp [ht]

/-- Evaluation of `homogeneousKappaBlowUp` for $t \ge T$. -/
theorem homogeneousKappaBlowUp_of_le {n : ℕ} (p : ℝ) {T t : ℝ} (ht : T ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    homogeneousKappaBlowUp p T x t = 0 := by
  rw [homogeneousKappaBlowUp_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht)]

private lemma hasDerivAt_homogeneousKappaBlowUp {n : ℕ} {p T t : ℝ} (hp : 1 < p) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ homogeneousKappaBlowUp p T x τ)
      (blowUpKappa p / (p - 1) * (T - t) ^ (-p / (p - 1))) t := by
  have hd : 0 < T - t := sub_pos.mpr ht
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hid : HasDerivAt (fun τ : ℝ ↦ τ) 1 t := hasDerivAt_id t
  have hsub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t := hid.const_sub T
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (T - τ) ^ (-(1 / (p - 1))))
      ((-1) * (-(1 / (p - 1))) * (T - t) ^ (-(1 / (p - 1)) - 1)) t :=
    hsub.rpow_const (Or.inl hd.ne')
  have hev : (fun τ ↦ homogeneousKappaBlowUp p T x τ) =ᶠ[𝓝 t]
      fun τ ↦ blowUpKappa p * (T - τ) ^ (-(1 / (p - 1))) := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact homogeneousKappaBlowUp_of_lt p hτ x
  refine ((hrpow.const_mul (blowUpKappa p)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp : -(1 / (p - 1)) - 1 = -p / (p - 1) := by field_simp [hp1.ne']; ring
  rw [hexp]; ring

/-- For $p > 1$ and $T > 0$, `homogeneousKappaBlowUp p T` is a classical solution of the
unperturbed ($g = 0$) semilinear heat equation on $\mathbb{R}^n \times [0, T)$. -/
theorem isClassicalPerturbedHeatSolution_homogeneousKappaBlowUp {n : ℕ} {p T : ℝ}
    (hp : 1 < p) (hT : 0 < T) :
    IsClassicalPerturbedHeatSolution (n := n) p 0 T (homogeneousKappaBlowUp p T) where
  T_pos := hT
  continuousOn_slab := by
    let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun q ↦ blowUpKappa p * (T - q.2) ^ (-(1 / (p - 1)))
    have hφ : ContinuousOn φ (Set.univ ×ˢ Set.Ico 0 T) :=
      continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuous_snd.continuousOn)
        fun _ hq ↦ Or.inl (sub_pos.mpr hq.2.2).ne')
    exact hφ.congr fun q hq ↦ homogeneousKappaBlowUp_of_lt p hq.2.2 q.1
  contDiff_space _ _ := by simpa [homogeneousKappaBlowUp_apply] using contDiff_const
  differentiableAt_time x t ht := (hasDerivAt_homogeneousKappaBlowUp hp ht.2 x).differentiableAt
  bdd_on_subintervals t₁ ht₁ := by
    have hk : 0 < blowUpKappa p := blowUpKappa_pos hp
    have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
    have hd₁ : 0 < T - t₁ := sub_pos.mpr ht₁.2
    refine ⟨blowUpKappa p * (T - t₁) ^ (-(1 / (p - 1))), by positivity, fun t ht x ↦ ?_⟩
    have htT : t < T := ht.2.trans_lt ht₁.2
    have hd : 0 < T - t := sub_pos.mpr htT
    rw [homogeneousKappaBlowUp_of_lt p htT x, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [Real.rpow_neg hd.le, Real.rpow_neg hd₁.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd₁ _)
      (Real.rpow_le_rpow hd₁.le (by linarith [ht.2]) hp1.le)
  bdd_derivs_on_compact_time t₀ t₁ _ _ ht₁T := by
    have hk : 0 < blowUpKappa p := blowUpKappa_pos hp
    have hp_pos : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
    have hd₁ : 0 < T - t₁ := sub_pos.mpr ht₁T
    have hM_nonneg : 0 ≤ blowUpKappa p / (p - 1) * (T - t₁) ^ (-p / (p - 1)) :=
      mul_nonneg (div_nonneg hk.le (sub_pos.mpr hp).le) (Real.rpow_nonneg hd₁.le _)
    refine ⟨blowUpKappa p / (p - 1) * (T - t₁) ^ (-p / (p - 1)), hM_nonneg, fun t ht x ↦ ?_⟩
    have htT : t < T := ht.2.trans_lt ht₁T
    have hd : 0 < T - t := sub_pos.mpr htT
    have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ homogeneousKappaBlowUp p T z t) =
        0 := by funext y; simp [homogeneousKappaBlowUp_apply]
    have hgrad : ‖∇ (fun z ↦ homogeneousKappaBlowUp p T z t) x‖ = 0 := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hf1]; simp
    have hf2 : ‖fderiv ℝ (fderiv ℝ (fun z ↦ homogeneousKappaBlowUp p T z t)) x‖ = 0 := by
      rw [hf1, fderiv_zero]; simp
    refine ⟨by rw [hgrad]; exact hM_nonneg, by rw [hf2]; exact hM_nonneg, ?_⟩
    rw [(hasDerivAt_homogeneousKappaBlowUp hp htT x).deriv,
      abs_of_nonneg (mul_nonneg (div_nonneg hk.le (sub_pos.mpr hp).le) (Real.rpow_nonneg hd.le _))]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hk.le (sub_pos.mpr hp).le)
    rw [neg_div, Real.rpow_neg hd.le, Real.rpow_neg hd₁.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd₁ _)
      (Real.rpow_le_rpow hd₁.le (by linarith [ht.2]) hp_pos.le)
  pde_eq x t ht := by
    have hd : 0 < T - t := sub_pos.mpr ht.2
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hk : 0 < blowUpKappa p := blowUpKappa_pos hp
    rw [(hasDerivAt_homogeneousKappaBlowUp hp ht.2 x).deriv]
    have hlap : Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ homogeneousKappaBlowUp p T z t) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL]
      have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ homogeneousKappaBlowUp p T z t) =
          0 := by funext y; simp [homogeneousKappaBlowUp_apply]
      rw [hf1, fderiv_zero]; simp
    rw [hlap, zero_add, Pi.zero_apply, add_zero, homogeneousKappaBlowUp_of_lt p ht.2 x]
    have hu_pos : 0 < blowUpKappa p * (T - t) ^ (-(1 / (p - 1))) :=
      mul_pos hk (Real.rpow_pos_of_pos hd _)
    rw [abs_of_pos hu_pos, Real.mul_rpow hk.le (Real.rpow_nonneg hd.le _),
      blowUpKappa_rpow_sub_one hp, ← Real.rpow_mul hd.le]
    have hm1 : -(1 / (p - 1)) * (p - 1) = -1 := by field_simp [hp1.ne']
    rw [hm1]
    have hrpow_combine : (T - t) ^ (-1 : ℝ) * (T - t) ^ (-(1 / (p - 1))) =
        (T - t) ^ (-p / (p - 1)) := by
      rw [← Real.rpow_add hd]; congr 1; field_simp [hp1.ne']; ring
    rw [← hrpow_combine]; ring

/-- `homogeneousKappaBlowUp p T` exhibits finite-time $L^\infty(\mathbb{R}^n)$ blow-up at $T$. -/
theorem isFiniteTimeBlowUp_homogeneousKappaBlowUp {n : ℕ} {p T : ℝ}
    (hp : 1 < p) (hT : 0 < T) :
    IsFiniteTimeBlowUp (n := n) T (homogeneousKappaBlowUp p T) := by
  refine ⟨hT, ?_⟩
  have hk : 0 < blowUpKappa p := blowUpKappa_pos hp
  have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  have hpow0 : Filter.Tendsto (fun t : ℝ ↦ (T - t) ^ (1 / (p - 1))) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Filter.Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_self] at hc
      have hr : Filter.Tendsto (fun r : ℝ ↦ r ^ (1 / (p - 1)))
          (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 / (p - 1)))) :=
        (continuousAt_id.rpow_const (Or.inr hp1.le)).tendsto
      rw [Real.zero_rpow hp1.ne'] at hr
      exact (hr.comp hc).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  have hinv : Filter.Tendsto (fun t : ℝ ↦ ((T - t) ^ (1 / (p - 1)))⁻¹)
      (𝓝[<] T) Filter.atTop := tendsto_inv_nhdsGT_zero.comp hpow0
  refine (Filter.Tendsto.const_mul_atTop hk hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
  have hd : 0 < T - t := sub_pos.mpr ht
  have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ homogeneousKappaBlowUp p T x t) =
      fun _ ↦ blowUpKappa p * (T - t) ^ (-(1 / (p - 1))) := by
    funext x; exact homogeneousKappaBlowUp_of_lt p ht x
  rw [hfn, spatialSupNorm_const, abs_of_pos (mul_pos hk (Real.rpow_pos_of_pos hd _)),
    Real.rpow_neg hd.le]

/-- Every point $b \in \mathbb{R}^n$ is a blow-up point of `homogeneousKappaBlowUp p T` at $T$. -/
theorem isBlowUpPoint_homogeneousKappaBlowUp {n : ℕ} {p T : ℝ}
    (hp : 1 < p) (hT : 0 < T) (b : EuclideanSpace ℝ (Fin n)) :
    IsBlowUpPoint T (homogeneousKappaBlowUp p T) b := by
  let t_seq : ℕ → ℝ := fun k ↦ T * (1 - 1 / ((k : ℝ) + 2))
  refine ⟨fun _ ↦ b, t_seq, ?_, tendsto_const_nhds, ?_, ?_⟩
  · intro k
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hdiv_lt : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨mul_nonneg hT.le (by linarith), (mul_lt_iff_lt_one_right hT).mpr (by linarith)⟩
  · have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have htend : Filter.Tendsto (fun k : ℕ ↦ T * (1 - 1 / ((k : ℝ) + 2)))
        Filter.atTop (𝓝 (T * (1 - 0))) :=
      (tendsto_const_nhds (x := T)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    simpa [t_seq] using htend
  · have hk_pos : 0 < blowUpKappa p := blowUpKappa_pos hp
    have hc_pos : 0 < blowUpKappa p * T ^ (-(1 / (p - 1))) :=
      mul_pos hk_pos (Real.rpow_pos_of_pos hT _)
    have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
    have hgrow : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ (1 / (p - 1)))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hp1).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    refine (Filter.Tendsto.const_mul_atTop hc_pos hgrow).congr fun k ↦ ?_
    have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    have hsub : T - t_seq k = T / ((k : ℝ) + 2) := by dsimp only [t_seq]; ring
    have ht_lt : t_seq k < T := by linarith [div_pos hT hk2_pos, hsub]
    rw [homogeneousKappaBlowUp_of_lt p ht_lt b, hsub]
    have hval : blowUpKappa p * (T / ((k : ℝ) + 2)) ^ (-(1 / (p - 1))) =
        blowUpKappa p * T ^ (-(1 / (p - 1))) * ((k : ℝ) + 2) ^ (1 / (p - 1)) := by
      rw [Real.div_rpow hT.le hk2_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg_one (((k : ℝ) + 2) ^ _), ← Real.rpow_mul hk2_pos.le]
      ring_nf
    rw [abs_of_pos (mul_pos hk_pos (Real.rpow_pos_of_pos (div_pos hT hk2_pos) _)), hval]

/-- In similarity variables around any space-time point $(b, T)$, `homogeneousKappaBlowUp p T`
equals the constant equilibrium $\kappa(p)$ identically for all $y \in \mathbb{R}^n$ and
$s \in \mathbb{R}$. -/
theorem similarityProfile_homogeneousKappaBlowUp {n : ℕ} (p T : ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    similarityProfile p T (homogeneousKappaBlowUp p T) b y s = blowUpKappa p := by
  have ht : T - Real.exp (-s) < T := sub_lt_self T (Real.exp_pos (-s))
  rw [similarityProfile_apply, homogeneousKappaBlowUp_of_lt p ht]
  have hsub : T - (T - Real.exp (-s)) = Real.exp (-s) := by ring
  rw [hsub, ← Real.exp_mul]
  have hexp : (-s) * -(1 / (p - 1)) = s / (p - 1) := by ring
  rw [hexp]
  calc
    Real.exp (-s / (p - 1)) * (blowUpKappa p * Real.exp (s / (p - 1))) =
        (Real.exp (-s / (p - 1)) * Real.exp (s / (p - 1))) * blowUpKappa p := by ring
    _ = blowUpKappa p := by
      rw [← Real.exp_add]
      have h0 : -s / (p - 1) + s / (p - 1) = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]

end SemilinearHeat
