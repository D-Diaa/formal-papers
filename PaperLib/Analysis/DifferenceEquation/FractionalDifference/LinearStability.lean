module

public import PaperLib.Analysis.DifferenceEquation.FractionalDifference.BinomialKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Analysis.DifferenceEquation.FractionalDifference.CausalWiener
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# Asymptotic Stability of Constant-Order Linear Fractional Difference Systems

This module formalizes equilibrium, Lyapunov stability, and asymptotic stability for discrete
Caputo-like fractional Volterra recurrences on $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`), develops
the matrix propagator $\Phi_\alpha(t)$ and causal convolution kernel equation
$(\tilde{\phi}_{-\alpha} I - \delta_1 B) * X = \tilde{\phi}_{1 - \alpha} X(0)$ for constant-order
linear fractional difference systems
$$X(t + 1) = X(0) + \sum_{j=0}^t \tilde{\phi}_\alpha(t - j)\,(A - I)\,X(j)
  \qquad (t \in \mathbb{N}),$$
and proves the **Čermák–Győri–Nechvátal / Abu-Saris–Al-Mdallal matrix stability theorem**: for any
dimension $N \in \mathbb{N}$, fractional order $0 < \alpha \le 1$, and real matrix
$A \in M_N(\mathbb{R})$, the zero solution is asymptotically stable if and only if every nonzero
complex root $z \in \mathbb{C} \setminus \{0\}$ of the characteristic determinant equation
$\det(z(1 - z^{-1})^\alpha I - (A - I)) = 0$ satisfies $\|z\| < 1$.

As consequences, we establish upper-triangular and diagonal matrix stability criteria, derive the
sharp explicit scalar stability interval $1 - 2^\alpha < r < 1$ via the unit-disk teardrop real-part
inequality and intermediate value root construction, and provide concrete scalar and $2 \times 2$
non-diagonalizable Jordan-block benchmark and sharpness witnesses.

## Main declarations

* **Fractional Volterra recurrences, equilibria, and Lyapunov/asymptotic stability**:
  `fracRecurrenceTrajectory`, `fracRecurrenceTrajectory_zero`, `fracRecurrenceTrajectory_succ`,
  `fracRecurrenceTrajectory_succ_eq_gamma_sum`, `IsFracEquilibrium`, `isFracEquilibrium_def`,
  `fracRecurrenceTrajectory_of_isFracEquilibrium`, `IsStableFracEquilibrium`,
  `isStableFracEquilibrium_def`, `isStableFracEquilibrium_iff_forall_nat`,
  `IsAsymptoticallyStableFracEquilibrium`, `isAsymptoticallyStableFracEquilibrium_def`,
  `IsAsymptoticallyStableFracEquilibrium.isStableFracEquilibrium`.
* **Constant-order linear fractional difference trajectories and zero-equilibrium stability**:
  `linearFracTrajectory`, `linearFracTrajectory_zero`, `linearFracTrajectory_succ`,
  `linearFracTrajectory_succ_eq_gamma_sum`, `linearFracTrajectory_eq_fracRecurrenceTrajectory`,
  `isFracEquilibrium_zero_linear`, `IsStableZeroLinearFrac`, `isStableZeroLinearFrac_def`,
  `isStableZeroLinearFrac_iff_forall_nat`, `isStableZeroLinearFrac_iff_isStableFracEquilibrium`,
  `IsAsymptoticallyStableZeroLinearFrac`, `isAsymptoticallyStableZeroLinearFrac_def`,
  `IsAsymptoticallyStableZeroLinearFrac.isStableZeroLinearFrac`,
  `isAsymptoticallyStableZeroLinearFrac_iff_isAsymptoticallyStableFracEquilibrium`.
* **Matrix propagator, linearity, and causal Wiener kernel equation**:
  `linearFracPropagator`, `linearFracPropagator_zero`, `linearFracPropagator_succ`,
  `ofLp_linearFracTrajectory`, `linearFracTrajectory_eq_propagator_mulVec`,
  `linearFracTrajectory_zero_left`, `linearFracTrajectory_add`, `linearFracTrajectory_smul`,
  `linearFracTrajectoryLinearMap`, `linearFracTrajectoryLinearMap_apply`,
  `isStableZeroLinearFrac_of_tendsto_propagator`,
  `isAsymptoticallyStableZeroLinearFrac_iff_tendsto_propagator`,
  `isAsymptoticallyStableZeroLinearFrac_iff_forall_tendsto`,
  `complexLinearFracRecurrence_iff_conv`.
* **Characteristic determinant and Čermák–Győri–Nechvátal matrix stability theorem**:
  `linearFracCharDet`, `linearFracCharDet_def`,
  `forall_linearFracCharDet_lt_one_iff_forall_eigenvalue`,
  `isAsymptoticallyStableZeroLinearFrac_iff`,
  `isAsymptoticallyStableZeroLinearFrac_of_isUpperTriangular_iff`,
  `isAsymptoticallyStableZeroLinearFrac_diagonal_iff`.
* **Scalar stability interval and concrete matrix/scalar benchmark witnesses**:
  `linearFracCharDet_one`, `isAsymptoticallyStableZeroLinearFrac_one_iff`,
  `scalarLinearFracTrajectory`, `scalarLinearFracTrajectory_zero`,
  `scalarLinearFracTrajectory_succ`, `scalarLinearFracTrajectory_succ_eq_gamma_sum`,
  `tendsto_scalarLinearFracTrajectory_zero_iff`, `linearFracTrajectory_one`,
  `isStableZeroLinearFrac_one`, `not_isAsymptoticallyStableZeroLinearFrac_one`,
  `isAsymptoticallyStableZeroLinearFrac_one_neg_half`,
  `not_isAsymptoticallyStableZeroLinearFrac_half_neg_half`,
  `isAsymptoticallyStableZeroLinearFrac_half_jordan`,
  `not_isAsymptoticallyStableZeroLinearFrac_half_two_half`,
  `not_isAsymptoticallyStableZeroLinearFrac_half_neg_half_half`.
-/

public section

open Filter Metric Set
open scoped DiscreteConvolution Matrix Topology

namespace PaperLib.FractionalDifference

/-! ### General Volterra fractional recurrences, equilibria, and stability -/

section GeneralRecurrence
variable {N : ℕ}

/-- Trajectory $X \colon \mathbb{N} \to \mathbb{R}^N$ of the Volterra fractional difference
recurrence $X(0) = X_0$ and $X(t + 1) = X_0 + \sum_{j=0}^t k^\alpha(t - j)\,(F(X(j)) - X(j))$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def fracRecurrenceTrajectory (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => X₀
  | t + 1 =>
      X₀ + (Finset.range (t + 1)).attach.sum fun j ↦
        binomSeq α (t - j.1) •
          (F (fracRecurrenceTrajectory α F X₀ j.1) - fracRecurrenceTrajectory α F X₀ j.1)
termination_by n => n
decreasing_by have := Finset.mem_range.mp j.2; omega

/-- Initial condition `fracRecurrenceTrajectory α F X₀ 0 = X₀`. -/
@[simp, grind =] theorem fracRecurrenceTrajectory_zero (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X₀ : EuclideanSpace ℝ (Fin N)) :
    fracRecurrenceTrajectory α F X₀ 0 = X₀ := by rw [fracRecurrenceTrajectory]

/-- One-step Volterra fractional recurrence formula for `fracRecurrenceTrajectory`. -/
@[simp, grind =] theorem fracRecurrenceTrajectory_succ (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    fracRecurrenceTrajectory α F X₀ (t + 1) =
      X₀ + ∑ j ∈ Finset.range (t + 1), binomSeq α (t - j) •
        (F (fracRecurrenceTrajectory α F X₀ j) - fracRecurrenceTrajectory α F X₀ j) := by
  rw [fracRecurrenceTrajectory]
  exact congrArg (X₀ + ·) (Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    binomSeq α (t - j) •
      (F (fracRecurrenceTrajectory α F X₀ j) - fracRecurrenceTrajectory α F X₀ j))

/-- Euler Gamma-quotient unfolding of `fracRecurrenceTrajectory` for $\alpha > 0$. -/
theorem fracRecurrenceTrajectory_succ_eq_gamma_sum {α : ℝ} (hα : 0 < α)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    fracRecurrenceTrajectory α F X₀ (t + 1) =
      X₀ + ∑ j ∈ Finset.range (t + 1),
        (Real.Gamma ((t - j : ℕ) + α) / (Real.Gamma α * Real.Gamma ((t - j : ℕ) + 1))) •
          (F (fracRecurrenceTrajectory α F X₀ j) - fracRecurrenceTrajectory α F X₀ j) := by
  rw [fracRecurrenceTrajectory_succ]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [binomSeq_eq_gamma_div hα (t - j)]

/-- Equilibrium point $X_* \in \mathbb{R}^N$ satisfying $F(X_*) = X_*$ for a fractional recurrence
map $F$. -/
def IsFracEquilibrium (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : Prop := F Xstar = Xstar

/-- Definitional characterization of `IsFracEquilibrium`. -/
theorem isFracEquilibrium_def (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : IsFracEquilibrium F Xstar ↔ F Xstar = Xstar := Iff.rfl

/-- Every equilibrium $X_*$ of $F$ generates a constant trajectory $X(t) = X_*$ for all
$t \in \mathbb{N}$ and every real order $\alpha \in \mathbb{R}$. -/
theorem fracRecurrenceTrajectory_of_isFracEquilibrium (α : ℝ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Xstar : EuclideanSpace ℝ (Fin N)} (hX : IsFracEquilibrium F Xstar) (t : ℕ) :
    fracRecurrenceTrajectory α F Xstar t = Xstar := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [fracRecurrenceTrajectory_succ]
      have hsum : ∑ j ∈ Finset.range (m + 1), binomSeq α (m - j) •
          (F (fracRecurrenceTrajectory α F Xstar j) -
            fracRecurrenceTrajectory α F Xstar j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj), hX, sub_self, smul_zero]
      rw [hsum, add_zero]

/-- Lyapunov stability of a point $X_* \in \mathbb{R}^N$ for `fracRecurrenceTrajectory α F`: for
every $\varepsilon > 0$ there exists $\delta > 0$ such that $\|X_0 - X_*\| < \delta$ implies
$\|X(t) - X_*\| < \varepsilon$ for all $t \ge 1$. -/
def IsStableFracEquilibrium (α : ℝ) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
    ‖X₀ - Xstar‖ < δ → ∀ t : ℕ, 1 ≤ t → ‖fracRecurrenceTrajectory α F X₀ t - Xstar‖ < ε

/-- Definitional unfolding of `IsStableFracEquilibrium`. -/
theorem isStableFracEquilibrium_def (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : IsStableFracEquilibrium α F Xstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
        ‖X₀ - Xstar‖ < δ → ∀ t : ℕ, 1 ≤ t → ‖fracRecurrenceTrajectory α F X₀ t - Xstar‖ < ε :=
  Iff.rfl

/-- Lyapunov stability for $t \ge 1$ is equivalent to uniform proximity for all $t \in \mathbb{N}$
(including $t = 0$). -/
theorem isStableFracEquilibrium_iff_forall_nat (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : IsStableFracEquilibrium α F Xstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
        ‖X₀ - Xstar‖ < δ → ∀ t : ℕ, ‖fracRecurrenceTrajectory α F X₀ t - Xstar‖ < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨min δ ε, lt_min hδ hε, fun X₀ hX₀ t ↦ ?_⟩
    cases t with
    | zero => simpa using hX₀.trans_le (min_le_right δ ε)
    | succ m =>
      exact hbound X₀ (hX₀.trans_le (min_le_left δ ε)) (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε; exact ⟨δ, hδ, fun X₀ hX₀ t _ ↦ hbound X₀ hX₀ t⟩

/-- Asymptotic stability of $X_* \in \mathbb{R}^N$ for `fracRecurrenceTrajectory α F`: $X_*$ is
Lyapunov stable and admits an attraction radius $\delta > 0$ within which every trajectory converges
to $X_*$ as $t \to \infty$. -/
def IsAsymptoticallyStableFracEquilibrium (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : Prop :=
  IsStableFracEquilibrium α F Xstar ∧ ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
    ‖X₀ - Xstar‖ < δ → Tendsto (fracRecurrenceTrajectory α F X₀) atTop (𝓝 Xstar)

/-- Definitional unfolding of `IsAsymptoticallyStableFracEquilibrium`. -/
theorem isAsymptoticallyStableFracEquilibrium_def (α : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Xstar : EuclideanSpace ℝ (Fin N)) : IsAsymptoticallyStableFracEquilibrium α F Xstar ↔
      IsStableFracEquilibrium α F Xstar ∧ ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
        ‖X₀ - Xstar‖ < δ → Tendsto (fracRecurrenceTrajectory α F X₀) atTop (𝓝 Xstar) := Iff.rfl

/-- Asymptotic stability of $X_*$ implies Lyapunov stability of $X_*$. -/
theorem IsAsymptoticallyStableFracEquilibrium.isStableFracEquilibrium {α : ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {Xstar : EuclideanSpace ℝ (Fin N)}
    (h : IsAsymptoticallyStableFracEquilibrium α F Xstar) : IsStableFracEquilibrium α F Xstar := h.1
end GeneralRecurrence

/-! ### Constant-order linear fractional difference systems and zero-solution stability -/

section LinearSystem
variable {N : ℕ}

/-- Trajectory $X \colon \mathbb{N} \to \mathbb{R}^N$ of the constant-order linear fractional
difference system $X(0) = X_0$ and $X(t + 1) = X_0 + \sum_{j=0}^t k^\alpha(t - j)\,(A - I)\,X(j)$
on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def linearFracTrajectory (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (X₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => X₀
  | t + 1 =>
      X₀ + (Finset.range (t + 1)).attach.sum fun j ↦
        binomSeq α (t - j.1) •
          WithLp.toLp 2 ((A - 1).mulVec (linearFracTrajectory α A X₀ j.1).ofLp)
termination_by n => n
decreasing_by have := Finset.mem_range.mp j.2; omega

/-- Initial condition `linearFracTrajectory α A X₀ 0 = X₀`. -/
@[simp, grind =] theorem linearFracTrajectory_zero (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (X₀ : EuclideanSpace ℝ (Fin N)) : linearFracTrajectory α A X₀ 0 = X₀ := by
  rw [linearFracTrajectory]

/-- One-step recurrence formula for `linearFracTrajectory`. -/
@[simp, grind =] theorem linearFracTrajectory_succ (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    linearFracTrajectory α A X₀ (t + 1) =
      X₀ + ∑ j ∈ Finset.range (t + 1), binomSeq α (t - j) •
        WithLp.toLp 2 ((A - 1).mulVec (linearFracTrajectory α A X₀ j).ofLp) := by
  rw [linearFracTrajectory]
  exact congrArg (X₀ + ·) (Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    binomSeq α (t - j) • WithLp.toLp 2 ((A - 1).mulVec (linearFracTrajectory α A X₀ j).ofLp))

/-- Euler Gamma-quotient unfolding of `linearFracTrajectory` for $\alpha > 0$. -/
theorem linearFracTrajectory_succ_eq_gamma_sum {α : ℝ} (hα : 0 < α)
    (A : Matrix (Fin N) (Fin N) ℝ) (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    linearFracTrajectory α A X₀ (t + 1) =
      X₀ + ∑ j ∈ Finset.range (t + 1),
        (Real.Gamma ((t - j : ℕ) + α) / (Real.Gamma α * Real.Gamma ((t - j : ℕ) + 1))) •
          WithLp.toLp 2 ((A - 1).mulVec (linearFracTrajectory α A X₀ j).ofLp) := by
  rw [linearFracTrajectory_succ]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [binomSeq_eq_gamma_div hα (t - j)]

/-- `linearFracTrajectory α A` coincides with `fracRecurrenceTrajectory` for the linear map
$X \mapsto A X$ on `EuclideanSpace ℝ (Fin N)`. -/
theorem linearFracTrajectory_eq_fracRecurrenceTrajectory (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (X₀ : EuclideanSpace ℝ (Fin N)) :
    linearFracTrajectory α A X₀ =
      fracRecurrenceTrajectory α (fun X ↦ WithLp.toLp 2 (A.mulVec X.ofLp)) X₀ := by
  funext t; induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [linearFracTrajectory_succ, fracRecurrenceTrajectory_succ]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← ih j (Finset.mem_range.mp hj)]; congr 1
      apply WithLp.ofLp_injective 2; ext i; simp [Matrix.sub_mulVec]

/-- The origin $0 \in \mathbb{R}^N$ is an equilibrium of the linear map $X \mapsto A X$. -/
theorem isFracEquilibrium_zero_linear (A : Matrix (Fin N) (Fin N) ℝ) :
    IsFracEquilibrium (fun X : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 (A.mulVec X.ofLp)) 0 := by
  apply WithLp.ofLp_injective 2; simp

/-- Lyapunov stability of the zero solution of the linear fractional difference system associated
to $(\alpha, A)$. -/
def IsStableZeroLinearFrac (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
    ‖X₀‖ < δ → ∀ t : ℕ, 1 ≤ t → ‖linearFracTrajectory α A X₀ t‖ < ε

/-- Definitional unfolding of `IsStableZeroLinearFrac`. -/
theorem isStableZeroLinearFrac_def (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStableZeroLinearFrac α A ↔
      ∀ ε > 0, ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
        ‖X₀‖ < δ → ∀ t : ℕ, 1 ≤ t → ‖linearFracTrajectory α A X₀ t‖ < ε := Iff.rfl

/-- `IsStableZeroLinearFrac α A` agrees with `IsStableFracEquilibrium` of $X \mapsto A X$ at $0$. -/
theorem isStableZeroLinearFrac_iff_isStableFracEquilibrium (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStableZeroLinearFrac α A ↔
      IsStableFracEquilibrium α (fun X ↦ WithLp.toLp 2 (A.mulVec X.ofLp)) 0 := by
  simp [IsStableZeroLinearFrac, IsStableFracEquilibrium,
    linearFracTrajectory_eq_fracRecurrenceTrajectory]

/-- Equivalence between `IsStableZeroLinearFrac α A` (for $t \ge 1$) and uniform norm bounds over
all $t \in \mathbb{N}$. -/
theorem isStableZeroLinearFrac_iff_forall_nat (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStableZeroLinearFrac α A ↔
      ∀ ε > 0, ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
        ‖X₀‖ < δ → ∀ t : ℕ, ‖linearFracTrajectory α A X₀ t‖ < ε := by
  rw [isStableZeroLinearFrac_iff_isStableFracEquilibrium, isStableFracEquilibrium_iff_forall_nat]
  simp [linearFracTrajectory_eq_fracRecurrenceTrajectory]

/-- Asymptotic stability of the zero solution of the linear fractional difference system associated
to $(\alpha, A)$. -/
def IsAsymptoticallyStableZeroLinearFrac (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsStableZeroLinearFrac α A ∧
    ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
      ‖X₀‖ < δ → Tendsto (linearFracTrajectory α A X₀) atTop (𝓝 0)

/-- Definitional unfolding of `IsAsymptoticallyStableZeroLinearFrac`. -/
theorem isAsymptoticallyStableZeroLinearFrac_def (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔
      IsStableZeroLinearFrac α A ∧
        ∃ δ > 0, ∀ X₀ : EuclideanSpace ℝ (Fin N),
          ‖X₀‖ < δ → Tendsto (linearFracTrajectory α A X₀) atTop (𝓝 0) := Iff.rfl

/-- Asymptotic stability of the zero solution implies Lyapunov stability of the zero solution. -/
theorem IsAsymptoticallyStableZeroLinearFrac.isStableZeroLinearFrac {α : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} (h : IsAsymptoticallyStableZeroLinearFrac α A) :
    IsStableZeroLinearFrac α A := h.1

/-- `IsAsymptoticallyStableZeroLinearFrac α A` agrees with `IsAsymptoticallyStableFracEquilibrium`
of $X \mapsto A X$ at $0$. -/
theorem isAsymptoticallyStableZeroLinearFrac_iff_isAsymptoticallyStableFracEquilibrium (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔
      IsAsymptoticallyStableFracEquilibrium α (fun X ↦ WithLp.toLp 2 (A.mulVec X.ofLp)) 0 := by
  rw [IsAsymptoticallyStableZeroLinearFrac, IsAsymptoticallyStableFracEquilibrium,
    isStableZeroLinearFrac_iff_isStableFracEquilibrium]
  simp [linearFracTrajectory_eq_fracRecurrenceTrajectory]

/-! ### Matrix propagator, linearity, and causal convolution kernel equation -/

/-- Matrix propagator $\Phi_\alpha \colon \mathbb{N} \to M_N(\mathbb{R})$ of the linear fractional
difference system, defined by $\Phi_\alpha(0) = I$ and
$\Phi_\alpha(t + 1) = I + \sum_{j=0}^t k^\alpha(t - j)\,(A - I)\,\Phi_\alpha(j)$. -/
noncomputable def linearFracPropagator (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | t + 1 =>
      1 + (Finset.range (t + 1)).attach.sum fun j ↦
        binomSeq α (t - j.1) • ((A - 1) * linearFracPropagator α A j.1)
termination_by n => n
decreasing_by have := Finset.mem_range.mp j.2; omega

/-- Initial condition `linearFracPropagator α A 0 = 1`. -/
@[simp, grind =] theorem linearFracPropagator_zero (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    linearFracPropagator α A 0 = 1 := by rw [linearFracPropagator]

/-- One-step recurrence formula for `linearFracPropagator`. -/
@[simp, grind =] theorem linearFracPropagator_succ (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    linearFracPropagator α A (t + 1) =
      1 + ∑ j ∈ Finset.range (t + 1),
        binomSeq α (t - j) • ((A - 1) * linearFracPropagator α A j) := by
  rw [linearFracPropagator]
  exact congrArg (1 + ·) (Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    binomSeq α (t - j) • ((A - 1) * linearFracPropagator α A j))

/-- Coordinatewise representation of `linearFracTrajectory` via `linearFracPropagator`. -/
theorem ofLp_linearFracTrajectory (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (linearFracTrajectory α A X₀ t).ofLp = (linearFracPropagator α A t).mulVec X₀.ofLp := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [linearFracTrajectory_succ, linearFracPropagator_succ, Matrix.add_mulVec,
        Matrix.one_mulVec, WithLp.ofLp_add, WithLp.ofLp_sum]
      congr 1; rw [Matrix.sum_mulVec]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, ih j (Finset.mem_range.mp hj),
        Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Propagator representation $X(t) = \Phi_\alpha(t)\,X_0$ on `EuclideanSpace ℝ (Fin N)`. -/
theorem linearFracTrajectory_eq_propagator_mulVec (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    linearFracTrajectory α A X₀ t =
      WithLp.toLp 2 ((linearFracPropagator α A t).mulVec X₀.ofLp) :=
  WithLp.ofLp_injective 2 (ofLp_linearFracTrajectory α A X₀ t)

/-- The trajectory starting from $X_0 = 0$ is identically $0$. -/
@[simp] theorem linearFracTrajectory_zero_left (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    linearFracTrajectory α A 0 t = 0 := by
  rw [linearFracTrajectory_eq_propagator_mulVec]; simp

/-- Superposition principle (additivity in the initial state $X_0$) for `linearFracTrajectory`. -/
theorem linearFracTrajectory_add (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (X₀ Y₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    linearFracTrajectory α A (X₀ + Y₀) t =
      linearFracTrajectory α A X₀ t + linearFracTrajectory α A Y₀ t := by
  apply WithLp.ofLp_injective 2; simp [ofLp_linearFracTrajectory, Matrix.mulVec_add]

/-- Homogeneity in the initial state $X_0$ for `linearFracTrajectory`. -/
theorem linearFracTrajectory_smul (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    linearFracTrajectory α A (c • X₀) t = c • linearFracTrajectory α A X₀ t := by
  apply WithLp.ofLp_injective 2; simp [ofLp_linearFracTrajectory, Matrix.mulVec_smul]

/-- Time-$t$ linear evolution operator $X_0 \mapsto X(t)$ bundled as an $\mathbb{R}$-linear map on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def linearFracTrajectoryLinearMap (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun X₀ := linearFracTrajectory α A X₀ t
  map_add' X₀ Y₀ := linearFracTrajectory_add α A X₀ Y₀ t
  map_smul' c X₀ := linearFracTrajectory_smul α A c X₀ t

/-- Evaluation of `linearFracTrajectoryLinearMap` returns `linearFracTrajectory`. -/
@[simp, grind =] theorem linearFracTrajectoryLinearMap_apply (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) (X₀ : EuclideanSpace ℝ (Fin N)) :
    linearFracTrajectoryLinearMap α A t X₀ = linearFracTrajectory α A X₀ t := (rfl)

private lemma tendsto_finset_sum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_toLp_mulVec_le (P : Matrix (Fin N) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 (P.mulVec X.ofLp)‖ ≤ (∑ i : Fin N, ∑ j : Fin N, |P i j|) * ‖X‖ := by
  have hdecomp : WithLp.toLp 2 (P.mulVec X.ofLp) =
      ∑ i : Fin N, ((P.mulVec X.ofLp) i) • EuclideanSpace.single i (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  calc
    ‖∑ i : Fin N, ((P.mulVec X.ofLp) i) • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin N, ‖((P.mulVec X.ofLp) i) • EuclideanSpace.single i (1 : ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin N, (∑ j : Fin N, |P i j|) * ‖X‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, Matrix.mulVec,
        dotProduct]
      calc
        |∑ j : Fin N, P i j * X.ofLp j|
            ≤ ∑ j : Fin N, |P i j * X.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |P i j| * |X.ofLp j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : Fin N, |P i j| * ‖X‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le X j
        _ = (∑ j : Fin N, |P i j|) * ‖X‖ := (Finset.sum_mul ..).symm
    _ = (∑ i : Fin N, ∑ j : Fin N, |P i j|) * ‖X‖ := (Finset.sum_mul ..).symm

/-- Entrywise convergence of the propagator matrix `linearFracPropagator α A t → 0` implies
Lyapunov stability of the zero solution. -/
theorem isStableZeroLinearFrac_of_tendsto_propagator {α : ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hprop : Tendsto (linearFracPropagator α A) atTop (𝓝 0)) :
    IsStableZeroLinearFrac α A := by
  let s : ℕ → ℝ := fun t ↦ ∑ i : Fin N, ∑ j : Fin N, |linearFracPropagator α A t i j|
  have hs_zero : Tendsto s atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦
      tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
        simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hprop i) j).abs
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hs_zero) 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range T, s k
  have hs_nn (k : ℕ) : 0 ≤ s k :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ hs_nn k)
  have hs_le (t : ℕ) : s t ≤ M := by
    by_cases ht : t < T
    · linarith [Finset.single_le_sum (fun k _ ↦ hs_nn k) (Finset.mem_range.mpr ht)]
    · have ht' : s t < 1 := by
        simpa [Real.dist_eq, abs_of_nonneg (hs_nn t)] using hT t (Nat.le_of_not_lt ht)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range T) ↦ hs_nn k]
  rw [isStableZeroLinearFrac_iff_forall_nat]
  refine fun ε hε ↦ ⟨ε / M, div_pos hε hM_pos, fun X₀ hX₀ t ↦ ?_⟩
  rw [linearFracTrajectory_eq_propagator_mulVec]
  calc
    ‖WithLp.toLp 2 ((linearFracPropagator α A t).mulVec X₀.ofLp)‖
        ≤ s t * ‖X₀‖ := norm_toLp_mulVec_le _ _
    _ ≤ M * ‖X₀‖ := mul_le_mul_of_nonneg_right (hs_le t) (norm_nonneg X₀)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hX₀ hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Asymptotic stability of the zero solution holds if and only if the matrix propagator
`linearFracPropagator α A t` converges to $0$ as $t \to \infty$. -/
theorem isAsymptoticallyStableZeroLinearFrac_iff_tendsto_propagator (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔
      Tendsto (linearFracPropagator α A) atTop (𝓝 0) := by
  refine ⟨fun ⟨_, δ, hδ, hlim⟩ ↦ ?_, fun hprop ↦ ?_⟩
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j (1 : ℝ)
    have hej_norm : ‖(δ / 2) • ej‖ < δ := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hcoord : Tendsto (fun t ↦ (linearFracTrajectory α A ((δ / 2) • ej) t).ofLp i)
        atTop (𝓝 0) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
        (hlim ((δ / 2) • ej) hej_norm)
    have hscale : Tendsto (fun t ↦ (δ / 2)⁻¹ * (linearFracTrajectory α A ((δ / 2) • ej) t).ofLp i)
        atTop (𝓝 0) := by simpa using hcoord.const_mul (δ / 2)⁻¹
    refine hscale.congr fun t ↦ ?_
    rw [linearFracTrajectory_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_left₀ (half_pos hδ).ne', ofLp_linearFracTrajectory]
    change (linearFracPropagator α A t *ᵥ Pi.single j 1) i = linearFracPropagator α A t i j
    rw [Matrix.mulVec_single_one]; rfl
  · refine ⟨isStableZeroLinearFrac_of_tendsto_propagator hprop, 1, zero_lt_one, fun X₀ _ ↦ ?_⟩
    have hcont : Continuous fun P : Matrix (Fin N) (Fin N) ℝ ↦
        WithLp.toLp 2 (P.mulVec X₀.ofLp) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)
    have h0 : WithLp.toLp 2 ((0 : Matrix (Fin N) (Fin N) ℝ).mulVec X₀.ofLp) = 0 := by
      apply WithLp.ofLp_injective 2; simp
    simpa only [Function.comp_def, ← linearFracTrajectory_eq_propagator_mulVec, h0] using
      hcont.continuousAt.tendsto.comp hprop

/-- By $\mathbb{R}$-linearity in the initial condition $X_0$, local asymptotic stability of the
zero solution is equivalent to global convergence $X(t) \to 0$ for every initial vector
$X_0 \in \mathbb{R}^N$. -/
theorem isAsymptoticallyStableZeroLinearFrac_iff_forall_tendsto (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔
      ∀ X₀ : EuclideanSpace ℝ (Fin N), Tendsto (linearFracTrajectory α A X₀) atTop (𝓝 0) := by
  refine ⟨fun h X₀ ↦ ?_, fun h ↦ ?_⟩
  · have hprop := (isAsymptoticallyStableZeroLinearFrac_iff_tendsto_propagator α A).mp h
    have hcont : Continuous fun P : Matrix (Fin N) (Fin N) ℝ ↦
        WithLp.toLp 2 (P.mulVec X₀.ofLp) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)
    have h0 : WithLp.toLp 2 ((0 : Matrix (Fin N) (Fin N) ℝ).mulVec X₀.ofLp) = 0 := by
      apply WithLp.ofLp_injective 2; simp
    simpa only [Function.comp_def, ← linearFracTrajectory_eq_propagator_mulVec, h0] using
      hcont.continuousAt.tendsto.comp hprop
  · rw [isAsymptoticallyStableZeroLinearFrac_iff_tendsto_propagator]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hcoord : Tendsto
        (fun t ↦ (linearFracTrajectory α A (EuclideanSpace.single j (1 : ℝ)) t).ofLp i)
        atTop (𝓝 0) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
        (h (EuclideanSpace.single j (1 : ℝ)))
    refine hcoord.congr fun t ↦ ?_
    rw [ofLp_linearFracTrajectory]
    change (linearFracPropagator α A t *ᵥ Pi.single j 1) i = linearFracPropagator α A t i j
    rw [Matrix.mulVec_single_one]; rfl

end LinearSystem

/-! ### Causal convolution helpers on `ℕ → ℂ` and the complex kernel equation -/

section ConvolutionHelpers

private noncomputable def complexBinomSeq (β : ℝ) : ℕ → ℂ := fun n ↦ (binomSeq β n : ℂ)

private lemma complexBinomSeq_zero_apply (β : ℝ) : complexBinomSeq β 0 = 1 := by
  simp [complexBinomSeq]

private lemma complexBinomSeq_zero_left : complexBinomSeq 0 = Pi.single 0 1 := by
  ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [complexBinomSeq, binomSeq_zero_left, *]

private lemma complexBinomSeq_one_left (n : ℕ) : complexBinomSeq 1 n = 1 := by
  simp [complexBinomSeq]

private lemma complexBinomSeq_addRingConvolution (α β : ℝ) :
    (complexBinomSeq α ⋆ᵣ₊ complexBinomSeq β) = complexBinomSeq (α + β) := by
  ext n; rw [DiscreteConvolution.nat_addRingConvolution_apply, complexBinomSeq,
    ← sum_range_binomSeq_mul_binomSeq α β n, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [complexBinomSeq]

private lemma single_one_conv_zero {R : Type*} [Semiring R] [TopologicalSpace R]
    (c : R) (g : ℕ → R) : (Pi.single 1 c ⋆ᵣ₊ g) 0 = 0 := by
  rw [DiscreteConvolution.nat_addRingConvolution_apply_swap, Finset.sum_range_one,
    Pi.single_eq_of_ne zero_ne_one, zero_mul]

private lemma single_one_conv_succ {R : Type*} [Semiring R] [TopologicalSpace R]
    (c : R) (g : ℕ → R) (t : ℕ) : (Pi.single 1 c ⋆ᵣ₊ g) (t + 1) = c * g t := by
  rw [DiscreteConvolution.nat_addRingConvolution_apply_swap, Finset.sum_eq_single 1]
  · simp
  · intro s _ hs; rw [Pi.single_eq_of_ne hs, zero_mul]
  · intro h1; exact absurd (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ t))) h1

/-- **Causal Wiener kernel equation** for complexified linear fractional recurrences: a vector
sequence $X \colon \mathbb{N} \to \mathbb{C}^N$ satisfies $X(0) = X_0$ and
$X(t + 1) = X_0 + \sum_{j=0}^t k^\alpha(t - j)\,B X(j)$ for all $t \in \mathbb{N}$ if and only if
$(\tilde{\phi}_{-\alpha} I - \delta_1 B) * X = \tilde{\phi}_{1 - \alpha} X_0$ at every index
$n \in \mathbb{N}$. -/
theorem complexLinearFracRecurrence_iff_conv {N : ℕ} (α : ℝ) (B : Matrix (Fin N) (Fin N) ℂ)
    (X₀ : Fin N → ℂ) (X : ℕ → Fin N → ℂ) :
    (X 0 = X₀ ∧ ∀ t : ℕ,
        X (t + 1) = X₀ + ∑ j ∈ Finset.range (t + 1), (binomSeq α (t - j) : ℂ) • (B *ᵥ X j)) ↔
      ∀ n : ℕ, ∑ s ∈ Finset.range (n + 1),
        ((binomSeq (-α) (n - s) : ℂ) • X s - (if n - s = 1 then B *ᵥ X s else 0)) =
          (binomSeq (1 - α) n : ℂ) • X₀ := by
  have hrec_iff : (X 0 = X₀ ∧ ∀ t : ℕ,
      X (t + 1) = X₀ + ∑ j ∈ Finset.range (t + 1), (binomSeq α (t - j) : ℂ) • (B *ᵥ X j)) ↔
      ∀ i : Fin N, (fun n ↦ X n i) = (fun n ↦ complexBinomSeq 1 n * X₀ i) +
        (Pi.single 1 (1 : ℂ) ⋆ᵣ₊ (complexBinomSeq α ⋆ᵣ₊ fun n ↦ (B *ᵥ X n) i)) := by
    constructor
    · rintro ⟨h0, hstep⟩ i; ext n
      cases n with
      | zero =>
        rw [Pi.add_apply, single_one_conv_zero, complexBinomSeq_one_left, one_mul, add_zero, h0]
      | succ t =>
        rw [Pi.add_apply, single_one_conv_succ, complexBinomSeq_one_left, one_mul, one_mul,
          DiscreteConvolution.nat_addRingConvolution_apply]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complexBinomSeq] using
          congrFun (hstep t) i
    · intro hi; refine ⟨funext fun i ↦ ?_, fun t ↦ funext fun i ↦ ?_⟩
      · have h0 := congrFun (hi i) 0
        rwa [Pi.add_apply, single_one_conv_zero, complexBinomSeq_one_left, one_mul, add_zero] at h0
      · have ht := congrFun (hi i) (t + 1)
        rw [Pi.add_apply, single_one_conv_succ, complexBinomSeq_one_left, one_mul, one_mul,
          DiscreteConvolution.nat_addRingConvolution_apply] at ht
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complexBinomSeq] using ht
  have hunit : IsUnit (complexBinomSeq (-α) 0) := by
    rw [complexBinomSeq_zero_apply]; exact isUnit_one
  have hinj := DiscreteConvolution.nat_addRingConvolution_right_injective hunit
  rw [hrec_iff]
  have hcoord (i : Fin N) : ((fun n ↦ X n i) = (fun n ↦ complexBinomSeq 1 n * X₀ i) +
      (Pi.single 1 (1 : ℂ) ⋆ᵣ₊ (complexBinomSeq α ⋆ᵣ₊ fun n ↦ (B *ᵥ X n) i))) ↔
      (complexBinomSeq (-α) ⋆ᵣ₊ fun n ↦ X n i) -
        (Pi.single 1 (1 : ℂ) ⋆ᵣ₊ fun n ↦ (B *ᵥ X n) i) =
          fun n ↦ complexBinomSeq (1 - α) n * X₀ i := by
    rw [← hinj.eq_iff, DiscreteConvolution.nat_addRingConvolution_add]
    have hconst : (complexBinomSeq (-α) ⋆ᵣ₊ fun n ↦ complexBinomSeq 1 n * X₀ i) =
        fun n ↦ complexBinomSeq (1 - α) n * X₀ i := by
      ext n; rw [DiscreteConvolution.nat_addRingConvolution_apply]
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [← DiscreteConvolution.nat_addRingConvolution_apply, complexBinomSeq_addRingConvolution,
        show -α + 1 = 1 - α by ring]
    have hmem : (complexBinomSeq (-α) ⋆ᵣ₊
        (Pi.single 1 (1 : ℂ) ⋆ᵣ₊ (complexBinomSeq α ⋆ᵣ₊ fun n ↦ (B *ᵥ X n) i))) =
        Pi.single 1 (1 : ℂ) ⋆ᵣ₊ fun n ↦ (B *ᵥ X n) i := by
      rw [← DiscreteConvolution.nat_addRingConvolution_assoc,
        _root_.DiscreteConvolution.addRingConvolution_comm (complexBinomSeq (-α)),
        DiscreteConvolution.nat_addRingConvolution_assoc,
        ← DiscreteConvolution.nat_addRingConvolution_assoc (complexBinomSeq (-α)),
        complexBinomSeq_addRingConvolution, neg_add_cancel, complexBinomSeq_zero_left,
        _root_.DiscreteConvolution.single_addRingConvolution]
    rw [hconst, hmem, sub_eq_iff_eq_add]
  simp_rw [hcoord]; constructor
  · intro hi n; ext i; have hni := congrFun (hi i) n
    simp only [Pi.sub_apply, DiscreteConvolution.nat_addRingConvolution_apply,
      complexBinomSeq] at hni
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← hni]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; by_cases hs : n - s = 1 <;> simp [hs]
  · intro hn i; ext n; have hni := congrFun (hn n) i
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib] at hni
    simp only [Pi.sub_apply, DiscreteConvolution.nat_addRingConvolution_apply, complexBinomSeq]
    rw [← hni]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : n - s = 1 <;> simp [hs]
end ConvolutionHelpers

/-! ### Characteristic determinant and the Čermák–Győri–Nechvátal matrix stability theorem -/

section MatrixStability
variable {N : ℕ}

/-- Characteristic determinant
$\Delta_{\alpha, A}(z) := \det(z(1 - z^{-1})^\alpha I - (A - I))$ of the constant-order linear
fractional difference system associated to $(\alpha, A)$ at $z \in \mathbb{C}$. -/
noncomputable def linearFracCharDet (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) : ℂ :=
  ((z * (1 - z⁻¹) ^ (α : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) -
    (A - 1).map Complex.ofReal).det

/-- Definitional expansion of `linearFracCharDet`. -/
theorem linearFracCharDet_def (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) :
    linearFracCharDet α A z =
      ((z * (1 - z⁻¹) ^ (α : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (A - 1).map Complex.ofReal).det := (rfl)

/-- Closed-disk eigenvalue characterization of the characteristic root condition: every root
$z \in \mathbb{C} \setminus \{0\}$ of `linearFracCharDet α A z = 0` satisfies $\|z\| < 1$ if and
only if for every eigenvalue $\mu \in \mathbb{C}$ of $B_{\mathbb{C}} := A - I$ and every
$w \in \mathbb{C}$ with $\|w\| \le 1$, one has $(1 - w)^\alpha - \mu w \ne 0$. -/
theorem forall_linearFracCharDet_lt_one_iff_forall_eigenvalue (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (∀ z : ℂ, z ≠ 0 → linearFracCharDet α A z = 0 → ‖z‖ < 1) ↔
      ∀ μ : ℂ, ((μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (A - 1).map Complex.ofReal).det = 0) →
        ∀ w : ℂ, ‖w‖ ≤ 1 → (1 - w) ^ (α : ℂ) - μ * w ≠ 0 := by
  constructor
  · intro hroots μ hμ w hw hzero
    by_cases hw0 : w = 0
    · subst hw0; simp at hzero
    · have hz0 : w⁻¹ ≠ 0 := inv_ne_zero hw0
      have hw_eq : (1 - w) ^ (α : ℂ) = μ * w := sub_eq_zero.mp hzero
      have hz_mu : w⁻¹ * (1 - (w⁻¹)⁻¹) ^ (α : ℂ) = μ := by
        rw [inv_inv, hw_eq, mul_comm μ w, inv_mul_cancel_left₀ hw0]
      have hdet : linearFracCharDet α A w⁻¹ = 0 := by rw [linearFracCharDet_def, hz_mu]; exact hμ
      have hlt : ‖w⁻¹‖ < 1 := hroots w⁻¹ hz0 hdet
      have hge : 1 ≤ ‖w⁻¹‖ := by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
      exact not_lt_of_ge hge hlt
  · intro heig z hz hdet
    by_contra hz_ge; push Not at hz_ge
    set μ : ℂ := z * (1 - z⁻¹) ^ (α : ℂ)
    have hw_le : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz_ge
    have hzero : (1 - z⁻¹) ^ (α : ℂ) - μ * z⁻¹ = 0 := by
      simp only [μ]; rw [mul_right_comm, mul_inv_cancel₀ hz, one_mul, sub_self]
    exact heig μ hdet z⁻¹ hw_le hzero

/-! #### Sufficiency via the Matrix Causal Analytic Wiener $1/F$ theorem -/

private lemma summable_norm_complexBinomSeq_neg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Summable fun n : ℕ ↦ ‖complexBinomSeq (-α) n‖ := by
  simpa [complexBinomSeq] using summable_abs_binomSeq_neg hα₀ hα₁

private lemma nat_addRingConvolution_sum {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [TopologicalSpace R] (f : ℕ → R) (s : Finset ι) (g : ι → ℕ → R) :
    (f ⋆ᵣ₊ ∑ i ∈ s, g i) = ∑ i ∈ s, (f ⋆ᵣ₊ g i) := by
  ext n; simp only [DiscreteConvolution.nat_addRingConvolution_apply, Finset.sum_apply,
    Finset.mul_sum]; exact Finset.sum_comm

private lemma nat_sum_addRingConvolution {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [TopologicalSpace R] (s : Finset ι) (f : ι → ℕ → R) (g : ℕ → R) :
    ((∑ i ∈ s, f i) ⋆ᵣ₊ g) = ∑ i ∈ s, (f i ⋆ᵣ₊ g) := by
  ext n; simp only [DiscreteConvolution.nat_addRingConvolution_apply, Finset.sum_apply,
    Finset.sum_mul]; exact Finset.sum_comm

private noncomputable def wienerKernelMatrix {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) DiscreteConvolution.CausalLpOneAlgebra :=
  let kNeg := DiscreteConvolution.CausalLpOneAlgebra.ofCoeff (complexBinomSeq (-α))
    (summable_norm_complexBinomSeq_neg hα₀ hα₁)
  Matrix.of fun i j ↦
    (if i = j then kNeg else 0) - DiscreteConvolution.CausalLpOneAlgebra.single 1 (B i j)

private lemma map_evalDisk_wienerKernelMatrix {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (B : Matrix (Fin N) (Fin N) ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (wienerKernelMatrix hα₀ hα₁ B).map (fun a ↦ a.evalDisk w) =
      (1 - w) ^ (α : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - w • B := by
  have hkNeg : (DiscreteConvolution.CausalLpOneAlgebra.ofCoeff (complexBinomSeq (-α))
      (summable_norm_complexBinomSeq_neg hα₀ hα₁)).evalDisk w = (1 - w) ^ (α : ℂ) := by
    rw [DiscreteConvolution.CausalLpOneAlgebra.evalDisk_def]
    simp only [DiscreteConvolution.CausalLpOneAlgebra.coeff_ofCoeff, complexBinomSeq]
    exact (hasSum_binomSeq_neg_mul_pow_closedBall hα₀ hα₁ hw).tsum_eq
  ext i j
  simp only [wienerKernelMatrix, Matrix.map_apply, Matrix.of_apply,
    DiscreteConvolution.CausalLpOneAlgebra.evalDisk_sub _ _ hw,
    DiscreteConvolution.CausalLpOneAlgebra.evalDisk_single, pow_one, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, hkNeg, mul_comm]

private lemma isUnit_wienerKernelMatrix {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hroots : ∀ z : ℂ, z ≠ 0 → linearFracCharDet α A z = 0 → ‖z‖ < 1) :
    IsUnit (wienerKernelMatrix hα₀.le hα₁ ((A - 1).map Complex.ofReal)) := by
  rw [DiscreteConvolution.CausalLpOneAlgebra.isUnit_matrix_iff_forall_det_ne_zero]
  intro w hw_ball
  have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_ball
  rw [map_evalDisk_wienerKernelMatrix hα₀.le hα₁ _ hw]
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hfactor : (1 - w) ^ (α : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        w • (A - 1).map Complex.ofReal =
        w • ((w⁻¹ * (1 - (w⁻¹)⁻¹) ^ (α : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          (A - 1).map Complex.ofReal) := by
      rw [inv_inv, smul_sub, smul_smul, mul_inv_cancel_left₀ hw0]
    rw [hfactor, Matrix.det_smul, Fintype.card_fin, ← linearFracCharDet_def]
    refine mul_ne_zero (pow_ne_zero N hw0) fun hdet ↦ not_lt_of_ge ?_
      (hroots w⁻¹ (inv_ne_zero hw0) hdet)
    rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw

private lemma isAsymptoticallyStableZeroLinearFrac_of_forall_roots {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (A : Matrix (Fin N) (Fin N) ℝ)
    (hroots : ∀ z : ℂ, z ≠ 0 → linearFracCharDet α A z = 0 → ‖z‖ < 1) :
    IsAsymptoticallyStableZeroLinearFrac α A := by
  let B : Matrix (Fin N) (Fin N) ℂ := (A - 1).map Complex.ofReal
  let M := wienerKernelMatrix hα₀.le hα₁ B
  obtain ⟨u, hu⟩ := isUnit_wienerKernelMatrix hα₀ hα₁ A hroots
  let Q : Matrix (Fin N) (Fin N) DiscreteConvolution.CausalLpOneAlgebra := ↑u⁻¹
  have hQM : Q * M = 1 := by dsimp only [Q, M, B]; rw [← hu]; exact u.inv_mul
  rw [isAsymptoticallyStableZeroLinearFrac_iff_forall_tendsto]; intro X₀
  let X : ℕ → Fin N → ℂ := fun t i ↦ ((linearFracTrajectory α A X₀ t).ofLp i : ℂ)
  let X₀ℂ : Fin N → ℂ := fun i ↦ (X₀.ofLp i : ℂ)
  have hrec : X 0 = X₀ℂ ∧ ∀ t : ℕ,
      X (t + 1) = X₀ℂ + ∑ j ∈ Finset.range (t + 1), (binomSeq α (t - j) : ℂ) • (B *ᵥ X j) := by
    refine ⟨funext fun i ↦ by simp [X, X₀ℂ], fun t ↦ funext fun i ↦ ?_⟩
    simp only [X, X₀ℂ, B, linearFracTrajectory_succ, WithLp.ofLp_add, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply]
  have hconv := (complexLinearFracRecurrence_iff_conv α B X₀ℂ X).mp hrec
  have hMX (j : Fin N) : (∑ k : Fin N, ((M j k).coeff ⋆ᵣ₊ fun t ↦ X t k)) =
      fun n ↦ complexBinomSeq (1 - α) n * X₀ℂ j := by
    ext n; have hnj := congrFun (hconv n) j
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnj
    rw [Finset.sum_apply, complexBinomSeq, ← hnj]
    simp only [DiscreteConvolution.nat_addRingConvolution_apply, M, wienerKernelMatrix,
      Matrix.of_apply, DiscreteConvolution.CausalLpOneAlgebra.coeff_sub,
      DiscreteConvolution.CausalLpOneAlgebra.coeff_single]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
    · simp only [apply_ite (fun a : DiscreteConvolution.CausalLpOneAlgebra ↦ a.coeff (n - s)),
        DiscreteConvolution.CausalLpOneAlgebra.coeff_ofCoeff,
        DiscreteConvolution.CausalLpOneAlgebra.coeff_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, complexBinomSeq]
    · by_cases hs : n - s = 1 <;> simp [hs, Matrix.mulVec, dotProduct]
  have hX_eq (i : Fin N) : (fun t ↦ X t i) =
      ∑ j : Fin N, ((Q i j).coeff ⋆ᵣ₊ fun n ↦ complexBinomSeq (1 - α) n * X₀ℂ j) := by
    simp_rw [← hMX, nat_addRingConvolution_sum]; rw [Finset.sum_comm]
    have hstep (k : Fin N) : ∑ j : Fin N, ((Q i j).coeff ⋆ᵣ₊ ((M j k).coeff ⋆ᵣ₊ fun t ↦ X t k)) =
        (((Q * M) i k).coeff ⋆ᵣ₊ fun t ↦ X t k) := by
      simp_rw [← DiscreteConvolution.nat_addRingConvolution_assoc,
        ← DiscreteConvolution.CausalLpOneAlgebra.coeff_mul, ← nat_sum_addRingConvolution]
      congr 1; ext n; simp [Matrix.mul_apply]
    simp_rw [hstep, hQM]; rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, DiscreteConvolution.CausalLpOneAlgebra.coeff_one,
        _root_.DiscreteConvolution.single_addRingConvolution]
    · intro k _ hki
      have hc0 : (0 : DiscreteConvolution.CausalLpOneAlgebra).coeff = 0 :=
        funext DiscreteConvolution.CausalLpOneAlgebra.coeff_zero
      rw [Matrix.one_apply_ne (Ne.symm hki), hc0,
        _root_.DiscreteConvolution.zero_addRingConvolution]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hbinom_zero : Tendsto (complexBinomSeq (1 - α)) atTop (𝓝 0) := by
    rw [show complexBinomSeq (1 - α) = fun n ↦ (binomSeq (1 - α) n : ℂ) from rfl]
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_binomSeq_zero_of_nonneg (sub_nonneg.mpr hα₁) (sub_lt_self 1 hα₀))
  have hX_zero (i : Fin N) : Tendsto (fun t ↦ X t i) atTop (𝓝 0) := by
    rw [hX_eq i]
    refine (tendsto_finset_sum_zero Finset.univ fun j _ ↦
      DiscreteConvolution.tendsto_nat_addRingConvolution_zero_of_summable_norm_of_tendsto_zero
        (Q i j).summable_norm_coeff (by simpa using hbinom_zero.mul_const (X₀ℂ j))).congr
      fun t ↦ (Finset.sum_apply t Finset.univ _).symm
  have hofLp_zero : Tendsto (fun t ↦ (linearFracTrajectory α A X₀ t).ofLp) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦
      ((Complex.continuous_re.tendsto 0).comp (hX_zero i)).congr fun t ↦ Complex.ofReal_re _
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).tendsto 0).comp hofLp_zero

/-! #### Necessity via eigenvector reduction and Abel generating-function asymptotics -/

private noncomputable def scalarComplexProp (α : ℝ) (μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | t + 1 =>
      1 + (Finset.range (t + 1)).attach.sum fun j ↦
        (binomSeq α (t - j.1) : ℂ) * (μ * scalarComplexProp α μ j.1)
termination_by n => n
decreasing_by have := Finset.mem_range.mp j.2; omega

@[simp] private lemma scalarComplexProp_zero (α : ℝ) (μ : ℂ) :
    scalarComplexProp α μ 0 = 1 := by rw [scalarComplexProp]

@[simp] private lemma scalarComplexProp_succ (α : ℝ) (μ : ℂ) (t : ℕ) :
    scalarComplexProp α μ (t + 1) =
      1 + ∑ j ∈ Finset.range (t + 1),
        (binomSeq α (t - j) : ℂ) * (μ * scalarComplexProp α μ j) := by
  rw [scalarComplexProp]
  exact congrArg (1 + ·) (Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    (binomSeq α (t - j) : ℂ) * (μ * scalarComplexProp α μ j))

private lemma map_propagator_mulVec_eigenvector (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    {μ : ℂ} {v : Fin N → ℂ} (hv : (A - 1).map Complex.ofReal *ᵥ v = μ • v) (t : ℕ) :
    (linearFracPropagator α A t).map Complex.ofReal *ᵥ v = scalarComplexProp α μ t • v := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h1 : ((1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal) = 1 := by
        ext r c; by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
      simp [h1]
    | succ m =>
      have hmap :
          (linearFracPropagator α A (m + 1)).map Complex.ofReal =
            1 + ∑ j ∈ Finset.range (m + 1), (binomSeq α (m - j) : ℂ) •
              ((A - 1).map Complex.ofReal *
                (linearFracPropagator α A j).map Complex.ofReal) := by
        ext r c; rw [linearFracPropagator_succ]
        by_cases hrc : r = c <;>
          simp [Matrix.one_apply, hrc, Matrix.sum_apply, Matrix.mul_apply, Complex.ofReal_sum]
      rw [hmap, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, scalarComplexProp_succ,
        add_smul, one_smul, Finset.sum_smul]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih j (Finset.mem_range.mp hj),
        Matrix.mulVec_smul, hv, smul_smul, smul_smul]
      congr 1; ring

private lemma tendsto_scalarComplexProp_zero_of_eigenvalue {α : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hstab : IsAsymptoticallyStableZeroLinearFrac α A)
    {μ : ℂ} (hdet : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (A - 1).map Complex.ofReal).det = 0) :
    Tendsto (scalarComplexProp α μ) atTop (𝓝 0) := by
  have hprop := (isAsymptoticallyStableZeroLinearFrac_iff_tendsto_propagator α A).mp hstab
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv : (A - 1).map Complex.ofReal *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact hv0.symm
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv_ne
  have hmap_zero : Tendsto (fun t ↦ (linearFracPropagator α A t).map Complex.ofReal)
      atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ by
      simpa [Function.comp_def, Matrix.map_apply] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hprop r) c)
  have hvec : Tendsto (fun t ↦ ((linearFracPropagator α A t).map Complex.ofReal *ᵥ v) i)
      atTop (𝓝 0) := by
    have hc : Continuous fun P : Matrix (Fin N) (Fin N) ℂ ↦ (P *ᵥ v) i :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hmap_zero
  have hmul : Tendsto (fun t ↦ (v i)⁻¹ * ((linearFracPropagator α A t).map Complex.ofReal *ᵥ v) i)
      atTop (𝓝 0) := by simpa using hvec.const_mul (v i)⁻¹
  refine hmul.congr fun t ↦ ?_
  rw [map_propagator_mulVec_eigenvector α A hv t, Pi.smul_apply, smul_eq_mul,
    mul_comm _ (v i), inv_mul_cancel_left₀ hvi]

private lemma scalarComplexProp_conv_eq (α : ℝ) (μ : ℂ) :
    ((complexBinomSeq (-α) - Pi.single 1 μ) ⋆ᵣ₊ scalarComplexProp α μ) =
      complexBinomSeq (1 - α) := by
  let B₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ μ
  let X₀₁ : Fin 1 → ℂ := fun _ ↦ 1
  let X₁ : ℕ → Fin 1 → ℂ := fun t _ ↦ scalarComplexProp α μ t
  have hrec : X₁ 0 = X₀₁ ∧ ∀ t : ℕ,
      X₁ (t + 1) = X₀₁ + ∑ j ∈ Finset.range (t + 1), (binomSeq α (t - j) : ℂ) • (B₁ *ᵥ X₁ j) := by
    refine ⟨funext fun _ ↦ by simp [X₁, X₀₁], fun t ↦ funext fun _ ↦ ?_⟩
    simp [X₁, X₀₁, B₁, Matrix.mulVec, dotProduct]
  have hconv := (complexLinearFracRecurrence_iff_conv α B₁ X₀₁ X₁).mp hrec
  ext n; have hn := congrFun (hconv n) 0
  simp only [X₁, X₀₁, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hn
  rw [DiscreteConvolution.nat_addRingConvolution_apply, complexBinomSeq, ← hn]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : n - s = 1
  · simp [hs, B₁, Matrix.mulVec, dotProduct, sub_mul, complexBinomSeq]
  · simp [hs, complexBinomSeq]

private lemma summable_norm_mul_pow_of_tendsto_zero {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 0))
    {w : ℂ} (hw : ‖w‖ < 1) : Summable fun n : ℕ ↦ ‖x n * w ^ n‖ := by
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hx) 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖x k‖
  have hx_le (n : ℕ) : ‖x n‖ ≤ C := by
    by_cases hn : n < N₀
    · linarith [Finset.single_le_sum (f := fun k ↦ ‖x k‖)
        (fun k _ ↦ norm_nonneg (x k)) (Finset.mem_range.mpr hn)]
    · have hn1 : ‖x n‖ < 1 := by simpa [dist_zero_right] using hN₀ n (Nat.le_of_not_lt hn)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N₀) ↦ norm_nonneg (x k)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left C)
  rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hx_le n) (pow_nonneg (norm_nonneg w) n)

private lemma scalarComplexProp_genFun_mul_eq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {μ : ℂ} (hx : Tendsto (scalarComplexProp α μ) atTop (𝓝 0)) {w : ℂ} (hw : ‖w‖ < 1) :
    ((1 - w) ^ (α : ℂ) - μ * w) * (∑' n : ℕ, scalarComplexProp α μ n * w ^ n) =
      (1 - w) ^ ((α - 1 : ℝ) : ℂ) := by
  let aμ : DiscreteConvolution.CausalLpOneAlgebra :=
    DiscreteConvolution.CausalLpOneAlgebra.ofCoeff (complexBinomSeq (-α))
      (summable_norm_complexBinomSeq_neg hα₀ hα₁) -
      DiscreteConvolution.CausalLpOneAlgebra.single 1 μ
  have haμ_coeff : aμ.coeff = complexBinomSeq (-α) - Pi.single 1 μ := by
    ext n; simp [aμ, DiscreteConvolution.CausalLpOneAlgebra.coeff_single]
  have haμ_eval : aμ.evalDisk w = (1 - w) ^ (α : ℂ) - μ * w := by
    rw [DiscreteConvolution.CausalLpOneAlgebra.evalDisk_sub _ _ hw.le,
      DiscreteConvolution.CausalLpOneAlgebra.evalDisk_single, pow_one,
      DiscreteConvolution.CausalLpOneAlgebra.evalDisk_def]
    simp only [DiscreteConvolution.CausalLpOneAlgebra.coeff_ofCoeff, complexBinomSeq]
    rw [(hasSum_binomSeq_neg_mul_pow_closedBall hα₀ hα₁ hw.le).tsum_eq]
  have hsumm_x_norm := summable_norm_mul_pow_of_tendsto_zero hx hw
  have hprod : HasSum (fun p : ℕ × ℕ ↦
      (aμ.coeff p.1 * w ^ p.1) * (scalarComplexProp α μ p.2 * w ^ p.2))
      (((1 - w) ^ (α : ℂ) - μ * w) * ∑' n : ℕ, scalarComplexProp α μ n * w ^ n) := by
    rw [← haμ_eval]
    exact (aμ.hasSum_evalDisk hw.le).mul hsumm_x_norm.of_norm.hasSum
      (summable_mul_of_summable_norm (aμ.summable_norm_coeff_mul_pow hw.le) hsumm_x_norm)
  have hsigma : HasSum (fun p : Σ n : ℕ, Finset.antidiagonal n ↦
      (aμ.coeff p.2.1.1 * scalarComplexProp α μ p.2.1.2) * w ^ p.1)
      (((1 - w) ^ (α : ℂ) - μ * w) * ∑' n : ℕ, scalarComplexProp α μ n * w ^ n) := by
    refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hprod).congr_fun ?_
    rintro ⟨n, ⟨i, j⟩, hij⟩
    have hpow : w ^ i * w ^ j = w ^ n := by rw [← pow_add, Finset.mem_antidiagonal.mp hij]
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [← hpow]; ring
  have hfiber : HasSum (fun n : ℕ ↦ (binomSeq (1 - α) n : ℂ) * w ^ n)
      (((1 - w) ^ (α : ℂ) - μ * w) * ∑' n : ℕ, scalarComplexProp α μ n * w ^ n) := by
    refine hsigma.sigma fun n ↦ ?_
    have hsum : (∑ y : Finset.antidiagonal n,
        (aμ.coeff y.1.1 * scalarComplexProp α μ y.1.2) * w ^ n) =
        (binomSeq (1 - α) n : ℂ) * w ^ n := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal n)
        (fun p ↦ (aμ.coeff p.1 * scalarComplexProp α μ p.2) * w ^ n),
        ← Finset.sum_mul, ← _root_.DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
        haμ_coeff, scalarComplexProp_conv_eq, complexBinomSeq]
    simpa only [hsum] using hasSum_fintype
      (fun y : Finset.antidiagonal n ↦ (aμ.coeff y.1.1 * scalarComplexProp α μ y.1.2) * w ^ n)
  have hrhs : HasSum (fun n : ℕ ↦ (binomSeq (1 - α) n : ℂ) * w ^ n)
      ((1 - w) ^ ((α - 1 : ℝ) : ℂ)) := by
    simpa [show -((1 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; ring] using
      hasSum_binomSeq_mul_pow (α := 1 - α) hw
  exact hfiber.unique hrhs

private lemma tendsto_one_sub_mul_tsum_zero_of_tendsto_zero {x : ℕ → ℂ}
    (hx : Tendsto x atTop (𝓝 0)) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) :
    Tendsto (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) * ∑' n : ℕ, x n * ((r : ℂ) * w₀) ^ n)
      (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hx) (ε / 2) (half_pos hε)
  let S : ℝ := ∑ n ∈ Finset.range N₀, ‖x n‖
  have hS1_pos : 0 < S + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  refine ⟨min 1 (ε / 2 / (S + 1)), lt_min zero_lt_one (div_pos (half_pos hε) hS1_pos),
    fun r hr_lt hr_dist ↦ ?_⟩
  rw [mem_Iio] at hr_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1r_lt_one : 1 - r < 1 := by
    have hd : |r - 1| < 1 := hr_dist.trans_le (min_le_left _ _)
    rwa [abs_sub_comm, abs_of_pos h1r_pos] at hd
  have h1r_lt_eps : 1 - r < ε / 2 / (S + 1) := by
    have hd : |r - 1| < ε / 2 / (S + 1) := hr_dist.trans_le (min_le_right _ _)
    rwa [abs_sub_comm, abs_of_pos h1r_pos] at hd
  have hr_pos : 0 < r := by linarith
  have hrw_norm : ‖(r : ℂ) * w₀‖ = r := by
    rw [norm_mul, hw₀, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hrw_lt : ‖(r : ℂ) * w₀‖ < 1 := hrw_norm.trans_lt hr_lt
  have hsumm_norm := summable_norm_mul_pow_of_tendsto_zero hx hrw_lt
  have hsplit := (hsumm_norm.of_norm.sum_add_tsum_nat_add N₀).symm
  have hhead : ‖∑ n ∈ Finset.range N₀, x n * ((r : ℂ) * w₀) ^ n‖ ≤ S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_pow, hrw_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr_pos.le hr_lt.le)
  have htail : ‖∑' m : ℕ, x (m + N₀) * ((r : ℂ) * w₀) ^ (m + N₀)‖ ≤ (ε / 2) * (1 - r)⁻¹ := by
    have hshift : Summable fun m : ℕ ↦ ‖x (m + N₀) * ((r : ℂ) * w₀) ^ (m + N₀)‖ :=
      (summable_nat_add_iff N₀).mpr hsumm_norm
    calc ‖∑' m : ℕ, x (m + N₀) * ((r : ℂ) * w₀) ^ (m + N₀)‖
        ≤ ∑' m : ℕ, ‖x (m + N₀) * ((r : ℂ) * w₀) ^ (m + N₀)‖ := norm_tsum_le_tsum_norm hshift
      _ ≤ ∑' m : ℕ, (ε / 2) * r ^ m := by
        refine hshift.tsum_le_tsum (fun m ↦ ?_)
          ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (ε / 2))
        rw [norm_mul, norm_pow, hrw_norm, pow_add]
        have hxm : ‖x (m + N₀)‖ ≤ ε / 2 :=
          (by simpa [dist_zero_right] using hN₀ (m + N₀) (Nat.le_add_left N₀ m) :
            ‖x (m + N₀)‖ < ε / 2).le
        calc ‖x (m + N₀)‖ * (r ^ m * r ^ N₀) ≤ ‖x (m + N₀)‖ * (r ^ m * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_lt.le) (pow_nonneg hr_pos.le m))
              (norm_nonneg _)
          _ ≤ (ε / 2) * r ^ m := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hxm (pow_nonneg hr_pos.le m)
      _ = (ε / 2) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le, hsplit]
  calc (1 - r) * ‖(∑ n ∈ Finset.range N₀, x n * ((r : ℂ) * w₀) ^ n) +
        ∑' m : ℕ, x (m + N₀) * ((r : ℂ) * w₀) ^ (m + N₀)‖
      ≤ (1 - r) * (S + (ε / 2) * (1 - r)⁻¹) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hhead htail)) h1r_pos.le
    _ = (1 - r) * S + ε / 2 := by rw [mul_add, mul_left_comm, mul_inv_cancel₀ h1r_pos.ne', mul_one]
    _ ≤ (1 - r) * (S + 1) + ε / 2 := by linarith
    _ < (ε / 2 / (S + 1)) * (S + 1) + ε / 2 := by gcongr
    _ = ε := by rw [div_mul_cancel₀ _ hS1_pos.ne', add_halves]

private lemma mem_slitPlane_one_sub_of_norm_le_one_local {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    1 - w ∈ Complex.slitPlane := by
  have hre_le : w.re ≤ 1 := ((le_abs_self w.re).trans (Complex.abs_re_le_norm w)).trans hw
  have hre_ne : w.re ≠ 1 := fun hre1 ↦ hw1 <| by
    have hns : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    have him0 : w.im = 0 := by nlinarith
    apply Complex.ext <;> simp [hre1, him0]
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  simp only [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr (lt_of_le_of_ne hre_le hre_ne)

private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (s : ℂ) : z ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private lemma not_tendsto_scalarComplexProp_zero_of_disk_root {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {μ w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1)
    (hD₀ : (1 - w₀) ^ (α : ℂ) - μ * w₀ = 0) :
    ¬ Tendsto (scalarComplexProp α μ) atTop (𝓝 0) := by
  intro hx_zero
  by_cases hw1 : w₀ = 1
  · subst hw1
    rw [sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), mul_one, zero_sub,
      neg_eq_zero] at hD₀
    subst hD₀
    have hconst : ∀ t : ℕ, scalarComplexProp α 0 t = 1 := fun t ↦ by cases t <;> simp
    exact one_ne_zero
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hx_zero)
  · have h1w₀_ne : 1 - w₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    rcases lt_or_eq_of_le hw₀ with hw_lt | hw_eq
    · have hid := scalarComplexProp_genFun_mul_eq hα₀.le hα₁ hx_zero hw_lt
      rw [hD₀, zero_mul] at hid
      exact cpow_ne_zero_of_ne_zero h1w₀_ne ((α - 1 : ℝ) : ℂ) hid.symm
    · have hw₀_ne0 : w₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_eq; exact zero_ne_one hw_eq
      let D : ℂ → ℂ := fun w ↦ (1 - w) ^ (α : ℂ) - μ * w
      have hslit : 1 - w₀ ∈ Complex.slitPlane :=
        mem_slitPlane_one_sub_of_norm_le_one_local hw₀ hw1
      have hD_diff : DifferentiableAt ℂ D w₀ :=
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const hslit).sub
          ((differentiableAt_const μ).mul differentiableAt_id)
      have hslope_w : Tendsto (fun z : ℂ ↦ (z - w₀)⁻¹ * (D z - D w₀))
          (𝓝[≠] w₀) (𝓝 (deriv D w₀)) := hasDerivAt_iff_tendsto_slope.mp hD_diff.hasDerivAt
      have hg_tendsto : Tendsto (fun r : ℝ ↦ (r : ℂ) * w₀) (𝓝[<] 1) (𝓝[≠] w₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun r : ℝ ↦ (r : ℂ) * w₀ :=
            Complex.continuous_ofReal.mul continuous_const
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          rw [mem_compl_singleton_iff]; intro heq
          have hr1 : (r : ℂ) = 1 := mul_right_cancel₀ hw₀_ne0 (by simpa using heq)
          exact (mem_Iio.mp hr).ne (Complex.ofReal_injective hr1)
      have hquot : Tendsto (fun r : ℝ ↦ D ((r : ℂ) * w₀) / ((1 - r : ℝ) : ℂ))
          (𝓝[<] 1) (𝓝 (-w₀ * deriv D w₀)) := by
        refine ((hslope_w.comp hg_tendsto).const_mul (-w₀)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have h1r_ne : ((1 - r : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (mem_Iio.mp hr).ne')
        dsimp only [Function.comp_apply]
        have hD_w₀ : D w₀ = 0 := hD₀
        rw [hD_w₀, sub_zero, show (r : ℂ) * w₀ - w₀ = -(((1 - r : ℝ) : ℂ) * w₀) by push_cast; ring]
        field_simp [hw₀_ne0, h1r_ne]
      have hprod_zero : Tendsto (fun r : ℝ ↦ (D ((r : ℂ) * w₀) / ((1 - r : ℝ) : ℂ)) *
          (((1 - r : ℝ) : ℂ) * ∑' n : ℕ, scalarComplexProp α μ n * ((r : ℂ) * w₀) ^ n))
          (𝓝[<] 1) (𝓝 0) := by
        simpa using hquot.mul (tendsto_one_sub_mul_tsum_zero_of_tendsto_zero hx_zero hw_eq)
      have hlhs_zero :
          Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * w₀) ^ ((α - 1 : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
        refine hprod_zero.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have h1r_ne : ((1 - r : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr.2.ne')
        have hrw_lt : ‖(r : ℂ) * w₀‖ < 1 := by
          rw [norm_mul, hw_eq, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
        rw [← mul_assoc, div_mul_cancel₀ _ h1r_ne]
        exact scalarComplexProp_genFun_mul_eq hα₀.le hα₁ hx_zero hrw_lt
      have hrhs_lim : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * w₀) ^ ((α - 1 : ℝ) : ℂ))
          (𝓝[<] 1) (𝓝 ((1 - w₀) ^ ((α - 1 : ℝ) : ℂ))) := by
        have hdiff_rhs : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z) ^ ((α - 1 : ℝ) : ℂ)) w₀ :=
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const hslit
        have hc : ContinuousAt (fun r : ℝ ↦ (1 - (r : ℂ) * w₀) ^ ((α - 1 : ℝ) : ℂ)) 1 := by
          refine ContinuousAt.comp (g := fun z : ℂ ↦ (1 - z) ^ ((α - 1 : ℝ) : ℂ)) ?_
            ((Complex.continuous_ofReal.mul continuous_const).continuousAt (x := 1))
          simpa using hdiff_rhs.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact cpow_ne_zero_of_ne_zero h1w₀_ne ((α - 1 : ℝ) : ℂ)
        (tendsto_nhds_unique hrhs_lim hlhs_zero)

/-- **Čermák–Győri–Nechvátal / Abu-Saris–Al-Mdallal Matrix Stability Theorem**: for any dimension
$N \in \mathbb{N}$, fractional order $0 < \alpha \le 1$, and real matrix $A \in M_N(\mathbb{R})$,
the zero solution of $X(t + 1) = X_0 + \sum_{j=0}^t k^\alpha(t - j)\,(A - I)\,X(j)$ is
asymptotically stable if and only if every nonzero root $z \in \mathbb{C} \setminus \{0\}$ of
`linearFracCharDet α A z = 0` satisfies $\|z\| < 1$. -/
theorem isAsymptoticallyStableZeroLinearFrac_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔
      ∀ z : ℂ, z ≠ 0 → linearFracCharDet α A z = 0 → ‖z‖ < 1 := by
  refine ⟨fun hstab ↦ ?_, isAsymptoticallyStableZeroLinearFrac_of_forall_roots hα₀ hα₁ A⟩
  rw [forall_linearFracCharDet_lt_one_iff_forall_eigenvalue]; intro μ hdet w hw hD₀
  exact not_tendsto_scalarComplexProp_zero_of_disk_root hα₀ hα₁ hw hD₀
    (tendsto_scalarComplexProp_zero_of_eigenvalue hstab hdet)

/-! #### Real-eigenvalue teardrop criterion and triangular / diagonal specializations -/

private lemma forall_norm_le_one_cpow_sub_mul_ne_zero_iff {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (r : ℝ) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → (1 - w) ^ (α : ℂ) - ((r - 1 : ℝ) : ℂ) * w ≠ 0) ↔
      1 - 2 ^ α < r ∧ r < 1 := by
  constructor
  · intro hno
    let ψ : ℝ → ℝ := fun t ↦ (1 - t) ^ α + (1 - r) * t
    have hψ_cont : Continuous ψ :=
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα₀.le).add
        (continuous_const.mul continuous_id)
    have hψ_ne : ∀ t ∈ Icc (-1 : ℝ) 1, ψ t ≠ 0 := by
      intro t ht h0
      have hw : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨ht.1, ht.2⟩
      apply hno (t : ℂ) hw
      have hc : ((ψ t : ℝ) : ℂ) = (1 - (t : ℂ)) ^ (α : ℂ) - ((r - 1 : ℝ) : ℂ) * (t : ℂ) := by
        simp only [ψ, Complex.ofReal_add, Complex.ofReal_cpow (sub_nonneg.mpr ht.2),
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring
      rw [← hc, h0, Complex.ofReal_zero]
    have hψ0 : ψ 0 = 1 := by simp [ψ]
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hψ_neg1 : ψ (-1) ≤ 0 := by
        have h2 : (1 - (-1 : ℝ)) ^ α = (2 : ℝ) ^ α := by norm_num
        simp only [ψ, h2]; linarith
      obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
        hψ_cont.continuousOn ⟨hψ_neg1, by linarith⟩
      exact hψ_ne t ⟨ht.1, ht.2.trans zero_le_one⟩ hψt
    · by_contra hge; push Not at hge
      have hψ1 : ψ 1 ≤ 0 := by
        simp only [ψ, sub_self, Real.zero_rpow hα₀.ne', zero_add, mul_one]; linarith
      obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
        hψ_cont.continuousOn ⟨hψ1, by linarith⟩
      exact hψ_ne t ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2⟩ hψt
  · rintro ⟨hr₀, hr₁⟩ w hw hzero
    by_cases hw1 : w = 1
    · subst hw1
      rw [sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), mul_one, zero_sub,
        neg_eq_zero, Complex.ofReal_eq_zero] at hzero
      linarith
    · have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
      have hcpow_mul : (1 - w) ^ (α : ℂ) * (1 - w) ^ (-(α : ℂ)) = 1 := by
        rw [Complex.cpow_def_of_ne_zero h1w_ne, Complex.cpow_def_of_ne_zero h1w_ne,
          ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero]
      have hprod :
          (1 + ((1 - r : ℝ) : ℂ) * w * (1 - w) ^ (-(α : ℂ))) =
            ((1 - w) ^ (α : ℂ) - ((r - 1 : ℝ) : ℂ) * w) * (1 - w) ^ (-(α : ℂ)) := by
        rw [sub_mul, hcpow_mul]; push_cast; ring
      have hre_zero : (1 + ((1 - r : ℝ) : ℂ) * w * (1 - w) ^ (-(α : ℂ))).re = 0 := by
        rw [hprod, hzero, zero_mul, Complex.zero_re]
      linarith [re_one_add_mul_cpow_neg_pos hα₀ hα₁ (by linarith : 0 ≤ 1 - r)
        (by linarith : 1 - r < 2 ^ α) hw hw1]

/-- Upper-triangular matrix stability criterion: for $0 < \alpha \le 1$ and an upper-triangular
real matrix $A \in M_N(\mathbb{R})$ (`A.BlockTriangular id`), the zero solution is asymptotically
stable if and only if every diagonal entry $A_{ii}$ lies strictly in $(1 - 2^\alpha, 1)$. -/
theorem isAsymptoticallyStableZeroLinearFrac_of_isUpperTriangular_iff {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.BlockTriangular id) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔
      ∀ i : Fin N, 1 - 2 ^ α < A i i ∧ A i i < 1 := by
  rw [isAsymptoticallyStableZeroLinearFrac_iff hα₀ hα₁ A,
    forall_linearFracCharDet_lt_one_iff_forall_eigenvalue]
  have hdet_iff (μ : ℂ) :
      (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (A - 1).map Complex.ofReal).det = 0 ↔
        ∃ i : Fin N, μ = ((A i i - 1 : ℝ) : ℂ) := by
    have htri : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (A - 1).map Complex.ofReal).BlockTriangular id := fun i j hij ↦ by
      dsimp only [id_eq] at hij; simp [hij.ne', hA hij]
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.map_apply, sub_eq_zero]
  simp_rw [hdet_iff, ← forall_norm_le_one_cpow_sub_mul_ne_zero_iff hα₀ hα₁]
  exact ⟨fun h i w hw ↦ h ((A i i - 1 : ℝ) : ℂ) ⟨i, rfl⟩ w hw,
    fun h μ ⟨i, hμ⟩ w hw ↦ hμ ▸ h i w hw⟩

/-- Diagonal matrix stability criterion: for $0 < \alpha \le 1$ and $d \colon \mathrm{Fin}\,N \to
\mathbb{R}$, the zero solution for `Matrix.diagonal d` is asymptotically stable if and only if
$1 - 2^\alpha < d_i < 1$ for every $i$. -/
theorem isAsymptoticallyStableZeroLinearFrac_diagonal_iff {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (d : Fin N → ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α (Matrix.diagonal d) ↔
      ∀ i : Fin N, 1 - 2 ^ α < d i ∧ d i < 1 := by
  have htri : (Matrix.diagonal d).BlockTriangular id :=
    fun i j hij ↦ Matrix.diagonal_apply_ne' d hij.ne
  simpa using isAsymptoticallyStableZeroLinearFrac_of_isUpperTriangular_iff hα₀ hα₁ htri

end MatrixStability

/-! ### Scalar stability interval ($1 - 2^\alpha < r < 1$) and concrete benchmark witnesses -/

section ScalarAndBenchmarks

/-- Explicit $1 \times 1$ formula for the characteristic determinant `linearFracCharDet`. -/
theorem linearFracCharDet_one (α : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (z : ℂ) :
    linearFracCharDet α A z = z * (1 - z⁻¹) ^ (α : ℂ) - ((A 0 0 - 1 : ℝ) : ℂ) := by
  simp [linearFracCharDet_def]

/-- Scalar $1 \times 1$ matrix stability interval: for $0 < \alpha \le 1$ and
$A \in M_1(\mathbb{R})$, the zero solution is asymptotically stable if and only if
$1 - 2^\alpha < A_{0, 0} < 1$. -/
theorem isAsymptoticallyStableZeroLinearFrac_one_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (A : Matrix (Fin 1) (Fin 1) ℝ) :
    IsAsymptoticallyStableZeroLinearFrac α A ↔ 1 - 2 ^ α < A 0 0 ∧ A 0 0 < 1 := by
  have htri : A.BlockTriangular id := fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
  simpa [Unique.forall_iff] using
    isAsymptoticallyStableZeroLinearFrac_of_isUpperTriangular_iff hα₀ hα₁ htri

/-- Scalar trajectory $x \colon \mathbb{N} \to \mathbb{R}$ of the constant-order linear fractional
difference equation $x(0) = x_0$ and
$x(t + 1) = x_0 + \sum_{j=0}^t k^\alpha(t - j)\,(r - 1)\,x(j)$. -/
noncomputable def scalarLinearFracTrajectory (α r x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
      x₀ + (Finset.range (t + 1)).attach.sum fun j ↦
        binomSeq α (t - j.1) * (r - 1) * scalarLinearFracTrajectory α r x₀ j.1
termination_by n => n
decreasing_by have := Finset.mem_range.mp j.2; omega

/-- Initial condition `scalarLinearFracTrajectory α r x₀ 0 = x₀`. -/
@[simp, grind =] theorem scalarLinearFracTrajectory_zero (α r x₀ : ℝ) :
    scalarLinearFracTrajectory α r x₀ 0 = x₀ := by rw [scalarLinearFracTrajectory]

/-- One-step Volterra recurrence formula for `scalarLinearFracTrajectory`. -/
@[simp, grind =] theorem scalarLinearFracTrajectory_succ (α r x₀ : ℝ) (t : ℕ) :
    scalarLinearFracTrajectory α r x₀ (t + 1) =
      x₀ + ∑ j ∈ Finset.range (t + 1),
        binomSeq α (t - j) * (r - 1) * scalarLinearFracTrajectory α r x₀ j := by
  rw [scalarLinearFracTrajectory]
  exact congrArg (x₀ + ·) (Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    binomSeq α (t - j) * (r - 1) * scalarLinearFracTrajectory α r x₀ j)

/-- Euler Gamma-quotient unfolding of `scalarLinearFracTrajectory` for $\alpha > 0$. -/
theorem scalarLinearFracTrajectory_succ_eq_gamma_sum {α : ℝ} (hα : 0 < α) (r x₀ : ℝ) (t : ℕ) :
    scalarLinearFracTrajectory α r x₀ (t + 1) = x₀ + ∑ j ∈ Finset.range (t + 1),
      (Real.Gamma ((t - j : ℕ) + α) / (Real.Gamma α * Real.Gamma ((t - j : ℕ) + 1))) *
        (r - 1) * scalarLinearFracTrajectory α r x₀ j := by
  rw [scalarLinearFracTrajectory_succ]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [binomSeq_eq_gamma_div hα (t - j)]

private lemma ofLp_linearFracTrajectory_fin_one (α r x₀ : ℝ) (t : ℕ) :
    (linearFracTrajectory α (Matrix.of fun _ _ : Fin 1 ↦ r)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ x₀) t).ofLp 0 = scalarLinearFracTrajectory α r x₀ t := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [linearFracTrajectory_succ, scalarLinearFracTrajectory_succ, WithLp.ofLp_add,
        WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply, WithLp.ofLp_toLp]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, ih j (Finset.mem_range.mp hj),
        mul_assoc]

/-- **Scalar Constant-Order Asymptotic Stability Interval**: for $0 < \alpha \le 1$ and
$r \in \mathbb{R}$, every trajectory `scalarLinearFracTrajectory α r x₀` converges to $0$ as
$t \to \infty$ if and only if $1 - 2^\alpha < r < 1$. -/
theorem tendsto_scalarLinearFracTrajectory_zero_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (r : ℝ) :
    (∀ x₀ : ℝ, Tendsto (scalarLinearFracTrajectory α r x₀) atTop (𝓝 0)) ↔
      1 - 2 ^ α < r ∧ r < 1 := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ r
  have hr : (1 - 2 ^ α < r ∧ r < 1) ↔ (1 - 2 ^ α < A₁ 0 0 ∧ A₁ 0 0 < 1) := by simp [A₁]
  rw [hr, ← isAsymptoticallyStableZeroLinearFrac_one_iff hα₀ hα₁ A₁,
    isAsymptoticallyStableZeroLinearFrac_iff_forall_tendsto]
  constructor
  · intro h X₀
    have h0 : Tendsto (fun t ↦ (linearFracTrajectory α A₁ X₀ t).ofLp) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_; rw [Subsingleton.elim i 0]
      have hX₀ : X₀ = WithLp.toLp 2 fun _ : Fin 1 ↦ X₀.ofLp 0 := by
        apply WithLp.ofLp_injective 2; ext j; rw [Subsingleton.elim j 0]
      rw [hX₀]
      exact (h (X₀.ofLp 0)).congr fun t ↦ (ofLp_linearFracTrajectory_fin_one α r (X₀.ofLp 0) t).symm
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).tendsto 0).comp h0
  · intro h x₀
    have hcoord : Tendsto (fun t ↦
        (linearFracTrajectory α A₁ (WithLp.toLp 2 fun _ : Fin 1 ↦ x₀) t).ofLp 0) atTop (𝓝 0) :=
      ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
        (h (WithLp.toLp 2 fun _ : Fin 1 ↦ x₀))
    exact hcoord.congr (ofLp_linearFracTrajectory_fin_one α r x₀)

/-! #### Concrete matrix and scalar benchmark / sharpness witnesses -/

/-- At $A = I$, every trajectory of `linearFracTrajectory α 1 X₀` is constant: $X(t) = X_0$ for all
$t \in \mathbb{N}$ and every real order $\alpha \in \mathbb{R}$. -/
@[simp] theorem linearFracTrajectory_one {N : ℕ} (α : ℝ) (X₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    linearFracTrajectory α (1 : Matrix (Fin N) (Fin N) ℝ) X₀ t = X₀ := by
  cases t <;> simp [linearFracTrajectory_succ]

/-- At the critical unit matrix $A = I$, the zero equilibrium is Lyapunov stable for every
dimension $N \in \mathbb{N}$ and order $\alpha \in \mathbb{R}$. -/
theorem isStableZeroLinearFrac_one {N : ℕ} (α : ℝ) :
    IsStableZeroLinearFrac α (1 : Matrix (Fin N) (Fin N) ℝ) :=
  (isStableZeroLinearFrac_iff_forall_nat _ _).mpr
    fun ε hε ↦ ⟨ε, hε, fun _ hX₀ _ ↦ by simpa using hX₀⟩

/-- Boundary sharpness at $A = I$: in positive dimension $N \ge 1$ (`[NeZero N]`), the zero
solution for $A = I$ is Lyapunov stable yet **not** asymptotically stable for any
$\alpha \in \mathbb{R}$. -/
theorem not_isAsymptoticallyStableZeroLinearFrac_one {N : ℕ} [NeZero N] (α : ℝ) :
    ¬ IsAsymptoticallyStableZeroLinearFrac α (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [isAsymptoticallyStableZeroLinearFrac_iff_forall_tendsto]; intro h
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((h e₀).congr fun t ↦ linearFracTrajectory_one α e₀ t)
  have h10 : (1 : ℝ) = 0 := by simpa [e₀] using congrFun (congrArg (WithLp.ofLp (p := 2)) he₀) 0
  exact one_ne_zero h10

/-- Classical $\alpha = 1$ benchmark: $r = -1/2 \in (-1, 1)$ is asymptotically stable at order
$\alpha = 1$. -/
theorem isAsymptoticallyStableZeroLinearFrac_one_neg_half :
    IsAsymptoticallyStableZeroLinearFrac 1 (Matrix.of fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ)) := by
  rw [isAsymptoticallyStableZeroLinearFrac_one_iff zero_lt_one le_rfl]; norm_num

/-- Fractional memory shrinkage benchmark: although $r = -1/2$ is asymptotically stable at
$\alpha = 1$, it is **unstable** at fractional order $\alpha = 1/2$ since
$-1/2 < 1 - \sqrt{2} = 1 - 2^{1/2}$. -/
theorem not_isAsymptoticallyStableZeroLinearFrac_half_neg_half :
    ¬ IsAsymptoticallyStableZeroLinearFrac (1 / 2) (Matrix.of fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ)) := by
  rw [isAsymptoticallyStableZeroLinearFrac_one_iff (by norm_num) (by norm_num)]
  rintro ⟨hlow, _⟩; simp only [Matrix.of_apply] at hlow
  have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- Non-diagonalizable $2 \times 2$ Jordan-block benchmark: at $\alpha = 1/2$, the upper-triangular
Jordan matrix $\begin{pmatrix} 1/2 & 1 \\ 0 & 1/2 \end{pmatrix}$ is asymptotically stable despite
its nontrivial Jordan nilpotent off-diagonal entry. -/
theorem isAsymptoticallyStableZeroLinearFrac_half_jordan :
    IsAsymptoticallyStableZeroLinearFrac (1 / 2)
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else if i < j then 1 else 0) := by
  refine (isAsymptoticallyStableZeroLinearFrac_of_isUpperTriangular_iff
    (by norm_num) (by norm_num) ?_).mpr fun i ↦ ?_
  · intro i j hij; dsimp only [id_eq] at hij; simp [Matrix.of_apply, hij.ne', not_lt_of_gt hij]
  · simp only [Matrix.of_apply, ↓reduceIte]
    have hgt : 1 < (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    exact ⟨by linarith, by norm_num⟩

/-- Upper-threshold $2 \times 2$ instability witness at $\alpha = 1/2$:
$\mathrm{diag}(2, 1/2)$ is not asymptotically stable since $2 \ge 1$. -/
theorem not_isAsymptoticallyStableZeroLinearFrac_half_two_half :
    ¬ IsAsymptoticallyStableZeroLinearFrac (1 / 2)
        (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 / 2) := by
  rw [isAsymptoticallyStableZeroLinearFrac_diagonal_iff (by norm_num) (by norm_num)]
  intro h; have h0 := (h 0).2; norm_num at h0

/-- Lower-threshold $2 \times 2$ instability witness at $\alpha = 1/2$:
$\mathrm{diag}(-1/2, 1/2)$ is not asymptotically stable since $-1/2 < 1 - 2^{1/2}$. -/
theorem not_isAsymptoticallyStableZeroLinearFrac_half_neg_half_half :
    ¬ IsAsymptoticallyStableZeroLinearFrac (1 / 2)
        (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (-1 / 2 : ℝ) else 1 / 2) := by
  rw [isAsymptoticallyStableZeroLinearFrac_diagonal_iff (by norm_num) (by norm_num)]
  intro h; have h0 := (h 0).1; simp only [↓reduceIte] at h0
  have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

end ScalarAndBenchmarks
end PaperLib.FractionalDifference
