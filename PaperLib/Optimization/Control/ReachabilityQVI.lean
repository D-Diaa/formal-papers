/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# State-Constrained Reachability Value Functions and Obstacle HJB–QVI Existence

Forward-horizon state-constrained reachability value functions on real inner product spaces and
their characterization as continuous viscosity solutions of the first-order obstacle
Hamilton–Jacobi–Bellman quasi-variational inequality (HJB–QVI):
$$\min\bigl\{w(t, x) - g(x),\; \partial_t w(t, x) + H(x, \nabla_x w(t, x))\bigr\} = 0
  \quad (t > 0,\; x \in E), \qquad w(0, x) = \max\{\nu(x), g(x)\},$$
with Hamiltonian $H(x, p) = -\inf_{u \in A} \langle p, f(x, u) \rangle$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.OptimalControl.reachTrajectorySet`, `PaperLib.OptimalControl.reachPayoff`,
  `PaperLib.OptimalControl.reachValue`, `PaperLib.OptimalControl.reachHamiltonian`: reachability
  trajectories, minimax-type obstacle payoff, value function, and control Hamiltonian, together
  with `_def`, `_apply`, and `_iff` APIs.
* `PaperLib.OptimalControl.IsObstacleHJBQVISubsolOn`,
  `PaperLib.OptimalControl.IsObstacleHJBQVISupersolOn`,
  `PaperLib.OptimalControl.IsObstacleHJBQVISolOn`: viscosity subsolution, supersolution, and
  solution predicates for the obstacle HJB–QVI on $I \times E$, with `_def`, `_iff`, and `.mono_I`
  open-interval restriction lemmas.

## Main results

* `PaperLib.OptimalControl.reachValue_zero`, `PaperLib.OptimalControl.le_reachValue_self`,
  `PaperLib.OptimalControl.reachHamiltonian_pos_homog`,
  `PaperLib.OptimalControl.abs_reachHamiltonian_sub_x_le`,
  `PaperLib.OptimalControl.abs_reachHamiltonian_sub_p_le`: structural properties of the value
  function and Hamiltonian.
* `PaperLib.OptimalControl.reachValue_dpp`: finite-horizon Dynamic Programming Principle.
* `PaperLib.OptimalControl.abs_reachValue_sub_x_le`,
  `PaperLib.OptimalControl.abs_reachValue_sub_t_le`,
  `PaperLib.OptimalControl.abs_reachValue_sub_le`,
  `PaperLib.OptimalControl.continuousOn_reachValue`: spatial, temporal, and joint space-time
  Lipschitz continuity of `reachValue`.
* `PaperLib.OptimalControl.isObstacleHJBQVISubsolOn_reachValue`,
  `PaperLib.OptimalControl.isObstacleHJBQVISupersolOn_reachValue`,
  `PaperLib.OptimalControl.isObstacleHJBQVISolOn_reachValue`: viscosity existence for
  `reachValue`.

## References

* A. Bensoussan and J.-L. Lions, *Impulse Control and Quasi-Variational Inequalities*,
  Gauthier-Villars, 1984.
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser Boston, 1997,
  `doi:10.1007/978-0-8176-4755-1`.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second
  order partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), 1–67,
  `doi:10.1090/s0273-0979-1992-00266-5`.
* M. G. Crandall and P.-L. Lions, *Viscosity solutions of Hamilton-Jacobi equations*,
  Trans. Amer. Math. Soc. 277 (1983), 1–42, `doi:10.1090/s0002-9947-1983-0690039-8`.
* L. C. Evans and P. E. Souganidis, *Differential Games and Representation Formulas for
  Solutions of Hamilton-Jacobi-Isaacs Equations*, DTIC Report, 1983,
  `doi:10.21236/ada127758`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Pointwise

namespace PaperLib.OptimalControl

/-! ### Section 1: Reachability Definitions and Obstacle HJB–QVI Predicates -/

section Defs

/-- Admissible trajectory-control pairs `(r, u)` on `[-t_f, 0]` starting at `x₀` under dynamics
`f` with control constraint `A`. -/
def reachTrajectorySet {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]
    (f : E → U → E) (A : Set U) (x₀ : E) (t_f : ℝ) : Set ((ℝ → E) × (ℝ → U)) :=
  {p | Measurable p.2 ∧ (∀ s, p.2 s ∈ A) ∧ ContinuousOn p.1 (Icc (-t_f) 0) ∧
    ∀ t ∈ Icc (-t_f) 0, p.1 t = x₀ + ∫ s in (-t_f)..t, f (p.1 s) (p.2 s)}

/-- Definitional unfolding of `PaperLib.OptimalControl.reachTrajectorySet`. -/
theorem reachTrajectorySet_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] (f : E → U → E) (A : Set U) (x₀ : E) (t_f : ℝ) :
    reachTrajectorySet f A x₀ t_f =
      {p | Measurable p.2 ∧ (∀ s, p.2 s ∈ A) ∧ ContinuousOn p.1 (Icc (-t_f) 0) ∧
        ∀ t ∈ Icc (-t_f) 0, p.1 t = x₀ + ∫ s in (-t_f)..t, f (p.1 s) (p.2 s)} := by
  rw [reachTrajectorySet]

@[grind =]
theorem mem_reachTrajectorySet_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {x₀ : E} {t_f : ℝ}
    {p : (ℝ → E) × (ℝ → U)} :
    p ∈ reachTrajectorySet f A x₀ t_f ↔
      Measurable p.2 ∧ (∀ s, p.2 s ∈ A) ∧ ContinuousOn p.1 (Icc (-t_f) 0) ∧
        ∀ t ∈ Icc (-t_f) 0, p.1 t = x₀ + ∫ s in (-t_f)..t, f (p.1 s) (p.2 s) := by
  rw [reachTrajectorySet_def, mem_ofPred_eq]

/-- State-constrained reachability payoff $\max\{\nu(r(0)), \sup_{s \in [-t_f, 0]} g(r(s))\}$. -/
def reachPayoff {E : Type*} (g ν : E → ℝ) (r : ℝ → E) (t_f : ℝ) : ℝ :=
  max (ν (r 0)) (sSup ((g ∘ r) '' Icc (-t_f) 0))

/-- Definitional unfolding of `PaperLib.OptimalControl.reachPayoff`. -/
theorem reachPayoff_def {E : Type*} :
    (reachPayoff : (E → ℝ) → (E → ℝ) → (ℝ → E) → ℝ → ℝ) =
      fun g ν r t_f ↦ max (ν (r 0)) (sSup ((g ∘ r) '' Icc (-t_f) 0)) := by
  funext g ν r t_f; rw [reachPayoff]

@[simp, grind =]
theorem reachPayoff_apply {E : Type*} (g ν : E → ℝ) (r : ℝ → E) (t_f : ℝ) :
    reachPayoff g ν r t_f = max (ν (r 0)) (sSup ((g ∘ r) '' Icc (-t_f) 0)) := by
  rw [reachPayoff]

/-- Forward-horizon state-constrained reachability value function at initial state `x₀` and
horizon `t_f`. -/
def reachValue {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]
    (f : E → U → E) (A : Set U) (g ν : E → ℝ) (x₀ : E) (t_f : ℝ) : ℝ :=
  sInf ((fun p : (ℝ → E) × (ℝ → U) ↦ reachPayoff g ν p.1 t_f) '' reachTrajectorySet f A x₀ t_f)

/-- Definitional unfolding of `PaperLib.OptimalControl.reachValue`. -/
theorem reachValue_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U] :
    (reachValue : (E → U → E) → Set U → (E → ℝ) → (E → ℝ) → E → ℝ → ℝ) =
      fun f A g ν x₀ t_f ↦ sInf ((fun p : (ℝ → E) × (ℝ → U) ↦
        reachPayoff g ν p.1 t_f) '' reachTrajectorySet f A x₀ t_f) := by
  funext f A g ν x₀ t_f; rw [reachValue]

@[simp, grind =]
theorem reachValue_apply {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] (f : E → U → E) (A : Set U) (g ν : E → ℝ) (x₀ : E) (t_f : ℝ) :
    reachValue f A g ν x₀ t_f = sInf ((fun p : (ℝ → E) × (ℝ → U) ↦
      reachPayoff g ν p.1 t_f) '' reachTrajectorySet f A x₀ t_f) := by
  rw [reachValue]

/-- Control Hamiltonian $H(x, p) = -\inf_{u \in A} \langle p, f(x, u) \rangle$. -/
def reachHamiltonian {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (A : Set U) (x p : E) : ℝ :=
  -sInf ((fun u ↦ ⟪p, f x u⟫_ℝ) '' A)

/-- Definitional unfolding of `PaperLib.OptimalControl.reachHamiltonian`. -/
theorem reachHamiltonian_def {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (reachHamiltonian : (E → U → E) → Set U → E → E → ℝ) =
      fun f A x p ↦ -sInf ((fun u ↦ ⟪p, f x u⟫_ℝ) '' A) := by
  funext f A x p; rw [reachHamiltonian]

@[simp, grind =]
theorem reachHamiltonian_apply {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (A : Set U) (x p : E) :
    reachHamiltonian f A x p = -sInf ((fun u ↦ ⟪p, f x u⟫_ℝ) '' A) := by
  rw [reachHamiltonian]

/-- Viscosity subsolution predicate for the obstacle HJB–QVI
$\min\{w - g,\; \partial_t w + H(x, \nabla_x w)\} = 0$ on $I \times E$. -/
def IsObstacleHJBQVISubsolOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (w : ℝ → E → ℝ) : Prop :=
  ∀ (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn I Set.univ w φ t₀ x₀ →
      w t₀ x₀ ≤ g x₀ ∨ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0

/-- Definitional unfolding of `PaperLib.OptimalControl.IsObstacleHJBQVISubsolOn`. -/
theorem isObstacleHJBQVISubsolOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (w : ℝ → E → ℝ) :
    IsObstacleHJBQVISubsolOn H g I w =
      (∀ (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Set.univ w φ t₀ x₀ →
          w t₀ x₀ ≤ g x₀ ∨ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsObstacleHJBQVISubsolOn]

@[grind =]
theorem isObstacleHJBQVISubsolOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {I : Set ℝ} {w : ℝ → E → ℝ} :
    IsObstacleHJBQVISubsolOn H g I w ↔
      ∀ (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Set.univ w φ t₀ x₀ →
          w t₀ x₀ ≤ g x₀ ∨ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isObstacleHJBQVISubsolOn_def]

/-- Viscosity supersolution predicate for the obstacle HJB–QVI
$\min\{w - g,\; \partial_t w + H(x, \nabla_x w)\} = 0$ on $I \times E$. -/
def IsObstacleHJBQVISupersolOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (w : ℝ → E → ℝ) : Prop :=
  ∀ (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn I Set.univ w φ t₀ x₀ →
      g x₀ ≤ w t₀ x₀ ∧ 0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)

/-- Definitional unfolding of `PaperLib.OptimalControl.IsObstacleHJBQVISupersolOn`. -/
theorem isObstacleHJBQVISupersolOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (w : ℝ → E → ℝ) :
    IsObstacleHJBQVISupersolOn H g I w =
      (∀ (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Set.univ w φ t₀ x₀ →
          g x₀ ≤ w t₀ x₀ ∧ 0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) := by
  rw [IsObstacleHJBQVISupersolOn]

@[grind =]
theorem isObstacleHJBQVISupersolOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {I : Set ℝ} {w : ℝ → E → ℝ} :
    IsObstacleHJBQVISupersolOn H g I w ↔
      ∀ (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Set.univ w φ t₀ x₀ →
          g x₀ ≤ w t₀ x₀ ∧ 0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀) := by
  rw [isObstacleHJBQVISupersolOn_def]

/-- Viscosity solution predicate for the obstacle HJB–QVI on $I \times E$. -/
def IsObstacleHJBQVISolOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (w : ℝ → E → ℝ) : Prop :=
  IsObstacleHJBQVISubsolOn H g I w ∧ IsObstacleHJBQVISupersolOn H g I w

/-- Definitional unfolding of `PaperLib.OptimalControl.IsObstacleHJBQVISolOn`. -/
theorem isObstacleHJBQVISolOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (w : ℝ → E → ℝ) :
    IsObstacleHJBQVISolOn H g I w =
      (IsObstacleHJBQVISubsolOn H g I w ∧ IsObstacleHJBQVISupersolOn H g I w) := by
  rw [IsObstacleHJBQVISolOn]

@[simp, grind =]
theorem isObstacleHJBQVISolOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {I : Set ℝ} {w : ℝ → E → ℝ} :
    IsObstacleHJBQVISolOn H g I w ↔
      IsObstacleHJBQVISubsolOn H g I w ∧ IsObstacleHJBQVISupersolOn H g I w := by
  rw [isObstacleHJBQVISolOn_def]

end Defs

/-! ### Section 2: Carathéodory Trajectory Helpers and Basic Properties -/

section BasicProperties

private lemma isCaratheodoryLipschitzOn_of_control {E U : Type*} [NormedAddCommGroup E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {M_f L_f a b : ℝ}
    (hab : a ≤ b) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {u : ℝ → U} (hu : Measurable u) (huA : ∀ t, u t ∈ A) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) a b (fun _ ↦ L_f) := by
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hLf,
    fun x ↦ (hf_meas u x hu huA).restrict, ?_,
    Eventually.of_forall fun t x y ↦ hf_lip x y (u t) (huA t)⟩
  refine (integrableOn_const (C := M_f) (hs := measure_Icc_lt_top.ne)).mono'
    (hf_meas u 0 hu huA).restrict (Eventually.of_forall fun t ↦ hf_bdd 0 (u t) (huA t))

private lemma exists_trajectory_of_control {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    {f : E → U → E} {A : Set U} {M_f L_f t_f : ℝ} (htf : 0 ≤ t_f) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (x₀ : E) {u : ℝ → U} (hu : Measurable u) (huA : ∀ t, u t ∈ A) :
    ∃ r : ℝ → E, (r, u) ∈ reachTrajectorySet f A x₀ t_f := by
  have hcar := isCaratheodoryLipschitzOn_of_control (a := -t_f) (b := 0) (by linarith) hLf
    hf_meas hf_bdd hf_lip hu huA
  exact ⟨hcar.forwardSol x₀, hu, huA, hcar.continuousOn_forwardSol x₀,
    hcar.forwardSol_eq_add_intervalIntegral x₀⟩

private lemma reachTrajectorySet_nonempty {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    {f : E → U → E} {A : Set U} {M_f L_f t_f : ℝ} (htf : 0 ≤ t_f) (hA : A.Nonempty) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (x₀ : E) : (reachTrajectorySet f A x₀ t_f).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hA
  obtain ⟨r, hr⟩ := exists_trajectory_of_control htf hLf hf_meas hf_bdd hf_lip x₀
    (u := fun _ ↦ u₀) measurable_const (fun _ ↦ hu₀)
  exact ⟨(r, fun _ ↦ u₀), hr⟩

private lemma reachTrajectory_init {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {x₀ : E} {t_f : ℝ} (htf : 0 ≤ t_f)
    {p : (ℝ → E) × (ℝ → U)} (hp : p ∈ reachTrajectorySet f A x₀ t_f) :
    p.1 (-t_f) = x₀ := by
  rw [mem_reachTrajectorySet_iff] at hp
  simpa only [intervalIntegral.integral_same, add_zero] using
    hp.2.2.2 (-t_f) ⟨le_rfl, by linarith⟩

private lemma reachTrajectory_intervalIntegrable {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {M_f L_f t_f : ℝ}
    (htf : 0 ≤ t_f) (hLf : 0 ≤ L_f) (a b : ℝ) (ha : -t_f ≤ a) (hab : a ≤ b) (hb : b ≤ 0)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {x₀ : E} {p : (ℝ → E) × (ℝ → U)} (hp : p ∈ reachTrajectorySet f A x₀ t_f) :
    IntervalIntegrable (fun s ↦ f (p.1 s) (p.2 s)) volume a b := by
  rw [mem_reachTrajectorySet_iff] at hp
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (((isCaratheodoryLipschitzOn_of_control (a := -t_f) (b := 0) (by linarith) hLf
      hf_meas hf_bdd hf_lip hp.1 hp.2.1).integrableOn_comp hp.2.2.1).mono_set
      (Icc_subset_Icc ha hb))

private lemma reachTrajectory_lipschitz {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {M_f L_f t_f : ℝ} (htf : 0 ≤ t_f)
    (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {x₀ : E} {p : (ℝ → E) × (ℝ → U)} (hp : p ∈ reachTrajectorySet f A x₀ t_f)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-t_f) 0) (hs₂ : s₂ ∈ Icc (-t_f) 0) :
    ‖p.1 s₂ - p.1 s₁‖ ≤ M_f * |s₂ - s₁| := by
  have hp' := mem_reachTrajectorySet_iff.mp hp
  have hle : ∀ {a b : ℝ}, a ∈ Icc (-t_f) 0 → b ∈ Icc (-t_f) 0 → a ≤ b →
      ‖p.1 b - p.1 a‖ ≤ M_f * (b - a) := fun {a b} ha hb hab ↦ by
    have hi1 := reachTrajectory_intervalIntegrable htf hLf (-t_f) a le_rfl ha.1 ha.2
      hf_meas hf_bdd hf_lip hp
    have hi2 := reachTrajectory_intervalIntegrable htf hLf a b ha.1 hab hb.2
      hf_meas hf_bdd hf_lip hp
    rw [hp'.2.2.2 b hb, hp'.2.2.2 a ha, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      fun s _ ↦ hf_bdd (p.1 s) (p.2 s) (hp'.2.1 s)).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
  rcases le_total s₁ s₂ with h | h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hle hs₁ hs₂ h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle hs₂ hs₁ h

private lemma bddAbove_image_comp_Icc {E : Type*} [NormedAddCommGroup E] {g : E → ℝ}
    {r : ℝ → E} {a b : ℝ} (hg : Continuous g) (hr : ContinuousOn r (Icc a b)) :
    BddAbove ((g ∘ r) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (hg.comp_continuousOn hr)).bddAbove

private lemma continuous_of_lip {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} {L_g : ℝ}
    (hLg : 0 ≤ L_g) (hg : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_g) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLg]; exact hg x y).continuous

private lemma le_reachPayoff_self {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ} {x₀ : E} {t_f : ℝ}
    (htf : 0 ≤ t_f) (hg : Continuous g)
    {p : (ℝ → E) × (ℝ → U)} (hp : p ∈ reachTrajectorySet f A x₀ t_f) :
    g x₀ ≤ reachPayoff g ν p.1 t_f := by
  rw [reachPayoff_apply]
  refine le_trans ?_ (le_max_right _ _)
  exact le_csSup (bddAbove_image_comp_Icc hg (mem_reachTrajectorySet_iff.mp hp).2.2.1)
    ⟨-t_f, ⟨le_rfl, by linarith⟩, by simp [reachTrajectory_init htf hp]⟩

private lemma bddBelow_reachPayoff_image {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ} {x₀ : E} {t_f : ℝ}
    (htf : 0 ≤ t_f) (hg : Continuous g) :
    BddBelow ((fun p : (ℝ → E) × (ℝ → U) ↦ reachPayoff g ν p.1 t_f) ''
      reachTrajectorySet f A x₀ t_f) :=
  ⟨g x₀, by rintro _ ⟨p, hp, rfl⟩; exact le_reachPayoff_self htf hg hp⟩

/-- At horizon `t_f = 0`, the reachability value equals `max (ν x₀) (g x₀)`. -/
theorem reachValue_zero {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ} {M_f L_f : ℝ}
    (hA : A.Nonempty) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (x₀ : E) :
    reachValue f A g ν x₀ 0 = max (ν x₀) (g x₀) := by
  have hne := reachTrajectorySet_nonempty (le_refl 0) hA hLf hf_meas hf_bdd hf_lip x₀
  have himg : ((fun p : (ℝ → E) × (ℝ → U) ↦ reachPayoff g ν p.1 0) ''
      reachTrajectorySet f A x₀ 0) = {max (ν x₀) (g x₀)} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp0 : p.1 0 = x₀ := by simpa using reachTrajectory_init (le_refl 0) hp
      simp [reachPayoff_apply, hp0]
    · rintro rfl; obtain ⟨p, hp⟩ := hne
      have hp0 : p.1 0 = x₀ := by simpa using reachTrajectory_init (le_refl 0) hp
      exact ⟨p, hp, by simp [reachPayoff_apply, hp0]⟩
  rw [reachValue_apply, himg, csInf_singleton]

/-- The reachability value always dominates the state obstacle `g x₀` for `0 ≤ t_f`. -/
theorem le_reachValue_self {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ} {M_f L_f t_f : ℝ}
    (htf : 0 ≤ t_f) (hA : A.Nonempty) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg : Continuous g) (x₀ : E) :
    g x₀ ≤ reachValue f A g ν x₀ t_f := by
  rw [reachValue_apply]
  refine le_csInf ((reachTrajectorySet_nonempty htf hA hLf hf_meas hf_bdd hf_lip x₀).image _) ?_
  rintro _ ⟨p, hp, rfl⟩; exact le_reachPayoff_self htf hg hp

/-- Positive 1-homogeneity of the reachability Hamiltonian in the costate variable. -/
theorem reachHamiltonian_pos_homog {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (A : Set U) (x p : E) {c : ℝ} (hc : 0 < c) :
    reachHamiltonian f A x (c • p) = c * reachHamiltonian f A x p := by
  simp only [reachHamiltonian_apply, inner_smul_left, RCLike.conj_to_real]
  rw [← neg_mul_eq_mul_neg]; congr 1
  have heq : (fun u ↦ c * ⟪p, f x u⟫_ℝ) '' A = c • ((fun u ↦ ⟪p, f x u⟫_ℝ) '' A) := by
    ext r; simp [Set.mem_smul_set, smul_eq_mul]
  rw [heq, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

private lemma bddBelow_inner_image {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → U → E} {A : Set U} {M_f : ℝ} (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f) (x p : E) :
    BddBelow ((fun u ↦ ⟪p, f x u⟫_ℝ) '' A) :=
  ⟨-(‖p‖ * M_f), by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := (abs_real_inner_le_norm p (f x u)).trans
      (mul_le_mul_of_nonneg_left (hf_bdd x u hu) (norm_nonneg p))
    linarith [(abs_le.mp h1).1]⟩

/-- Spatial Lipschitz bound on the reachability Hamiltonian. -/
theorem abs_reachHamiltonian_sub_x_le {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → U → E} {A : Set U} {M_f L_f : ℝ} (hA : A.Nonempty)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (x y p : E) :
    |reachHamiltonian f A x p - reachHamiltonian f A y p| ≤ L_f * ‖x - y‖ * ‖p‖ := by
  have hle : ∀ x₁ x₂ : E, sInf ((fun u ↦ ⟪p, f x₂ u⟫_ℝ) '' A) - L_f * ‖x₁ - x₂‖ * ‖p‖ ≤
      sInf ((fun u ↦ ⟪p, f x₁ u⟫_ℝ) '' A) := fun x₁ x₂ ↦
    le_csInf (hA.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      have hinf := csInf_le (bddBelow_inner_image hf_bdd x₂ p) (mem_image_of_mem _ hu)
      have hdiff : |⟪p, f x₁ u⟫_ℝ - ⟪p, f x₂ u⟫_ℝ| ≤ L_f * ‖x₁ - x₂‖ * ‖p‖ := by
        rw [← inner_sub_right]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hf_lip x₁ x₂ u hu) (norm_nonneg p))).trans_eq (by ring)
      linarith [(abs_le.mp hdiff).1])
  simp only [reachHamiltonian_apply]; rw [abs_le]
  have h1 := hle x y; have h2 := hle y x; rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- Costate Lipschitz bound on the reachability Hamiltonian. -/
theorem abs_reachHamiltonian_sub_p_le {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → U → E} {A : Set U} {M_f : ℝ} (hA : A.Nonempty)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f) (x p₁ p₂ : E) :
    |reachHamiltonian f A x p₁ - reachHamiltonian f A x p₂| ≤ M_f * ‖p₁ - p₂‖ := by
  have hle : ∀ q₁ q₂ : E, sInf ((fun u ↦ ⟪q₂, f x u⟫_ℝ) '' A) - M_f * ‖q₁ - q₂‖ ≤
      sInf ((fun u ↦ ⟪q₁, f x u⟫_ℝ) '' A) := fun q₁ q₂ ↦
    le_csInf (hA.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      have hinf := csInf_le (bddBelow_inner_image hf_bdd x q₂) (mem_image_of_mem _ hu)
      have hdiff : |⟪q₁, f x u⟫_ℝ - ⟪q₂, f x u⟫_ℝ| ≤ M_f * ‖q₁ - q₂‖ := by
        rw [← inner_sub_left]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hf_bdd x u hu) (norm_nonneg _))).trans_eq (by ring)
      linarith [(abs_le.mp hdiff).1])
  simp only [reachHamiltonian_apply]; rw [abs_le]
  have h1 := hle p₁ p₂; have h2 := hle p₂ p₁; rw [norm_sub_rev] at h2
  constructor <;> linarith

end BasicProperties

/-! ### Section 3: Dynamic Programming Principle -/

section DynamicProgramming

private lemma reachTrajectory_shift {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {M_f L_f t_f h : ℝ}
    (hh : 0 ≤ h) (hht : h ≤ t_f) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {x₀ : E} {p : (ℝ → E) × (ℝ → U)} (hp : p ∈ reachTrajectorySet f A x₀ t_f) :
    p ∈ reachTrajectorySet f A (p.1 (h - t_f)) (t_f - h) := by
  have hp' := mem_reachTrajectorySet_iff.mp hp
  refine mem_reachTrajectorySet_iff.mpr
    ⟨hp'.1, hp'.2.1, hp'.2.2.1.mono (Icc_subset_Icc_left (by linarith)), fun t ht ↦ ?_⟩
  rw [show -(t_f - h) = h - t_f by ring] at ht ⊢
  have hi1 := reachTrajectory_intervalIntegrable (hh.trans hht) hLf (-t_f) (h - t_f) le_rfl
    (by linarith) (by linarith) hf_meas hf_bdd hf_lip hp
  have hi2 := reachTrajectory_intervalIntegrable (hh.trans hht) hLf (h - t_f) t
    (by linarith) ht.1 ht.2 hf_meas hf_bdd hf_lip hp
  rw [hp'.2.2.2 t ⟨by linarith [ht.1], ht.2⟩, hp'.2.2.2 (h - t_f) ⟨by linarith, by linarith⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_assoc]

private lemma exists_glued_trajectory {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {M_f L_f t_f h : ℝ}
    (hh : 0 ≤ h) (hht : h ≤ t_f) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {x₀ : E} {p₁ p₂ : (ℝ → E) × (ℝ → U)}
    (hp₁ : p₁ ∈ reachTrajectorySet f A x₀ t_f)
    (hp₂ : p₂ ∈ reachTrajectorySet f A (p₁.1 (h - t_f)) (t_f - h)) :
    ∃ p ∈ reachTrajectorySet f A x₀ t_f,
      (∀ t ∈ Icc (-t_f) (h - t_f), p.1 t = p₁.1 t) ∧
      (∀ t ∈ Icc (h - t_f) 0, p.1 t = p₂.1 t) := by
  have hp₁' := mem_reachTrajectorySet_iff.mp hp₁
  have hp₂' := mem_reachTrajectorySet_iff.mp hp₂
  let a : ℝ := h - t_f
  have ha_eq : -(t_f - h) = a := by ring
  let u : ℝ → U := fun s ↦ if s ≤ a then p₁.2 s else p₂.2 s
  have hu : Measurable u := Measurable.ite measurableSet_Iic hp₁'.1 hp₂'.1
  have huA : ∀ s, u s ∈ A := fun s ↦ by dsimp only [u]; split_ifs; exacts [hp₁'.2.1 s, hp₂'.2.1 s]
  obtain ⟨r, hr⟩ := exists_trajectory_of_control (hh.trans hht) hLf
    hf_meas hf_bdd hf_lip x₀ hu huA
  have hr' := mem_reachTrajectorySet_iff.mp hr; dsimp only at hr'
  have hr0 : r (-t_f) = x₀ := reachTrajectory_init (hh.trans hht) hr
  have hsub1 : Icc (-t_f) a ⊆ Icc (-t_f) 0 := Icc_subset_Icc_right (by linarith)
  have hsub2 : Icc a 0 ⊆ Icc (-t_f) 0 := Icc_subset_Icc_left (by linarith)
  have hr1_eq : ∀ t ∈ Icc (-t_f) a, r t = p₁.1 t := by
    have hcar1 := isCaratheodoryLipschitzOn_of_control (a := -t_f) (b := a) (by linarith) hLf
      hf_meas hf_bdd hf_lip hu huA
    have hp1_c1 := hp₁'.2.2.1.mono hsub1
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun t x ↦ f x (u t)) hcar1 (hr'.2.2.1.mono hsub1) hp1_c1
      (hcar1.integrableOn_comp hp1_c1)
      (fun t ht ↦ by rw [hr0]; exact hr'.2.2.2 t (hsub1 ht))
      (fun t ht ↦ by
        rw [reachTrajectory_init (hh.trans hht) hp₁, hp₁'.2.2.2 t (hsub1 ht)]
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        exact congrArg (f (p₁.1 s))
          (ite_eq_left_iff.mpr fun hns ↦ (hns (hs.2.trans ht.2)).elim).symm)
    intro t ht; have hle0 := hbound t ht
    rw [hr0, reachTrajectory_init (hh.trans hht) hp₁, sub_self, norm_zero, zero_add] at hle0
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, zero_mul] at hle0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hr2_eq : ∀ t ∈ Icc a 0, r t = p₂.1 t := by
    have hcar2 := isCaratheodoryLipschitzOn_of_control (a := a) (b := 0) (by linarith) hLf
      hf_meas hf_bdd hf_lip hu huA
    have hp2_c2 : ContinuousOn p₂.1 (Icc a 0) := by simpa [a, ha_eq] using hp₂'.2.2.1
    have hra_eq : r a = p₂.1 a := by
      calc r a = p₁.1 a := hr1_eq a ⟨by linarith, le_rfl⟩
        _ = p₁.1 (h - t_f) := rfl
        _ = p₂.1 (-(t_f - h)) := (reachTrajectory_init (sub_nonneg.mpr hht) hp₂).symm
        _ = p₂.1 a := by rw [ha_eq]
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun t x ↦ f x (u t)) hcar2 (hr'.2.2.1.mono hsub2) hp2_c2
      (hcar2.integrableOn_comp hp2_c2)
      (fun t ht ↦ by
        have hi1 := reachTrajectory_intervalIntegrable (hh.trans hht) hLf (-t_f) a le_rfl
          (by linarith) (by linarith) hf_meas hf_bdd hf_lip hr
        have hi2 := reachTrajectory_intervalIntegrable (hh.trans hht) hLf a t
          (by linarith) ht.1 ht.2 hf_meas hf_bdd hf_lip hr
        change r t = r a + ∫ s in a..t, f (r s) (u s)
        rw [hr'.2.2.2 t (hsub2 ht), hr'.2.2.2 a (hsub2 ⟨le_rfl, by linarith⟩),
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_assoc])
      (fun t ht ↦ by
        have ht' : t ∈ Icc (-(t_f - h)) 0 := by simpa [a, ha_eq] using ht
        rw [hp₂'.2.2.2 t ht', ← ha_eq, reachTrajectory_init (sub_nonneg.mpr hht) hp₂]
        congr 1; refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
        rw [ha_eq, uIoc_of_le ht.1] at hs
        exact congrArg (f (p₂.1 s))
          (ite_eq_right_iff.mpr fun hs' ↦ (not_le.mpr hs.1 hs').elim).symm)
    intro t ht; have hle0 := hbound t ht
    rw [hra_eq, sub_self, norm_zero, zero_add] at hle0
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, zero_mul] at hle0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  exact ⟨(r, u), hr, hr1_eq, hr2_eq⟩

/-- **Dynamic Programming Principle** for the reachability value function. -/
theorem reachValue_dpp {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ} {M_f L_f t_f h : ℝ}
    (hh : 0 ≤ h) (hht : h ≤ t_f) (hA : A.Nonempty) (hLf : 0 ≤ L_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg : Continuous g) (x₀ : E) :
    reachValue f A g ν x₀ t_f =
      sInf ((fun p : (ℝ → E) × (ℝ → U) ↦
        max (reachValue f A g ν (p.1 (h - t_f)) (t_f - h))
          (sSup ((g ∘ p.1) '' Icc (-t_f) (h - t_f)))) ''
        reachTrajectorySet f A x₀ t_f) := by
  have htf : 0 ≤ t_f := hh.trans hht
  have hsub : 0 ≤ t_f - h := sub_nonneg.mpr hht
  have hS_bdd : BddBelow ((fun p : (ℝ → E) × (ℝ → U) ↦
      max (reachValue f A g ν (p.1 (h - t_f)) (t_f - h))
        (sSup ((g ∘ p.1) '' Icc (-t_f) (h - t_f)))) '' reachTrajectorySet f A x₀ t_f) :=
    ⟨g x₀, by
      rintro _ ⟨p, hp, rfl⟩
      exact (le_csSup (bddAbove_image_comp_Icc hg
        ((mem_reachTrajectorySet_iff.mp hp).2.2.1.mono (Icc_subset_Icc_right (by linarith))))
        ⟨-t_f, ⟨le_rfl, by linarith⟩, by simp [reachTrajectory_init htf hp]⟩).trans
        (le_max_right _ _)⟩
  apply le_antisymm
  · refine le_csInf ((reachTrajectorySet_nonempty htf hA hLf hf_meas hf_bdd hf_lip x₀).image _) ?_
    rintro _ ⟨p₁, hp₁, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hne₂ := (reachTrajectorySet_nonempty hsub hA hLf
      hf_meas hf_bdd hf_lip (p₁.1 (h - t_f))).image
      (fun q : (ℝ → E) × (ℝ → U) ↦ reachPayoff g ν q.1 (t_f - h))
    obtain ⟨_, ⟨p₂, hp₂, rfl⟩, hp₂_lt⟩ := exists_lt_of_csInf_lt hne₂
      (by rw [← reachValue_apply]; exact lt_add_of_pos_right _ hε)
    obtain ⟨p, hp, hp_left, hp_right⟩ :=
      exists_glued_trajectory hh hht hLf hf_meas hf_bdd hf_lip hp₁ hp₂
    have hle_pay : reachValue f A g ν x₀ t_f ≤ reachPayoff g ν p.1 t_f :=
      csInf_le (bddBelow_reachPayoff_image htf hg) (mem_image_of_mem _ hp)
    have himg_eq : (g ∘ p.1) '' Icc (-t_f) 0 =
        ((g ∘ p₁.1) '' Icc (-t_f) (h - t_f)) ∪ ((g ∘ p₂.1) '' Icc (h - t_f) 0) := by
      rw [← Icc_union_Icc_eq_Icc (a := -t_f) (b := h - t_f) (c := 0) (by linarith) (by linarith),
        image_union]
      exact congrArg₂ (· ∪ ·) (image_congr fun s hs ↦ congrArg g (hp_left s hs))
        (image_congr fun s hs ↦ congrArg g (hp_right s hs))
    have hsup1_bdd : BddAbove ((g ∘ p₁.1) '' Icc (-t_f) (h - t_f)) :=
      bddAbove_image_comp_Icc hg
        ((mem_reachTrajectorySet_iff.mp hp₁).2.2.1.mono (Icc_subset_Icc_right (by linarith)))
    have hsup2_bdd : BddAbove ((g ∘ p₂.1) '' Icc (h - t_f) 0) :=
      bddAbove_image_comp_Icc hg
        (by simpa [show -(t_f - h) = h - t_f by ring] using
          (mem_reachTrajectorySet_iff.mp hp₂).2.2.1)
    have hpay_eq : reachPayoff g ν p.1 t_f =
        max (reachPayoff g ν p₂.1 (t_f - h)) (sSup ((g ∘ p₁.1) '' Icc (-t_f) (h - t_f))) := by
      rw [reachPayoff_apply, himg_eq, csSup_union hsup1_bdd
        ⟨g (p₁.1 (-t_f)), mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩
        hsup2_bdd ⟨g (p₂.1 0), mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩,
        hp_right 0 ⟨by linarith, le_rfl⟩, reachPayoff_apply, show -(t_f - h) = h - t_f by ring]
      ac_rfl
    have hle_max : max (reachPayoff g ν p₂.1 (t_f - h))
        (sSup ((g ∘ p₁.1) '' Icc (-t_f) (h - t_f))) ≤
        max (reachValue f A g ν (p₁.1 (h - t_f)) (t_f - h))
          (sSup ((g ∘ p₁.1) '' Icc (-t_f) (h - t_f))) + ε :=
      max_le (hp₂_lt.le.trans (add_le_add (le_max_left _ _) le_rfl))
        ((le_max_right _ _).trans (le_add_of_le_of_nonneg le_rfl hε.le))
    linarith
  · rw [reachValue_apply]
    refine le_csInf ((reachTrajectorySet_nonempty htf hA hLf hf_meas hf_bdd hf_lip x₀).image _) ?_
    rintro _ ⟨p, hp, rfl⟩; dsimp only
    refine (csInf_le hS_bdd (mem_image_of_mem _ hp)).trans ?_
    have hp_cont := (mem_reachTrajectorySet_iff.mp hp).2.2.1
    have hp_shift := reachTrajectory_shift hh hht hLf hf_meas hf_bdd hf_lip hp
    refine max_le ((csInf_le (bddBelow_reachPayoff_image hsub hg)
      (mem_image_of_mem _ hp_shift)).trans ?_) ?_
    · rw [reachPayoff_apply, reachPayoff_apply, show -(t_f - h) = h - t_f by ring]
      have hsub_ne : ((g ∘ p.1) '' Icc (h - t_f) 0).Nonempty :=
        ⟨g (p.1 0), mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩
      exact max_le (le_max_left _ _)
        ((csSup_le_csSup (bddAbove_image_comp_Icc (a := -t_f) (b := 0) hg hp_cont)
          hsub_ne (image_mono (Icc_subset_Icc_left (by linarith)))).trans (le_max_right _ _))
    · rw [reachPayoff_apply]
      have hsub_ne : ((g ∘ p.1) '' Icc (-t_f) (h - t_f)).Nonempty :=
        ⟨g (p.1 (-t_f)), mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩
      exact (csSup_le_csSup (bddAbove_image_comp_Icc (a := -t_f) (b := 0) hg hp_cont)
        hsub_ne (image_mono (Icc_subset_Icc_right (by linarith)))).trans (le_max_right _ _)

end DynamicProgramming

/-! ### Section 4: Spatial, Temporal, and Joint Space-Time Lipschitz Continuity -/

section LipschitzContinuity

private lemma reachValue_sub_x_le {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ}
    {M_f L_f L_g L_ν t_f : ℝ} (htf : 0 ≤ t_f) (hA : A.Nonempty) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) (x₁ x₂ : E) :
    reachValue f A g ν x₁ t_f ≤
      reachValue f A g ν x₂ t_f + max L_g L_ν * Real.exp (t_f * L_f) * ‖x₁ - x₂‖ := by
  have hg_cont : Continuous g := continuous_of_lip hLg hg_lip
  set C : ℝ := max L_g L_ν * Real.exp (t_f * L_f) * ‖x₁ - x₂‖
  change reachValue f A g ν x₁ t_f ≤ reachValue f A g ν x₂ t_f + C
  rw [← sub_le_iff_le_add, reachValue_apply (x₀ := x₂)]
  refine le_csInf ((reachTrajectorySet_nonempty htf hA hLf hf_meas hf_bdd hf_lip x₂).image
    (fun p : (ℝ → E) × (ℝ → U) ↦ reachPayoff g ν p.1 t_f)) ?_
  rintro _ ⟨p₂, hp₂, rfl⟩
  rw [sub_le_iff_le_add]
  have hp₂' := mem_reachTrajectorySet_iff.mp hp₂
  obtain ⟨r₁, hr₁⟩ := exists_trajectory_of_control htf hLf hf_meas hf_bdd hf_lip
    x₁ hp₂'.1 hp₂'.2.1
  have hr₁' := mem_reachTrajectorySet_iff.mp hr₁; dsimp only at hr₁'
  have hr₁0 : r₁ (-t_f) = x₁ := reachTrajectory_init htf hr₁
  have hr₂0 : p₂.1 (-t_f) = x₂ := reachTrajectory_init htf hp₂
  have hcar := isCaratheodoryLipschitzOn_of_control (a := -t_f) (b := 0) (by linarith) hLf
    hf_meas hf_bdd hf_lip hp₂'.1 hp₂'.2.1
  have hgron := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun t x ↦ f x (p₂.2 t))
    hcar hr₁'.2.2.1 hp₂'.2.2.1 (hcar.integrableOn_comp hp₂'.2.2.1)
    (fun t ht ↦ by rw [hr₁0]; exact hr₁'.2.2.2 t ht)
    (fun t ht ↦ by rw [hr₂0]; exact hp₂'.2.2.2 t ht)
  have hnorm_le : ∀ t ∈ Icc (-t_f) 0, ‖r₁ t - p₂.1 t‖ ≤ Real.exp (t_f * L_f) * ‖x₁ - x₂‖ := by
    intro t ht; have hbt := hgron t ht
    rw [hr₁0, hr₂0] at hbt
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at hbt
    have hexp : Real.exp (∫ _ in (-t_f)..t, L_f) ≤ Real.exp (t_f * L_f) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hLf)
    exact hbt.trans ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hν_le : ν (r₁ 0) ≤ ν (p₂.1 0) + C := by
    have h2 : L_ν * ‖r₁ 0 - p₂.1 0‖ ≤ C :=
      ((mul_le_mul_of_nonneg_left (hnorm_le 0 ⟨by linarith, le_rfl⟩) hLν).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans_eq (by ring)
    linarith [(abs_le.mp (hν_lip (r₁ 0) (p₂.1 0))).2]
  have hg_le : sSup ((g ∘ r₁) '' Icc (-t_f) 0) ≤ sSup ((g ∘ p₂.1) '' Icc (-t_f) 0) + C := by
    refine csSup_le ⟨g (r₁ 0), mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have h2 : L_g * ‖r₁ s - p₂.1 s‖ ≤ C :=
      ((mul_le_mul_of_nonneg_left (hnorm_le s hs) hLg).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans_eq (by ring)
    have hsup := le_csSup (bddAbove_image_comp_Icc hg_cont hp₂'.2.2.1)
      (mem_image_of_mem (g ∘ p₂.1) hs)
    change g (p₂.1 s) ≤ sSup ((g ∘ p₂.1) '' Icc (-t_f) 0) at hsup
    change g (r₁ s) ≤ sSup ((g ∘ p₂.1) '' Icc (-t_f) 0) + C
    linarith [(abs_le.mp (hg_lip (r₁ s) (p₂.1 s))).2]
  refine (csInf_le (bddBelow_reachPayoff_image htf hg_cont) ⟨(r₁, p₂.2), hr₁, rfl⟩).trans ?_
  dsimp only; rw [reachPayoff_apply, reachPayoff_apply]
  exact max_le (hν_le.trans (add_le_add (le_max_left _ _) le_rfl))
    (hg_le.trans (add_le_add (le_max_right _ _) le_rfl))

/-- Spatial Lipschitz continuity of `reachValue`. -/
theorem abs_reachValue_sub_x_le {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ}
    {M_f L_f L_g L_ν t_f : ℝ} (htf : 0 ≤ t_f) (hA : A.Nonempty) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) (x₁ x₂ : E) :
    |reachValue f A g ν x₁ t_f - reachValue f A g ν x₂ t_f| ≤
      max L_g L_ν * Real.exp (t_f * L_f) * ‖x₁ - x₂‖ := by
  rw [abs_le]
  have h1 := reachValue_sub_x_le htf hA hLf hLg hLν hf_meas hf_bdd hf_lip hg_lip hν_lip x₁ x₂
  have h2 := reachValue_sub_x_le htf hA hLf hLg hLν hf_meas hf_bdd hf_lip hg_lip hν_lip x₂ x₁
  rw [norm_sub_rev] at h2; constructor <;> linarith

/-- Temporal Lipschitz continuity of `reachValue` on `[0, T]`. -/
theorem abs_reachValue_sub_t_le {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ}
    {M_f L_f L_g L_ν T t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₂0 : 0 ≤ t₂)
    (ht₁T : t₁ ≤ T) (ht₂T : t₂ ≤ T) (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) (x : E) :
    |reachValue f A g ν x t₁ - reachValue f A g ν x t₂| ≤
      max L_g L_ν * Real.exp (T * L_f) * M_f * |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]
    exact this ht₂0 ht₁0 ht₂T ht₁T (le_of_not_ge hle)
  have hg_cont : Continuous g := continuous_of_lip hLg hg_lip
  have hh0 : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hdpp := reachValue_dpp hh0 (by linarith : t₂ - t₁ ≤ t₂) hA hLf
    hf_meas hf_bdd hf_lip hg_cont x (g := g) (ν := ν)
  rw [show t₂ - (t₂ - t₁) = t₁ by ring, show t₂ - t₁ - t₂ = -t₁ by ring] at hdpp
  set Δ : ℝ := max L_g L_ν * Real.exp (T * L_f) * M_f * (t₂ - t₁)
  have hexp_le : Real.exp (t₁ * L_f) ≤ Real.exp (T * L_f) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht₁T hLf)
  have hexp_ge_one : 1 ≤ Real.exp (T * L_f) :=
    Real.one_le_exp (mul_nonneg (ht₁0.trans ht₁T) hLf)
  have hp_est : ∀ p ∈ reachTrajectorySet f A x t₂,
      reachValue f A g ν x t₁ - Δ ≤
        max (reachValue f A g ν (p.1 (-t₁)) t₁) (sSup ((g ∘ p.1) '' Icc (-t₂) (-t₁))) ∧
      max (reachValue f A g ν (p.1 (-t₁)) t₁) (sSup ((g ∘ p.1) '' Icc (-t₂) (-t₁))) ≤
        reachValue f A g ν x t₁ + Δ := by
    intro p hp
    have hs_norm : ∀ s ∈ Icc (-t₂) (-t₁), ‖p.1 s - x‖ ≤ M_f * (t₂ - t₁) := fun s hs ↦ by
      have hlip := reachTrajectory_lipschitz ht₂0 hLf hf_meas hf_bdd hf_lip hp
        ⟨le_rfl, by linarith⟩ (Icc_subset_Icc_right (by linarith) hs)
      rw [reachTrajectory_init ht₂0 hp, abs_of_nonneg (by linarith [hs.1])] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hMf)
    have hx_diff : |reachValue f A g ν (p.1 (-t₁)) t₁ - reachValue f A g ν x t₁| ≤ Δ := by
      have h1 := abs_reachValue_sub_x_le ht₁0 hA hLf hLg hLν
        hf_meas hf_bdd hf_lip hg_lip hν_lip (p.1 (-t₁)) x
      have hn1 := hs_norm (-t₁) ⟨by linarith, le_rfl⟩
      calc |reachValue f A g ν (p.1 (-t₁)) t₁ - reachValue f A g ν x t₁|
        _ ≤ max L_g L_ν * Real.exp (t₁ * L_f) * ‖p.1 (-t₁) - x‖ := h1
        _ ≤ max L_g L_ν * Real.exp (T * L_f) * (M_f * (t₂ - t₁)) := by gcongr
        _ = Δ := by ring
    have hg_sup : sSup ((g ∘ p.1) '' Icc (-t₂) (-t₁)) ≤ reachValue f A g ν x t₁ + Δ := by
      refine csSup_le ⟨g (p.1 (-t₁)), mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have h2 : g x ≤ reachValue f A g ν x t₁ :=
        le_reachValue_self ht₁0 hA hLf hf_meas hf_bdd hf_lip hg_cont x
      have h3 : L_g * ‖p.1 s - x‖ ≤ Δ :=
        ((mul_le_mul_of_nonneg_left (hs_norm s hs) hLg).trans
          (mul_le_mul_of_nonneg_right ((le_max_left L_g L_ν).trans
            (le_mul_of_one_le_right (le_max_of_le_left hLg) hexp_ge_one))
            (mul_nonneg hMf hh0))).trans_eq (by ring)
      change g (p.1 s) ≤ reachValue f A g ν x t₁ + Δ
      linarith [(abs_le.mp (hg_lip (p.1 s) x)).2]
    refine ⟨le_trans (by linarith [(abs_le.mp hx_diff).1]) (le_max_left _ _),
      max_le (by linarith [(abs_le.mp hx_diff).2]) hg_sup⟩
  have hne₂ := (reachTrajectorySet_nonempty ht₂0 hA hLf hf_meas hf_bdd hf_lip x).image
    (fun p : (ℝ → E) × (ℝ → U) ↦
      max (reachValue f A g ν (p.1 (-t₁)) t₁) (sSup ((g ∘ p.1) '' Icc (-t₂) (-t₁))))
  have h_lower : reachValue f A g ν x t₁ - Δ ≤ reachValue f A g ν x t₂ := by
    rw [hdpp]; exact le_csInf hne₂ (by rintro _ ⟨p, hp, rfl⟩; exact (hp_est p hp).1)
  have h_upper : reachValue f A g ν x t₂ ≤ reachValue f A g ν x t₁ + Δ := by
    obtain ⟨p₀, hp₀⟩ := reachTrajectorySet_nonempty ht₂0 hA hLf hf_meas hf_bdd hf_lip x
    rw [hdpp]
    exact (csInf_le ⟨reachValue f A g ν x t₁ - Δ, by rintro _ ⟨p, hp, rfl⟩; exact (hp_est p hp).1⟩
      (mem_image_of_mem _ hp₀)).trans (hp_est p₀ hp₀).2
  rw [abs_sub_comm t₁ t₂, abs_of_nonneg hh0, abs_le]; constructor <;> linarith

/-- Joint space-time Lipschitz continuity of `reachValue` on `[0, T] × E`. -/
theorem abs_reachValue_sub_le {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ}
    {M_f L_f L_g L_ν T : ℝ} (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x₁ x₂ : E) :
    |reachValue f A g ν x₁ t₁ - reachValue f A g ν x₂ t₂| ≤
      max L_g L_ν * Real.exp (T * L_f) * (‖x₁ - x₂‖ + M_f * |t₁ - t₂|) := by
  have hx := abs_reachValue_sub_x_le ht₁.1 hA hLf hLg hLν
    hf_meas hf_bdd hf_lip hg_lip hν_lip x₁ x₂
  have ht := abs_reachValue_sub_t_le ht₁.1 ht₂.1 ht₁.2 ht₂.2 hA hMf hLf hLg hLν
    hf_meas hf_bdd hf_lip hg_lip hν_lip x₂
  have hexp : Real.exp (t₁ * L_f) ≤ Real.exp (T * L_f) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht₁.2 hLf)
  have hx' := hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (le_max_of_le_left hLg)) (norm_nonneg _))
  exact ((abs_sub_le _ _ _).trans (add_le_add hx' ht)).trans_eq (by ring)

/-- Joint space-time continuity of `reachValue` on `[0, ∞) × E`. -/
theorem continuousOn_reachValue {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U} {g ν : E → ℝ}
    {M_f L_f L_g L_ν : ℝ} (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) :
    ContinuousOn (Function.uncurry fun t x ↦ reachValue f A g ν x t) (Ici 0 ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  set T : ℝ := t₀ + 1
  set C : ℝ := max L_g L_ν * Real.exp (T * L_f) * max 1 M_f + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hdist
  dsimp only at ht₀ ht hdist ⊢; rw [mem_Ici] at ht ht₀
  have ht_lt : |t - t₀| < 1 := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hlip := abs_reachValue_sub_le (T := T) hA hMf hLf hLg hLν
    hf_meas hf_bdd hf_lip hg_lip hν_lip ⟨ht, by linarith [(abs_lt.mp ht_lt).2]⟩
    ⟨ht₀, by linarith⟩ x x₀
  have hmax_nn : 0 ≤ max L_g L_ν * Real.exp (T * L_f) := by positivity
  have hC1 : max L_g L_ν * Real.exp (T * L_f) ≤ C := by
    dsimp only [C]
    exact (le_mul_of_one_le_right hmax_nn (le_max_left 1 M_f)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hC2 : max L_g L_ν * Real.exp (T * L_f) * M_f ≤ C := by
    dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 M_f) hmax_nn).trans
      (le_add_of_nonneg_right zero_le_one)
  have hbound : |reachValue f A g ν x t - reachValue f A g ν x₀ t₀| ≤
      2 * C * max |t - t₀| ‖x - x₀‖ :=
    (hlip.trans_eq (by ring)).trans ((add_le_add
      ((mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
      ((mul_le_mul_of_nonneg_right hC2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le))).trans_eq (by ring))
  rw [Real.dist_eq]; change |reachValue f A g ν x t - reachValue f A g ν x₀ t₀| < ε
  exact hbound.trans_lt (((mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _))
    (by positivity)).trans_eq (mul_comm _ _)).trans_eq (div_mul_cancel₀ ε (by positivity)))

end LipschitzContinuity

/-! ### Section 5: Viscosity Solution Existence on `(0, ∞) × E` -/

section ViscosityExistence

private lemma contDiffAt_spaceTime_linear_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ (h : ℝ) (y : E), max |h| ‖y - x₀‖ < δ →
      |φ (t₀ + h) y - φ t₀ x₀ -
        (h * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, y - x₀⟫_ℝ)| ≤
        c * max |h| ‖y - x₀‖ := by
  let Φ : ℝ × E → ℝ := Function.uncurry φ
  let D : ℝ × E →L[ℝ] ℝ := fderiv ℝ Φ (t₀, x₀)
  have hΦ : HasFDerivAt Φ D (t₀, x₀) := (hφ.differentiableAt one_ne_zero).hasFDerivAt
  have hDt : HasDerivAt (fun t : ℝ ↦ φ t x₀) (D (1, (0 : E))) t₀ := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, (0 : E)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    simpa [Φ, Function.comp_def] using hΦ.comp_hasDerivAt t₀ hline
  have hDt_eq : D (1, (0 : E)) = deriv (fun t ↦ φ t x₀) t₀ := hDt.deriv.symm
  have hDx_eq : fderiv ℝ (φ t₀) x₀ =
      D.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) :=
    (hΦ.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))).fderiv
  have hD_apply : ∀ (h : ℝ) (dx : E),
      D (h, dx) = h * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, dx⟫_ℝ := by
    intro h dx
    have hsplit : (h, dx) = h • (1, (0 : E)) + (0, dx) := by ext <;> simp
    have hgrad : ⟪gradient (φ t₀) x₀, dx⟫_ℝ = D (0, dx) := by
      rw [← toDual_apply_apply, toDual_gradient, hDx_eq]; rfl
    rw [hsplit, D.map_add, D.map_smul, smul_eq_mul, hDt_eq, hgrad]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hΦ.isLittleO hc)
  refine ⟨δ, hδ, fun h y hmax ↦ ?_⟩
  have hmem : (t₀ + h, y) ∈ Metric.ball (t₀, x₀) δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm] using hmax
  have hres := mem_ofPred_eq.mp (hball hmem)
  have hsub_pt : (t₀ + h, y) - (t₀, x₀) = (h, y - x₀) := by ext <;> simp
  have hnorm_pt : ‖(h, y - x₀)‖ = max |h| ‖y - x₀‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  dsimp only [Φ] at hres
  rw [hsub_pt, hD_apply h (y - x₀), hnorm_pt, Real.norm_eq_abs] at hres
  exact hres

private lemma trajectory_sub_init_norm_le {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U] {f : E → U → E} {A : Set U} {M_f L_f t₀ h : ℝ}
    (hh : 0 ≤ h) (hht : h ≤ t₀) (hLf : 0 ≤ L_f) (hMf : 0 ≤ M_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {x₀ : E} {r : ℝ → E} {u : ℝ → U} (hp : (r, u) ∈ reachTrajectorySet f A x₀ t₀)
    {s : ℝ} (hs : s ∈ Icc (-t₀) (h - t₀)) :
    ‖r s - x₀‖ ≤ M_f * h := by
  have hlip := reachTrajectory_lipschitz (hh.trans hht) hLf hf_meas hf_bdd hf_lip hp
    ⟨le_rfl, by linarith⟩ (Icc_subset_Icc_right (by linarith) hs)
  rw [reachTrajectory_init (hh.trans hht) hp, abs_of_nonneg (by linarith [hs.1])] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hMf)

private lemma mul_div_max_le_half {ε : ℝ} (hε : 0 < ε) (M_f : ℝ) :
    (ε / (2 * (max 1 M_f + 1))) * max 1 M_f ≤ ε / 2 := by
  have _h1 : max 1 M_f ≤ max 1 M_f + 1 := le_add_of_nonneg_right zero_le_one
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have _heq : (ε / 2) * (2 * (max 1 M_f + 1)) = ε * max 1 M_f + ε := by ring
  linarith

private lemma spaceTime_touch_step {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U}
    {M_f L_f t₀ h δ₁ δ₂ c : ℝ} (hh : 0 < h) (hht : h ≤ t₀) (hLf : 0 ≤ L_f) (hMf : 0 ≤ M_f)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    {φ : ℝ → E → ℝ} {x₀ : E}
    (hlin : ∀ (dt : ℝ) (y : E), max |dt| ‖y - x₀‖ < δ₁ →
      |φ (t₀ + dt) y - φ t₀ x₀ -
        (dt * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, y - x₀⟫_ℝ)| ≤
        c * max |dt| ‖y - x₀‖)
    (hc : 0 ≤ c) (hmax_lt : max 1 M_f * h < min δ₁ δ₂)
    {r : ℝ → E} {u : ℝ → U} (hr : (r, u) ∈ reachTrajectorySet f A x₀ t₀) :
    (t₀ - h, r (h - t₀)) ∈ Metric.ball (t₀, x₀) δ₂ ∧
    |φ (t₀ - h) (r (h - t₀)) - φ t₀ x₀ -
      (-h * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, r (h - t₀) - x₀⟫_ℝ)| ≤
      c * (max 1 M_f * h) ∧
    (r (h - t₀) - x₀ = ∫ s in (-t₀)..(h - t₀), f (r s) (u s)) ∧
    IntervalIntegrable (fun s ↦ f (r s) (u s)) volume (-t₀) (h - t₀) := by
  have hmax_norm : max |-h| ‖r (h - t₀) - x₀‖ ≤ max 1 M_f * h := by
    have hr_norm := trajectory_sub_init_norm_le hh.le hht hLf hMf
      hf_meas hf_bdd hf_lip hr ⟨by linarith, le_rfl⟩
    rw [abs_neg, abs_of_pos hh]
    exact max_le (le_mul_of_one_le_left hh.le (le_max_left 1 M_f))
      (hr_norm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M_f) hh.le))
  have hmax_lt_min : max |-h| ‖r (h - t₀) - x₀‖ < min δ₁ δ₂ := hmax_norm.trans_lt hmax_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm, show t₀ - h - t₀ = -h by ring]
    exact hmax_lt_min.trans_le (min_le_right _ _)
  · have hlin' := hlin (-h) (r (h - t₀)) (hmax_lt_min.trans_le (min_le_left _ _))
    rw [show t₀ + -h = t₀ - h by ring] at hlin'
    exact hlin'.trans (mul_le_mul_of_nonneg_left hmax_norm hc)
  · have hr_eq := (mem_reachTrajectorySet_iff.mp hr).2.2.2 (h - t₀) ⟨by linarith, by linarith⟩
    dsimp only at hr_eq
    rw [hr_eq, add_sub_cancel_left]
  · exact reachTrajectory_intervalIntegrable (hh.le.trans hht) hLf (-t₀) (h - t₀) le_rfl
      (by linarith) (by linarith) hf_meas hf_bdd hf_lip hr

/-- Viscosity subsolution property of `reachValue` on `(0, ∞) × E`. -/
theorem isObstacleHJBQVISubsolOn_reachValue {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U}
    {g ν : E → ℝ} {M_f L_f L_g L_ν : ℝ} (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) :
    IsObstacleHJBQVISubsolOn (reachHamiltonian f A) g (Ioi 0)
      (fun t x ↦ reachValue f A g ν x t) := by
  have _ := hLν; have _ := hν_lip
  intro t₀ x₀ φ hφ ht
  rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht with ⟨ht₀, _, hweq, hle⟩
  have ht₀_pos : 0 < t₀ := ht₀
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩)] at hle
  rw [or_iff_not_imp_left]; intro hg_not
  have hΔ_pos : 0 < reachValue f A g ν x₀ t₀ - g x₀ := sub_pos.mpr (lt_of_not_ge hg_not)
  rw [reachHamiltonian_apply]; refine sub_nonpos.mpr (le_csInf (hA.image _) ?_)
  rintro _ ⟨u, hu, rfl⟩
  set p : E := gradient (φ t₀) x₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := ε / (2 * (max 1 M_f + 1))
  obtain ⟨δ₁, hδ₁, hlin⟩ := contDiffAt_spaceTime_linear_approx hφ (by positivity : 0 < c)
  obtain ⟨δ₂, hδ₂, htouch⟩ := Metric.mem_nhds_iff.mp hle
  have hg_cont : Continuous g := continuous_of_lip hLg hg_lip
  obtain ⟨r, hr⟩ := exists_trajectory_of_control ht₀_pos.le hLf
    hf_meas hf_bdd hf_lip x₀ measurable_const (fun _ ↦ hu)
  set K : ℝ := max 1 M_f + L_g * M_f + ‖p‖ * L_f * M_f + 1
  have hK_pos : 0 < K := by positivity
  set η : ℝ := min (min δ₁ δ₂) (min (reachValue f A g ν x₀ t₀ - g x₀) (ε / 2))
  have hη_pos : 0 < η := lt_min (lt_min hδ₁ hδ₂) (lt_min hΔ_pos (half_pos hε))
  set h : ℝ := min (t₀ / 2) (η / (2 * K))
  have hh_pos : 0 < h := lt_min (half_pos ht₀_pos) (div_pos hη_pos (by positivity))
  have hht : h ≤ t₀ := (min_le_left _ _).trans (by linarith)
  have hKh_lt_η : K * h < η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_lt
      (by rw [show K * (η / (2 * K)) = η / 2 by field_simp]; exact half_lt_self hη_pos)
  have hK1 : max 1 M_f ≤ K := by
    dsimp only [K]; linarith [mul_nonneg hLg hMf, show 0 ≤ ‖p‖ * L_f * M_f from by positivity]
  have hK2 : L_g * M_f ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ max 1 M_f from by positivity, show 0 ≤ ‖p‖ * L_f * M_f from by positivity]
  have hK3 : ‖p‖ * L_f * M_f ≤ K := by
    dsimp only [K]; linarith [show 0 ≤ max 1 M_f from by positivity, mul_nonneg hLg hMf]
  have hsup_lt : sSup ((g ∘ r) '' Icc (-t₀) (h - t₀)) < reachValue f A g ν x₀ t₀ := by
    have hsup_le : sSup ((g ∘ r) '' Icc (-t₀) (h - t₀)) ≤ g x₀ + L_g * M_f * h := by
      refine csSup_le ⟨g (r (-t₀)), mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hnorm := trajectory_sub_init_norm_le hh_pos.le hht hLf hMf hf_meas hf_bdd hf_lip hr hs
      have hmul : L_g * ‖r s - x₀‖ ≤ L_g * M_f * h :=
        (mul_le_mul_of_nonneg_left hnorm hLg).trans_eq (by ring)
      change g (r s) ≤ g x₀ + L_g * M_f * h
      linarith [(abs_le.mp (hg_lip (r s) x₀)).2]
    have hLMh := (mul_le_mul_of_nonneg_right hK2 hh_pos.le).trans_lt
      (hKh_lt_η.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hw_le_next : reachValue f A g ν x₀ t₀ ≤ reachValue f A g ν (r (h - t₀)) (t₀ - h) := by
    have hdpp := reachValue_dpp hh_pos.le hht hA hLf hf_meas hf_bdd hf_lip hg_cont x₀ (g := g) (ν :=
      ν)
    have hbdd : BddBelow ((fun q : (ℝ → E) × (ℝ → U) ↦
        max (reachValue f A g ν (q.1 (h - t₀)) (t₀ - h))
          (sSup ((g ∘ q.1) '' Icc (-t₀) (h - t₀)))) '' reachTrajectorySet f A x₀ t₀) := by
      refine ⟨g x₀, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (le_csSup (bddAbove_image_comp_Icc hg_cont
        ((mem_reachTrajectorySet_iff.mp hq).2.2.1.mono (Icc_subset_Icc_right (by linarith))))
        ⟨-t₀, ⟨le_rfl, by linarith⟩, by simp [reachTrajectory_init ht₀_pos.le hq]⟩).trans
        (le_max_right _ _)
    exact (le_max_iff.mp (hdpp ▸ csInf_le hbdd (mem_image_of_mem _ hr))).resolve_right
      (not_le_of_gt hsup_lt)
  obtain ⟨hball₂, hlin_err, hsub_int, hint_r⟩ := spaceTime_touch_step hh_pos hht hLf hMf
    hf_meas hf_bdd hf_lip hlin (by positivity)
    ((mul_le_mul_of_nonneg_right hK1 hh_pos.le).trans_lt (hKh_lt_η.trans_le (min_le_left _ _))) hr
  have hφ_nonneg : 0 ≤ φ (t₀ - h) (r (h - t₀)) - φ t₀ x₀ := by
    have ht1 := mem_ofPred_eq.mp (htouch hball₂); dsimp only at ht1 hweq; linarith
  have hφ_upper : φ (t₀ - h) (r (h - t₀)) - φ t₀ x₀ ≤
      -h * deriv (fun t ↦ φ t x₀) t₀ + ⟪p, r (h - t₀) - x₀⟫_ℝ + c * (max 1 M_f * h) :=
    by linarith [(abs_le.mp hlin_err).2]
  have hinner_upper : ⟪p, r (h - t₀) - x₀⟫_ℝ ≤ h * ⟪p, f x₀ u⟫_ℝ + (ε / 2) * h := by
    have hsub_eq : r (h - t₀) - x₀ - h • f x₀ u = ∫ s in (-t₀)..(h - t₀), (f (r s) u - f x₀ u) := by
      rw [hsub_int, intervalIntegral.integral_sub hint_r intervalIntegrable_const,
        intervalIntegral.integral_const, show h - t₀ - -t₀ = h by ring]
    have hnorm_rem : ‖r (h - t₀) - x₀ - h • f x₀ u‖ ≤ (L_f * M_f * h) * h := by
      rw [hsub_eq]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
        (by rw [show h - t₀ - -t₀ = h by ring, abs_of_pos hh_pos])
      rw [uIoc_of_le (by linarith)] at hs
      have hnorm := trajectory_sub_init_norm_le hh_pos.le hht hLf hMf
        hf_meas hf_bdd hf_lip hr ⟨hs.1.le, hs.2⟩
      exact ((hf_lip (r s) x₀ u hu).trans (mul_le_mul_of_nonneg_left hnorm hLf)).trans_eq (by ring)
    have hinner_rem : ⟪p, r (h - t₀) - x₀ - h • f x₀ u⟫_ℝ ≤ (‖p‖ * L_f * M_f * h) * h :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hnorm_rem (norm_nonneg p)).trans_eq (by ring))
    rw [inner_sub_right, inner_smul_right] at hinner_rem
    have hpLMh := (mul_le_mul_of_nonneg_right hK3 hh_pos.le).trans
      (hKh_lt_η.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hmul_le := mul_le_mul_of_nonneg_right hpLMh hh_pos.le
    linarith
  have hc_bound : c * (max 1 M_f * h) ≤ (ε / 2) * h := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_div_max_le_half hε M_f) hh_pos.le
  have hprod_nonneg : 0 ≤ h * (-deriv (fun t ↦ φ t x₀) t₀ + ⟪p, f x₀ u⟫_ℝ + ε) := by linarith
  linarith [nonneg_of_mul_nonneg_right hprod_nonneg hh_pos]

/-- Viscosity supersolution property of `reachValue` on `(0, ∞) × E`. -/
theorem isObstacleHJBQVISupersolOn_reachValue {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U}
    {g ν : E → ℝ} {M_f L_f L_g L_ν : ℝ} (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) :
    IsObstacleHJBQVISupersolOn (reachHamiltonian f A) g (Ioi 0)
      (fun t x ↦ reachValue f A g ν x t) := by
  have _ := hLν; have _ := hν_lip
  have hg_cont : Continuous g := continuous_of_lip hLg hg_lip
  intro t₀ x₀ φ hφ ht
  rcases TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht with ⟨ht₀, _, hweq, hge⟩
  have ht₀_pos : 0 < t₀ := ht₀
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩)] at hge
  refine ⟨le_reachValue_self ht₀_pos.le hA hLf hf_meas hf_bdd hf_lip hg_cont x₀, ?_⟩
  set p : E := gradient (φ t₀) x₀
  suffices hneg : -(deriv (fun t ↦ φ t x₀) t₀ + reachHamiltonian f A x₀ p) ≤ 0 by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set c : ℝ := ε / (2 * (max 1 M_f + 1))
  obtain ⟨δ₁, hδ₁, hlin⟩ := contDiffAt_spaceTime_linear_approx hφ (by positivity : 0 < c)
  obtain ⟨δ₂, hδ₂, htouch⟩ := Metric.mem_nhds_iff.mp hge
  set K : ℝ := max 1 M_f + ‖p‖ * L_f * M_f + 1
  have hK_pos : 0 < K := by positivity
  set η : ℝ := min (min δ₁ δ₂) (ε / 2)
  have hη_pos : 0 < η := lt_min (lt_min hδ₁ hδ₂) (half_pos hε)
  set h : ℝ := min (t₀ / 2) (η / (2 * K))
  have hh_pos : 0 < h := lt_min (half_pos ht₀_pos) (div_pos hη_pos (by positivity))
  have hht : h ≤ t₀ := (min_le_left _ _).trans (by linarith)
  have hKh_lt_η : K * h < η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_lt
      (by rw [show K * (η / (2 * K)) = η / 2 by field_simp]; exact half_lt_self hη_pos)
  have hK1 : max 1 M_f ≤ K := by
    dsimp only [K]; linarith [show 0 ≤ ‖p‖ * L_f * M_f from by positivity]
  have hK3 : ‖p‖ * L_f * M_f + 1 ≤ K := by
    dsimp only [K]; linarith [show 0 ≤ max 1 M_f from by positivity]
  have hdpp := reachValue_dpp hh_pos.le hht hA hLf hf_meas hf_bdd hf_lip hg_cont x₀ (g := g) (ν :=
    ν)
  have hne := (reachTrajectorySet_nonempty ht₀_pos.le hA hLf hf_meas hf_bdd hf_lip x₀).image
    (fun q : (ℝ → E) × (ℝ → U) ↦ max (reachValue f A g ν (q.1 (h - t₀)) (t₀ - h))
      (sSup ((g ∘ q.1) '' Icc (-t₀) (h - t₀))))
  obtain ⟨_, ⟨⟨r, u⟩, hr, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne
    (by rw [← hdpp]; exact lt_add_of_pos_right _ (sq_pos_of_pos hh_pos))
  have hr' := mem_reachTrajectorySet_iff.mp hr
  obtain ⟨hball₂, hlin_err, hsub_int, hint_r⟩ := spaceTime_touch_step hh_pos hht hLf hMf
    hf_meas hf_bdd hf_lip hlin (by positivity)
    ((mul_le_mul_of_nonneg_right hK1 hh_pos.le).trans_lt (hKh_lt_η.trans_le (min_le_left _ _))) hr
  have hφ_upper : φ (t₀ - h) (r (h - t₀)) - φ t₀ x₀ ≤ h ^ 2 := by
    have ht1 := mem_ofPred_eq.mp (htouch hball₂); dsimp only at ht1 hweq
    have ht2 := (le_max_left _ _).trans hr_lt.le
    linarith
  have hφ_lower : -h * deriv (fun t ↦ φ t x₀) t₀ + ⟪p, r (h - t₀) - x₀⟫_ℝ - c * (max 1 M_f * h) ≤
      φ (t₀ - h) (r (h - t₀)) - φ t₀ x₀ :=
    by linarith [(abs_le.mp hlin_err).1]
  have hinner_lower :
      h * (-reachHamiltonian f A x₀ p) - (‖p‖ * L_f * M_f) * h ^ 2 ≤ ⟪p, r (h - t₀) - x₀⟫_ℝ := by
    have hint_rhs : IntervalIntegrable (fun s ↦ ⟪p, f (r s) (u s)⟫_ℝ) volume (-t₀) (h - t₀) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        ((toDual ℝ E p).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hint_r))
    rw [hsub_int]
    have hcomm : ⟪p, ∫ s in (-t₀)..(h - t₀), f (r s) (u s)⟫_ℝ =
        ∫ s in (-t₀)..(h - t₀), ⟪p, f (r s) (u s)⟫_ℝ := by
      simpa only [toDual_apply_apply] using ((toDual ℝ E p).intervalIntegral_comp_comm hint_r).symm
    rw [hcomm]
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (c := -reachHamiltonian f A x₀ p - ‖p‖ * L_f * M_f * h))
      hint_rhs fun s hs ↦ by
        have hnorm := trajectory_sub_init_norm_le hh_pos.le hht hLf hMf hf_meas hf_bdd hf_lip hr hs
        have hham : -reachHamiltonian f A x₀ p ≤ ⟪p, f x₀ (u s)⟫_ℝ := by
          rw [reachHamiltonian_apply, neg_neg]
          exact csInf_le (bddBelow_inner_image hf_bdd x₀ p) (mem_image_of_mem _ (hr'.2.1 s))
        have hdiff : ⟪p, f x₀ (u s)⟫_ℝ - ⟪p, f (r s) (u s)⟫_ℝ ≤ ‖p‖ * L_f * M_f * h := by
          rw [← inner_sub_right]
          calc ⟪p, f x₀ (u s) - f (r s) (u s)⟫_ℝ
            _ ≤ ‖p‖ * ‖f x₀ (u s) - f (r s) (u s)‖ := real_inner_le_norm _ _
            _ ≤ ‖p‖ * (L_f * ‖x₀ - r s‖) :=
                mul_le_mul_of_nonneg_left (hf_lip x₀ (r s) (u s) (hr'.2.1 s)) (norm_nonneg p)
            _ ≤ ‖p‖ * (L_f * (M_f * h)) := by
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hLf)
                  (norm_nonneg p)
            _ = ‖p‖ * L_f * M_f * h := by ring
        linarith
    rw [intervalIntegral.integral_const, show h - t₀ - -t₀ = h by ring, smul_eq_mul] at hmono
    linarith [show h * (-reachHamiltonian f A x₀ p - ‖p‖ * L_f * M_f * h) =
      h * (-reachHamiltonian f A x₀ p) - (‖p‖ * L_f * M_f) * h ^ 2 by ring]
  have hc_bound : c * (max 1 M_f * h) ≤ (ε / 2) * h := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_div_max_le_half hε M_f) hh_pos.le
  have hK_err := (mul_le_mul_of_nonneg_right hK3 hh_pos.le).trans
    (hKh_lt_η.le.trans (min_le_right _ _))
  have hprod_le : -(deriv (fun t ↦ φ t x₀) t₀ + reachHamiltonian f A x₀ p) * h ≤ ε * h := by
    have _h1 : -(deriv (fun t ↦ φ t x₀) t₀ + reachHamiltonian f A x₀ p) * h ≤
        (‖p‖ * L_f * M_f + 1) * h ^ 2 + c * (max 1 M_f * h) := by
      linarith [show -(deriv (fun t ↦ φ t x₀) t₀ + reachHamiltonian f A x₀ p) * h =
        -h * deriv (fun t ↦ φ t x₀) t₀ + h * (-reachHamiltonian f A x₀ p) by ring,
        show (‖p‖ * L_f * M_f + 1) * h ^ 2 = (‖p‖ * L_f * M_f) * h ^ 2 + h ^ 2 by ring]
    have h2 : (‖p‖ * L_f * M_f + 1) * h ^ 2 ≤ (ε / 2) * h := by
      rw [show (‖p‖ * L_f * M_f + 1) * h ^ 2 = ((‖p‖ * L_f * M_f + 1) * h) * h by ring]
      exact mul_le_mul_of_nonneg_right hK_err hh_pos.le
    linarith
  exact le_of_mul_le_mul_right hprod_le hh_pos

/-- **Viscosity existence**: `reachValue` is a viscosity solution of the obstacle HJB–QVI on
`(0, ∞) × E`. -/
theorem isObstacleHJBQVISolOn_reachValue {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace U] {f : E → U → E} {A : Set U}
    {g ν : E → ℝ} {M_f L_f L_g L_ν : ℝ} (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖) :
    IsObstacleHJBQVISolOn (reachHamiltonian f A) g (Ioi 0)
      (fun t x ↦ reachValue f A g ν x t) :=
  ⟨isObstacleHJBQVISubsolOn_reachValue hA hMf hLf hLg hLν hf_meas hf_bdd hf_lip hg_lip hν_lip,
    isObstacleHJBQVISupersolOn_reachValue hA hMf hLf hLg hLν hf_meas hf_bdd hf_lip hg_lip hν_lip⟩

/-- Open-interval restriction for `IsObstacleHJBQVISubsolOn`. -/
theorem IsObstacleHJBQVISubsolOn.mono_I {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {I I' : Set ℝ} {w : ℝ → E → ℝ}
    (hw : IsObstacleHJBQVISubsolOn H g I w) (hI' : IsOpen I') (hsub : I' ⊆ I) :
    IsObstacleHJBQVISubsolOn H g I' w := by
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  have hle := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr ((hI'.prod isOpen_univ).mem_nhds ⟨ht.1, mem_univ x₀⟩)] at hle
  exact hw t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
    ⟨hsub ht.1, ht.2.1, ht.2.2.1, hle.filter_mono nhdsWithin_le_nhds⟩)

/-- Open-interval restriction for `IsObstacleHJBQVISupersolOn`. -/
theorem IsObstacleHJBQVISupersolOn.mono_I {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {I I' : Set ℝ}
    {w : ℝ → E → ℝ} (hw : IsObstacleHJBQVISupersolOn H g I w) (hI' : IsOpen I')
    (hsub : I' ⊆ I) :
    IsObstacleHJBQVISupersolOn H g I' w := by
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
  have hge := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr ((hI'.prod isOpen_univ).mem_nhds ⟨ht.1, mem_univ x₀⟩)] at hge
  exact hw t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
    ⟨hsub ht.1, ht.2.1, ht.2.2.1, hge.filter_mono nhdsWithin_le_nhds⟩)

/-- Open-interval restriction for `IsObstacleHJBQVISolOn`. -/
theorem IsObstacleHJBQVISolOn.mono_I {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {I I' : Set ℝ} {w : ℝ → E → ℝ}
    (hw : IsObstacleHJBQVISolOn H g I w) (hI' : IsOpen I') (hsub : I' ⊆ I) :
    IsObstacleHJBQVISolOn H g I' w :=
  ⟨hw.1.mono_I hI' hsub, hw.2.mono_I hI' hsub⟩

end ViscosityExistence

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private lemma norm_toLp_fin1 (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

private lemma coord_sub_abs_le_norm_fin1 (x y : EuclideanSpace ℝ (Fin 1)) :
    |x 0 - y 0| ≤ ‖x - y‖ := by
  have hsq : |x 0 - y 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Exact closed-form reachability value `w(t, x) = x₀` on `EuclideanSpace ℝ (Fin 1)` for
leftward unit drift `f(x, u) = -e₀`, `A = {0}`, `g(x) = x₀`, and `ν(x) = x₀ - 1`. -/
private theorem witness_reachValue_fin1 {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 1)) :
    reachValue (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ WithLp.toLp 2 ![(-1 : ℝ)])
      ({0} : Set ℝ) (fun y ↦ y 0) (fun y ↦ y 0 - 1) x t = x 0 := by
  let e_neg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e_neg
  let A : Set ℝ := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
  let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 - 1
  have hg_cont : Continuous g := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hlower : x 0 ≤ reachValue f A g ν x t :=
    le_reachValue_self (M_f := 1) ht ⟨0, mem_singleton 0⟩ le_rfl
      (fun _ _ _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ _ ↦ by rw [norm_toLp_fin1]; norm_num) (fun _ _ _ _ ↦ by simp [f]) hg_cont x
  let r : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ x + (s + t) • e_neg
  have hr : (r, fun _ : ℝ ↦ (0 : ℝ)) ∈ reachTrajectorySet f A x t := by
    rw [mem_reachTrajectorySet_iff]
    refine ⟨measurable_const, fun _ ↦ mem_singleton 0,
      (continuous_const.add
        ((continuous_id.add continuous_const).smul continuous_const)).continuousOn,
      fun s _ ↦ ?_⟩
    simp only [f, intervalIntegral.integral_const, r]
    congr 1; ext i; fin_cases i; simp [e_neg]
  have hpay_le : reachPayoff g ν r t ≤ x 0 := by
    rw [reachPayoff_apply]
    refine max_le ?_ (csSup_le ⟨g (r (-t)), mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩ ?_)
    · simp only [ν, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_neg, Matrix.cons_val_zero]
      linarith
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Function.comp_apply, g, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_neg,
        Matrix.cons_val_zero]
      linarith [hs.1]
  exact le_antisymm
    ((csInf_le (bddBelow_reachPayoff_image ht hg_cont) ⟨(r, fun _ ↦ 0), hr, rfl⟩).trans hpay_le)
    hlower

/-- Positive non-vacuity witness: the leftward-drift reachability value on
`EuclideanSpace ℝ (Fin 1)` is a viscosity solution of the obstacle HJB–QVI on `(0, ∞) × ℝ¹`. -/
private theorem witness_isObstacleHJBQVISolOn_fin1 :
    IsObstacleHJBQVISolOn
      (reachHamiltonian
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ WithLp.toLp 2 ![(-1 : ℝ)]) ({0} : Set ℝ))
      (fun y ↦ y 0) (Ioi 0)
      (fun t x ↦ reachValue
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ WithLp.toLp 2 ![(-1 : ℝ)])
        ({0} : Set ℝ) (fun y ↦ y 0) (fun y ↦ y 0 - 1) x t) :=
  isObstacleHJBQVISolOn_reachValue (M_f := 1) (L_f := 0) (L_g := 1) (L_ν := 1)
    ⟨0, mem_singleton 0⟩ zero_le_one le_rfl zero_le_one zero_le_one
    (fun _ _ _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ ↦ by rw [norm_toLp_fin1]; norm_num) (fun _ _ _ _ ↦ by simp)
    (fun x y ↦ by simpa using coord_sub_abs_le_norm_fin1 x y)
    (fun x y ↦ by
      have h := coord_sub_abs_le_norm_fin1 x y
      rw [show (x 0 - 1) - (y 0 - 1) = x 0 - y 0 by ring, one_mul]; exact h)

/-- Sharpness witness refuting the reversed `max` sign convention: for leftward unit drift on
`EuclideanSpace ℝ (Fin 1)`, the true solution `w(t, x) = x₀` satisfies
`min {w - g, ∂_t w + H} = 0` whereas `max {g - w, ∂_t w + H} = 1 ≠ 0` at `(1, 0)`. -/
private theorem witness_not_max_sign_qvi_fin1 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let A : Set ℝ := {0}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 - 1
    let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ reachValue f A g ν x t
    max (g 0 - w 1 0)
      (deriv (fun t ↦ w t 0) 1 + reachHamiltonian f A 0 (gradient (w 1) 0)) = 1 := by
  intro f A g ν w
  let e_pos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hw10 : w 1 0 = 0 := by
    simpa [w, f, A, g, ν] using witness_reachValue_fin1 zero_le_one (0 : EuclideanSpace ℝ (Fin 1))
  have hderiv : deriv (fun t ↦ w t 0) 1 = 0 := by
    have hev : (fun t ↦ w t 0) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      simpa [w, f, A, g, ν] using
        witness_reachValue_fin1 (le_of_lt ht) (0 : EuclideanSpace ℝ (Fin 1))
    rw [hev.deriv_eq, deriv_const]
  have hgrad : gradient (w 1) 0 = e_pos := by
    have hw1_eq : w 1 = fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 := by
      ext y; exact witness_reachValue_fin1 zero_le_one y
    rw [hw1_eq]
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) e_pos 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
          ⇑(toDual ℝ (EuclideanSpace ℝ (Fin 1)) e_pos) := by
        ext y; simp [toDual_apply_apply, PiLp.inner_apply, e_pos]
      rw [hfn]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin 1)) e_pos).hasFDerivAt
    exact hg.gradient
  have hham : reachHamiltonian f A 0 e_pos = 1 := by
    rw [reachHamiltonian_apply, show (fun u ↦ ⟪e_pos, f 0 u⟫_ℝ) '' A = {(-1 : ℝ)} from by
      ext r; simp [A, f, PiLp.inner_apply, e_pos], csInf_singleton]
    norm_num
  have hg0 : g 0 = 0 := rfl
  rw [hg0, hw10, hderiv, hgrad, hham]; norm_num

/-- Non-tautology witness: the zero function `w ≡ 0` is not a viscosity solution of the obstacle
HJB–QVI when the obstacle is `g ≡ 1`. -/
private theorem witness_not_isObstacleHJBQVISolOn_zero_fin1 :
    ¬ IsObstacleHJBQVISolOn
      (reachHamiltonian (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ 0) ({0} : Set ℝ))
      (fun _ ↦ (1 : ℝ)) (Ioi 0) (fun _ _ ↦ (0 : ℝ)) := by
  intro hsol
  have ht : TauCeti.PDE.TouchesEvoFromBelowOn (Ioi 0) Set.univ
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) 1 0 :=
    TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
      ⟨zero_lt_one, mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩
  have hle := (hsol.2 1 0 (fun _ _ ↦ (0 : ℝ)) contDiffAt_const ht).1
  norm_num at hle

end Witnesses

end PaperLib.OptimalControl
