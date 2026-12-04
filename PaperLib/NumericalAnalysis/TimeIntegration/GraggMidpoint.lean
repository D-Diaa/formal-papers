module

public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Tactic.Module

/-!
# Gragg Modified Midpoint Discretization

This module formalizes Gragg's modified midpoint method (leapfrog substepping with three-point
endpoint smoothing) for ordinary differential equations on real modules and seminormed spaces:
1. **Leapfrog substeps, smoothed step, four-division macro-step, and multi-step rollout**: the
   recursive leapfrog pair (`graggMidpointSubstep`), the general $(m + 1)$-substep smoothed
   operator (`graggMidpointStep`), the four-division macro-step across $H = 4 h$
   (`graggMidpointFourStep`) with explicit 5-evaluation expansion
   (`graggMidpointFourStep_eq_evals`), and the discrete multi-step iteration
   (`graggMidpointFourStepIter`) advancing from $t_n = n H$ with substep $h = H / 4$.
2. **Consistency, autonomous invariance, equilibrium preservation, and quadratic exactness**:
   zero-step identities (`graggMidpointSubstep_zero_h`, `graggMidpointStep_zero_h`,
   `graggMidpointFourStep_zero_h`, `graggMidpointFourStepIter_zero_step`), autonomous
   time-invariance (`graggMidpointSubstep_autonomous_eq`, `graggMidpointStep_autonomous_eq`,
   `graggMidpointFourStep_autonomous_eq`), equilibrium stationarity
   (`graggMidpointSubstep_eq_self_of_equilibrium`, `graggMidpointStep_eq_self_of_equilibrium`,
   `graggMidpointFourStep_eq_self_of_equilibrium`,
   `graggMidpointFourStepIter_eq_self_of_equilibrium`), constant-velocity exactness
   (`graggMidpointStep_const`, `graggMidpointFourStep_const`, `graggMidpointFourStepIter_const`),
   composite trapezoidal quadrature reduction (`graggMidpointFourStep_stateIndependent`), and
   exact integration of quadratic trajectories (`graggMidpointStep_exact_quadratic`,
   `graggMidpointStep_exact_quadratic_trajectory`, `graggMidpointFourStep_exact_quadratic`,
   `graggMidpointFourStep_total_step_exact_quadratic`, `graggMidpointFourStepIter_exact_quadratic`,
   `graggMidpointFourStepIter_exact_quadratic_trajectory`).
3. **Submodule invariance and linear symmetry**: closure under invariant $\mathbb{R}$-submodules
   (`graggMidpointSubstep_mem_submodule`, `graggMidpointStep_mem_submodule`,
   `graggMidpointFourStep_mem_submodule`, `graggMidpointFourStepIter_mem_submodule`), linear-map
   equivariance (`map_graggMidpointSubstep`, `map_graggMidpointStep`,
   `map_graggMidpointFourStep`, `map_graggMidpointFourStepIter`), and fixed-point linear symmetry
   preservation (`map_graggMidpointStep_eq_self`, `map_graggMidpointFourStep_eq_self`,
   `map_graggMidpointFourStepIter_eq_self`).
4. **Lipschitz stability and second-order separation witnesses**: explicit one-step and multi-step
   Lipschitz perturbation bounds on real seminormed spaces (`norm_graggMidpointSubstep_sub_le`,
   `norm_graggMidpointStep_sub_le`, `norm_graggMidpointFourStep_sub_le`,
   `norm_graggMidpointFourStepIter_sub_le`), together with concrete scalar separation witnesses
   confirming exactness on $t^2$ (`graggMidpointFourStep_quadratic_witness`) and nonzero truncation
   error on $t^3$ (`graggMidpointFourStep_cubic_eval`, `graggMidpointFourStep_not_exact_cubic`).

## Main declarations

- `graggMidpointSubstep`, `graggMidpointStep`, `graggMidpointFourStep`,
  `graggMidpointFourStepIter`: Gragg modified midpoint leapfrog substeps, smoothed step,
  four-division macro-step, and discrete trajectory iteration.
- `graggMidpointStep_zero_h`, `graggMidpointFourStep_zero_h`,
  `graggMidpointStep_autonomous_eq`, `graggMidpointFourStep_autonomous_eq`,
  `graggMidpointStep_eq_self_of_equilibrium`, `graggMidpointFourStepIter_eq_self_of_equilibrium`:
  zero-step consistency, autonomous time-invariance, and equilibrium preservation.
- `graggMidpointStep_exact_quadratic`, `graggMidpointFourStep_exact_quadratic`,
  `graggMidpointFourStep_total_step_exact_quadratic`, `graggMidpointFourStepIter_exact_quadratic`,
  `graggMidpointFourStep_stateIndependent`: quadratic trajectory exactness and composite
  trapezoidal quadrature reduction.
- `graggMidpointSubstep_mem_submodule`, `graggMidpointStep_mem_submodule`,
  `graggMidpointFourStep_mem_submodule`, `graggMidpointFourStepIter_mem_submodule`,
  `map_graggMidpointFourStepIter_eq_self`: submodule and linear-symmetry invariance.
- `norm_graggMidpointStep_sub_le`, `norm_graggMidpointFourStepIter_sub_le`,
  `graggMidpointFourStep_quadratic_witness`, `graggMidpointFourStep_not_exact_cubic`:
  seminormed Lipschitz stability and second-order sharpness witnesses.
-/

@[expose] public section

section GraggMidpointMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Recursive leapfrog state pair $(z_k, z_{k+1})$ of Gragg's modified midpoint method on an
$\mathbb{R}$-module $E$ for vector field $f : \mathbb{R} \to E \to E$, base time $t$, substep $h$,
and initial state $y$: $z_0 = y$, $z_1 = y + h \cdot f(t, y)$, and
$z_{k+1} = z_{k-1} + (2 h) \cdot f(t + k h, z_k)$. -/
def graggMidpointSubstep (f : ℝ → E → E) (t h : ℝ) (y : E) : ℕ → E × E
  | 0 => (y, y + h • f t y)
  | k + 1 =>
    let p := graggMidpointSubstep f t h y k
    (p.2, p.1 + (2 * h) • f (t + ((k + 1 : ℕ) : ℝ) * h) p.2)

/-- Unfolded match formula for `graggMidpointSubstep`. -/
lemma graggMidpointSubstep_def (f : ℝ → E → E) (t h : ℝ) (y : E) (k : ℕ) :
    graggMidpointSubstep f t h y k =
      match k with
      | 0 => (y, y + h • f t y)
      | m + 1 =>
        let p := graggMidpointSubstep f t h y m
        (p.2, p.1 + (2 * h) • f (t + ((m + 1 : ℕ) : ℝ) * h) p.2) := by
  cases k <;> rfl

@[simp, grind =]
lemma graggMidpointSubstep_zero (f : ℝ → E → E) (t h : ℝ) (y : E) :
    graggMidpointSubstep f t h y 0 = (y, y + h • f t y) :=
  rfl

@[simp, grind =]
lemma graggMidpointSubstep_succ (f : ℝ → E → E) (t h : ℝ) (y : E) (k : ℕ) :
    graggMidpointSubstep f t h y (k + 1) =
      ((graggMidpointSubstep f t h y k).2,
        (graggMidpointSubstep f t h y k).1 +
          (2 * h) • f (t + ((k + 1 : ℕ) : ℝ) * h) (graggMidpointSubstep f t h y k).2) :=
  rfl

/-- General $(m + 1)$-substep Gragg modified midpoint step on an $\mathbb{R}$-module $E$, advancing
$y$ from $t$ across total step $H = (m + 1) h$ via $z_0, \dots, z_{m+1}$ followed by Gragg's
three-point smoothing finalizer
$\frac{1}{2}\bigl(z_{m+1} + z_m + h \cdot f(t + (m + 1) h, z_{m+1})\bigr)$. -/
noncomputable def graggMidpointStep (f : ℝ → E → E) (m : ℕ) (t h : ℝ) (y : E) : E :=
  let p := graggMidpointSubstep f t h y m
  (1 / 2 : ℝ) • (p.2 + p.1 + h • f (t + ((m + 1 : ℕ) : ℝ) * h) p.2)

/-- Function-level unfolding of `graggMidpointStep`. -/
lemma graggMidpointStep_def (f : ℝ → E → E) (m : ℕ) :
    graggMidpointStep f m = fun t h y ↦
      let p := graggMidpointSubstep f t h y m
      (1 / 2 : ℝ) • (p.2 + p.1 + h • f (t + ((m + 1 : ℕ) : ℝ) * h) p.2) :=
  rfl

@[simp, grind =]
lemma graggMidpointStep_apply (f : ℝ → E → E) (m : ℕ) (t h : ℝ) (y : E) :
    graggMidpointStep f m t h y =
      (1 / 2 : ℝ) •
        ((graggMidpointSubstep f t h y m).2 + (graggMidpointSubstep f t h y m).1 +
          h • f (t + ((m + 1 : ℕ) : ℝ) * h) (graggMidpointSubstep f t h y m).2) :=
  rfl

/-- Single-substep ($m = 0$) Heun / trapezoidal predictor–corrector specialization of
`graggMidpointStep`. -/
@[grind =]
lemma graggMidpointStep_zero (f : ℝ → E → E) (t h : ℝ) (y : E) :
    graggMidpointStep f 0 t h y =
      (1 / 2 : ℝ) • ((y + h • f t y) + y + h • f (t + h) (y + h • f t y)) := by
  simp [graggMidpointStep_apply]

/-- Four-division Gragg modified midpoint macro-step across total step $H = 4 h$ ($m = 3$ leapfrog
stages after the Euler starter), requiring 5 vector-field evaluations per macro-step. -/
noncomputable def graggMidpointFourStep (f : ℝ → E → E) (t h : ℝ) (y : E) : E :=
  graggMidpointStep f 3 t h y

/-- Function-level unfolding of `graggMidpointFourStep`. -/
lemma graggMidpointFourStep_def (f : ℝ → E → E) :
    graggMidpointFourStep f = fun t h y ↦ graggMidpointStep f 3 t h y :=
  rfl

@[simp, grind =]
lemma graggMidpointFourStep_apply (f : ℝ → E → E) (t h : ℝ) (y : E) :
    graggMidpointFourStep f t h y = graggMidpointStep f 3 t h y :=
  rfl

/-- Explicit 5-evaluation unrolling of `graggMidpointFourStep` across $H = 4 h$ ($z_1, z_2, z_3,
z_4$ and Gragg's smoothed endpoint at $t + 4 h$). -/
@[grind =]
theorem graggMidpointFourStep_eq_evals (f : ℝ → E → E) (t h : ℝ) (y : E) :
    graggMidpointFourStep f t h y =
      let z₁ := y + h • f t y
      let z₂ := y + (2 * h) • f (t + h) z₁
      let z₃ := z₁ + (2 * h) • f (t + 2 * h) z₂
      let z₄ := z₂ + (2 * h) • f (t + 3 * h) z₃
      (1 / 2 : ℝ) • (z₄ + z₃ + h • f (t + 4 * h) z₄) := by
  rw [graggMidpointFourStep_apply, graggMidpointStep_apply]
  simp only [graggMidpointSubstep_succ, graggMidpointSubstep_zero]
  norm_num [one_mul]

/-- Multi-step discrete iteration of `graggMidpointFourStep` from initial state $y_0$ at $t = 0$,
advancing across macro-steps $[n H, (n + 1) H]$ of length $H$ using substep $h = H / 4$. -/
noncomputable def graggMidpointFourStepIter (f : ℝ → E → E) (H : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n + 1 => graggMidpointFourStep f ((n : ℝ) * H) (H / 4) (graggMidpointFourStepIter f H y₀ n)

/-- Unfolded match formula for `graggMidpointFourStepIter`. -/
lemma graggMidpointFourStepIter_def (f : ℝ → E → E) (H : ℝ) (y₀ : E) (n : ℕ) :
    graggMidpointFourStepIter f H y₀ n =
      match n with
      | 0 => y₀
      | m + 1 =>
        graggMidpointFourStep f ((m : ℝ) * H) (H / 4) (graggMidpointFourStepIter f H y₀ m) := by
  cases n <;> rfl

@[simp, grind =]
lemma graggMidpointFourStepIter_zero (f : ℝ → E → E) (H : ℝ) (y₀ : E) :
    graggMidpointFourStepIter f H y₀ 0 = y₀ :=
  rfl

@[simp, grind =]
lemma graggMidpointFourStepIter_succ (f : ℝ → E → E) (H : ℝ) (y₀ : E) (n : ℕ) :
    graggMidpointFourStepIter f H y₀ (n + 1) =
      graggMidpointFourStep f ((n : ℝ) * H) (H / 4) (graggMidpointFourStepIter f H y₀ n) :=
  rfl

private lemma half_smul_add_self (y : E) : (1 / 2 : ℝ) • (y + y) = y := by
  have h1 : y + y = ((1 : ℝ) + 1) • y := by rw [add_smul, one_smul]
  rw [h1, smul_smul]
  norm_num

/-- At substep size $h = 0$, every leapfrog pair `graggMidpointSubstep` equals $(y, y)$. -/
@[grind =]
theorem graggMidpointSubstep_zero_h (f : ℝ → E → E) (t : ℝ) (y : E) (k : ℕ) :
    graggMidpointSubstep f t 0 y k = (y, y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [graggMidpointSubstep_succ, ih]
    simp

/-- At substep size $h = 0$, `graggMidpointStep` leaves $y$ unchanged. -/
@[grind =]
theorem graggMidpointStep_zero_h (f : ℝ → E → E) (m : ℕ) (t : ℝ) (y : E) :
    graggMidpointStep f m t 0 y = y := by
  rw [graggMidpointStep_apply, graggMidpointSubstep_zero_h, zero_smul, add_zero]
  exact half_smul_add_self y

/-- At substep size $h = 0$, `graggMidpointFourStep` leaves $y$ unchanged. -/
@[grind =]
theorem graggMidpointFourStep_zero_h (f : ℝ → E → E) (t : ℝ) (y : E) :
    graggMidpointFourStep f t 0 y = y :=
  graggMidpointStep_zero_h f 3 t y

/-- At macro-step size $H = 0$, `graggMidpointFourStepIter` remains constant at $y_0$. -/
@[grind =]
theorem graggMidpointFourStepIter_zero_step (f : ℝ → E → E) (y₀ : E) (n : ℕ) :
    graggMidpointFourStepIter f 0 y₀ n = y₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [graggMidpointFourStepIter_succ, ih, zero_div, graggMidpointFourStep_zero_h]

/-- For an autonomous vector field $(t, z) \mapsto F(z)$, `graggMidpointSubstep` is independent of
the base time $t$. -/
theorem graggMidpointSubstep_autonomous_eq (F : E → E) (t₁ t₂ h : ℝ) (y : E) (k : ℕ) :
    graggMidpointSubstep (fun _ ↦ F) t₁ h y k = graggMidpointSubstep (fun _ ↦ F) t₂ h y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [graggMidpointSubstep_succ, graggMidpointSubstep_succ, ih]

/-- For an autonomous vector field $(t, z) \mapsto F(z)$, `graggMidpointStep` is independent of the
base time $t$. -/
theorem graggMidpointStep_autonomous_eq (F : E → E) (m : ℕ) (t₁ t₂ h : ℝ) (y : E) :
    graggMidpointStep (fun _ ↦ F) m t₁ h y = graggMidpointStep (fun _ ↦ F) m t₂ h y := by
  rw [graggMidpointStep_apply, graggMidpointStep_apply,
    graggMidpointSubstep_autonomous_eq F t₁ t₂ h y m]

/-- For an autonomous vector field $(t, z) \mapsto F(z)$, `graggMidpointFourStep` is independent of
the base time $t$. -/
theorem graggMidpointFourStep_autonomous_eq (F : E → E) (t₁ t₂ h : ℝ) (y : E) :
    graggMidpointFourStep (fun _ ↦ F) t₁ h y = graggMidpointFourStep (fun _ ↦ F) t₂ h y :=
  graggMidpointStep_autonomous_eq F 3 t₁ t₂ h y

/-- If $y$ is an equilibrium of $f$ ($f(s, y) = 0$ for all $s \in \mathbb{R}$), then every leapfrog
pair `graggMidpointSubstep` stays at $(y, y)$. -/
theorem graggMidpointSubstep_eq_self_of_equilibrium {f : ℝ → E → E} {y : E}
    (hy : ∀ s, f s y = 0) (t h : ℝ) (k : ℕ) :
    graggMidpointSubstep f t h y k = (y, y) := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    rw [graggMidpointSubstep_succ, ih]
    simp [hy]

/-- If $y$ is an equilibrium of $f$ ($f(s, y) = 0$ for all $s \in \mathbb{R}$), then
`graggMidpointStep` leaves $y$ fixed for every $m \in \mathbb{N}$ and $t, h \in \mathbb{R}$. -/
theorem graggMidpointStep_eq_self_of_equilibrium {f : ℝ → E → E} {y : E}
    (hy : ∀ s, f s y = 0) (m : ℕ) (t h : ℝ) :
    graggMidpointStep f m t h y = y := by
  rw [graggMidpointStep_apply, graggMidpointSubstep_eq_self_of_equilibrium hy, hy, smul_zero,
    add_zero]
  exact half_smul_add_self y

/-- If $y$ is an equilibrium of $f$ ($f(s, y) = 0$ for all $s \in \mathbb{R}$), then
`graggMidpointFourStep` leaves $y$ fixed. -/
theorem graggMidpointFourStep_eq_self_of_equilibrium {f : ℝ → E → E} {y : E}
    (hy : ∀ s, f s y = 0) (t h : ℝ) :
    graggMidpointFourStep f t h y = y :=
  graggMidpointStep_eq_self_of_equilibrium hy 3 t h

/-- If $y_0$ is an equilibrium of $f$ ($f(s, y_0) = 0$ for all $s \in \mathbb{R}$), then the
discrete trajectory `graggMidpointFourStepIter` remains identically equal to $y_0$. -/
theorem graggMidpointFourStepIter_eq_self_of_equilibrium {f : ℝ → E → E} {y₀ : E}
    (hy₀ : ∀ s, f s y₀ = 0) (H : ℝ) (n : ℕ) :
    graggMidpointFourStepIter f H y₀ n = y₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [graggMidpointFourStepIter_succ, ih, graggMidpointFourStep_eq_self_of_equilibrium hy₀]

/-- Submodule invariance of `graggMidpointSubstep`: if $W \le E$ is an $\mathbb{R}$-submodule
invariant under $f(s, \cdot)$ for all $s \in \mathbb{R}$ and $y \in W$, then both components of
every leapfrog pair remain in $W$. -/
theorem graggMidpointSubstep_mem_submodule {f : ℝ → E → E} (W : Submodule ℝ E)
    (hf : ∀ s z, z ∈ W → f s z ∈ W) (t h : ℝ) {y : E} (hy : y ∈ W) (k : ℕ) :
    (graggMidpointSubstep f t h y k).1 ∈ W ∧ (graggMidpointSubstep f t h y k).2 ∈ W := by
  induction k with
  | zero =>
    exact ⟨hy, W.add_mem hy (W.smul_mem h (hf t y hy))⟩
  | succ k ih =>
    exact ⟨ih.2, W.add_mem ih.1 (W.smul_mem (2 * h) (hf _ _ ih.2))⟩

/-- Submodule invariance of `graggMidpointStep`: if $W \le E$ is an $\mathbb{R}$-submodule
invariant under $f(s, \cdot)$ for all $s \in \mathbb{R}$ and $y \in W$, then
`graggMidpointStep f m t h y ∈ W`. -/
theorem graggMidpointStep_mem_submodule {f : ℝ → E → E} (W : Submodule ℝ E)
    (hf : ∀ s z, z ∈ W → f s z ∈ W) (m : ℕ) (t h : ℝ) {y : E} (hy : y ∈ W) :
    graggMidpointStep f m t h y ∈ W := by
  have hsub := graggMidpointSubstep_mem_submodule W hf t h hy m
  rw [graggMidpointStep_apply]
  exact W.smul_mem (1 / 2 : ℝ)
    (W.add_mem (W.add_mem hsub.2 hsub.1) (W.smul_mem h (hf _ _ hsub.2)))

/-- Submodule invariance of `graggMidpointFourStep`. -/
theorem graggMidpointFourStep_mem_submodule {f : ℝ → E → E} (W : Submodule ℝ E)
    (hf : ∀ s z, z ∈ W → f s z ∈ W) (t h : ℝ) {y : E} (hy : y ∈ W) :
    graggMidpointFourStep f t h y ∈ W :=
  graggMidpointStep_mem_submodule W hf 3 t h hy

/-- Submodule invariance of `graggMidpointFourStepIter`: if $W \le E$ is an $\mathbb{R}$-submodule
invariant under $f(s, \cdot)$ for all $s \in \mathbb{R}$ and $y_0 \in W$, then every iterate
remains in $W$. -/
theorem graggMidpointFourStepIter_mem_submodule {f : ℝ → E → E} (W : Submodule ℝ E)
    (hf : ∀ s z, z ∈ W → f s z ∈ W) (H : ℝ) {y₀ : E} (hy₀ : y₀ ∈ W) (n : ℕ) :
    graggMidpointFourStepIter f H y₀ n ∈ W := by
  induction n with
  | zero => exact hy₀
  | succ n ih => exact graggMidpointFourStep_mem_submodule W hf _ _ ih

/-- Linear-map equivariance of `graggMidpointSubstep`: if $T : E \to_{\mathbb{R}} F$ intertwines
$f$ and $g$ ($T(f(s, z)) = g(s, T(z))$), then applying $T$ componentwise commutes with
`graggMidpointSubstep`. -/
theorem map_graggMidpointSubstep {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) {f : ℝ → E → E} {g : ℝ → F → F}
    (hT : ∀ s z, T (f s z) = g s (T z)) (t h : ℝ) (y : E) (k : ℕ) :
    (T (graggMidpointSubstep f t h y k).1, T (graggMidpointSubstep f t h y k).2) =
      graggMidpointSubstep g t h (T y) k := by
  induction k with
  | zero =>
    simp [map_add, map_smul, hT]
  | succ k ih =>
    have h1 : T (graggMidpointSubstep f t h y k).1 = (graggMidpointSubstep g t h (T y) k).1 :=
      congrArg Prod.fst ih
    have h2 : T (graggMidpointSubstep f t h y k).2 = (graggMidpointSubstep g t h (T y) k).2 :=
      congrArg Prod.snd ih
    simp [map_add, map_smul, hT, h1, h2]

/-- Linear-map equivariance of `graggMidpointStep`. -/
theorem map_graggMidpointStep {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) {f : ℝ → E → E} {g : ℝ → F → F}
    (hT : ∀ s z, T (f s z) = g s (T z)) (m : ℕ) (t h : ℝ) (y : E) :
    T (graggMidpointStep f m t h y) = graggMidpointStep g m t h (T y) := by
  have hsub := map_graggMidpointSubstep T hT t h y m
  have h1 : T (graggMidpointSubstep f t h y m).1 = (graggMidpointSubstep g t h (T y) m).1 :=
    congrArg Prod.fst hsub
  have h2 : T (graggMidpointSubstep f t h y m).2 = (graggMidpointSubstep g t h (T y) m).2 :=
    congrArg Prod.snd hsub
  simp [map_add, map_smul, hT, h1, h2]

/-- Linear-map equivariance of `graggMidpointFourStep`. -/
theorem map_graggMidpointFourStep {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) {f : ℝ → E → E} {g : ℝ → F → F}
    (hT : ∀ s z, T (f s z) = g s (T z)) (t h : ℝ) (y : E) :
    T (graggMidpointFourStep f t h y) = graggMidpointFourStep g t h (T y) :=
  map_graggMidpointStep T hT 3 t h y

/-- Linear-map equivariance of `graggMidpointFourStepIter`. -/
theorem map_graggMidpointFourStepIter {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) {f : ℝ → E → E} {g : ℝ → F → F}
    (hT : ∀ s z, T (f s z) = g s (T z)) (H : ℝ) (y₀ : E) (n : ℕ) :
    T (graggMidpointFourStepIter f H y₀ n) = graggMidpointFourStepIter g H (T y₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [graggMidpointFourStepIter_succ, graggMidpointFourStepIter_succ,
      map_graggMidpointFourStep T hT, ih]

/-- Fixed-point linear-symmetry invariance of `graggMidpointStep`: if $T : E \to_{\mathbb{R}} E$
fixes $y$ and fixes $f(s, z)$ whenever $T(z) = z$, then $T$ fixes `graggMidpointStep f m t h y`. -/
theorem map_graggMidpointStep_eq_self (T : E →ₗ[ℝ] E) {f : ℝ → E → E}
    (hf : ∀ s z, T z = z → T (f s z) = f s z) (m : ℕ) (t h : ℝ) {y : E} (hy : T y = y) :
    T (graggMidpointStep f m t h y) = graggMidpointStep f m t h y :=
  graggMidpointStep_mem_submodule (LinearMap.eqLocus T LinearMap.id) hf m t h hy

/-- Fixed-point linear-symmetry invariance of `graggMidpointFourStep`. -/
theorem map_graggMidpointFourStep_eq_self (T : E →ₗ[ℝ] E) {f : ℝ → E → E}
    (hf : ∀ s z, T z = z → T (f s z) = f s z) (t h : ℝ) {y : E} (hy : T y = y) :
    T (graggMidpointFourStep f t h y) = graggMidpointFourStep f t h y :=
  map_graggMidpointStep_eq_self T hf 3 t h hy

/-- Fixed-point linear-symmetry invariance of `graggMidpointFourStepIter`: if
$T : E \to_{\mathbb{R}} E$ fixes $y_0$ and satisfies $T(z) = z \implies T(f(s, z)) = f(s, z)$, then
$T$ fixes every iterate `graggMidpointFourStepIter f H y₀ n`. -/
theorem map_graggMidpointFourStepIter_eq_self (T : E →ₗ[ℝ] E) {f : ℝ → E → E}
    (hf : ∀ s z, T z = z → T (f s z) = f s z) (H : ℝ) {y₀ : E} (hy₀ : T y₀ = y₀) (n : ℕ) :
    T (graggMidpointFourStepIter f H y₀ n) = graggMidpointFourStepIter f H y₀ n :=
  graggMidpointFourStepIter_mem_submodule (LinearMap.eqLocus T LinearMap.id) hf H hy₀ n

end GraggMidpointMonoid

section GraggMidpointGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On a constant vector field $f(s, z) = v$, every leapfrog pair `graggMidpointSubstep` tracks the
exact linear trajectory $(y + k h \cdot v, y + (k + 1) h \cdot v)$. -/
theorem graggMidpointSubstep_const (v : E) (t h : ℝ) (y : E) (k : ℕ) :
    graggMidpointSubstep (fun _ _ ↦ v) t h y k =
      (y + ((k : ℝ) * h) • v, y + (((k + 1 : ℕ) : ℝ) * h) • v) := by
  induction k with
  | zero =>
    ext <;> simp
  | succ k ih =>
    rw [graggMidpointSubstep_succ, ih]
    refine Prod.ext rfl ?_
    push_cast
    module

/-- On a constant vector field $f(s, z) = v$, `graggMidpointStep` reproduces
$y + ((m + 1) h) \cdot v$ exactly. -/
theorem graggMidpointStep_const (v : E) (m : ℕ) (t h : ℝ) (y : E) :
    graggMidpointStep (fun _ _ ↦ v) m t h y = y + (((m + 1 : ℕ) : ℝ) * h) • v := by
  rw [graggMidpointStep_apply, graggMidpointSubstep_const]
  push_cast
  module

/-- On a constant vector field $f(s, z) = v$, `graggMidpointFourStep` reproduces
$y + (4 h) \cdot v$ exactly. -/
theorem graggMidpointFourStep_const (v : E) (t h : ℝ) (y : E) :
    graggMidpointFourStep (fun _ _ ↦ v) t h y = y + (4 * h) • v := by
  simpa using graggMidpointStep_const v 3 t h y

/-- On a constant vector field $f(s, z) = v$, `graggMidpointFourStepIter` after $n$ macro-steps of
length $H$ equals $y_0 + (n H) \cdot v$. -/
theorem graggMidpointFourStepIter_const (v : E) (H : ℝ) (y₀ : E) (n : ℕ) :
    graggMidpointFourStepIter (fun _ _ ↦ v) H y₀ n = y₀ + ((n : ℝ) * H) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [graggMidpointFourStepIter_succ, ih, graggMidpointFourStep_const]
    push_cast
    module

/-- When $f(s, z) = g(s)$ is state-independent, `graggMidpointFourStep` reduces to the
four-panel composite trapezoidal quadrature rule on $[t, t + 4 h]$. -/
theorem graggMidpointFourStep_stateIndependent (g : ℝ → E) (t h : ℝ) (y : E) :
    graggMidpointFourStep (fun s _ ↦ g s) t h y =
      y + (h / 2 : ℝ) •
        (g t + (2 : ℝ) • g (t + h) + (2 : ℝ) • g (t + 2 * h) +
          (2 : ℝ) • g (t + 3 * h) + g (t + 4 * h)) := by
  rw [graggMidpointFourStep_eq_evals]
  dsimp only
  module

/-- Closed-form leapfrog states on an affine-in-time vector field $f(s, z) = v + (s - t) \cdot a$,
exhibiting the exact even–odd parity defect $\frac{(-1)^k - 1}{4} h^2 \cdot a$ that cancels in
Gragg's smoothing finalizer. -/
theorem graggMidpointSubstep_exact_quadratic (t h : ℝ) (y v a : E) (k : ℕ) :
    graggMidpointSubstep (fun s _ ↦ v + (s - t) • a) t h y k =
      (y + ((k : ℝ) * h) • v +
          (((2 * (k : ℝ) ^ 2 - 1 + (-1 : ℝ) ^ k) / 4) * h ^ 2) • a,
        y + (((k + 1 : ℕ) : ℝ) * h) • v +
          (((2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 + (-1 : ℝ) ^ (k + 1)) / 4) * h ^ 2) • a) := by
  induction k with
  | zero =>
    refine Prod.ext ?_ ?_ <;> (simp only [graggMidpointSubstep_zero]; norm_num)
  | succ k ih =>
    rw [graggMidpointSubstep_succ, ih]
    refine Prod.ext rfl ?_
    have hpow : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
      rw [pow_succ, pow_succ]
      ring
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, hpow]
    module

/-- Second-order consistency (exactness on quadratic trajectories) of `graggMidpointStep` for every
subdivision count $m \in \mathbb{N}$: on $f(s, z) = v + (s - t) \cdot a$, Gragg's smoothing cancels
the leapfrog even–odd parity defect and reproduces
$y + ((m + 1) h) \cdot v + \frac{1}{2}((m + 1) h)^2 \cdot a$ identically. -/
theorem graggMidpointStep_exact_quadratic (m : ℕ) (t h : ℝ) (y v a : E) :
    graggMidpointStep (fun s _ ↦ v + (s - t) • a) m t h y =
      y + (((m + 1 : ℕ) : ℝ) * h) • v +
        ((1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * h) ^ 2) • a := by
  rw [graggMidpointStep_apply, graggMidpointSubstep_exact_quadratic]
  have hpow : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
    rw [pow_succ]
    ring
  simp only [Nat.cast_add, Nat.cast_one, hpow]
  module

/-- Polynomial trajectory form of quadratic exactness for `graggMidpointStep`: for any quadratic
trajectory $y(s) = a + s \cdot b + s^2 \cdot c$ with derivative $f(s, z) = b + (2 s) \cdot c$, one
$(m + 1)$-substep Gragg step maps $y(t)$ identically to $y(t + (m + 1) h)$. -/
theorem graggMidpointStep_exact_quadratic_trajectory (m : ℕ) (t h : ℝ) (a b c : E) :
    graggMidpointStep (fun s _ ↦ b + (2 * s) • c) m t h (a + t • b + (t ^ 2) • c) =
      a + (t + ((m + 1 : ℕ) : ℝ) * h) • b + ((t + ((m + 1 : ℕ) : ℝ) * h) ^ 2) • c := by
  have hf : (fun s (_ : E) ↦ b + (2 * s) • c) =
      fun s _ ↦ (b + (2 * t) • c) + (s - t) • ((2 : ℝ) • c) := by
    ext s _
    module
  rw [hf, graggMidpointStep_exact_quadratic]
  module

/-- Exactness on quadratic trajectories of `graggMidpointFourStep` in terms of substep $h$: on
$f(s, z) = v + (s - t) \cdot a$, one four-division step reproduces
$y + (4 h) \cdot v + \frac{1}{2} (4 h)^2 \cdot a$ identically. -/
theorem graggMidpointFourStep_exact_quadratic (t h : ℝ) (y v a : E) :
    graggMidpointFourStep (fun s _ ↦ v + (s - t) • a) t h y =
      y + (4 * h) • v + ((1 / 2 : ℝ) * (4 * h) ^ 2) • a := by
  simpa using graggMidpointStep_exact_quadratic 3 t h y v a

/-- Macro-step $H = 4 h$ formulation of quadratic exactness for `graggMidpointFourStep`: with
substep $h = H / 4$, one step reproduces $y + H \cdot v + \frac{1}{2} H^2 \cdot a$ identically. -/
theorem graggMidpointFourStep_total_step_exact_quadratic (t H : ℝ) (y v a : E) :
    graggMidpointFourStep (fun s _ ↦ v + (s - t) • a) t (H / 4) y =
      y + H • v + ((1 / 2 : ℝ) * H ^ 2) • a := by
  rw [graggMidpointFourStep_exact_quadratic]
  have hH : 4 * (H / 4) = H := by ring
  rw [hH]

/-- Global $N$-macro-step quadratic trajectory exactness of `graggMidpointFourStepIter`: iterating
macro-steps of length $H$ on $f(s, z) = v + s \cdot a$ from $y_0$ at $t = 0$ reproduces
$y_0 + (N H) \cdot v + \frac{1}{2} (N H)^2 \cdot a$ for every $N \in \mathbb{N}$. -/
theorem graggMidpointFourStepIter_exact_quadratic (H : ℝ) (y₀ v a : E) (N : ℕ) :
    graggMidpointFourStepIter (fun s _ ↦ v + s • a) H y₀ N =
      y₀ + ((N : ℝ) * H) • v + ((1 / 2 : ℝ) * ((N : ℝ) * H) ^ 2) • a := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hf_shift : (fun s (_ : E) ↦ v + s • a) =
        fun s _ ↦ (v + ((n : ℝ) * H) • a) + (s - (n : ℝ) * H) • a := by
      ext s _
      module
    rw [graggMidpointFourStepIter_succ, ih, hf_shift,
      graggMidpointFourStep_total_step_exact_quadratic]
    push_cast
    module

/-- Polynomial trajectory form of global quadratic exactness for `graggMidpointFourStepIter`:
for $y(s) = a + s \cdot b + s^2 \cdot c$ with $f(s, z) = b + (2 s) \cdot c$, iterating from $a$ at
$t = 0$ reproduces $a + (N H) \cdot b + (N H)^2 \cdot c$ for every $N \in \mathbb{N}$. -/
theorem graggMidpointFourStepIter_exact_quadratic_trajectory (H : ℝ) (a b c : E) (N : ℕ) :
    graggMidpointFourStepIter (fun s _ ↦ b + (2 * s) • c) H a N =
      a + ((N : ℝ) * H) • b + (((N : ℝ) * H) ^ 2) • c := by
  have hf : (fun (s : ℝ) (_ : E) ↦ b + (2 * s) • c) =
      fun s _ ↦ b + s • ((2 : ℝ) • c) := by
    ext s _
    module
  rw [congrArg (fun f ↦ graggMidpointFourStepIter f H a N) hf,
    graggMidpointFourStepIter_exact_quadratic]
  module

end GraggMidpointGroup

section GraggMidpointNormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_add_smul_sub_le_local (α : ℝ) (y₁ y₂ v₁ v₂ : E) :
    ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖ ≤ ‖y₁ - y₂‖ + |α| * ‖v₁ - v₂‖ := by
  have heq : (y₁ + α • v₁) - (y₂ + α • v₂) = (y₁ - y₂) + α • (v₁ - v₂) := by module
  rw [heq]
  calc ‖(y₁ - y₂) + α • (v₁ - v₂)‖
      ≤ ‖y₁ - y₂‖ + ‖α • (v₁ - v₂)‖ := norm_add_le _ _
    _ = ‖y₁ - y₂‖ + |α| * ‖v₁ - v₂‖ := by rw [norm_smul, Real.norm_eq_abs]

/-- Leapfrog substep Lipschitz stability on real seminormed spaces: if $f(s, \cdot)$ is uniformly
$L$-Lipschitz with $0 \le L$, then at stage $k$ the two leapfrog components satisfy
$\|z_k(y_1) - z_k(y_2)\| \le (1 + 2 |h| L)^k \|y_1 - y_2\|$ and
$\|z_{k+1}(y_1) - z_{k+1}(y_2)\| \le (1 + 2 |h| L)^{k+1} \|y_1 - y_2\|$. -/
theorem norm_graggMidpointSubstep_sub_le {f : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L * ‖z₁ - z₂‖)
    (t h : ℝ) (y₁ y₂ : E) (k : ℕ) :
    ‖(graggMidpointSubstep f t h y₁ k).1 - (graggMidpointSubstep f t h y₂ k).1‖ ≤
        (1 + 2 * |h| * L) ^ k * ‖y₁ - y₂‖ ∧
      ‖(graggMidpointSubstep f t h y₁ k).2 - (graggMidpointSubstep f t h y₂ k).2‖ ≤
        (1 + 2 * |h| * L) ^ (k + 1) * ‖y₁ - y₂‖ := by
  have h1 : 1 ≤ 1 + 2 * |h| * L := by
    have : 0 ≤ 2 * |h| * L := by positivity
    linarith
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [graggMidpointSubstep_zero, zero_add, pow_one]
    calc ‖(y₁ + h • f t y₁) - (y₂ + h • f t y₂)‖
        ≤ ‖y₁ - y₂‖ + |h| * ‖f t y₁ - f t y₂‖ := norm_add_smul_sub_le_local h y₁ y₂ _ _
      _ ≤ ‖y₁ - y₂‖ + |h| * (L * ‖y₁ - y₂‖) := by gcongr; exact hf t y₁ y₂
      _ ≤ (1 + 2 * |h| * L) * ‖y₁ - y₂‖ := by
          have : 0 ≤ |h| * L * ‖y₁ - y₂‖ := by positivity
          linarith
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [graggMidpointSubstep_succ]
    have hpow : (1 + 2 * |h| * L) ^ k ≤ (1 + 2 * |h| * L) ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) h1
    calc ‖((graggMidpointSubstep f t h y₁ k).1 +
            (2 * h) • f (t + ((k + 1 : ℕ) : ℝ) * h) (graggMidpointSubstep f t h y₁ k).2) -
          ((graggMidpointSubstep f t h y₂ k).1 +
            (2 * h) • f (t + ((k + 1 : ℕ) : ℝ) * h) (graggMidpointSubstep f t h y₂ k).2)‖
        ≤ ‖(graggMidpointSubstep f t h y₁ k).1 - (graggMidpointSubstep f t h y₂ k).1‖ +
            |2 * h| * ‖f (t + ((k + 1 : ℕ) : ℝ) * h) (graggMidpointSubstep f t h y₁ k).2 -
              f (t + ((k + 1 : ℕ) : ℝ) * h) (graggMidpointSubstep f t h y₂ k).2‖ :=
          norm_add_smul_sub_le_local (2 * h) _ _ _ _
      _ ≤ (1 + 2 * |h| * L) ^ k * ‖y₁ - y₂‖ +
            (2 * |h|) * (L * ((1 + 2 * |h| * L) ^ (k + 1) * ‖y₁ - y₂‖)) := by
          rw [abs_mul, abs_two]
          gcongr
          · exact ih.1
          · exact (hf _ _ _).trans (mul_le_mul_of_nonneg_left ih.2 hL)
      _ ≤ (1 + 2 * |h| * L) ^ (k + 1) * ‖y₁ - y₂‖ +
            (2 * |h|) * (L * ((1 + 2 * |h| * L) ^ (k + 1) * ‖y₁ - y₂‖)) := by
          gcongr
      _ = (1 + 2 * |h| * L) ^ (k + 1 + 1) * ‖y₁ - y₂‖ := by
          rw [pow_succ]
          ring

/-- One-step Lipschitz stability of `graggMidpointStep` on a real seminormed space: if $f(s, \cdot)$
is uniformly $L$-Lipschitz with $0 \le L$, then one $(m + 1)$-substep smoothed step amplifies
state perturbations by at most $(1 + 2 |h| L)^{m + 2}$. -/
theorem norm_graggMidpointStep_sub_le {f : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L * ‖z₁ - z₂‖)
    (m : ℕ) (t h : ℝ) (y₁ y₂ : E) :
    ‖graggMidpointStep f m t h y₁ - graggMidpointStep f m t h y₂‖ ≤
      (1 + 2 * |h| * L) ^ (m + 2) * ‖y₁ - y₂‖ := by
  have hsub := norm_graggMidpointSubstep_sub_le hL hf t h y₁ y₂ m
  have h1 : 1 ≤ 1 + 2 * |h| * L := by
    have : 0 ≤ 2 * |h| * L := by positivity
    linarith
  have hpow : (1 + 2 * |h| * L) ^ m ≤ (1 + 2 * |h| * L) ^ (m + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) h1
  set p₁ := graggMidpointSubstep f t h y₁ m
  set p₂ := graggMidpointSubstep f t h y₂ m
  have hdecomp : graggMidpointStep f m t h y₁ - graggMidpointStep f m t h y₂ =
      (1 / 2 : ℝ) • ((p₁.2 - p₂.2) + (p₁.1 - p₂.1) +
        h • (f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2)) := by
    rw [graggMidpointStep_apply, graggMidpointStep_apply]
    module
  rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖(p₁.2 - p₂.2) + (p₁.1 - p₂.1) +
      h • (f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2)‖ ≤
      ‖p₁.2 - p₂.2‖ + ‖p₁.1 - p₂.1‖ +
        |h| * ‖f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2‖ := by
    calc ‖(p₁.2 - p₂.2) + (p₁.1 - p₂.1) +
            h • (f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2)‖
        ≤ ‖(p₁.2 - p₂.2) + (p₁.1 - p₂.1)‖ +
            ‖h • (f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2)‖ :=
          norm_add_le _ _
      _ ≤ (‖p₁.2 - p₂.2‖ + ‖p₁.1 - p₂.1‖) +
            |h| * ‖f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact norm_add_le _ _
  have hsum : ‖p₁.2 - p₂.2‖ + ‖p₁.1 - p₂.1‖ +
      |h| * ‖f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2‖ ≤
      (2 + |h| * L) * ((1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖) := by
    have hf_bd : ‖f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2‖ ≤
        L * ((1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖) :=
      (hf _ _ _).trans (mul_le_mul_of_nonneg_left hsub.2 hL)
    have h1_bd : ‖p₁.1 - p₂.1‖ ≤ (1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖ :=
      hsub.1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    have h2_bd : ‖p₁.2 - p₂.2‖ ≤ (1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖ := hsub.2
    have h3_bd : |h| * ‖f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 -
        f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2‖ ≤
        |h| * (L * ((1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖)) :=
      mul_le_mul_of_nonneg_left hf_bd (abs_nonneg h)
    linarith
  have hcoeff : (1 / 2 : ℝ) * (2 + |h| * L) ≤ 1 + 2 * |h| * L := by
    have : 0 ≤ |h| * L := by positivity
    linarith
  calc (1 / 2 : ℝ) * ‖(p₁.2 - p₂.2) + (p₁.1 - p₂.1) +
        h • (f (t + ((m + 1 : ℕ) : ℝ) * h) p₁.2 - f (t + ((m + 1 : ℕ) : ℝ) * h) p₂.2)‖
      ≤ (1 / 2 : ℝ) * ((2 + |h| * L) * ((1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖)) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum) (by positivity)
    _ = ((1 / 2 : ℝ) * (2 + |h| * L)) * ((1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖) := by ring
    _ ≤ (1 + 2 * |h| * L) * ((1 + 2 * |h| * L) ^ (m + 1) * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (1 + 2 * |h| * L) ^ (m + 2) * ‖y₁ - y₂‖ := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
        ring

/-- One-step Lipschitz stability of `graggMidpointFourStep` on a real seminormed space. -/
theorem norm_graggMidpointFourStep_sub_le {f : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L * ‖z₁ - z₂‖)
    (t h : ℝ) (y₁ y₂ : E) :
    ‖graggMidpointFourStep f t h y₁ - graggMidpointFourStep f t h y₂‖ ≤
      (1 + 2 * |h| * L) ^ 5 * ‖y₁ - y₂‖ :=
  norm_graggMidpointStep_sub_le hL hf 3 t h y₁ y₂

/-- Multi-step Lipschitz stability of `graggMidpointFourStepIter` on a real seminormed space: after
$n$ macro-steps of length $H$ (substep $h = H / 4$), perturbations grow by at most
$((1 + \frac{1}{2}|H| L)^5)^n$. -/
theorem norm_graggMidpointFourStepIter_sub_le {f : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L * ‖z₁ - z₂‖)
    (H : ℝ) (y₁ y₂ : E) (n : ℕ) :
    ‖graggMidpointFourStepIter f H y₁ n - graggMidpointFourStepIter f H y₂ n‖ ≤
      ((1 + |H| * L / 2) ^ 5) ^ n * ‖y₁ - y₂‖ := by
  have hstep : 1 + 2 * |H / 4| * L = 1 + |H| * L / 2 := by
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖graggMidpointFourStepIter f H y₁ (n + 1) - graggMidpointFourStepIter f H y₂ (n + 1)‖
        ≤ (1 + 2 * |H / 4| * L) ^ 5 *
            ‖graggMidpointFourStepIter f H y₁ n - graggMidpointFourStepIter f H y₂ n‖ :=
          norm_graggMidpointFourStep_sub_le hL hf _ _ _ _
      _ = (1 + |H| * L / 2) ^ 5 *
            ‖graggMidpointFourStepIter f H y₁ n - graggMidpointFourStepIter f H y₂ n‖ := by
          rw [hstep]
      _ ≤ (1 + |H| * L / 2) ^ 5 * (((1 + |H| * L / 2) ^ 5) ^ n * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((1 + |H| * L / 2) ^ 5) ^ (n + 1) * ‖y₁ - y₂‖ := by
          rw [← mul_assoc, ← pow_succ']

end GraggMidpointNormed

section GraggMidpointWitnesses

/-- Concrete scalar witness of quadratic exactness on $\mathbb{R}$: `graggMidpointFourStep`
integrates $y'(t) = 2 t$ from $y(0) = 0$ across $[0, 4]$ with substep $h = 1$ to the exact value
$4^2 = 16$. -/
theorem graggMidpointFourStep_quadratic_witness :
    graggMidpointFourStep (fun t _ ↦ (2 : ℝ) * t) 0 1 (0 : ℝ) = (4 : ℝ) ^ 2 := by
  rw [graggMidpointFourStep_stateIndependent]
  norm_num

/-- Concrete scalar evaluation on $y'(t) = 3 t^2$ across $[0, 4]$ with substep $h = 1$: the
four-panel composite trapezoidal reduction yields $66$ instead of the exact integral $4^3 = 64$. -/
theorem graggMidpointFourStep_cubic_eval :
    graggMidpointFourStep (fun t _ ↦ (3 : ℝ) * t ^ 2) 0 1 (0 : ℝ) = 66 := by
  rw [graggMidpointFourStep_stateIndependent]
  norm_num

/-- Separation witness showing that `graggMidpointFourStep` is second-order and not third-order
exact: on $y'(t) = 3 t^2$ with $y(0) = 0$ and substep $h = 1$, the output $66$ differs from the
exact cubic value $4^3 = 64$. -/
theorem graggMidpointFourStep_not_exact_cubic :
    graggMidpointFourStep (fun t _ ↦ (3 : ℝ) * t ^ 2) 0 1 (0 : ℝ) ≠ (4 : ℝ) ^ 3 := by
  rw [graggMidpointFourStep_cubic_eval]
  norm_num

end GraggMidpointWitnesses
