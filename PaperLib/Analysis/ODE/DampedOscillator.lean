module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.ODE.NormalMode
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Viscously Damped Normal Modes, Perturbed Lyapunov Decay, and Driven Resonance

This module develops the second-order linear evolution theory governing viscously damped,
unforced, and harmonically forced elastic oscillators on real vector, normed, and inner product
spaces, extending `TauCeti.normalModeMotion`.

`PaperLib.ODE.dampedModeMotion γ ω x y` unifies the underdamped (`γ² < ω²`), critically damped
(`γ² = ω²`), and overdamped (`ω² < γ²`) regimes of `u'' + 2 γ u' + ω² u = 0` into a single
propagator with uniform time derivative `dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x)`,
yielding global Cauchy uniqueness and Rayleigh-damped modal superposition on arbitrary real normed
spaces. On arbitrary real inner product spaces (without completeness or finite-dimensionality),
`PaperLib.ODE.elasticMechanicalEnergy M K u v` obeys the operator power--dissipation identity along
`M v' + D v + K u = f` and decays exponentially at explicit positive rate
`PaperLib.ODE.lyapunovDecayRate M D m₀ k₀ γ₀` when `M`, `K`, `D` are coercive (`m₀, k₀, γ₀ > 0`)
and `f = 0`. Finally, for harmonic forcing `u'' + 2 γ u' + ω² u = cos (Ω t) • F₀`, we construct
the steady-state response `PaperLib.ODE.steadyStateHarmonicMotion` when
`PaperLib.ODE.harmonicImpedanceDenom γ ω Ω ≠ 0`, prove the affine initial-value characterization,
and establish exact quarter-period norm growth and trajectory unboundedness of
`PaperLib.ODE.resonantHarmonicMotion` at exact undamped resonance (`γ = 0`, `Ω = ω ≠ 0`, `F₀ ≠ 0`).

## Main definitions

* `PaperLib.ODE.dampedModeMotion`: unified underdamped, critically damped, and overdamped
  normal-mode propagator.
* `PaperLib.ODE.elasticMechanicalEnergy`: operator mechanical energy
  `1 / 2 * (⟪M v, v⟫ + ⟪K u, u⟫)`.
* `PaperLib.ODE.lyapunovDecayRate`: explicit Haraux--Komornik exponential energy decay rate.
* `PaperLib.ODE.harmonicImpedanceDenom`, `PaperLib.ODE.steadyStateHarmonicMotion`,
  `PaperLib.ODE.steadyStateHarmonicVelocity`: steady-state harmonic frequency response.
* `PaperLib.ODE.resonantHarmonicMotion`, `PaperLib.ODE.resonantHarmonicVelocity`: undamped
  secular resonant trajectory and velocity.

## Main results

* `PaperLib.ODE.hasDerivAt_dampedModeMotion`, `PaperLib.ODE.hasDerivAt_dampedModeMotion_second`:
  uniform modal ODE calculus across all damping regimes.
* `PaperLib.ODE.eq_of_hasDerivAt_damped_second_order`, `PaperLib.ODE.eq_sum_dampedModeMotion`,
  `PaperLib.ODE.homogeneousDamped_ivp_iff`: global Cauchy uniqueness on `ℝ` and Rayleigh-damped
  normal-mode superposition.
* `PaperLib.ODE.hasDerivAt_elasticMechanicalEnergy`,
  `PaperLib.ODE.elasticMechanicalEnergy_antitone`,
  `PaperLib.ODE.elasticMechanicalEnergy_le_three_mul_exp`,
  `PaperLib.ODE.exists_pos_elasticMechanicalEnergy_le_three_mul_exp`: operator power--dissipation
  identity, accretive monotonicity, and uniform Haraux--Komornik exponential decay.
* `PaperLib.ODE.steadyStateHarmonic_ode`, `PaperLib.ODE.harmonicDriven_ivp_iff`: steady-state
  forced ODE solution and complete initial-value characterization under harmonic forcing.
* `PaperLib.ODE.resonantHarmonic_ode`, `PaperLib.ODE.norm_resonantHarmonicMotion_quarterPeriod`,
  `PaperLib.ODE.not_isBounded_range_resonantHarmonicMotion`: secular resonant ODE, quarter-period
  amplitude growth, and trajectory unboundedness.

## References

* P. Hartman, *Ordinary Differential Equations*, SIAM, 2002,
  DOI `10.1137/1.9780898719222`.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Amer. Math. Soc., 2012,
  DOI `10.1090/gsm/140`.
* V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Springer, 1988, DOI `10.1007/978-1-4612-1037-5`.
* L. Cesari, *Asymptotic Behavior and Stability Problems in Ordinary Differential Equations*,
  Springer, 1959, DOI `10.1007/978-3-662-40368-6`.
* D. W. Jordan and P. Smith, *Nonlinear Ordinary Differential Equations*, Oxford Univ. Press, 2007,
  DOI `10.1093/oso/9780199208241.001.0001`.
* M. Fabrizio and A. Morro, *Mathematical Problems in Linear Viscoelasticity*, SIAM, 1992,
  DOI `10.1137/1.9781611970807`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ODE

open TauCeti

/-! ### Unified damped normal-mode propagator and algebraic linearity -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **damped normal-mode motion** with damping rate `γ`, angular frequency parameter `ω`,
initial position `x`, and initial velocity `y`:
`exp (-γ * t) • normalModeMotion √(ω ^ 2 - γ ^ 2) x (y + γ • x) t` when `γ ^ 2 ≤ ω ^ 2`, and
`exp (-γ * t) • (cosh (μ * t) • x + (sinh (μ * t) / μ) • (y + γ • x))` with
`μ = √(γ ^ 2 - ω ^ 2) > 0` when `ω ^ 2 < γ ^ 2`. -/
noncomputable def dampedModeMotion (γ ω : ℝ) (x y : E) (t : ℝ) : E :=
  have := Classical.propDecidable (γ ^ 2 ≤ ω ^ 2)
  if γ ^ 2 ≤ ω ^ 2 then
    Real.exp (-γ * t) • normalModeMotion √(ω ^ 2 - γ ^ 2) x (y + γ • x) t
  else
    let μ := √(γ ^ 2 - ω ^ 2)
    Real.exp (-γ * t) • (Real.cosh (μ * t) • x + (Real.sinh (μ * t) / μ) • (y + γ • x))

/-- Definitional unfolding of `dampedModeMotion` into the underdamped/critically damped
(`γ ^ 2 ≤ ω ^ 2`) and overdamped (`ω ^ 2 < γ ^ 2`) branches. -/
theorem dampedModeMotion_def (γ ω : ℝ) (x y : E) (t : ℝ) :
    dampedModeMotion γ ω x y t =
      (have := Classical.propDecidable (γ ^ 2 ≤ ω ^ 2)
      if γ ^ 2 ≤ ω ^ 2 then
        Real.exp (-γ * t) • normalModeMotion √(ω ^ 2 - γ ^ 2) x (y + γ • x) t
      else
        let μ := √(γ ^ 2 - ω ^ 2)
        Real.exp (-γ * t) •
          (Real.cosh (μ * t) • x + (Real.sinh (μ * t) / μ) • (y + γ • x))) :=
  (rfl)

/-- In the underdamped and critically damped regime `γ ^ 2 ≤ ω ^ 2`, `dampedModeMotion` is an
exponentially modulated undamped normal mode of reduced frequency `√(ω ^ 2 - γ ^ 2)`. -/
theorem dampedModeMotion_of_sq_le {γ ω : ℝ} (h : γ ^ 2 ≤ ω ^ 2) (x y : E) (t : ℝ) :
    dampedModeMotion γ ω x y t =
      Real.exp (-γ * t) • normalModeMotion √(ω ^ 2 - γ ^ 2) x (y + γ • x) t := by
  simp [dampedModeMotion_def, h]

/-- In the overdamped regime `ω ^ 2 < γ ^ 2`, `dampedModeMotion` evaluates to the hyperbolic
propagator with positive rate `μ = √(γ ^ 2 - ω ^ 2)`. -/
theorem dampedModeMotion_of_lt_sq {γ ω : ℝ} (h : ω ^ 2 < γ ^ 2) (x y : E) (t : ℝ) :
    dampedModeMotion γ ω x y t =
      Real.exp (-γ * t) •
        (Real.cosh (√(γ ^ 2 - ω ^ 2) * t) • x +
          (Real.sinh (√(γ ^ 2 - ω ^ 2) * t) / √(γ ^ 2 - ω ^ 2)) • (y + γ • x)) := by
  simp [dampedModeMotion_def, not_le.mpr h]

/-- At critical damping `γ ^ 2 = ω ^ 2`, `dampedModeMotion` reduces to the secular-exponential
motion `exp (-γ * t) • (x + t • (y + γ • x))`. -/
theorem dampedModeMotion_critical {γ ω : ℝ} (h : γ ^ 2 = ω ^ 2) (x y : E) (t : ℝ) :
    dampedModeMotion γ ω x y t = Real.exp (-γ * t) • (x + t • (y + γ • x)) := by
  rw [dampedModeMotion_of_sq_le h.le, h, sub_self, Real.sqrt_zero, normalModeMotion_zero_left]

/-- With zero damping `γ = 0`, `dampedModeMotion` specializes to `normalModeMotion` for every
real frequency parameter `ω`. -/
@[simp, grind =]
theorem dampedModeMotion_zero_left (ω : ℝ) (x y : E) (t : ℝ) :
    dampedModeMotion 0 ω x y t = normalModeMotion ω x y t := by
  rw [dampedModeMotion_of_sq_le (by nlinarith [sq_nonneg ω] : (0 : ℝ) ^ 2 ≤ ω ^ 2)]
  simp only [neg_zero, zero_mul, Real.exp_zero, zero_pow (by positivity : 2 ≠ 0), sub_zero,
    Real.sqrt_sq_eq_abs, zero_smul, add_zero, one_smul]
  rcases abs_cases ω with ⟨habs, -⟩ | ⟨habs, -⟩ <;> simp [habs]

/-- At `t = 0`, `dampedModeMotion` evaluates to its prescribed initial position `x`. -/
@[simp, grind =]
theorem dampedModeMotion_apply_zero (γ ω : ℝ) (x y : E) :
    dampedModeMotion γ ω x y 0 = x := by
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h <;>
    simp [dampedModeMotion_of_sq_le, dampedModeMotion_of_lt_sq, h]

/-- `dampedModeMotion` is even in the frequency parameter `ω`. -/
@[simp, grind =]
theorem dampedModeMotion_neg_omega (γ ω : ℝ) (x y : E) (t : ℝ) :
    dampedModeMotion γ (-ω) x y t = dampedModeMotion γ ω x y t := by
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h
  · have h' : γ ^ 2 ≤ (-ω) ^ 2 := by simpa only [neg_sq] using h
    simp only [dampedModeMotion_of_sq_le h, dampedModeMotion_of_sq_le h', neg_sq]
  · have h' : (-ω) ^ 2 < γ ^ 2 := by simpa only [neg_sq] using h
    simp only [dampedModeMotion_of_lt_sq h, dampedModeMotion_of_lt_sq h', neg_sq]

/-- Starting from zero initial position and zero initial velocity, `dampedModeMotion` stays
identically zero at all times. -/
@[simp, grind =]
theorem dampedModeMotion_zero_state (γ ω : ℝ) (t : ℝ) :
    dampedModeMotion γ ω (0 : E) 0 t = 0 := by
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h <;>
    simp [dampedModeMotion_of_sq_le, dampedModeMotion_of_lt_sq, h, normalModeMotion_def]

/-- `dampedModeMotion` is additive in the initial state pair `(x, y)`. -/
theorem dampedModeMotion_add (γ ω : ℝ) (x y x' y' : E) (t : ℝ) :
    dampedModeMotion γ ω (x + x') (y + y') t =
      dampedModeMotion γ ω x y t + dampedModeMotion γ ω x' y' t := by
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h
  · rw [dampedModeMotion_of_sq_le h, dampedModeMotion_of_sq_le h, dampedModeMotion_of_sq_le h,
      show y + y' + γ • (x + x') = (y + γ • x) + (y' + γ • x') by module,
      normalModeMotion_add, smul_add]
  · rw [dampedModeMotion_of_lt_sq h, dampedModeMotion_of_lt_sq h, dampedModeMotion_of_lt_sq h]
    module

/-- `dampedModeMotion` commutes with scalar multiplication on the initial state pair `(x, y)`. -/
theorem dampedModeMotion_smul (γ ω c : ℝ) (x y : E) (t : ℝ) :
    dampedModeMotion γ ω (c • x) (c • y) t = c • dampedModeMotion γ ω x y t := by
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h
  · rw [dampedModeMotion_of_sq_le h, dampedModeMotion_of_sq_le h,
      show c • y + γ • c • x = c • (y + γ • x) by module, normalModeMotion_smul, smul_comm]
  · rw [dampedModeMotion_of_lt_sq h, dampedModeMotion_of_lt_sq h]
    module

/-- Any `ℝ`-linear map intertwines `dampedModeMotion`. -/
theorem map_dampedModeMotion {F G : Type*} [AddCommGroup F] [Module ℝ F] [FunLike G E F]
    [LinearMapClass G ℝ E F] (L : G) (γ ω : ℝ) (x y : E) (t : ℝ) :
    L (dampedModeMotion γ ω x y t) = dampedModeMotion γ ω (L x) (L y) t := by
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h <;>
    simp [dampedModeMotion_of_sq_le, dampedModeMotion_of_lt_sq, h, map_normalModeMotion]

end Module

/-! ### Modal ODE calculus, global Cauchy uniqueness, and Rayleigh superposition -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_cos_mul (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Ω * s)) (-Ω * Real.sin (Ω * t)) t :=
  (((hasDerivAt_id' t).const_mul Ω).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Ω * Real.cos (Ω * t)) t :=
  (((hasDerivAt_id' t).const_mul Ω).sin).congr_deriv (by ring)

/-- The time derivative of `dampedModeMotion γ ω x y` at `t` is the damped normal-mode motion
with initial state `(y, -(2 * γ) • y - (ω ^ 2) • x)` evaluated at `t`, uniformly across the
underdamped, critically damped, and overdamped regimes. -/
theorem hasDerivAt_dampedModeMotion (γ ω : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (dampedModeMotion γ ω x y)
      (dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x) t) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t :=
    (((hasDerivAt_id' t).const_mul (-γ)).exp).congr_deriv (by ring)
  rcases le_or_gt (γ ^ 2) (ω ^ 2) with h | h
  · set ν := √(ω ^ 2 - γ ^ 2)
    have hνsq : ν ^ 2 = ω ^ 2 - γ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr h)
    rw [funext (dampedModeMotion_of_sq_le h x y)]
    refine (hexp.smul (hasDerivAt_normalModeMotion ν x (y + γ • x) t)).congr_deriv ?_
    rw [dampedModeMotion_of_sq_le h y (-(2 * γ) • y - (ω ^ 2) • x) t]
    change Real.exp (-γ * t) • normalModeMotion ν (y + γ • x) (-(ν ^ 2) • x) t +
        (-γ * Real.exp (-γ * t)) • normalModeMotion ν x (y + γ • x) t =
      Real.exp (-γ * t) • normalModeMotion ν y (-(2 * γ) • y - (ω ^ 2) • x + γ • y) t
    rw [show (-γ * Real.exp (-γ * t)) • normalModeMotion ν x (y + γ • x) t =
        Real.exp (-γ * t) • ((-γ) • normalModeMotion ν x (y + γ • x) t) by
          rw [mul_comm (-γ), mul_smul],
      ← normalModeMotion_smul ν (-γ), ← smul_add, ← normalModeMotion_add]
    congr 1; congr 1
    · module
    · rw [hνsq]; module
  · set μ := √(γ ^ 2 - ω ^ 2)
    have hμ_ne : μ ≠ 0 := (Real.sqrt_pos_of_pos (sub_pos.mpr h)).ne'
    have hμsq : μ ^ 2 = γ ^ 2 - ω ^ 2 := Real.sq_sqrt (sub_pos.mpr h).le
    have hcosh : HasDerivAt (fun s ↦ Real.cosh (μ * s)) (μ * Real.sinh (μ * t)) t :=
      (((hasDerivAt_id' t).const_mul μ).cosh).congr_deriv (by ring)
    have hsinh : HasDerivAt (fun s ↦ Real.sinh (μ * s) / μ) (Real.cosh (μ * t)) t :=
      ((((hasDerivAt_id' t).const_mul μ).sinh).div_const μ).congr_deriv (by field_simp)
    rw [funext (dampedModeMotion_of_lt_sq h x y)]
    refine (hexp.smul ((hcosh.smul_const x).fun_add
      (hsinh.smul_const (y + γ • x)))).congr_deriv ?_
    rw [dampedModeMotion_of_lt_sq h y (-(2 * γ) • y - (ω ^ 2) • x) t]
    change Real.exp (-γ * t) • ((μ * Real.sinh (μ * t)) • x + Real.cosh (μ * t) • (y + γ • x)) +
        (-γ * Real.exp (-γ * t)) •
          (Real.cosh (μ * t) • x + (Real.sinh (μ * t) / μ) • (y + γ • x)) =
      Real.exp (-γ * t) •
        (Real.cosh (μ * t) • y +
          (Real.sinh (μ * t) / μ) • (-(2 * γ) • y - (ω ^ 2) • x + γ • y))
    rw [show μ * Real.sinh (μ * t) = (Real.sinh (μ * t) / μ) * μ ^ 2 by field_simp, hμsq]
    module

/-- At `t = 0`, the velocity of `dampedModeMotion γ ω x y` equals `y`. -/
theorem hasDerivAt_dampedModeMotion_zero (γ ω : ℝ) (x y : E) :
    HasDerivAt (dampedModeMotion γ ω x y) y 0 := by
  simpa using hasDerivAt_dampedModeMotion γ ω x y 0

/-- The velocity trajectory `v := dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x)` satisfies
the homogeneous damped oscillator equation `v'(t) = -(2 * γ) • v(t) - (ω ^ 2) • u(t)`. -/
theorem hasDerivAt_dampedModeMotion_second (γ ω : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x))
      (-(2 * γ) • dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x) t -
        (ω ^ 2) • dampedModeMotion γ ω x y t) t := by
  set z : E := -(2 * γ) • y - (ω ^ 2) • x
  refine (hasDerivAt_dampedModeMotion γ ω y z t).congr_deriv ?_
  rw [show -(2 * γ) • dampedModeMotion γ ω y z t - (ω ^ 2) • dampedModeMotion γ ω x y t =
      (-(2 * γ)) • dampedModeMotion γ ω y z t + (-(ω ^ 2)) • dampedModeMotion γ ω x y t by module,
    ← dampedModeMotion_smul γ ω (-(2 * γ)) y z t,
    ← dampedModeMotion_smul γ ω (-(ω ^ 2)) x y t, ← dampedModeMotion_add]
  congr 2 <;> (simp only [z]; module)

/-- Along joint eigenvectors `x`, `y` of `A` (with eigenvalue `-ω²`) and `D` (with eigenvalue
`2 γ`), the velocity of `dampedModeMotion γ ω x y` has derivative `A u(t) - D v(t)`. -/
theorem hasDerivAt_dampedModeMotion_of_apply_eq {D A : E →L[ℝ] E} {γ ω : ℝ} {x y : E}
    (hxA : A x = -(ω ^ 2) • x) (hxD : D x = (2 * γ) • x)
    (hyA : A y = -(ω ^ 2) • y) (hyD : D y = (2 * γ) • y) (t : ℝ) :
    HasDerivAt (dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x))
      (A (dampedModeMotion γ ω x y t) -
        D (dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x) t)) t := by
  refine (hasDerivAt_dampedModeMotion_second γ ω x y t).congr_deriv ?_
  have hAu : A (dampedModeMotion γ ω x y t) = -(ω ^ 2) • dampedModeMotion γ ω x y t := by
    rw [map_dampedModeMotion, hxA, hyA, dampedModeMotion_smul]
  have hzD : D (-(2 * γ) • y - (ω ^ 2) • x) = (2 * γ) • (-(2 * γ) • y - (ω ^ 2) • x) := by
    simp only [map_sub, map_smul, hxD, hyD]; module
  rw [hAu, map_dampedModeMotion, hyD, hzD, dampedModeMotion_smul]; module

/-- **Global Cauchy uniqueness for `u'' + D u' = A u`.** Two solutions `(u, u')` and `(w, w')` of
`u' = v`, `v' = A u - D v` with bounded linear operators `D, A : E →L[ℝ] E` that agree in position
and velocity at a single time `t₀` agree in both position and velocity at all times. -/
theorem eq_of_hasDerivAt_damped_second_order {D A : E →L[ℝ] E} {u u' w w' : ℝ → E}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (A (u t) - D (u' t)) t)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (A (w t) - D (w' t)) t)
    {t₀ : ℝ} (h₀ : u t₀ = w t₀) (h₀' : u' t₀ = w' t₀) :
    u = w ∧ u' = w' := by
  let V : E × E →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E E).prod
    (A.comp (ContinuousLinearMap.fst ℝ E E) - D.comp (ContinuousLinearMap.snd ℝ E E))
  have h := ODE_solution_unique_univ (v := fun _ ↦ V) (s := fun _ ↦ Set.univ)
    (f := fun t ↦ (u t, u' t)) (g := fun t ↦ (w t, w' t)) (t₀ := t₀)
    (fun _ ↦ V.lipschitzWith.lipschitzOnWith)
    (fun t ↦ ⟨(hu t).prodMk (hu' t), trivial⟩)
    (fun t ↦ ⟨(hw t).prodMk (hw' t), trivial⟩) (Prod.ext h₀ h₀')
  exact ⟨funext fun t ↦ congrArg Prod.fst (congrFun h t),
    funext fun t ↦ congrArg Prod.snd (congrFun h t)⟩

/-- **Rayleigh-damped modal superposition.** If the initial position and velocity of a solution
`(u, u')` of `u'' + D u' = A u` decompose as finite sums `∑ i, x i` and `∑ i, y i` of joint
eigenvectors of `A` (with eigenvalues `-(ω i) ^ 2`) and `D` (with eigenvalues `2 * γ i`), then
`u` is the finite superposition of the corresponding `dampedModeMotion` trajectories. -/
theorem eq_sum_dampedModeMotion {ι : Type*} [Fintype ι] {D A : E →L[ℝ] E} {γ ω : ι → ℝ}
    {x y : ι → E} (hxA : ∀ i, A (x i) = -(ω i ^ 2) • x i)
    (hxD : ∀ i, D (x i) = (2 * γ i) • x i)
    (hyA : ∀ i, A (y i) = -(ω i ^ 2) • y i)
    (hyD : ∀ i, D (y i) = (2 * γ i) • y i)
    {u u' : ℝ → E} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (A (u t) - D (u' t)) t)
    (h₀ : u 0 = ∑ i, x i) (h₀' : u' 0 = ∑ i, y i) :
    u = fun t ↦ ∑ i, dampedModeMotion (γ i) (ω i) (x i) (y i) t := by
  refine (eq_of_hasDerivAt_damped_second_order hu hu'
    (w := fun t ↦ ∑ i, dampedModeMotion (γ i) (ω i) (x i) (y i) t)
    (w' := fun t ↦ ∑ i, dampedModeMotion (γ i) (ω i) (y i)
      (-(2 * γ i) • y i - (ω i ^ 2) • x i) t)
    (fun t ↦ HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_dampedModeMotion _ _ _ _ t)
    (fun t ↦ ?_) (t₀ := 0) (by simpa using h₀) (by simpa using h₀')).1
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_dampedModeMotion_of_apply_eq (hxA i) (hxD i) (hyA i) (hyD i) t

/-- Scalar-coefficient uniqueness for the homogeneous damped oscillator
`u' = v`, `v' = -(2 * γ) • v - (ω ^ 2) • u` with initial data `u 0 = x` and `u' 0 = y`. -/
theorem homogeneousDamped_ivp_iff (γ ω : ℝ) (x y : E) {u u' : ℝ → E} :
    ((∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' (-(2 * γ) • u' t - (ω ^ 2) • u t) t) ∧
      u 0 = x ∧ u' 0 = y) ↔
    (∀ t, u t = dampedModeMotion γ ω x y t) ∧
      (∀ t, u' t = dampedModeMotion γ ω y (-(2 * γ) • y - (ω ^ 2) • x) t) := by
  constructor
  · rintro ⟨hu, hu', hx, hy⟩
    let D : E →L[ℝ] E := (2 * γ) • ContinuousLinearMap.id ℝ E
    let A : E →L[ℝ] E := -(ω ^ 2) • ContinuousLinearMap.id ℝ E
    have hAD (p q : E) : -(2 * γ) • q - (ω ^ 2) • p = A p - D q := by
      simp only [A, D, smul_apply, ContinuousLinearMap.id_apply]; module
    have heq := eq_of_hasDerivAt_damped_second_order (D := D) (A := A) hu
      (fun t ↦ hAD (u t) (u' t) ▸ hu' t)
      (hasDerivAt_dampedModeMotion γ ω x y)
      (fun t ↦ hAD _ _ ▸ hasDerivAt_dampedModeMotion_second γ ω x y t)
      (t₀ := 0) (by simpa using hx) (by simpa using hy)
    exact ⟨congrFun heq.1, congrFun heq.2⟩
  · rintro ⟨hu, hu'⟩
    rw [funext hu, funext hu']
    exact ⟨hasDerivAt_dampedModeMotion γ ω x y, hasDerivAt_dampedModeMotion_second γ ω x y,
      dampedModeMotion_apply_zero γ ω x y, dampedModeMotion_apply_zero γ ω y _⟩

end Normed

/-! ### Operator mechanical energy and Haraux--Komornik exponential decay -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **operator mechanical energy** `(1 / 2) * (⟪M v, v⟫_ℝ + ⟪K u, u⟫_ℝ)` associated with
bounded linear mass operator `M` and stiffness operator `K` at displacement `u` and velocity `v`. -/
noncomputable def elasticMechanicalEnergy (M K : F →L[ℝ] F) (u v : F) : ℝ :=
  1 / 2 * (⟪M v, v⟫_ℝ + ⟪K u, u⟫_ℝ)

/-- Definitional unfolding of `elasticMechanicalEnergy M K u v` as
`(1 / 2) * (⟪M v, v⟫_ℝ + ⟪K u, u⟫_ℝ)`. -/
theorem elasticMechanicalEnergy_def (M K : F →L[ℝ] F) (u v : F) :
    elasticMechanicalEnergy M K u v = 1 / 2 * (⟪M v, v⟫_ℝ + ⟪K u, u⟫_ℝ) :=
  (rfl)

/-- At zero displacement and zero velocity, `elasticMechanicalEnergy` vanishes. -/
@[simp, grind =]
theorem elasticMechanicalEnergy_zero (M K : F →L[ℝ] F) :
    elasticMechanicalEnergy M K 0 0 = 0 := by
  simp [elasticMechanicalEnergy_def]

/-- Negating the displacement leaves `elasticMechanicalEnergy` unchanged. -/
@[simp]
theorem elasticMechanicalEnergy_neg_left (M K : F →L[ℝ] F) (u v : F) :
    elasticMechanicalEnergy M K (-u) v = elasticMechanicalEnergy M K u v := by
  simp [elasticMechanicalEnergy_def]

/-- Negating the velocity leaves `elasticMechanicalEnergy` unchanged. -/
@[simp]
theorem elasticMechanicalEnergy_neg_right (M K : F →L[ℝ] F) (u v : F) :
    elasticMechanicalEnergy M K u (-v) = elasticMechanicalEnergy M K u v := by
  simp [elasticMechanicalEnergy_def]

/-- Homogeneous quadratic scaling of `elasticMechanicalEnergy` under simultaneous scalar
multiplication of position and velocity. -/
theorem elasticMechanicalEnergy_smul (M K : F →L[ℝ] F) (c : ℝ) (u v : F) :
    elasticMechanicalEnergy M K (c • u) (c • v) = c ^ 2 * elasticMechanicalEnergy M K u v := by
  simp only [elasticMechanicalEnergy_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- When `M` and `K` have nonnegative quadratic forms, `elasticMechanicalEnergy M K u v` is
nonnegative for every state `(u, v)`. -/
theorem elasticMechanicalEnergy_nonneg {M K : F →L[ℝ] F}
    (hM : ∀ w, 0 ≤ ⟪M w, w⟫_ℝ) (hK : ∀ w, 0 ≤ ⟪K w, w⟫_ℝ) (u v : F) :
    0 ≤ elasticMechanicalEnergy M K u v := by
  rw [elasticMechanicalEnergy_def]; linarith [hM v, hK u]

private lemma hasDerivAt_quadForm {T : F →L[ℝ] F} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {w : ℝ → F} {w' : F} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ ⟪T (w s), w s⟫_ℝ) (2 * ⟪T (w t), w'⟫_ℝ) t := by
  refine ((T.hasFDerivAt.comp_hasDerivAt t hw).inner ℝ hw).congr_deriv ?_
  change ⟪T (w t), w'⟫_ℝ + ⟪T w', w t⟫_ℝ = 2 * ⟪T (w t), w'⟫_ℝ
  linarith [show ⟪T w', w t⟫_ℝ = ⟪T (w t), w'⟫_ℝ by rw [hT w' (w t), real_inner_comm]]

/-- **Operator power--dissipation identity.** Along a trajectory `u' = v`, `v' = a` solving
`M (a t) + D (v t) + K (u t) = f t` with symmetric bounded operators `M` and `K`, the time
derivative of `elasticMechanicalEnergy M K (u s) (v s)` at `t` equals
`⟪f t, v t⟫_ℝ - ⟪D (v t), v t⟫_ℝ`. -/
theorem hasDerivAt_elasticMechanicalEnergy {M D K : F →L[ℝ] F}
    (hM : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) (hK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    {u v v' f : ℝ → F} {t : ℝ} (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (v' t) t)
    (hode : M (v' t) + D (v t) + K (u t) = f t) :
    HasDerivAt (fun s ↦ elasticMechanicalEnergy M K (u s) (v s))
      (⟪f t, v t⟫_ℝ - ⟪D (v t), v t⟫_ℝ) t := by
  rw [funext fun s ↦ elasticMechanicalEnergy_def M K (u s) (v s)]
  refine (((hasDerivAt_quadForm hM hv).fun_add
    (hasDerivAt_quadForm hK hu)).const_mul (1 / 2)).congr_deriv ?_
  have hMsymm : ⟪M (v t), v' t⟫_ℝ = ⟪M (v' t), v t⟫_ℝ := by rw [hM (v t) (v' t), real_inner_comm]
  have hMK : M (v' t) + K (u t) = f t - D (v t) := by
    calc M (v' t) + K (u t) = M (v' t) + D (v t) + K (u t) - D (v t) := by abel
      _ = f t - D (v t) := by rw [hode]
  linarith [show ⟪M (v' t), v t⟫_ℝ + ⟪K (u t), v t⟫_ℝ = ⟪f t, v t⟫_ℝ - ⟪D (v t), v t⟫_ℝ by
    rw [← inner_add_left, hMK, inner_sub_left]]

/-- **Energy monotonicity under accretive damping.** For any homogeneous solution of
`M v' + D v + K u = 0` with symmetric `M`, `K` and accretive `D` (`∀ w, 0 ≤ ⟪D w, w⟫_ℝ`), the
mechanical energy `t ↦ elasticMechanicalEnergy M K (u t) (v t)` is antitone on `ℝ`. -/
theorem elasticMechanicalEnergy_antitone {M D K : F →L[ℝ] F}
    (hM : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) (hK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    (hD : ∀ w, 0 ≤ ⟪D w, w⟫_ℝ) {u v v' : ℝ → F}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hode : ∀ t, M (v' t) + D (v t) + K (u t) = 0) :
    Antitone (fun t ↦ elasticMechanicalEnergy M K (u t) (v t)) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ elasticMechanicalEnergy M K (u s) (v s))
      (-⟪D (v t), v t⟫_ℝ) t := fun t ↦ by
    simpa using hasDerivAt_elasticMechanicalEnergy hM hK (f := fun _ ↦ 0) (hu t) (hv t) (hode t)
  refine antitone_of_deriv_nonpos (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_
  rw [(hd t).deriv]; linarith [hD (v t)]

/-- The explicit **Haraux--Komornik exponential energy decay rate** associated with mass operator
`M`, damping operator `D`, and coercivity constants `m₀`, `k₀`, `γ₀`:
`(2 / 3) * min (γ₀ / M₁) (min (1 / (2 * C₀)) (γ₀ / (2 * M₁ + ‖D‖ ^ 2 / k₀)))` with
`M₁ = max ‖M‖ m₀` and `C₀ = M₁ * max m₀⁻¹ k₀⁻¹`. -/
noncomputable def lyapunovDecayRate (M D : F →L[ℝ] F) (m₀ k₀ γ₀ : ℝ) : ℝ :=
  let M₁ := max ‖M‖ m₀
  let C₀ := M₁ * max m₀⁻¹ k₀⁻¹
  let ε := min (1 / (2 * C₀)) (γ₀ / (2 * M₁ + ‖D‖ ^ 2 / k₀))
  2 / 3 * min (γ₀ / M₁) ε

/-- Definitional unfolding of the Haraux--Komornik exponential decay rate `lyapunovDecayRate`. -/
theorem lyapunovDecayRate_def (M D : F →L[ℝ] F) (m₀ k₀ γ₀ : ℝ) :
    lyapunovDecayRate M D m₀ k₀ γ₀ =
      (let M₁ := max ‖M‖ m₀
      let C₀ := M₁ * max m₀⁻¹ k₀⁻¹
      let ε := min (1 / (2 * C₀)) (γ₀ / (2 * M₁ + ‖D‖ ^ 2 / k₀))
      2 / 3 * min (γ₀ / M₁) ε) :=
  (rfl)

/-- Whenever `m₀`, `k₀`, and `γ₀` are strictly positive, `lyapunovDecayRate M D m₀ k₀ γ₀ > 0`
(even when `F` is trivial and `‖M‖ = ‖D‖ = 0`). -/
theorem lyapunovDecayRate_pos (M D : F →L[ℝ] F) {m₀ k₀ γ₀ : ℝ}
    (hm₀ : 0 < m₀) (hk₀ : 0 < k₀) (hγ₀ : 0 < γ₀) :
    0 < lyapunovDecayRate M D m₀ k₀ γ₀ := by
  rw [lyapunovDecayRate_def]; dsimp only
  have hM₁ : 0 < max ‖M‖ m₀ := lt_of_lt_of_le hm₀ (le_max_right _ _)
  have _hC₀ : 0 < max ‖M‖ m₀ * max m₀⁻¹ k₀⁻¹ :=
    mul_pos hM₁ (lt_of_lt_of_le (inv_pos.mpr hm₀) (le_max_left _ _))
  have _hdenom : 0 < 2 * max ‖M‖ m₀ + ‖D‖ ^ 2 / k₀ := by positivity
  positivity

/-- **Uniform Haraux--Komornik exponential mechanical energy decay.** On any real inner product
space `F` (without completeness or finite-dimensionality assumptions), if `M` and `K` are
symmetric bounded linear operators and `M`, `K`, `D` are uniformly coercive with positive
constants `m₀`, `k₀`, `γ₀ > 0`, then every homogeneous solution of `M v' + D v + K u = 0`
satisfies `ℰ(t) ≤ 3 * exp (-α * (t - t₀)) * ℰ(t₀)` for all `t₀ ≤ t`, with explicit rate
`α = lyapunovDecayRate M D m₀ k₀ γ₀`. -/
theorem elasticMechanicalEnergy_le_three_mul_exp {M D K : F →L[ℝ] F}
    (hM_symm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) (hK_symm : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    {m₀ k₀ γ₀ : ℝ} (hm₀ : 0 < m₀) (hk₀ : 0 < k₀) (hγ₀ : 0 < γ₀)
    (hM_coerc : ∀ w, m₀ * ‖w‖ ^ 2 ≤ ⟪M w, w⟫_ℝ) (hK_coerc : ∀ w, k₀ * ‖w‖ ^ 2 ≤ ⟪K w, w⟫_ℝ)
    (hD_coerc : ∀ w, γ₀ * ‖w‖ ^ 2 ≤ ⟪D w, w⟫_ℝ) {u v v' : ℝ → F}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hode : ∀ t, M (v' t) + D (v t) + K (u t) = 0) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    elasticMechanicalEnergy M K (u t) (v t) ≤
      3 * Real.exp (-lyapunovDecayRate M D m₀ k₀ γ₀ * (t - t₀)) *
        elasticMechanicalEnergy M K (u t₀) (v t₀) := by
  set M₁ : ℝ := max ‖M‖ m₀
  set C₀ : ℝ := M₁ * max m₀⁻¹ k₀⁻¹
  set ε : ℝ := min (1 / (2 * C₀)) (γ₀ / (2 * M₁ + ‖D‖ ^ 2 / k₀))
  set β : ℝ := min (γ₀ / M₁) ε
  set α : ℝ := 2 / 3 * β
  rw [lyapunovDecayRate_def]
  change elasticMechanicalEnergy M K (u t) (v t) ≤
    3 * Real.exp (-α * (t - t₀)) * elasticMechanicalEnergy M K (u t₀) (v t₀)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hm₀ (le_max_right _ _)
  have hM_le : ‖M‖ ≤ M₁ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := mul_pos hM₁_pos (lt_of_lt_of_le (inv_pos.mpr hm₀) (le_max_left _ _))
  have hdenom_pos : 0 < 2 * M₁ + ‖D‖ ^ 2 / k₀ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hβ_pos : 0 < β := by positivity
  have hM_nonneg (w : F) : 0 ≤ ⟪M w, w⟫_ℝ := le_trans (by positivity) (hM_coerc w)
  have hK_nonneg (w : F) : 0 ≤ ⟪K w, w⟫_ℝ := le_trans (by positivity) (hK_coerc w)
  have hMv_norm (q p : F) : |⟪M q, p⟫_ℝ| ≤ M₁ * (‖q‖ * ‖p‖) := by
    calc |⟪M q, p⟫_ℝ| ≤ ‖M q‖ * ‖p‖ := abs_real_inner_le_norm (M q) p
      _ ≤ (‖M‖ * ‖q‖) * ‖p‖ := mul_le_mul_of_nonneg_right (M.le_opNorm q) (norm_nonneg p)
      _ ≤ (M₁ * ‖q‖) * ‖p‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM_le (norm_nonneg q)) (norm_nonneg p)
      _ = M₁ * (‖q‖ * ‖p‖) := by ring
  have hcross (p q : F) : |⟪M q, p⟫_ℝ| ≤ C₀ * elasticMechanicalEnergy M K p q := by
    have hq_sq : ‖q‖ ^ 2 ≤ m₀⁻¹ * ⟪M q, q⟫_ℝ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hm₀, mul_comm]; exact hM_coerc q
    have hp_sq : ‖p‖ ^ 2 ≤ k₀⁻¹ * ⟪K p, p⟫_ℝ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hk₀, mul_comm]; exact hK_coerc p
    have hsum_le : m₀⁻¹ * ⟪M q, q⟫_ℝ + k₀⁻¹ * ⟪K p, p⟫_ℝ ≤
        max m₀⁻¹ k₀⁻¹ * (⟪M q, q⟫_ℝ + ⟪K p, p⟫_ℝ) := by
      linarith [mul_le_mul_of_nonneg_right (le_max_left m₀⁻¹ k₀⁻¹) (hM_nonneg q),
        mul_le_mul_of_nonneg_right (le_max_right m₀⁻¹ k₀⁻¹) (hK_nonneg p)]
    have hqp : M₁ * (‖q‖ * ‖p‖) ≤ M₁ / 2 * (‖q‖ ^ 2 + ‖p‖ ^ 2) := by
      nlinarith [sq_nonneg (‖q‖ - ‖p‖)]
    rw [elasticMechanicalEnergy_def]
    exact (hMv_norm q p).trans (hqp.trans (by
      simpa only [C₀] using (mul_le_mul_of_nonneg_left
        ((add_le_add hq_sq hp_sq).trans hsum_le) (by positivity : 0 ≤ M₁ / 2)).trans_eq (by ring)))
  set L : ℝ → ℝ := fun s ↦ elasticMechanicalEnergy M K (u s) (v s) + ε * ⟪M (v s), u s⟫_ℝ
  have hεC₀ : ε * C₀ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hC₀_pos.le).trans_eq (by field_simp)
  have hL_bounds (s : ℝ) :
      1 / 2 * elasticMechanicalEnergy M K (u s) (v s) ≤ L s ∧
        L s ≤ 3 / 2 * elasticMechanicalEnergy M K (u s) (v s) := by
    have hE_nn := elasticMechanicalEnergy_nonneg hM_nonneg hK_nonneg (u s) (v s)
    have habs : |ε * ⟪M (v s), u s⟫_ℝ| ≤ 1 / 2 * elasticMechanicalEnergy M K (u s) (v s) := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul_of_nonneg_left (hcross (u s) (v s)) hε_pos.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hεC₀ hE_nn)
    obtain ⟨hl, hr⟩ := abs_le.mp habs
    exact ⟨by simp only [L]; linarith, by simp only [L]; linarith⟩
  let L' : ℝ → ℝ := fun s ↦
    -⟪D (v s), v s⟫_ℝ + ε * (-⟪D (v s), u s⟫_ℝ - ⟪K (u s), u s⟫_ℝ + ⟪M (v s), v s⟫_ℝ)
  have hL_deriv (s : ℝ) : HasDerivAt L (L' s) s := by
    have hE' : HasDerivAt (fun r ↦ elasticMechanicalEnergy M K (u r) (v r))
        (-⟪D (v s), v s⟫_ℝ) s := by
      simpa using hasDerivAt_elasticMechanicalEnergy hM_symm hK_symm (f := fun _ ↦ 0)
        (hu s) (hv s) (hode s)
    have hMv'_eq : M (v' s) = -D (v s) - K (u s) := by
      calc M (v' s) = M (v' s) + D (v s) + K (u s) - D (v s) - K (u s) := by abel
        _ = -D (v s) - K (u s) := by simp [hode s]
    have hMv : HasDerivAt (fun r ↦ M (v r)) (M (v' s)) s :=
      M.hasFDerivAt.comp_hasDerivAt s (hv s)
    refine (hE'.fun_add ((hMv.inner ℝ (hu s)).const_mul ε)).congr_deriv ?_
    simp only [L', hMv'_eq, inner_sub_left, inner_neg_left]; ring
  have hL'_le (s : ℝ) : L' s ≤ -α * L s := by
    have hDu : -⟪D (v s), u s⟫_ℝ ≤
        ‖D‖ ^ 2 / (2 * k₀) * ‖v s‖ ^ 2 + 1 / 2 * ⟪K (u s), u s⟫_ℝ := by
      have h1 : -⟪D (v s), u s⟫_ℝ ≤ ‖D‖ * ‖v s‖ * ‖u s‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (D.le_opNorm (v s)) (norm_nonneg (u s))))
      have hsq : 0 ≤ (‖D‖ * ‖v s‖ - k₀ * ‖u s‖) ^ 2 / (2 * k₀) := by positivity
      have hid : (‖D‖ * ‖v s‖ - k₀ * ‖u s‖) ^ 2 / (2 * k₀) =
          ‖D‖ ^ 2 / (2 * k₀) * ‖v s‖ ^ 2 + k₀ / 2 * ‖u s‖ ^ 2 - ‖D‖ * ‖v s‖ * ‖u s‖ := by
        field_simp; ring
      linarith [hK_coerc (u s)]
    have hMv_upper : ⟪M (v s), v s⟫_ℝ ≤ M₁ * ‖v s‖ ^ 2 :=
      (le_abs_self _).trans ((hMv_norm (v s) (v s)).trans_eq (by ring))
    have hε_coeff : ε * (M₁ + ‖D‖ ^ 2 / (2 * k₀)) ≤ γ₀ / 2 := by
      have hmul : ε * (2 * M₁ + ‖D‖ ^ 2 / k₀) ≤ γ₀ :=
        (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
      linarith [show ε * (M₁ + ‖D‖ ^ 2 / (2 * k₀)) = 1 / 2 * (ε * (2 * M₁ + ‖D‖ ^ 2 / k₀)) by ring]
    have hstep1 : L' s ≤ -(γ₀ / 2) * ‖v s‖ ^ 2 - ε / 2 * ⟪K (u s), u s⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left
        (show -⟪D (v s), u s⟫_ℝ - ⟪K (u s), u s⟫_ℝ + ⟪M (v s), v s⟫_ℝ ≤
          (M₁ + ‖D‖ ^ 2 / (2 * k₀)) * ‖v s‖ ^ 2 - 1 / 2 * ⟪K (u s), u s⟫_ℝ by linarith) hε_pos.le
      have hcoeff_v := mul_nonpos_of_nonpos_of_nonneg
        (by linarith : ε * (M₁ + ‖D‖ ^ 2 / (2 * k₀)) - γ₀ / 2 ≤ 0) (sq_nonneg ‖v s‖)
      simp only [L']; linarith [hD_coerc (v s)]
    have hv_lower : -(γ₀ / 2) * ‖v s‖ ^ 2 ≤ -(γ₀ / (2 * M₁)) * ⟪M (v s), v s⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hM₁_pos).mpr (by linarith : ⟪M (v s), v s⟫_ℝ ≤ ‖v s‖ ^ 2 * M₁))
        (by positivity : 0 ≤ γ₀ / 2)
      linarith [show γ₀ / 2 * (⟪M (v s), v s⟫_ℝ / M₁) = γ₀ / (2 * M₁) * ⟪M (v s), v s⟫_ℝ by ring]
    have hstep2 : L' s ≤ -β * elasticMechanicalEnergy M K (u s) (v s) := by
      have hm_term := mul_le_mul_of_nonneg_right
        (by linarith [min_le_left (γ₀ / M₁) ε, show γ₀ / M₁ / 2 = γ₀ / (2 * M₁) by ring] :
          β / 2 ≤ γ₀ / (2 * M₁)) (hM_nonneg (v s))
      have hk_term := mul_le_mul_of_nonneg_right
        (by linarith [min_le_right (γ₀ / M₁) ε] : β / 2 ≤ ε / 2) (hK_nonneg (u s))
      rw [elasticMechanicalEnergy_def]; linarith
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [(hL_bounds s).2] : 2 / 3 * L s ≤ elasticMechanicalEnergy M K (u s) (v s))
      hβ_pos.le
    simp only [α]; linarith
  set g : ℝ → ℝ := fun s ↦ Real.exp (α * (s - t₀)) * L s
  have hg_deriv (s : ℝ) :
      HasDerivAt g (Real.exp (α * (s - t₀)) * (α * L s + L' s)) s := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * (r - t₀))) (α * Real.exp (α * (s - t₀))) s :=
      ((((hasDerivAt_id' s).sub_const t₀).const_mul α).exp).congr_deriv (by ring)
    exact (hexp.fun_mul (hL_deriv s)).congr_deriv (by ring)
  have hg_anti : Antitone g :=
    antitone_of_deriv_nonpos (fun s ↦ (hg_deriv s).differentiableAt) fun s ↦ by
      rw [(hg_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hL'_le s])
  have hexp_mul : Real.exp (-α * (t - t₀)) * Real.exp (α * (t - t₀)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hlt_bound : L t ≤ Real.exp (-α * (t - t₀)) * L t₀ := by
    simpa only [g, ← mul_assoc, hexp_mul, one_mul] using mul_le_mul_of_nonneg_left
      ((hg_anti ht).trans_eq (by simp [g])) (Real.exp_pos (-α * (t - t₀))).le
  have hscale := mul_le_mul_of_nonneg_left (hL_bounds t₀).2 (Real.exp_pos (-α * (t - t₀))).le
  linarith [(hL_bounds t).1]

/-- Existential uniform exponential energy decay corollary: there exists a single positive rate
`α > 0` depending only on `(M, D, m₀, k₀, γ₀)` that governs every homogeneous trajectory of
`M v' + D v + K u = 0`. -/
theorem exists_pos_elasticMechanicalEnergy_le_three_mul_exp {M D K : F →L[ℝ] F}
    (hM_symm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) (hK_symm : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    {m₀ k₀ γ₀ : ℝ} (hm₀ : 0 < m₀) (hk₀ : 0 < k₀) (hγ₀ : 0 < γ₀)
    (hM_coerc : ∀ w, m₀ * ‖w‖ ^ 2 ≤ ⟪M w, w⟫_ℝ) (hK_coerc : ∀ w, k₀ * ‖w‖ ^ 2 ≤ ⟪K w, w⟫_ℝ)
    (hD_coerc : ∀ w, γ₀ * ‖w‖ ^ 2 ≤ ⟪D w, w⟫_ℝ) :
    ∃ α > 0, ∀ (u v v' : ℝ → F), (∀ t, HasDerivAt u (v t) t) → (∀ t, HasDerivAt v (v' t) t) →
      (∀ t, M (v' t) + D (v t) + K (u t) = 0) → ∀ ⦃t₀ t : ℝ⦄, t₀ ≤ t →
        elasticMechanicalEnergy M K (u t) (v t) ≤
          3 * Real.exp (-α * (t - t₀)) * elasticMechanicalEnergy M K (u t₀) (v t₀) :=
  ⟨lyapunovDecayRate M D m₀ k₀ γ₀, lyapunovDecayRate_pos M D hm₀ hk₀ hγ₀,
    fun _ _ _ hu hv hode _ _ ht ↦
      elasticMechanicalEnergy_le_three_mul_exp hM_symm hK_symm hm₀ hk₀ hγ₀
        hM_coerc hK_coerc hD_coerc hu hv hode ht⟩

/-- **Active coercive decay witness.** On any nontrivial real inner product space `F`, the
critically damped isotropic oscillator (`M = K = id`, `D = 2 • id`) admits a homogeneous
trajectory with strictly positive initial mechanical energy decaying exponentially at rate
`lyapunovDecayRate M D 1 1 2 > 0`. -/
private theorem exists_coercive_damped_pos_energy_decay [Nontrivial F] :
    let M : F →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let K : F →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let D : F →L[ℝ] F := (2 : ℝ) • ContinuousLinearMap.id ℝ F
    ∃ u v v' : ℝ → F, (∀ t, HasDerivAt u (v t) t) ∧ (∀ t, HasDerivAt v (v' t) t) ∧
      (∀ t, M (v' t) + D (v t) + K (u t) = 0) ∧ 0 < elasticMechanicalEnergy M K (u 0) (v 0) ∧
      ∀ t ≥ 0, elasticMechanicalEnergy M K (u t) (v t) ≤
        3 * Real.exp (-lyapunovDecayRate M D 1 1 2 * t) *
          elasticMechanicalEnergy M K (u 0) (v 0) := by
  intro M K D
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  let u : ℝ → F := dampedModeMotion 1 1 x 0
  let v : ℝ → F := dampedModeMotion 1 1 0 (-(2 * (1 : ℝ)) • (0 : F) - ((1 : ℝ) ^ 2) • x)
  let v' : ℝ → F := fun t ↦ -(2 * (1 : ℝ)) • v t - ((1 : ℝ) ^ 2) • u t
  have hode : ∀ t, M (v' t) + D (v t) + K (u t) = 0 := fun t ↦ by
    simp only [M, K, D, v', ContinuousLinearMap.id_apply, smul_apply]; module
  refine ⟨u, v, v', hasDerivAt_dampedModeMotion 1 1 x 0,
    hasDerivAt_dampedModeMotion_second 1 1 x 0, hode, ?_, fun t ht ↦ ?_⟩
  · simp only [elasticMechanicalEnergy_def, u, v, dampedModeMotion_apply_zero, M, K,
      ContinuousLinearMap.id_apply, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]
    have _hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  · simpa only [sub_zero] using elasticMechanicalEnergy_le_three_mul_exp (M := M) (D := D) (K := K)
      (fun p q ↦ by simp [M]) (fun p q ↦ by simp [K]) zero_lt_one zero_lt_one two_pos
      (fun w ↦ by simp [M]) (fun w ↦ by simp [K]) (fun w ↦ by simp [D, real_inner_smul_left])
      (hasDerivAt_dampedModeMotion 1 1 x 0) (hasDerivAt_dampedModeMotion_second 1 1 x 0)
      hode (t₀ := 0) ht

/-- **Sharpness of positive damping coercivity (`γ₀ > 0`).** On any nontrivial real inner product
space `F`, with coercive mass and stiffness (`M = K = id`, `m₀ = k₀ = 1 > 0`) and accretive
zero damping `D = 0`, there exists a homogeneous trajectory with strictly positive constant
mechanical energy that admits no exponential decay bound `ℰ(t) ≤ 3 * exp (-α * t) * ℰ(0)` for
`α > 0`. -/
private theorem exists_undamped_constant_pos_elasticMechanicalEnergy [Nontrivial F] :
    let M : F →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let K : F →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let D : F →L[ℝ] F := 0
    ∃ u v v' : ℝ → F, (∀ t, HasDerivAt u (v t) t) ∧ (∀ t, HasDerivAt v (v' t) t) ∧
      (∀ t, M (v' t) + D (v t) + K (u t) = 0) ∧ 0 < elasticMechanicalEnergy M K (u 0) (v 0) ∧
      (∀ t, elasticMechanicalEnergy M K (u t) (v t) = elasticMechanicalEnergy M K (u 0) (v 0)) ∧
      ¬ ∃ α > 0, ∀ t ≥ 0, elasticMechanicalEnergy M K (u t) (v t) ≤
        3 * Real.exp (-α * t) * elasticMechanicalEnergy M K (u 0) (v 0) := by
  intro M K D
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  let u : ℝ → F := normalModeMotion 1 x 0
  let v : ℝ → F := normalModeMotion 1 0 (-((1 : ℝ) ^ 2) • x)
  let v' : ℝ → F := fun t ↦ -u t
  have hu : ∀ t, HasDerivAt u (v t) t := hasDerivAt_normalModeMotion 1 x 0
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
    have hA : (-ContinuousLinearMap.id ℝ F) x = -((1 : ℝ) ^ 2) • x := by simp
    have hA0 : (-ContinuousLinearMap.id ℝ F) (0 : F) = -((1 : ℝ) ^ 2) • (0 : F) := by simp
    simpa [v, v', u] using hasDerivAt_normalModeMotion_of_apply_eq hA hA0 t
  have hode : ∀ t, M (v' t) + D (v t) + K (u t) = 0 := fun t ↦ by simp [M, K, D, v']
  have hE_pos : 0 < elasticMechanicalEnergy M K (u 0) (v 0) := by
    simp only [elasticMechanicalEnergy_def, u, v, normalModeMotion_apply_zero, M, K,
      ContinuousLinearMap.id_apply, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]
    have _hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hE_const : ∀ t,
      elasticMechanicalEnergy M K (u t) (v t) = elasticMechanicalEnergy M K (u 0) (v 0) := by
    have hanti1 := elasticMechanicalEnergy_antitone (M := M) (D := D) (K := K)
      (fun p q ↦ by simp [M]) (fun p q ↦ by simp [K]) (fun _ ↦ by simp [D]) hu hv hode
    have hderiv0 (t : ℝ) :
        HasDerivAt (fun s ↦ -elasticMechanicalEnergy M K (u s) (v s)) 0 t := by
      simpa [D] using (hasDerivAt_elasticMechanicalEnergy (M := M) (D := D) (K := K)
        (fun p q ↦ by simp [M]) (fun p q ↦ by simp [K])
        (f := fun _ ↦ 0) (hu t) (hv t) (hode t)).fun_neg
    have hanti2 : Antitone (fun s ↦ -elasticMechanicalEnergy M K (u s) (v s)) :=
      antitone_of_deriv_nonpos (fun t ↦ (hderiv0 t).differentiableAt)
        fun t ↦ by rw [(hderiv0 t).deriv]
    intro t
    rcases le_total 0 t with ht | ht <;> linarith [hanti1 ht, hanti2 ht]
  refine ⟨u, v, v', hu, hv, hode, hE_pos, hE_const, ?_⟩
  rintro ⟨α, hα, hbound⟩
  have hspec := hbound (3 / α) (by positivity)
  rw [hE_const (3 / α), show -α * (3 / α) = -3 by field_simp, Real.exp_neg] at hspec
  have hexp3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hinv : (Real.exp 3)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by positivity) hexp3
  nlinarith

end InnerProductSpace

/-! ### Harmonic forcing response and undamped secular resonance -/

/-- The **harmonic impedance denominator** `(ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * Ω ^ 2` of the
driven oscillator `u'' + 2 γ u' + ω² u = cos (Ω t) • F₀`. -/
def harmonicImpedanceDenom (γ ω Ω : ℝ) : ℝ :=
  (ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * Ω ^ 2

/-- Definitional unfolding of `harmonicImpedanceDenom γ ω Ω` as
`(ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * Ω ^ 2`. -/
theorem harmonicImpedanceDenom_def (γ ω Ω : ℝ) :
    harmonicImpedanceDenom γ ω Ω = (ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * Ω ^ 2 :=
  (rfl)

/-- `harmonicImpedanceDenom γ ω Ω` vanishes if and only if `|Ω| = |ω|` and either `γ = 0` or
`Ω = 0`. -/
theorem harmonicImpedanceDenom_eq_zero_iff {γ ω Ω : ℝ} :
    harmonicImpedanceDenom γ ω Ω = 0 ↔ |Ω| = |ω| ∧ (γ = 0 ∨ Ω = 0) := by
  rw [harmonicImpedanceDenom_def]
  have hsq_abs : Ω ^ 2 = ω ^ 2 ↔ |Ω| = |ω| := by
    rw [← sq_abs Ω, ← sq_abs ω, sq_eq_sq₀ (abs_nonneg Ω) (abs_nonneg ω)]
  constructor
  · intro h
    have h1 : (ω ^ 2 - Ω ^ 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * γ * Ω)]
    have h2 : (γ * Ω) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (ω ^ 2 - Ω ^ 2)]
    have hsq : Ω ^ 2 = ω ^ 2 := by linarith [sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))]
    exact ⟨hsq_abs.mp hsq, mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))⟩
  · rintro ⟨habs, hγ | hΩ⟩
    · simp [hsq_abs.mpr habs, hγ]
    · have hsq := hsq_abs.mpr habs
      rw [hΩ] at hsq; simp [hΩ, ← hsq]

/-- Whenever `|Ω| ≠ |ω|`, the impedance denominator `harmonicImpedanceDenom γ ω Ω` is nonzero. -/
theorem harmonicImpedanceDenom_ne_zero_of_abs_ne {γ ω Ω : ℝ} (h : |Ω| ≠ |ω|) :
    harmonicImpedanceDenom γ ω Ω ≠ 0 :=
  fun h0 ↦ h (harmonicImpedanceDenom_eq_zero_iff.mp h0).1

/-- Whenever both damping `γ ≠ 0` and driving frequency `Ω ≠ 0` are nonzero, the impedance
denominator `harmonicImpedanceDenom γ ω Ω` is strictly positive for every `ω`. -/
theorem harmonicImpedanceDenom_pos_of_damped {γ Ω : ℝ} (hγ : γ ≠ 0) (hΩ : Ω ≠ 0) (ω : ℝ) :
    0 < harmonicImpedanceDenom γ ω Ω := by
  rw [harmonicImpedanceDenom_def]
  have hterm : 0 < 4 * γ ^ 2 * Ω ^ 2 := by positivity
  linarith [sq_nonneg (ω ^ 2 - Ω ^ 2)]

section DrivenModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **steady-state harmonic response**
`(((ω² - Ω²) cos (Ω t) + 2 γ Ω sin (Ω t)) / harmonicImpedanceDenom γ ω Ω) • F₀` of the driven
oscillator `u'' + 2 γ u' + ω² u = cos (Ω t) • F₀`. -/
noncomputable def steadyStateHarmonicMotion (γ ω Ω : ℝ) (F₀ : E) (t : ℝ) : E :=
  (((ω ^ 2 - Ω ^ 2) * Real.cos (Ω * t) + 2 * γ * Ω * Real.sin (Ω * t)) /
    harmonicImpedanceDenom γ ω Ω) • F₀

/-- Definitional unfolding of `steadyStateHarmonicMotion`. -/
theorem steadyStateHarmonicMotion_def (γ ω Ω : ℝ) (F₀ : E) (t : ℝ) :
    steadyStateHarmonicMotion γ ω Ω F₀ t =
      (((ω ^ 2 - Ω ^ 2) * Real.cos (Ω * t) + 2 * γ * Ω * Real.sin (Ω * t)) /
        harmonicImpedanceDenom γ ω Ω) • F₀ :=
  (rfl)

/-- The **steady-state harmonic velocity**
`(((-Ω (ω² - Ω²) sin (Ω t) + 2 γ Ω² cos (Ω t)) / harmonicImpedanceDenom γ ω Ω)) • F₀`. -/
noncomputable def steadyStateHarmonicVelocity (γ ω Ω : ℝ) (F₀ : E) (t : ℝ) : E :=
  ((-Ω * (ω ^ 2 - Ω ^ 2) * Real.sin (Ω * t) + 2 * γ * Ω ^ 2 * Real.cos (Ω * t)) /
    harmonicImpedanceDenom γ ω Ω) • F₀

/-- Definitional unfolding of `steadyStateHarmonicVelocity`. -/
theorem steadyStateHarmonicVelocity_def (γ ω Ω : ℝ) (F₀ : E) (t : ℝ) :
    steadyStateHarmonicVelocity γ ω Ω F₀ t =
      ((-Ω * (ω ^ 2 - Ω ^ 2) * Real.sin (Ω * t) + 2 * γ * Ω ^ 2 * Real.cos (Ω * t)) /
        harmonicImpedanceDenom γ ω Ω) • F₀ :=
  (rfl)

/-- Evaluation of `steadyStateHarmonicMotion γ ω Ω F₀` at `t = 0`. -/
@[simp, grind =]
theorem steadyStateHarmonicMotion_apply_zero (γ ω Ω : ℝ) (F₀ : E) :
    steadyStateHarmonicMotion γ ω Ω F₀ 0 =
      ((ω ^ 2 - Ω ^ 2) / harmonicImpedanceDenom γ ω Ω) • F₀ := by
  simp [steadyStateHarmonicMotion_def]

/-- Evaluation of `steadyStateHarmonicVelocity γ ω Ω F₀` at `t = 0`. -/
@[simp, grind =]
theorem steadyStateHarmonicVelocity_apply_zero (γ ω Ω : ℝ) (F₀ : E) :
    steadyStateHarmonicVelocity γ ω Ω F₀ 0 =
      (2 * γ * Ω ^ 2 / harmonicImpedanceDenom γ ω Ω) • F₀ := by
  simp [steadyStateHarmonicVelocity_def]

/-- The **resonant secular harmonic motion** `(t * sin (ω t) / (2 * ω)) • F₀` solving the
undamped resonantly driven oscillator `u'' + ω² u = cos (ω t) • F₀` from rest (`ω ≠ 0`). -/
noncomputable def resonantHarmonicMotion (ω : ℝ) (F₀ : E) (t : ℝ) : E :=
  (t * Real.sin (ω * t) / (2 * ω)) • F₀

/-- Definitional unfolding of `resonantHarmonicMotion`. -/
theorem resonantHarmonicMotion_def (ω : ℝ) (F₀ : E) (t : ℝ) :
    resonantHarmonicMotion ω F₀ t = (t * Real.sin (ω * t) / (2 * ω)) • F₀ :=
  (rfl)

/-- The **resonant secular harmonic velocity**
`((sin (ω t) + ω * t * cos (ω t)) / (2 * ω)) • F₀`. -/
noncomputable def resonantHarmonicVelocity (ω : ℝ) (F₀ : E) (t : ℝ) : E :=
  ((Real.sin (ω * t) + ω * t * Real.cos (ω * t)) / (2 * ω)) • F₀

/-- Definitional unfolding of `resonantHarmonicVelocity`. -/
theorem resonantHarmonicVelocity_def (ω : ℝ) (F₀ : E) (t : ℝ) :
    resonantHarmonicVelocity ω F₀ t =
      ((Real.sin (ω * t) + ω * t * Real.cos (ω * t)) / (2 * ω)) • F₀ :=
  (rfl)

/-- At `t = 0`, `resonantHarmonicMotion ω F₀` vanishes. -/
@[simp, grind =]
theorem resonantHarmonicMotion_apply_zero (ω : ℝ) (F₀ : E) :
    resonantHarmonicMotion ω F₀ 0 = 0 := by
  simp [resonantHarmonicMotion_def]

/-- At `t = 0`, `resonantHarmonicVelocity ω F₀` vanishes. -/
@[simp, grind =]
theorem resonantHarmonicVelocity_apply_zero (ω : ℝ) (F₀ : E) :
    resonantHarmonicVelocity ω F₀ 0 = 0 := by
  simp [resonantHarmonicVelocity_def]

end DrivenModule

section DrivenNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time derivative of `steadyStateHarmonicMotion γ ω Ω F₀` is
`steadyStateHarmonicVelocity γ ω Ω F₀`. -/
theorem hasDerivAt_steadyStateHarmonicMotion (γ ω Ω : ℝ) (F₀ : E) (t : ℝ) :
    HasDerivAt (steadyStateHarmonicMotion γ ω Ω F₀)
      (steadyStateHarmonicVelocity γ ω Ω F₀ t) t := by
  have hnum := ((hasDerivAt_cos_mul Ω t).const_mul (ω ^ 2 - Ω ^ 2)).fun_add
    ((hasDerivAt_sin_mul Ω t).const_mul (2 * γ * Ω))
  rw [funext (steadyStateHarmonicMotion_def γ ω Ω F₀), steadyStateHarmonicVelocity_def]
  exact ((hnum.div_const (harmonicImpedanceDenom γ ω Ω)).smul_const F₀).congr_deriv
    (by congr 1; ring)

/-- When `harmonicImpedanceDenom γ ω Ω ≠ 0`, `steadyStateHarmonicMotion` and
`steadyStateHarmonicVelocity` solve `u' = v`, `v' + 2 γ v + ω² u = cos (Ω t) • F₀` on `ℝ`. -/
theorem steadyStateHarmonic_ode {γ ω Ω : ℝ} (hΔ : harmonicImpedanceDenom γ ω Ω ≠ 0)
    (F₀ : E) (t : ℝ) :
    HasDerivAt (steadyStateHarmonicMotion γ ω Ω F₀)
        (steadyStateHarmonicVelocity γ ω Ω F₀ t) t ∧
      HasDerivAt (steadyStateHarmonicVelocity γ ω Ω F₀)
        (Real.cos (Ω * t) • F₀ - (2 * γ) • steadyStateHarmonicVelocity γ ω Ω F₀ t -
          (ω ^ 2) • steadyStateHarmonicMotion γ ω Ω F₀ t) t := by
  refine ⟨hasDerivAt_steadyStateHarmonicMotion γ ω Ω F₀ t, ?_⟩
  have hnum := ((hasDerivAt_sin_mul Ω t).const_mul (-Ω * (ω ^ 2 - Ω ^ 2))).fun_add
    ((hasDerivAt_cos_mul Ω t).const_mul (2 * γ * Ω ^ 2))
  rw [steadyStateHarmonicVelocity_def γ ω Ω F₀ t, steadyStateHarmonicMotion_def γ ω Ω F₀ t,
    funext (steadyStateHarmonicVelocity_def γ ω Ω F₀)]
  refine ((hnum.div_const (harmonicImpedanceDenom γ ω Ω)).smul_const F₀).congr_deriv ?_
  have hscalar :
      (-Ω * (ω ^ 2 - Ω ^ 2) * (Ω * Real.cos (Ω * t)) +
          2 * γ * Ω ^ 2 * (-Ω * Real.sin (Ω * t))) / harmonicImpedanceDenom γ ω Ω =
      Real.cos (Ω * t) -
        2 * γ * ((-Ω * (ω ^ 2 - Ω ^ 2) * Real.sin (Ω * t) +
          2 * γ * Ω ^ 2 * Real.cos (Ω * t)) / harmonicImpedanceDenom γ ω Ω) -
        ω ^ 2 * (((ω ^ 2 - Ω ^ 2) * Real.cos (Ω * t) +
          2 * γ * Ω * Real.sin (Ω * t)) / harmonicImpedanceDenom γ ω Ω) := by
    have hΔ_eq := harmonicImpedanceDenom_def γ ω Ω
    field_simp; rw [hΔ_eq]; ring
  rw [← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, ← sub_smul, ← sub_smul, hscalar]

/-- **Complete initial-value characterization under non-resonant or damped harmonic forcing.**
When `harmonicImpedanceDenom γ ω Ω ≠ 0`, a pair of trajectories `(u, u')` solves
`u'(t) = v(t)`, `v'(t) + 2 γ v(t) + ω² u(t) = cos (Ω t) • F₀` on `ℝ` with `u(0) = x`, `u'(0) = y`
if and only if `(u, u')` equals the steady-state harmonic response plus the homogeneous
`dampedModeMotion` carrying the initial state excess `(x - u_ss(0), y - v_ss(0))`. -/
theorem harmonicDriven_ivp_iff {γ ω Ω : ℝ} (hΔ : harmonicImpedanceDenom γ ω Ω ≠ 0)
    (F₀ x y : E) {u u' : ℝ → E} :
    ((∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' (Real.cos (Ω * t) • F₀ - (2 * γ) • u' t - (ω ^ 2) • u t) t) ∧
      u 0 = x ∧ u' 0 = y) ↔
    (∀ t, u t = steadyStateHarmonicMotion γ ω Ω F₀ t +
        dampedModeMotion γ ω (x - steadyStateHarmonicMotion γ ω Ω F₀ 0)
          (y - steadyStateHarmonicVelocity γ ω Ω F₀ 0) t) ∧
      (∀ t, u' t = steadyStateHarmonicVelocity γ ω Ω F₀ t +
        dampedModeMotion γ ω (y - steadyStateHarmonicVelocity γ ω Ω F₀ 0)
          (-(2 * γ) • (y - steadyStateHarmonicVelocity γ ω Ω F₀ 0) -
            (ω ^ 2) • (x - steadyStateHarmonicMotion γ ω Ω F₀ 0)) t) := by
  set u_ss := steadyStateHarmonicMotion γ ω Ω F₀
  set v_ss := steadyStateHarmonicVelocity γ ω Ω F₀
  set x₀ := x - u_ss 0
  set y₀ := y - v_ss 0
  constructor
  · rintro ⟨hu, hu', hx, hy⟩
    have hdiff : ((∀ t, HasDerivAt (fun s ↦ u s - u_ss s) (u' t - v_ss t) t) ∧
        (∀ t, HasDerivAt (fun s ↦ u' s - v_ss s)
          (-(2 * γ) • (u' t - v_ss t) - (ω ^ 2) • (u t - u_ss t)) t) ∧
        u 0 - u_ss 0 = x₀ ∧ u' 0 - v_ss 0 = y₀) :=
      ⟨fun t ↦ (hu t).sub (steadyStateHarmonic_ode hΔ F₀ t).1,
        fun t ↦ ((hu' t).sub (steadyStateHarmonic_ode hΔ F₀ t).2).congr_deriv (by module),
        by simp [x₀, hx], by simp [y₀, hy]⟩
    obtain ⟨hd, hd'⟩ := (homogeneousDamped_ivp_iff γ ω x₀ y₀).mp hdiff
    exact ⟨fun t ↦ eq_add_of_sub_eq' (hd t), fun t ↦ eq_add_of_sub_eq' (hd' t)⟩
  · rintro ⟨hu_eq, hu'_eq⟩
    rw [funext hu_eq, funext hu'_eq]
    exact ⟨fun t ↦ (steadyStateHarmonic_ode hΔ F₀ t).1.fun_add
        (hasDerivAt_dampedModeMotion γ ω x₀ y₀ t),
      fun t ↦ ((steadyStateHarmonic_ode hΔ F₀ t).2.fun_add
        (hasDerivAt_dampedModeMotion_second γ ω x₀ y₀ t)).congr_deriv (by module),
      by simp [x₀], by simp [y₀]⟩

/-- The time derivative of `resonantHarmonicMotion ω F₀` is `resonantHarmonicVelocity ω F₀`. -/
theorem hasDerivAt_resonantHarmonicMotion (ω : ℝ) (F₀ : E) (t : ℝ) :
    HasDerivAt (resonantHarmonicMotion ω F₀) (resonantHarmonicVelocity ω F₀ t) t := by
  have htsin : HasDerivAt (fun s ↦ s * Real.sin (ω * s))
      (Real.sin (ω * t) + ω * t * Real.cos (ω * t)) t :=
    ((hasDerivAt_id' t).fun_mul (hasDerivAt_sin_mul ω t)).congr_deriv (by ring)
  rw [funext (resonantHarmonicMotion_def ω F₀), resonantHarmonicVelocity_def]
  exact (htsin.div_const (2 * ω)).smul_const F₀

/-- For `ω ≠ 0`, `resonantHarmonicMotion ω F₀` and `resonantHarmonicVelocity ω F₀` solve the
undamped resonantly driven oscillator `u' = v`, `v' + ω² u = cos (ω t) • F₀` on `ℝ` from rest. -/
theorem resonantHarmonic_ode {ω : ℝ} (hω : ω ≠ 0) (F₀ : E) (t : ℝ) :
    HasDerivAt (resonantHarmonicMotion ω F₀) (resonantHarmonicVelocity ω F₀ t) t ∧
      HasDerivAt (resonantHarmonicVelocity ω F₀)
        (Real.cos (ω * t) • F₀ - (ω ^ 2) • resonantHarmonicMotion ω F₀ t) t := by
  refine ⟨hasDerivAt_resonantHarmonicMotion ω F₀ t, ?_⟩
  have htcos : HasDerivAt (fun s ↦ ω * s * Real.cos (ω * s))
      (ω * Real.cos (ω * t) - ω ^ 2 * t * Real.sin (ω * t)) t :=
    (((hasDerivAt_id' t).const_mul ω).fun_mul (hasDerivAt_cos_mul ω t)).congr_deriv (by ring)
  rw [resonantHarmonicMotion_def ω F₀ t, funext (resonantHarmonicVelocity_def ω F₀)]
  refine ((((hasDerivAt_sin_mul ω t).fun_add htcos).div_const (2 * ω)).smul_const F₀).congr_deriv
    ?_
  rw [← smul_assoc, smul_eq_mul, ← sub_smul]
  congr 1; field_simp; ring

/-- **Quarter-period secular amplitude growth.** For `ω ≠ 0` and every `k : ℕ`, at the
quarter-period instants `t_k = (2 * k + 1) * π / (2 * |ω|)`, the resonant trajectory norm grows
affinely in `k`: `‖resonantHarmonicMotion ω F₀ t_k‖ = (2 * k + 1) * π / (4 * ω ^ 2) * ‖F₀‖`. -/
theorem norm_resonantHarmonicMotion_quarterPeriod {ω : ℝ} (hω : ω ≠ 0) (F₀ : E) (k : ℕ) :
    ‖resonantHarmonicMotion ω F₀ ((2 * k + 1) * Real.pi / (2 * |ω|))‖ =
      (2 * k + 1) * Real.pi / (4 * ω ^ 2) * ‖F₀‖ := by
  set tk : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (2 * |ω|)
  have _habs_pos : 0 < |ω| := abs_pos.mpr hω
  have htk_nonneg : 0 ≤ tk := by simp only [tk]; positivity
  have hsin_abs : |Real.sin (ω * tk)| = 1 := by
    have hpos_arg : |ω| * tk = Real.pi / 2 + (k : ℝ) * Real.pi := by
      simp only [tk]; field_simp; ring
    rcases abs_choice ω with hchoice | hchoice
    · rw [← hchoice, hpos_arg, Real.sin_add_nat_mul_pi]; simp
    · rw [show ω * tk = -(|ω| * tk) by rw [hchoice]; ring, Real.sin_neg, abs_neg, hpos_arg,
        Real.sin_add_nat_mul_pi]; simp
  rw [resonantHarmonicMotion_def, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_nonneg htk_nonneg, hsin_abs, mul_one, abs_of_pos (two_pos : (0 : ℝ) < 2), ← sq_abs ω]
  congr 1; simp only [tk]; field_simp; ring

/-- **Unboundedness of undamped resonant trajectories.** Whenever `ω ≠ 0` and the forcing
amplitude `F₀ ≠ 0`, the trajectory image `Set.range (resonantHarmonicMotion ω F₀)` is unbounded
in `E`. -/
theorem not_isBounded_range_resonantHarmonicMotion {ω : ℝ} (hω : ω ≠ 0) {F₀ : E}
    (hF₀ : F₀ ≠ 0) :
    ¬ Bornology.IsBounded (Set.range (resonantHarmonicMotion ω F₀)) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  set c : ℝ := Real.pi / (4 * ω ^ 2) * ‖F₀‖
  have _hF₀_pos : 0 < ‖F₀‖ := norm_pos_iff.mpr hF₀
  have hc_pos : 0 < c := by simp only [c]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (2 * c))
  have hle := hC _ ⟨(2 * k + 1) * Real.pi / (2 * |ω|), rfl⟩
  rw [norm_resonantHarmonicMotion_quarterPeriod hω F₀ k,
    show (2 * (k : ℝ) + 1) * Real.pi / (4 * ω ^ 2) * ‖F₀‖ = (2 * (k : ℝ) + 1) * c by
      simp only [c]; ring] at hle
  have hgt : C < (k : ℝ) * (2 * c) := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mp hk
  nlinarith

end DrivenNormed

end PaperLib.ODE
