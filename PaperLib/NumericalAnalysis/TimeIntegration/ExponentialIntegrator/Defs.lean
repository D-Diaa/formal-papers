module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Entire $\varphi$-Operators, Mild Solutions, and Explicit Exponential Runge–Kutta Schemes

Core definitions and algebraic/evaluative APIs for Duhamel mild solutions, bounded Bochner
$\varphi_k(h A)$ operators of a $C_0$-semigroup, Exponential Euler, and two-stage explicit
Exponential Runge–Kutta schemes with canonical Hochbruck–Ostermann stiff order-2 operator weights
over `TauCeti.Semigroups.StronglyContinuousSemigroup`.

## Main declarations

- `TauCeti.Semigroups.StronglyContinuousSemigroup.IsMildSolution`: Duhamel mild solutions of
  $u'(t) = A u(t) + g(t, u(t))$ on $[0, T]$.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.intervalIntegrable_phiIntegrand`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.phiOperator`: bounded Bochner $\varphi_k(h A)$
  operators and their $[0, 1]$ integrand integrability, recursion, and zero-step evaluations.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.expEulerStep`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.expEulerIter`: Exponential Euler step map and
  discrete trajectory.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.expRK2Stage`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.expRK2Step`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.expRK2Iter`: two-stage explicit Exponential
  Runge–Kutta internal stage, step map, and discrete trajectory.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.hochbruckOstermannA21`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.hochbruckOstermannB1`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.hochbruckOstermannB2`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.hochbruckOstermannB1_add_B2`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.smul_hochbruckOstermannB2`: canonical
  Hochbruck–Ostermann stiff order-2 operator coefficients and weight identities.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal Topology

namespace TauCeti.Semigroups

private theorem integral_pow_div_factorial (k : ℕ) :
    ∫ θ in (0 : ℝ)..1, θ ^ k / (k.factorial : ℝ) = (((k + 1).factorial : ℝ))⁻¹ := by
  rw [intervalIntegral.integral_div, integral_pow]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, one_pow, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]; field_simp

section NormedSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- Duhamel mild solution of $u'(t) = A u(t) + g(t, u(t))$ on $[0, T]$ ($T \ge 0$) with initial
state $u_0 \in X$: $u$ is continuous on $[0, T]$ and for every $t \in [0, T]$ the Duhamel integrand
is interval-integrable with $u(t) = S(t) u_0 + \int_0^t S(t - s) g(s, u(s)) \, ds$. -/
def IsMildSolution (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (u₀ : X) (T : ℝ)
    (u : ℝ → X) : Prop :=
  0 ≤ T ∧ ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
    IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s (u s))) volume 0 t ∧
      u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s (u s))

/-- Definitional equality unfolding `IsMildSolution`. -/
theorem isMildSolution_def (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (u₀ : X) (T : ℝ)
    (u : ℝ → X) : S.IsMildSolution g u₀ T u = (0 ≤ T ∧ ContinuousOn u (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s (u s))) volume 0 t ∧
        u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s (u s))) := rfl

/-- Characterization of `IsMildSolution` via non-negativity of $T$, continuity on $[0, T]$, and
Duhamel's variation-of-constants equation. -/
@[simp, grind =]
theorem isMildSolution_iff {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {u₀ : X} {T : ℝ}
    {u : ℝ → X} : S.IsMildSolution g u₀ T u ↔ 0 ≤ T ∧ ContinuousOn u (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s (u s))) volume 0 t ∧
        u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s (u s)) := Iff.rfl

/-- Any mild solution on $[0, T]$ has non-negative time horizon $0 \le T$. -/
theorem IsMildSolution.nonneg_time {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {u₀ : X}
    {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g u₀ T u) : 0 ≤ T := hu.1

/-- Any mild solution on $[0, T]$ is continuous on $[0, T]$. -/
theorem IsMildSolution.continuousOn {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {u₀ : X}
    {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g u₀ T u) : ContinuousOn u (Set.Icc 0 T) := hu.2.1

/-- Interval integrability of the Duhamel integrand on $[0, t]$ for any $t \in [0, T]$. -/
theorem IsMildSolution.intervalIntegrable {S : StronglyContinuousSemigroup X} {g : ℝ → X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s (u s))) volume 0 t := (hu.2.2 t ht).1

/-- Duhamel variation-of-constants identity $u(t) = S(t) u_0 + \int_0^t S(t - s) g(s, u(s))\,ds$
for any $t \in [0, T]$. -/
theorem IsMildSolution.duhamel_eq {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {u₀ : X}
    {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s (u s)) :=
  (hu.2.2 t ht).2

/-- A mild solution with initial state $u_0$ satisfies $u(0) = u_0$. -/
theorem IsMildSolution.apply_zero {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {u₀ : X}
    {T : ℝ} {u : ℝ → X} (hu : S.IsMildSolution g u₀ T u) : u 0 = u₀ := by
  simpa using hu.duhamel_eq ⟨le_rfl, hu.nonneg_time⟩

section ExpRK2Defs
variable (S : StronglyContinuousSemigroup X) (c₂ : ℝ) (a₂₁ b₁ b₂ : X →L[ℝ] X) (g : ℝ → X → X)

/-- Internal stage $U_2(t, u) = S(c_2 h) u + h a_{21} g(t, u)$ of a two-stage explicit Exponential
Runge–Kutta scheme. -/
noncomputable def expRK2Stage (t h : ℝ) (u : X) : X := S.realOperator (c₂ * h) u + h • a₂₁ (g t u)

/-- Definitional unfolding of `expRK2Stage`. -/
theorem expRK2Stage_def (t h : ℝ) (u : X) :
    S.expRK2Stage c₂ a₂₁ g t h u = S.realOperator (c₂ * h) u + h • a₂₁ (g t u) := rfl

/-- At zero step size $h = 0$, the internal stage `expRK2Stage` equals the input state $u$. -/
@[simp, grind =]
theorem expRK2Stage_zero_step (t : ℝ) (u : X) :
    S.expRK2Stage c₂ a₂₁ g t 0 u = u := by simp [expRK2Stage_def]

/-- Two-stage explicit Exponential Runge–Kutta step map
$\Phi^{\mathrm{ERK},2}_{t, h}(u) = S(h) u + h b_1 g(t, u) + h b_2 g(t + c_2 h, U_2(t, u))$. -/
noncomputable def expRK2Step (t h : ℝ) (u : X) : X :=
  S.realOperator h u + h • b₁ (g t u) + h • b₂ (g (t + c₂ * h) (S.expRK2Stage c₂ a₂₁ g t h u))

/-- Definitional unfolding of `expRK2Step`. -/
theorem expRK2Step_def (t h : ℝ) (u : X) :
    S.expRK2Step c₂ a₂₁ b₁ b₂ g t h u = S.realOperator h u + h • b₁ (g t u) +
      h • b₂ (g (t + c₂ * h) (S.expRK2Stage c₂ a₂₁ g t h u)) := rfl

/-- At zero step size $h = 0$, the two-stage step map `expRK2Step` equals the input state $u$. -/
@[simp, grind =]
theorem expRK2Step_zero_step (t : ℝ) (u : X) :
    S.expRK2Step c₂ a₂₁ b₁ b₂ g t 0 u = u := by simp [expRK2Step_def]

/-- Discrete trajectory $u_{m+1} = \Phi^{\mathrm{ERK},2}_{m h, h}(u_m)$ of a two-stage explicit
Exponential Runge–Kutta scheme from initial state $u_0 \in X$. -/
noncomputable def expRK2Iter (h : ℝ) (u₀ : X) : ℕ → X
  | 0 => u₀
  | m + 1 => S.expRK2Step c₂ a₂₁ b₁ b₂ g ((m : ℝ) * h) h (expRK2Iter h u₀ m)

/-- Base step $m = 0$ of `expRK2Iter` equals the initial state $u_0$. -/
@[simp, grind =]
theorem expRK2Iter_zero (h : ℝ) (u₀ : X) : S.expRK2Iter c₂ a₂₁ b₁ b₂ g h u₀ 0 = u₀ := rfl

/-- Recursive step $m + 1$ of `expRK2Iter`. -/
@[simp, grind =]
theorem expRK2Iter_succ (h : ℝ) (u₀ : X) (m : ℕ) : S.expRK2Iter c₂ a₂₁ b₁ b₂ g h u₀ (m + 1) =
      S.expRK2Step c₂ a₂₁ b₁ b₂ g ((m : ℝ) * h) h (S.expRK2Iter c₂ a₂₁ b₁ b₂ g h u₀ m) := rfl

end ExpRK2Defs

end StronglyContinuousSemigroup

end NormedSpace

section CompleteSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

private theorem continuous_realOperator_one_sub_mul (S : StronglyContinuousSemigroup X) (h : ℝ)
    (v : X) : Continuous fun θ : ℝ ↦ S.realOperator ((1 - θ) * h) v :=
  (S.continuous_realOperator_apply v).comp (by fun_prop)

/-- Interval integrability on $[0, 1]$ of the Bochner integrand defining $\varphi_{k+1}(h A) v$. -/
theorem intervalIntegrable_phiIntegrand (S : StronglyContinuousSemigroup X) (k : ℕ) (h : ℝ)
    (v : X) : IntervalIntegrable
      (fun θ : ℝ ↦ (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v) volume 0 1 :=
  (((continuous_pow k).div_const _).smul
    (S.continuous_realOperator_one_sub_mul h v)).intervalIntegrable 0 1

/-- Bounded linear $\varphi$-operators $\varphi_k(h A) \in \mathcal{L}(X)$ of a strongly continuous
semigroup: $\varphi_0(h A) = S(h)$ and
$\varphi_{k+1}(h A) v = \int_0^1 \frac{\theta^k}{k!} S((1 - \theta) h) v \, d\theta$. -/
noncomputable def phiOperator (S : StronglyContinuousSemigroup X) : ℕ → ℝ → X →L[ℝ] X
  | 0, h => S.realOperator h
  | k + 1, h =>
    LinearMap.mkContinuousOfExistsBound
      { toFun := fun v ↦
          ∫ θ in (0 : ℝ)..1, (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v
        map_add' := fun u v ↦ by
          have hc : (fun θ : ℝ ↦
                (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) (u + v)) =
              fun θ : ℝ ↦ (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) u +
                (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v := by
            ext θ; rw [_root_.map_add, smul_add]
          rw [hc, intervalIntegral.integral_add (S.intervalIntegrable_phiIntegrand k h u)
            (S.intervalIntegrable_phiIntegrand k h v)]
        map_smul' := fun c v ↦ by
          have hc : (fun θ : ℝ ↦
                (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) (c • v)) =
              fun θ : ℝ ↦ c • ((θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v) := by
            ext θ; rw [_root_.map_smul, smul_comm]
          rw [RingHom.id_apply, hc, intervalIntegral.integral_smul] }
      (by
        obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
        refine ⟨M * Real.exp (max ω 0 * |h|), fun v ↦ ?_⟩
        have hle : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
            ‖(θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v‖ ≤
              M * Real.exp (max ω 0 * |h|) * ‖v‖ := by
          rw [Set.uIoc_of_le zero_le_one]; rintro θ ⟨hθ0, hθ1⟩
          have hθ_pow : θ ^ k / (k.factorial : ℝ) ≤ 1 := (div_le_one
            (Nat.cast_pos.mpr k.factorial_pos)).mpr
            ((pow_le_one₀ hθ0.le hθ1).trans (by exact_mod_cast k.factorial_pos))
          have htime : max ((1 - θ) * h) 0 ≤ |h| := max_le ((le_abs_self _).trans
            ((abs_mul _ _).trans_le
              (by rw [abs_of_nonneg (sub_nonneg.mpr hθ1)]; nlinarith [abs_nonneg h])))
            (abs_nonneg h)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← S.realOperator_max_zero]
          exact (mul_le_mul hθ_pow (((S.realOperator _).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right
              (hb.norm_le_mul_exp_max_zero_mul_of_le (le_max_right _ _) htime) (norm_nonneg v)))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle)

/-- Definitional evaluation formula for `phiOperator` matching on index $k$. -/
theorem phiOperator_apply_def (S : StronglyContinuousSemigroup X) (k : ℕ) (h : ℝ) (v : X) :
    S.phiOperator k h v = match k with
      | 0 => S.realOperator h v
      | m + 1 =>
          ∫ θ in (0 : ℝ)..1, (θ ^ m / (m.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v := by
  cases k <;> rfl

/-- Zeroth $\varphi$-operator equals the semigroup operator: $\varphi_0(h A) = S(h)$. -/
@[simp, grind =]
theorem phiOperator_zero (S : StronglyContinuousSemigroup X) (h : ℝ) :
    S.phiOperator 0 h = S.realOperator h := rfl

/-- Bochner integral evaluation of $\varphi_{k+1}(h A)$ on a vector $v \in X$. -/
@[simp, grind =]
theorem phiOperator_succ_apply (S : StronglyContinuousSemigroup X) (k : ℕ) (h : ℝ) (v : X) :
    S.phiOperator (k + 1) h v =
      ∫ θ in (0 : ℝ)..1, (θ ^ k / (k.factorial : ℝ)) • S.realOperator ((1 - θ) * h) v := rfl

/-- Zero-step evaluation $\varphi_k(0) = \frac{1}{k!} I_X$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem phiOperator_zero_step (S : StronglyContinuousSemigroup X) (k : ℕ) :
    S.phiOperator k 0 = (k.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ X := by
  ext v; rcases k with _ | k
  · simp
  · simp only [phiOperator_succ_apply, mul_zero, S.realOperator_zero,
      ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [intervalIntegral.integral_smul_const, integral_pow_div_factorial]

/-- Exponential Euler step map
$\Phi^{\mathrm{EE}}_{t, h}(u) = S(h) u + h \varphi_1(h A) g(t, u)$. -/
noncomputable def expEulerStep (S : StronglyContinuousSemigroup X) (g : ℝ → X → X)
    (t h : ℝ) (u : X) : X := S.realOperator h u + h • S.phiOperator 1 h (g t u)

/-- Definitional unfolding of `expEulerStep`. -/
theorem expEulerStep_def (S : StronglyContinuousSemigroup X) (g : ℝ → X → X)
    (t h : ℝ) (u : X) :
    S.expEulerStep g t h u = S.realOperator h u + h • S.phiOperator 1 h (g t u) := rfl

/-- At zero step size $h = 0$, the Exponential Euler step equals the input state $u$. -/
@[simp, grind =]
theorem expEulerStep_zero_step (S : StronglyContinuousSemigroup X) (g : ℝ → X → X)
    (t : ℝ) (u : X) : S.expEulerStep g t 0 u = u := by simp [expEulerStep_def]

/-- Discrete trajectory $u_{m+1} = \Phi^{\mathrm{EE}}_{m h, h}(u_m)$ generated by Exponential Euler
from initial state $u_0 \in X$. -/
noncomputable def expEulerIter (S : StronglyContinuousSemigroup X) (g : ℝ → X → X)
    (h : ℝ) (u₀ : X) : ℕ → X
  | 0 => u₀
  | m + 1 => S.expEulerStep g ((m : ℝ) * h) h (S.expEulerIter g h u₀ m)

/-- Base step $m = 0$ of `expEulerIter` equals the initial state $u_0$. -/
@[simp, grind =]
theorem expEulerIter_zero (S : StronglyContinuousSemigroup X) (g : ℝ → X → X)
    (h : ℝ) (u₀ : X) : S.expEulerIter g h u₀ 0 = u₀ := rfl

/-- Recursive step $m + 1$ of `expEulerIter`. -/
@[simp, grind =]
theorem expEulerIter_succ (S : StronglyContinuousSemigroup X) (g : ℝ → X → X)
    (h : ℝ) (u₀ : X) (m : ℕ) : S.expEulerIter g h u₀ (m + 1) =
      S.expEulerStep g ((m : ℝ) * h) h (S.expEulerIter g h u₀ m) := rfl

/-- Canonical Hochbruck–Ostermann internal-stage operator coefficient
$a_{21}(h) = c_2 \varphi_1(c_2 h A) \in \mathcal{L}(X)$. -/
noncomputable def hochbruckOstermannA21 (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    X →L[ℝ] X := c₂ • S.phiOperator 1 (c₂ * h)

/-- Definitional unfolding of `hochbruckOstermannA21`. -/
theorem hochbruckOstermannA21_def (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    S.hochbruckOstermannA21 c₂ h = c₂ • S.phiOperator 1 (c₂ * h) := rfl

/-- Canonical Hochbruck–Ostermann second-quadrature operator weight
$b_2(h) = c_2^{-1} \varphi_2(h A) \in \mathcal{L}(X)$. -/
noncomputable def hochbruckOstermannB2 (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    X →L[ℝ] X := c₂⁻¹ • S.phiOperator 2 h

/-- Definitional unfolding of `hochbruckOstermannB2`. -/
theorem hochbruckOstermannB2_def (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    S.hochbruckOstermannB2 c₂ h = c₂⁻¹ • S.phiOperator 2 h := rfl

/-- Canonical Hochbruck–Ostermann first-quadrature operator weight
$b_1(h) = \varphi_1(h A) - c_2^{-1} \varphi_2(h A) \in \mathcal{L}(X)$. -/
noncomputable def hochbruckOstermannB1 (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    X →L[ℝ] X := S.phiOperator 1 h - c₂⁻¹ • S.phiOperator 2 h

/-- Definitional unfolding of `hochbruckOstermannB1`. -/
theorem hochbruckOstermannB1_def (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    S.hochbruckOstermannB1 c₂ h = S.phiOperator 1 h - c₂⁻¹ • S.phiOperator 2 h := rfl

/-- First stiff order-2 weight relation $b_1(h) + b_2(h) = \varphi_1(h A)$. -/
@[simp, grind =]
theorem hochbruckOstermannB1_add_B2 (S : StronglyContinuousSemigroup X) (c₂ h : ℝ) :
    S.hochbruckOstermannB1 c₂ h + S.hochbruckOstermannB2 c₂ h = S.phiOperator 1 h :=
  sub_add_cancel _ _

/-- Second stiff order-2 weight relation $c_2 b_2(h) = \varphi_2(h A)$ for $c_2 \ne 0$. -/
@[simp, grind =]
theorem smul_hochbruckOstermannB2 (S : StronglyContinuousSemigroup X) {c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (h : ℝ) : c₂ • S.hochbruckOstermannB2 c₂ h = S.phiOperator 2 h := smul_inv_smul₀ hc₂ _

end StronglyContinuousSemigroup

end CompleteSpace

end TauCeti.Semigroups
