module

public import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Increments
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Quantitative Euler–Maruyama $L^2$ Convergence for Multidimensional Lipschitz Itô SDEs

This module defines the explicit multidimensional Euler–Maruyama scheme and its piecewise-linear
continuous path interpolation on $C([0, T], \mathbb{R}^d)$, and establishes quantitative $O(1 / M)$
mean-square convergence for strong solutions of multidimensional Lipschitz Itô stochastic
differential equations
$$\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t, \qquad X_0 = \xi,$$
driven by an $m$-dimensional filtered independent pre-Brownian motion $B$ with continuous sample
paths:

1. **Multidimensional Euler–Maruyama scheme and continuous path interpolation**:
   defines the one-step map `ProbabilityTheory.lipschitzMultidimEulerStep`, the uniform-grid
   recursion `ProbabilityTheory.lipschitzMultidimEulerGrid` at grid dates $t_k = k T / M$, the
   increment-indexed recursion `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements`, and the
   piecewise-linear continuous path interpolation `ProbabilityTheory.multidimEulerPath` in
   `C(Set.Icc (0 : ℝ≥0) T, Euc(d))` together with its increment-factored continuous realization
   `ProbabilityTheory.multidimEulerPathOfIncrements`.
2. **Quantitative $O(1 / M)$ mean-square convergence
   (`ProbabilityTheory.integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE`)
   **:
   combines the second-moment temporal Hölder bound on $X$, the elementary Itô integral identity
   `itoIntegral_simpleHolding_indist`, the Itô isometry, and discrete Grönwall's inequality to
   bound $\mathbb{E}[\lVert X_{k T / M} - E^{(M)}_k\rVert^2] \le C / M$ uniformly for $1 \le M$
   and $0 \le k \le M$.

## Main declarations

* `ProbabilityTheory.lipschitzMultidimEulerStep`,
  `ProbabilityTheory.lipschitzMultidimEulerStep_def`,
  `ProbabilityTheory.lipschitzMultidimEulerStep_apply`,
  `ProbabilityTheory.ofLp_lipschitzMultidimEulerStep`,
  `ProbabilityTheory.continuous_lipschitzMultidimEulerStep`,
  `ProbabilityTheory.measurable_lipschitzMultidimEulerStep`.
* `ProbabilityTheory.lipschitzMultidimEulerGrid`,
  `ProbabilityTheory.lipschitzMultidimEulerGrid_def`,
  `ProbabilityTheory.lipschitzMultidimEulerGrid_zero`,
  `ProbabilityTheory.lipschitzMultidimEulerGrid_succ`,
  `ProbabilityTheory.ofLp_lipschitzMultidimEulerGrid_eq_add_sum`,
  `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements`,
  `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements_def`,
  `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements_zero`,
  `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements_succ`,
  `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements_eq_lipschitzMultidimEulerGrid`,
  `ProbabilityTheory.continuous_lipschitzMultidimEulerGridOfIncrements`,
  `ProbabilityTheory.stronglyMeasurable_lipschitzMultidimEulerGrid`,
  `ProbabilityTheory.memLp_norm_lipschitzMultidimEulerGrid`.
* `ProbabilityTheory.multidimEulerPath`, `ProbabilityTheory.multidimEulerPath_def`,
  `ProbabilityTheory.multidimEulerPath_apply`, `ProbabilityTheory.multidimEulerPath_gridTime`,
  `ProbabilityTheory.multidimEulerPathOfIncrements`,
  `ProbabilityTheory.multidimEulerPathOfIncrements_def`,
  `ProbabilityTheory.multidimEulerPath_eq_ofIncrements`,
  `ProbabilityTheory.continuous_multidimEulerPathOfIncrements`,
  `ProbabilityTheory.measurable_multidimEulerPathOfIncrements`,
  `ProbabilityTheory.measurable_multidimEulerPath`.
* `ProbabilityTheory.integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Private utilities -/

section Helpers

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun _ ↦ by simp only [Pi.add_apply, Finset.sum_insert ha]

private lemma gridTime_le_horizon (T : ℝ≥0) {M k : ℕ} (hk : k ≤ M) :
    (k : ℝ≥0) * T / (M : ℝ≥0) ≤ T := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)), mul_comm T]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le

private lemma gridTime_monotone (T : ℝ≥0) (M : ℕ) :
    Monotone (fun k : ℕ ↦ (k : ℝ≥0) * T / (M : ℝ≥0)) := fun _ _ hkl ↦
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) zero_le) zero_le

private lemma gridTime_sub_coe (T : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ((((k + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0) : ℝ≥0) : ℝ) -
      (((k : ℝ≥0) * T / (M : ℝ≥0) : ℝ≥0) : ℝ) = (T : ℝ) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hM0]; ring

private lemma memLp_norm_sub_of_memLp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → Euc(d)}
    (hf_sm : StronglyMeasurable f) (hg_sm : StronglyMeasurable g)
    (hf_lp : MemLp (fun ω ↦ ‖f ω‖) 2 P) (hg_lp : MemLp (fun ω ↦ ‖g ω‖) 2 P) :
    MemLp (fun ω ↦ ‖f ω - g ω‖) 2 P :=
  (hf_lp.add hg_lp).mono (hf_sm.sub hg_sm).norm.aestronglyMeasurable (.of_forall fun ω ↦ by
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_sub_le (f ω) (g ω))

private lemma norm_sub_sq_le_two_add {d : ℕ} (x y z : Euc(d)) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

private lemma brownianIntegrable_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (H - K) := by
  have hneg : BrownianIntegrable ℱ P (fun t ω ↦ (-1 : ℝ) * K t ω) := hK.const_mul (-1)
  have heq : (H - K) = fun t ω ↦ H t ω + (-1 : ℝ) * K t ω := by
    ext t ω; simp [Pi.sub_apply, sub_eq_add_neg]
  rw [heq]; exact hH.add hneg

private lemma discrete_gronwall_sum_bound {M : ℕ} {e : ℕ → ℝ} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : ∀ k ≤ M, e k ≤ a + c * ∑ l ∈ Finset.range k, e l) :
    ∀ k ≤ M, e k ≤ a * (1 + (M : ℝ) * c * Real.exp ((M : ℝ) * c)) := by
  have hS : ∀ k ≤ M, ∑ l ∈ Finset.range k, e l ≤ (k : ℝ) * a * Real.exp ((k : ℝ) * c) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkM : k ≤ M := (Nat.le_succ k).trans hk
      have hexp_c : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
      have h1_exp : 1 ≤ Real.exp (((k : ℝ) + 1) * c) :=
        Real.one_le_exp (mul_nonneg (by positivity) hc)
      calc ∑ l ∈ Finset.range (k + 1), e l
          = (∑ l ∈ Finset.range k, e l) + e k := Finset.sum_range_succ e k
        _ ≤ (1 + c) * (∑ l ∈ Finset.range k, e l) + a := by linarith [he k hkM]
        _ ≤ (1 + c) * ((k : ℝ) * a * Real.exp ((k : ℝ) * c)) + a :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hkM) (by positivity)) le_rfl
        _ ≤ Real.exp c * ((k : ℝ) * a * Real.exp ((k : ℝ) * c)) +
              a * Real.exp (((k : ℝ) + 1) * c) :=
            add_le_add (mul_le_mul_of_nonneg_right hexp_c (by positivity))
              (le_mul_of_one_le_right ha h1_exp)
        _ = ((k + 1 : ℕ) : ℝ) * a * Real.exp (((k + 1 : ℕ) : ℝ) * c) := by
            push_cast
            rw [show ((k : ℝ) + 1) * c = c + (k : ℝ) * c by ring, Real.exp_add]; ring
  intro k hk
  have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
  calc e k ≤ a + c * ((k : ℝ) * a * Real.exp ((k : ℝ) * c)) :=
        (he k hk).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS k hk) hc))
    _ ≤ a + c * ((M : ℝ) * a * Real.exp ((M : ℝ) * c)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right hkM ha)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkM hc))
          (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg M) ha)) hc)
    _ = a * (1 + (M : ℝ) * c * Real.exp ((M : ℝ) * c)) := by ring

private lemma sq_add_finsetSum_le {m : ℕ} (a : ℝ) (f : Fin m → ℝ) :
    (a + ∑ j : Fin m, f j) ^ 2 ≤ (2 * (m : ℝ) + 2) * (a ^ 2 + ∑ j : Fin m, (f j) ^ 2) := by
  have h1 : (a + ∑ j : Fin m, f j) ^ 2 ≤ 2 * a ^ 2 + 2 * (∑ j : Fin m, f j) ^ 2 := by
    nlinarith [sq_nonneg (a - ∑ j : Fin m, f j)]
  have h2 : (∑ j : Fin m, f j) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, (f j) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := f)
  have h3 : 0 ≤ a ^ 2 := sq_nonneg a
  have h4 : 0 ≤ ∑ j : Fin m, (f j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (f j)
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]

end Helpers

/-! ### 1. Multidimensional Euler–Maruyama scheme and continuous path interpolation -/

section EulerScheme

/-- One-step multidimensional Euler–Maruyama map
$x + \Delta t \cdot b(x) + \sigma(x)\,\Delta B$ in `EuclideanSpace ℝ (Fin d)`. -/
def lipschitzMultidimEulerStep {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (x : Euc(d)) (dt : ℝ) (dB : Fin m → ℝ) : Euc(d) :=
  x + dt • b x + WithLp.toLp 2 ((σ x).mulVec dB)

/-- Definitional unfolding of `ProbabilityTheory.lipschitzMultidimEulerStep`. -/
theorem lipschitzMultidimEulerStep_def {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (x : Euc(d)) (dt : ℝ) (dB : Fin m → ℝ) :
    lipschitzMultidimEulerStep b σ x dt dB = x + dt • b x + WithLp.toLp 2 ((σ x).mulVec dB) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.lipschitzMultidimEulerStep`. -/
@[simp, grind =]
theorem lipschitzMultidimEulerStep_apply {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (x : Euc(d)) (dt : ℝ) (dB : Fin m → ℝ) :
    lipschitzMultidimEulerStep b σ x dt dB = x + dt • b x + WithLp.toLp 2 ((σ x).mulVec dB) := by
  rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.lipschitzMultidimEulerStep`. -/
theorem ofLp_lipschitzMultidimEulerStep {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (x : Euc(d)) (dt : ℝ) (dB : Fin m → ℝ) (i : Fin d) :
    (lipschitzMultidimEulerStep b σ x dt dB).ofLp i =
      x.ofLp i + dt * (b x).ofLp i + ∑ j : Fin m, σ x i j * dB j := by
  simp [Matrix.mulVec, dotProduct]

/-- Joint continuity of `lipschitzMultidimEulerStep` when `b` and `σ` are continuous. -/
theorem continuous_lipschitzMultidimEulerStep {d m : ℕ} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : Continuous b) (hσ : Continuous σ) :
    Continuous (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦
      lipschitzMultidimEulerStep b σ p.1 p.2.1 p.2.2) := by
  have heq : (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ lipschitzMultidimEulerStep b σ p.1 p.2.1 p.2.2) =
      WithLp.toLp 2 ∘ fun p i ↦ (lipschitzMultidimEulerStep b σ p.1 p.2.1 p.2.2).ofLp i := by
    ext p i; rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  simp only [ofLp_lipschitzMultidimEulerStep]
  have h1 : Continuous (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ p.1.ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst
  have h2 : Continuous (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ p.2.1 * (b p.1).ofLp i) :=
    (continuous_fst.comp continuous_snd).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hb).comp continuous_fst)
  have h3 : Continuous (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ ∑ j : Fin m, σ p.1 i j * p.2.2 j) :=
    continuous_sum_finset _ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hσ)).comp continuous_fst).mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  exact (h1.add h2).add h3

/-- Joint Borel measurability of `lipschitzMultidimEulerStep` when `b` and `σ` are measurable. -/
theorem measurable_lipschitzMultidimEulerStep {d m : ℕ} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : Measurable b) (hσ : Measurable σ) :
    Measurable (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦
      lipschitzMultidimEulerStep b σ p.1 p.2.1 p.2.2) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  change Measurable fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦
    (lipschitzMultidimEulerStep b σ p.1 p.2.1 p.2.2).ofLp i
  simp only [ofLp_lipschitzMultidimEulerStep]
  have h1 : Measurable (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ p.1.ofLp i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).comp measurable_fst
  have h2 : Measurable (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ p.2.1 * (b p.1).ofLp i) :=
    (measurable_fst.comp measurable_snd).mul
      ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).comp hb).comp measurable_fst)
  have h3 : Measurable (fun p : Euc(d) × ℝ × (Fin m → ℝ) ↦ ∑ j : Fin m, σ p.1 i j * p.2.2 j) :=
    Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)).comp measurable_fst).mul
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  exact (h1.add h2).add h3

/-- Uniform-grid multidimensional Euler–Maruyama recursion on `[0, T]` with `M` steps and grid
dates `t_k = k * T / M`, started at `x₀` along driving paths `w : Fin m → ℝ≥0 → ℝ`. -/
def lipschitzMultidimEulerGrid {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) : ℕ → Euc(d)
  | 0 => x₀
  | k + 1 =>
    lipschitzMultidimEulerStep b σ (lipschitzMultidimEulerGrid b σ T M x₀ w k) ((T : ℝ) / (M : ℝ))
      (fun j ↦ w j (((k + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) -
        w j ((k : ℝ≥0) * T / (M : ℝ≥0)))

/-- Initial value `lipschitzMultidimEulerGrid b σ T M x₀ w 0 = x₀`. -/
@[simp, grind =]
theorem lipschitzMultidimEulerGrid_zero {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) :
    lipschitzMultidimEulerGrid b σ T M x₀ w 0 = x₀ := by
  rfl

/-- One-step recursion for `ProbabilityTheory.lipschitzMultidimEulerGrid` at `k + 1`. -/
@[simp, grind =]
theorem lipschitzMultidimEulerGrid_succ {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) (k : ℕ) :
    lipschitzMultidimEulerGrid b σ T M x₀ w (k + 1) =
      lipschitzMultidimEulerStep b σ (lipschitzMultidimEulerGrid b σ T M x₀ w k) ((T : ℝ) / (M : ℝ))
        (fun j ↦ w j (((k + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) -
          w j ((k : ℝ≥0) * T / (M : ℝ≥0))) := by
  rfl

/-- Definitional unfolding of `ProbabilityTheory.lipschitzMultidimEulerGrid`. -/
theorem lipschitzMultidimEulerGrid_def {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) :
    lipschitzMultidimEulerGrid b σ T M x₀ w =
      Nat.rec x₀ fun k y ↦ lipschitzMultidimEulerStep b σ y ((T : ℝ) / (M : ℝ))
        (fun j ↦ w j (((k + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) -
          w j ((k : ℝ≥0) * T / (M : ℝ≥0))) := by
  ext k : 1
  induction k with
  | zero => rfl
  | succ k ih => rw [lipschitzMultidimEulerGrid_succ, ih]

/-- Coordinatewise telescoping sum for `lipschitzMultidimEulerGrid` over `Finset.range k`. -/
theorem ofLp_lipschitzMultidimEulerGrid_eq_add_sum {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) (k : ℕ) (i : Fin d) :
    (lipschitzMultidimEulerGrid b σ T M x₀ w k).ofLp i =
      x₀.ofLp i +
        (∑ l ∈ Finset.range k,
          ((T : ℝ) / (M : ℝ)) * (b (lipschitzMultidimEulerGrid b σ T M x₀ w l)).ofLp i) +
        ∑ j : Fin m, ∑ l ∈ Finset.range k,
          σ (lipschitzMultidimEulerGrid b σ T M x₀ w l) i j *
            (w j (((l + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) -
              w j ((l : ℝ≥0) * T / (M : ℝ≥0))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lipschitzMultidimEulerGrid_succ, ofLp_lipschitzMultidimEulerStep, ih, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    ring

/-- Increment-indexed Euler–Maruyama grid recursion driven by `Δ : Fin M → Fin m → ℝ`. -/
def lipschitzMultidimEulerGridOfIncrements {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (dt : ℝ) (M : ℕ) (x₀ : Euc(d)) (Δ : Fin M → Fin m → ℝ) : ℕ → Euc(d)
  | 0 => x₀
  | k + 1 =>
    if hk : k < M then
      lipschitzMultidimEulerStep b σ
        (lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ k) dt (Δ ⟨k, hk⟩)
    else
      lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ k

/-- Initial value `lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ 0 = x₀`. -/
@[simp, grind =]
theorem lipschitzMultidimEulerGridOfIncrements_zero {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (dt : ℝ) (M : ℕ) (x₀ : Euc(d)) (Δ : Fin M → Fin m → ℝ) :
    lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ 0 = x₀ := by
  rfl

/-- One-step recursion for `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements` at `k + 1`. -/
@[simp, grind =]
theorem lipschitzMultidimEulerGridOfIncrements_succ {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (dt : ℝ) (M : ℕ) (x₀ : Euc(d)) (Δ : Fin M → Fin m → ℝ) (k : ℕ) :
    lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ (k + 1) =
      if hk : k < M then
        lipschitzMultidimEulerStep b σ
          (lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ k) dt (Δ ⟨k, hk⟩)
      else
        lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ k := by
  rfl

/-- Definitional unfolding of `ProbabilityTheory.lipschitzMultidimEulerGridOfIncrements`. -/
theorem lipschitzMultidimEulerGridOfIncrements_def {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (dt : ℝ) (M : ℕ) (x₀ : Euc(d)) (Δ : Fin M → Fin m → ℝ) :
    lipschitzMultidimEulerGridOfIncrements b σ dt M x₀ Δ =
      Nat.rec x₀ fun k y ↦
        if hk : k < M then lipschitzMultidimEulerStep b σ y dt (Δ ⟨k, hk⟩) else y := by
  ext k : 1
  induction k with
  | zero => rfl
  | succ k ih => rw [lipschitzMultidimEulerGridOfIncrements_succ, ih]

/-- Agreement of `lipschitzMultidimEulerGridOfIncrements` with `lipschitzMultidimEulerGrid` for
`k ≤ M` when driven by the uniform-grid increments of `w`. -/
theorem lipschitzMultidimEulerGridOfIncrements_eq_lipschitzMultidimEulerGrid {d m : ℕ} (b : Euc(d) →
    Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) {k : ℕ} (hk : k ≤ M) :
    lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M x₀
      (fun (l : Fin M) j ↦ w j (((l.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) -
        w j ((l.1 : ℝ≥0) * T / (M : ℝ≥0))) k =
      lipschitzMultidimEulerGrid b σ T M x₀ w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < M := Nat.lt_of_succ_le hk
    simp only [lipschitzMultidimEulerGridOfIncrements_succ, hklt, ↓reduceDIte, ih hklt.le,
      lipschitzMultidimEulerGrid_succ]

/-- Joint continuity of `lipschitzMultidimEulerGridOfIncrements` in `(x₀, Δ)` when `b` and `σ` are
continuous. -/
theorem continuous_lipschitzMultidimEulerGridOfIncrements {d m : ℕ} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : Continuous b) (hσ : Continuous σ) (dt : ℝ) (M k : ℕ) :
    Continuous (fun p : Euc(d) × (Fin M → Fin m → ℝ) ↦
      lipschitzMultidimEulerGridOfIncrements b σ dt M p.1 p.2 k) := by
  induction k with
  | zero => exact continuous_fst
  | succ k ih =>
    simp only [lipschitzMultidimEulerGridOfIncrements_succ]
    split_ifs with hk
    · exact (continuous_lipschitzMultidimEulerStep hb hσ).comp
        (ih.prodMk (continuous_const.prodMk ((continuous_apply ⟨k, hk⟩).comp continuous_snd)))
    · exact ih

private def clampedLinearPath {d : ℕ} (T : ℝ≥0) (M : ℕ) (y : ℕ → Euc(d)) :
    C(Set.Icc (0 : ℝ≥0) T, Euc(d)) where
  toFun t := y 0 + ∑ k : Fin M,
    max (0 : ℝ) (min 1 ((M : ℝ) * (t.1 : ℝ) / (T : ℝ) - (k.1 : ℝ))) • (y (k.1 + 1) - y k.1)
  continuous_toFun := continuous_const.add (continuous_sum_finset _ fun k _ ↦ by
    have hu : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦
        (M : ℝ) * (t.1 : ℝ) / (T : ℝ) - (k.1 : ℝ)) :=
      (((continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)).div_const
        (T : ℝ)).sub continuous_const)
    exact (continuous_const.max (continuous_const.min hu)).smul continuous_const)

private lemma clampedLinearPath_gridTime {d : ℕ} {T : ℝ≥0} {M : ℕ} (hM : 1 ≤ M)
    (y : ℕ → Euc(d)) (hy0 : T = 0 → ∀ k ≤ M, y k = y 0) {k : ℕ} (hk : k ≤ M)
    (ht : ((k : ℝ≥0) * T / (M : ℝ≥0)) ∈ Set.Icc (0 : ℝ≥0) T) :
    clampedLinearPath T M y ⟨(k : ℝ≥0) * T / (M : ℝ≥0), ht⟩ = y k := by
  dsimp only [clampedLinearPath, ContinuousMap.coe_mk]
  by_cases hT0 : T = 0
  · subst hT0; simp [hy0 rfl k hk]
  · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hscale : (M : ℝ) * (((k : ℝ≥0) * T / (M : ℝ≥0) : ℝ≥0) : ℝ) / (T : ℝ) = (k : ℝ) := by
      push_cast; field_simp [hTpos.ne', hMpos.ne']
    simp_rw [hscale]
    have hsum : (∑ l : Fin M,
        max (0 : ℝ) (min 1 ((k : ℝ) - (l.1 : ℝ))) • (y (l.1 + 1) - y l.1)) =
        ∑ l ∈ Finset.range k, (y (l + 1) - y l) := by
      rw [Fin.sum_univ_eq_sum_range (fun l ↦
        max (0 : ℝ) (min 1 ((k : ℝ) - (l : ℝ))) • (y (l + 1) - y l)) M,
        ← Finset.sum_subset (Finset.range_mono hk)]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : (1 : ℝ) ≤ (k : ℝ) - (l : ℝ) := by
          have : ((l : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hl)
          linarith
        rw [min_eq_left hlk, max_eq_right zero_le_one, one_smul]
      · intro l _ hnot
        have hkl : (k : ℝ) - (l : ℝ) ≤ 0 := by
          have : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hnot))
          linarith
        rw [min_eq_right (hkl.trans zero_le_one), max_eq_left hkl, zero_smul]
    rw [hsum, Finset.sum_range_sub, add_sub_cancel]

/-- Piecewise-linear continuous path interpolation in `C(Set.Icc (0 : ℝ≥0) T, Euc(d))` of
`lipschitzMultidimEulerGrid b σ T M x₀ w` across the grid dates `k * T / M` (`0 ≤ k ≤ M`). -/
def multidimEulerPath {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) :
    C(Set.Icc (0 : ℝ≥0) T, Euc(d)) :=
  clampedLinearPath T M (lipschitzMultidimEulerGrid b σ T M x₀ w)

/-- Definitional unfolding of `ProbabilityTheory.multidimEulerPath`. -/
theorem multidimEulerPath_def {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) :
    (multidimEulerPath b σ T M x₀ w : Set.Icc (0 : ℝ≥0) T → Euc(d)) =
      fun t ↦ x₀ + ∑ k : Fin M,
        max (0 : ℝ) (min 1 ((M : ℝ) * (t.1 : ℝ) / (T : ℝ) - (k.1 : ℝ))) •
          (lipschitzMultidimEulerGrid b σ T M x₀ w (k.1 + 1) -
            lipschitzMultidimEulerGrid b σ T M x₀ w k.1) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.multidimEulerPath`. -/
@[simp, grind =]
theorem multidimEulerPath_apply {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ)
    (t : Set.Icc (0 : ℝ≥0) T) :
    multidimEulerPath b σ T M x₀ w t =
      x₀ + ∑ k : Fin M,
        max (0 : ℝ) (min 1 ((M : ℝ) * (t.1 : ℝ) / (T : ℝ) - (k.1 : ℝ))) •
          (lipschitzMultidimEulerGrid b σ T M x₀ w (k.1 + 1) -
            lipschitzMultidimEulerGrid b σ T M x₀ w k.1) := by
  rfl

/-- At every grid time `t_k = k * T / M` (`1 ≤ M`, `k ≤ M`), `multidimEulerPath` agrees with
`lipschitzMultidimEulerGrid b σ T M x₀ w k`. -/
theorem multidimEulerPath_gridTime {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M)
    (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ)
    (ht : ((k : ℝ≥0) * T / (M : ℝ≥0)) ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, by
        rcases eq_or_ne M 0 with rfl | hM0
        · simp
        · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)), mul_comm T]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le⟩) :
    multidimEulerPath b σ T M x₀ w ⟨(k : ℝ≥0) * T / (M : ℝ≥0), ht⟩ =
      lipschitzMultidimEulerGrid b σ T M x₀ w k := by
  refine clampedLinearPath_gridTime hM (lipschitzMultidimEulerGrid b σ T M x₀ w) ?_ hk ht
  intro hT0 l hl
  subst hT0
  induction l with
  | zero => rfl
  | succ l ih =>
    ext i
    rw [lipschitzMultidimEulerGrid_succ, ofLp_lipschitzMultidimEulerStep, ih (Nat.le_of_succ_le hl)]
    simp

/-- Increment-factored realization of `multidimEulerPath` as a function of
`(x₀, Δ) : Euc(d) × (Fin M → Fin m → ℝ)`. -/
def multidimEulerPathOfIncrements {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ) (T : ℝ≥0) (M : ℕ)
    (p : Euc(d) × (Fin M → Fin m → ℝ)) : C(Set.Icc (0 : ℝ≥0) T, Euc(d)) :=
  clampedLinearPath T M (lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M p.1 p.2)

/-- Definitional unfolding of `ProbabilityTheory.multidimEulerPathOfIncrements`. -/
theorem multidimEulerPathOfIncrements_def {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ) (T : ℝ≥0) (M : ℕ)
    (p : Euc(d) × (Fin M → Fin m → ℝ)) (t : Set.Icc (0 : ℝ≥0) T) :
    multidimEulerPathOfIncrements b σ T M p t =
      p.1 + ∑ k : Fin M,
        max (0 : ℝ) (min 1 ((M : ℝ) * (t.1 : ℝ) / (T : ℝ) - (k.1 : ℝ))) •
          (lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M p.1 p.2 (k.1 + 1) -
            lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M p.1 p.2 k.1) := by
  rfl

/-- Factorization of `multidimEulerPath` through `multidimEulerPathOfIncrements` and the grid
increments `w j ((k + 1) * T / M) - w j (k * T / M)`. -/
theorem multidimEulerPath_eq_ofIncrements {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (M : ℕ) (x₀ : Euc(d)) (w : Fin m → ℝ≥0 → ℝ) :
    multidimEulerPath b σ T M x₀ w =
      multidimEulerPathOfIncrements b σ T M
        (x₀, fun (k : Fin M) j ↦ w j (((k.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) -
          w j ((k.1 : ℝ≥0) * T / (M : ℝ≥0))) := by
  ext t : 1
  simp only [multidimEulerPath_apply, multidimEulerPathOfIncrements_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lipschitzMultidimEulerGridOfIncrements_eq_lipschitzMultidimEulerGrid b σ T M x₀ w
      (Nat.succ_le_of_lt k.2),
    lipschitzMultidimEulerGridOfIncrements_eq_lipschitzMultidimEulerGrid b σ T M x₀ w k.2.le]

/-- Continuity of `multidimEulerPathOfIncrements` from `Euc(d) × (Fin M → Fin m → ℝ)` into
`C(Set.Icc (0 : ℝ≥0) T, Euc(d))` when `b` and `σ` are continuous. -/
theorem continuous_multidimEulerPathOfIncrements {d m : ℕ} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : Continuous b) (hσ : Continuous σ) (T : ℝ≥0) (M : ℕ) :
    Continuous (multidimEulerPathOfIncrements b σ T M) := by
  let F : (Euc(d) × (Fin M → Fin m → ℝ)) × Set.Icc (0 : ℝ≥0) T → Euc(d) := fun q ↦
    q.1.1 + ∑ k : Fin M,
      max (0 : ℝ) (min 1 ((M : ℝ) * (q.2.1 : ℝ) / (T : ℝ) - (k.1 : ℝ))) •
        (lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M q.1.1 q.1.2 (k.1 + 1) -
          lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M q.1.1 q.1.2 k.1)
  have hF : Continuous F :=
    (continuous_fst.comp continuous_fst).add (continuous_sum_finset _ fun k _ ↦ by
      have hu : Continuous (fun q : (Euc(d) × (Fin M → Fin m → ℝ)) × Set.Icc (0 : ℝ≥0) T ↦
          (M : ℝ) * (q.2.1 : ℝ) / (T : ℝ) - (k.1 : ℝ)) :=
        (((continuous_const.mul
          (NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_snd))).div_const
          (T : ℝ)).sub continuous_const)
      have hy : Continuous (fun q : (Euc(d) × (Fin M → Fin m → ℝ)) × Set.Icc (0 : ℝ≥0) T ↦
          lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M q.1.1 q.1.2 (k.1 + 1) -
            lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M q.1.1 q.1.2 k.1) :=
        ((continuous_lipschitzMultidimEulerGridOfIncrements hb hσ _ M (k.1 + 1)).sub
          (continuous_lipschitzMultidimEulerGridOfIncrements hb hσ _ M k.1)).comp continuous_fst
      exact (continuous_const.max (continuous_const.min hu)).smul hy)
  exact (ContinuousMap.curry ⟨F, hF⟩).continuous

/-- Borel measurability of `multidimEulerPathOfIncrements` when `b` and `σ` are continuous. -/
theorem measurable_multidimEulerPathOfIncrements {d m : ℕ} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : Continuous b) (hσ : Continuous σ) (T : ℝ≥0) (M : ℕ) :
    Measurable (multidimEulerPathOfIncrements b σ T M) :=
  (continuous_multidimEulerPathOfIncrements hb hσ T M).measurable

/-- Borel measurability of `ω ↦ multidimEulerPath b σ T M (X₀ ω) (fun j t ↦ B j t ω)` into
`C(Set.Icc (0 : ℝ≥0) T, Euc(d))`. -/
theorem measurable_multidimEulerPath {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : Continuous b) (hσ : Continuous σ) (T : ℝ≥0) (M : ℕ)
    {X₀ : Ω → Euc(d)} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hX₀ : Measurable X₀) (hB : ∀ j t, Measurable (B j t)) :
    Measurable (fun ω ↦ multidimEulerPath b σ T M (X₀ ω) (fun j t ↦ B j t ω)) := by
  have heq : (fun ω ↦ multidimEulerPath b σ T M (X₀ ω) (fun j t ↦ B j t ω)) =
      (multidimEulerPathOfIncrements b σ T M) ∘
        fun ω ↦ (X₀ ω, fun (k : Fin M) j ↦
          B j (((k.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) ω -
            B j ((k.1 : ℝ≥0) * T / (M : ℝ≥0)) ω) := by
    ext ω : 1
    exact multidimEulerPath_eq_ofIncrements b σ T M (X₀ ω) (fun j t ↦ B j t ω)
  rw [heq]
  exact (measurable_multidimEulerPathOfIncrements hb hσ T M).comp
    (hX₀.prodMk (Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ (hB j _).sub (hB j _)))

end EulerScheme

/-! ### 2. Quantitative $O(1 / M)$ $L^2$ convergence of `lipschitzMultidimEulerGrid` -/

section EulerL2Convergence

private lemma memLp_drift_entry_of_memLp {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ}
    (hcoeff : IsMultidimLipschitzCoeff b σ L) {t : ℝ≥0} {Z : Ω → Euc(d)}
    (hZ_sm : StronglyMeasurable[ℱ t] Z) (hZ_lp : MemLp (fun ω ↦ ‖Z ω‖) 2 P) (i : Fin d) :
    MemLp (fun ω ↦ (b (Z ω)).ofLp i) 2 P :=
  ((memLp_const ‖b 0‖).add (hZ_lp.const_mul L)).mono
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      hcoeff.continuous_drift).comp_stronglyMeasurable hZ_sm).mono (ℱ.le _)).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg
        (add_nonneg (norm_nonneg _) (mul_nonneg hcoeff.nonneg (norm_nonneg _)))]
      exact (abs_ofLp_le_norm (b (Z ω)) i).trans (hcoeff.norm_drift_le (Z ω)))

private lemma memLp_diff_entry_of_memLp {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ}
    (hcoeff : IsMultidimLipschitzCoeff b σ L) {t : ℝ≥0} {Z : Ω → Euc(d)}
    (hZ_sm : StronglyMeasurable[ℱ t] Z) (hZ_lp : MemLp (fun ω ↦ ‖Z ω‖) 2 P)
    (i : Fin d) (j : Fin m) :
    MemLp (fun ω ↦ σ (Z ω) i j) 2 P := by
  refine ((memLp_const (√(2 * sdeFrobeniusSq (σ 0)))).add (hZ_lp.const_mul (√2 * L))).mono
    (((hcoeff.continuous_diff_entry i j).comp_stronglyMeasurable hZ_sm).mono
      (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  have hrhs_nn : 0 ≤ √(2 * sdeFrobeniusSq (σ 0)) + √2 * L * ‖Z ω‖ :=
    add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcoeff.nonneg) (norm_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn]
  have hsq : |σ (Z ω) i j| ^ 2 ≤ (√(2 * sdeFrobeniusSq (σ 0)) + √2 * L * ‖Z ω‖) ^ 2 := by
    rw [sq_abs]
    calc (σ (Z ω) i j) ^ 2 ≤ sdeFrobeniusSq (σ (Z ω)) := sq_entry_le_sdeFrobeniusSq _ i j
      _ ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖Z ω‖ ^ 2 :=
          hcoeff.sdeFrobeniusSq_diff_le (Z ω)
      _ ≤ (√(2 * sdeFrobeniusSq (σ 0)) + √2 * L * ‖Z ω‖) ^ 2 := by
          have h1 : (√(2 * sdeFrobeniusSq (σ 0))) ^ 2 = 2 * sdeFrobeniusSq (σ 0) :=
            Real.sq_sqrt (mul_nonneg (by norm_num) (sdeFrobeniusSq_nonneg _))
          have h2 : (√2 * L * ‖Z ω‖) ^ 2 = 2 * L ^ 2 * ‖Z ω‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          have hc : 0 ≤ 2 * √(2 * sdeFrobeniusSq (σ 0)) * (√2 * L * ‖Z ω‖) :=
            mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcoeff.nonneg) (norm_nonneg _))
          nlinarith
  exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2

/-- Strong `ℱ (k * T / M)`-measurability of `lipschitzMultidimEulerGrid` on a filtered space. -/
theorem stronglyMeasurable_lipschitzMultidimEulerGrid {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ}
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hB_ad : ∀ j : Fin m, Adapted ℱ (B j))
    {X₀ : Ω → Euc(d)} (hX₀_meas : Measurable[ℱ 0] X₀)
    (T : ℝ≥0) (M k : ℕ) :
    StronglyMeasurable[ℱ ((k : ℝ≥0) * T / (M : ℝ≥0))]
      (fun ω ↦ lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) k) := by
  induction k with
  | zero =>
    have h0 : ((0 : ℕ) : ℝ≥0) * T / (M : ℝ≥0) = 0 := by simp
    rw [h0]; exact hX₀_meas.stronglyMeasurable
  | succ k ih =>
    let τ (n : ℕ) : ℝ≥0 := (n : ℝ≥0) * T / (M : ℝ≥0)
    have hstep : τ k ≤ τ (k + 1) := gridTime_monotone T M (Nat.le_succ k)
    have hEk : Measurable[ℱ (τ (k + 1))]
        (fun ω ↦ lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) k) :=
      (ih.mono (ℱ.mono hstep)).measurable
    have hdB : Measurable[ℱ (τ (k + 1))]
        (fun ω (j : Fin m) ↦ B j (τ (k + 1)) ω - B j (τ k) ω) :=
      @Measurable.of_eval _ _ _ (ℱ (τ (k + 1))) _ _ fun j ↦
        (hB_ad j (τ (k + 1))).sub ((hB_ad j (τ k)).mono (ℱ.mono hstep) le_rfl)
    exact ((continuous_lipschitzMultidimEulerStep hcoeff.continuous_drift
      hcoeff.continuous_diff).measurable.comp
        (hEk.prodMk (measurable_const.prodMk hdB))).stronglyMeasurable

/-- Square-integrability `MemLp (fun ω ↦ ‖lipschitzMultidimEulerGrid ... k‖) 2 P` under globally
Lipschitz coefficients and $L^2(\mathcal{F}_0, P)$ initial data. -/
theorem memLp_norm_lipschitzMultidimEulerGrid {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ}
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    {X₀ : Ω → Euc(d)} (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P)
    (T : ℝ≥0) (M k : ℕ) :
    MemLp (fun ω ↦ ‖lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) k‖) 2 P := by
  have := hB.isProbabilityMeasure
  induction k with
  | zero => simpa using hX₀_L2
  | succ k ih =>
    let τ (n : ℕ) : ℝ≥0 := (n : ℝ≥0) * T / (M : ℝ≥0)
    let E (n : ℕ) (ω : Ω) : Euc(d) :=
      lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) n
    have hstep : τ k ≤ τ (k + 1) := gridTime_monotone T M (Nat.le_succ k)
    have hEk_sm : StronglyMeasurable[ℱ (τ k)] (E k) :=
      stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M k
    have hEk1_sm : StronglyMeasurable[ℱ (τ (k + 1))] (E (k + 1)) :=
      stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M (k + 1)
    have hcoord_lp (i : Fin d) : MemLp (fun ω ↦ (E (k + 1) ω).ofLp i) 2 P := by
      have hx_lp : MemLp (fun ω ↦ (E k ω).ofLp i) 2 P :=
        ih.mono ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
          hEk_sm).mono (ℱ.le _)).aestronglyMeasurable) (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
            exact abs_ofLp_le_norm (E k ω) i)
      have hb_lp := memLp_drift_entry_of_memLp hcoeff hEk_sm ih i
      have hσ_lp (j : Fin m) :
          MemLp (fun ω ↦ σ (E k ω) i j * (B j (τ (k + 1)) ω - B j (τ k) ω)) 2 P :=
        (hB.coord_isFilteredPreBrownianReal j).memLp_mul_sub hstep
          ((hcoeff.continuous_diff_entry i j).comp_stronglyMeasurable hEk_sm)
          (memLp_diff_entry_of_memLp hcoeff hEk_sm ih i j)
      have hrew : (fun ω ↦ (E (k + 1) ω).ofLp i) = fun ω ↦
          (E k ω).ofLp i + ((T : ℝ) / (M : ℝ)) * (b (E k ω)).ofLp i +
            ∑ j : Fin m, σ (E k ω) i j * (B j (τ (k + 1)) ω - B j (τ k) ω) :=
        funext fun ω ↦ ofLp_lipschitzMultidimEulerStep b σ (E k ω) ((T : ℝ) / (M : ℝ)) _ i
      rw [hrew]
      exact (hx_lp.add (hb_lp.const_mul _)).add
        (memLp_finsetSum Finset.univ fun j _ ↦ hσ_lp j)
    refine (memLp_finsetSum Finset.univ fun i _ ↦ (hcoord_lp i).abs).mono
      (((hEk1_sm.norm).mono (ℱ.le _)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    dsimp only [Finset.sum_apply, Pi.abs_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    have hsq : |‖E (k + 1) ω‖| ^ 2 ≤ (∑ i : Fin d, |(E (k + 1) ω).ofLp i|) ^ 2 := by
      rw [abs_of_nonneg (norm_nonneg _), euclideanSpace_norm_sq]
      calc ∑ i : Fin d, ((E (k + 1) ω).ofLp i) ^ 2
          = ∑ i : Fin d, |(E (k + 1) ω).ofLp i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ (∑ i : Fin d, |(E (k + 1) ω).ofLp i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    have hle := (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2
    rwa [abs_of_nonneg (norm_nonneg _)] at hle

private lemma setIntegral_Ioc_simpleHolding {Ω : Type*} {τ : ℕ → ℝ≥0} {M n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic M)) (hn : n ≤ M) (a : ℕ → Ω → ℝ) (ω : Ω) :
    ∫ u in Set.Ioc (τ 0) (τ n), simpleHolding τ M a u ω ∂nnvolume =
      ∑ l ∈ Finset.range n, (((τ (l + 1) : ℝ≥0) : ℝ) - ((τ l : ℝ≥0) : ℝ)) * a l ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnM : n < M := Nat.lt_of_succ_le hn
    have h0n : τ 0 ≤ τ n := hτ (Nat.zero_le M) hnM.le (Nat.zero_le n)
    have hnn1 : τ n ≤ τ (n + 1) := hτ hnM.le hn (Nat.le_succ n)
    have hpiece : ∀ u ∈ Set.Ioc (τ n) (τ (n + 1)), simpleHolding τ M a u ω = a n ω :=
      fun u hu ↦ simpleHolding_of_mem_Ioc hτ hnM hu ω
    have hint_n : IntegrableOn (fun u ↦ simpleHolding τ M a u ω)
        (Set.Ioc (τ 0) (τ n)) nnvolume := by
      have hmeas : Measurable (fun u ↦ simpleHolding τ M a u ω) := by
        have hrew : (fun u ↦ simpleHolding τ M a u ω) = fun u ↦
            ∑ l ∈ Finset.range M,
              (Set.Ioc (τ l) (τ (l + 1))).indicator (fun _ ↦ a l ω) u :=
          funext fun u ↦ simpleHolding_def τ M a u ω
        rw [hrew]
        exact Finset.measurable_sum _ fun l _ ↦ measurable_const.indicator measurableSet_Ioc
      refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hmeas.aestronglyMeasurable (∑ l ∈ Finset.range M, |a l ω|) (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, simpleHolding_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      by_cases hu : u ∈ Set.Ioc (τ l) (τ (l + 1)) <;> simp [hu]
    have hint_step : IntegrableOn (fun u ↦ simpleHolding τ M a u ω)
        (Set.Ioc (τ n) (τ (n + 1))) nnvolume :=
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).congr_fun
        (fun u hu ↦ (hpiece u hu).symm) measurableSet_Ioc
    rw [← Set.Ioc_union_Ioc_eq_Ioc h0n hnn1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_n hint_step,
      ih hnM.le, Finset.sum_range_succ, setIntegral_congr_fun measurableSet_Ioc hpiece,
      setIntegral_const, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hnn1, smul_eq_mul]

private lemma integral_timeMeasure_prod_eq_sum_steps {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → ℝ≥0} {M n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic M)) (hτ0 : τ 0 = 0) (hn : n ≤ M) (g : ℝ≥0 → Ω → ℝ)
    (hg : Integrable (Function.uncurry g) ((timeMeasure (τ n)).prod P)) :
    ∫ p, g p.1 p.2 ∂((timeMeasure (τ n)).prod P) =
      ∑ l ∈ Finset.range n,
        ∫ p, g p.1 p.2 ∂((nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))).prod P) := by
  induction n with
  | zero => rw [hτ0, timeMeasure_zero, Measure.zero_prod, integral_zero_measure]; simp
  | succ n ih =>
    have hnM : n < M := Nat.lt_of_succ_le hn
    have hnn1 : τ n ≤ τ (n + 1) := hτ hnM.le hn (Nat.le_succ n)
    have hg_n : Integrable (Function.uncurry g) ((timeMeasure (τ n)).prod P) :=
      hg.mono_measure (Measure.prod_mono (by
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hnn1) le_rfl) le_rfl)
    have hg_step : Integrable (Function.uncurry g)
        ((nnvolume.restrict (Set.Ioc (τ n) (τ (n + 1)))).prod P) :=
      hg.mono_measure (Measure.prod_mono (by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl) le_rfl)
    have hg_n' : Integrable (Function.uncurry g)
        ((nnvolume.restrict (Set.Ioc 0 (τ n))).prod P) := by
      simpa only [← timeMeasure_eq_nnvolume_restrict] using hg_n
    change ∫ p, Function.uncurry g p ∂((timeMeasure (τ (n + 1))).prod P) = _
    rw [Finset.sum_range_succ, ← ih hnM.le hg_n, timeMeasure_eq_nnvolume_restrict,
      ← Set.Ioc_union_Ioc_eq_Ioc zero_le hnn1,
      Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Measure.add_prod, integral_add_measure hg_n' hg_step,
      ← timeMeasure_eq_nnvolume_restrict]
    rfl

/-- **Quantitative $O(1 / M)$ $L^2$ convergence of `lipschitzMultidimEulerGrid`**: for any strong
solution `X` of `SolvesMultidimItoSDE hB T X₀ b σ X` with globally Lipschitz coefficients `(b, σ)`
and $L^2(\mathcal{F}_0, P)$ initial datum `X₀`, there exists `C ≥ 0` independent of `M` and `k`
such that $\mathbb{E}[\lVert X_{k T / M} - E^{(M)}_k\rVert^2] \le C / M$ for all `M ≥ 1` and
`k ≤ M`. -/
theorem integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ k ≤ M,
      ∫ ω, ‖X ((k : ℝ≥0) * T / (M : ℝ≥0)) ω -
        lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) k‖ ^ 2 ∂P ≤
        C / (M : ℝ) := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, _, hX_L2, hb_bi, hσ_bi⟩ :=
    memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  obtain ⟨C_inc, hCinc0, hX_inc⟩ :=
    integral_norm_sub_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  let K_m : ℝ := 2 * (m : ℝ) + 2
  let K_T : ℝ := (T : ℝ) + 1
  let A₀ : ℝ := 2 * K_m * K_T * L ^ 2 * C_inc * (T : ℝ) ^ 2
  let B₀ : ℝ := 2 * K_m * K_T * L ^ 2 * (T : ℝ)
  let C : ℝ := A₀ * (1 + B₀ * Real.exp B₀)
  have hA0 : 0 ≤ A₀ := by positivity
  have hB0 : 0 ≤ B₀ := by positivity
  refine ⟨C, mul_nonneg hA0 (add_nonneg zero_le_one (mul_nonneg hB0 (Real.exp_pos _).le)),
    fun M hM k hk ↦ ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let τ (n : ℕ) : ℝ≥0 := (n : ℝ≥0) * T / (M : ℝ≥0)
  have hτ_mono : MonotoneOn τ (Set.Iic M) := fun _ _ _ _ hnl ↦ gridTime_monotone T M hnl
  have hτ0 : τ 0 = 0 := by simp [τ]
  let E (n : ℕ) (ω : Ω) : Euc(d) := lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) n
  let e (n : ℕ) : ℝ := ∫ ω, ‖X (τ n) ω - E n ω‖ ^ 2 ∂P
  let X_pred := stoppedStateProcess T X
  have hX_pred_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, X_pred u ω = X (min u T) ω :=
    stoppedStateProcess_ae_eq_min hX.ae_continuous T
  have hE_sm (n : ℕ) : StronglyMeasurable[ℱ (τ n)] (E n) :=
    stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M n
  have hE_lp (n : ℕ) : MemLp (fun ω ↦ ‖E n ω‖) 2 P :=
    memLp_norm_lipschitzMultidimEulerGrid hB hcoeff hX₀_meas hX₀_L2 T M n
  have hbE_sm (i : Fin d) (l : ℕ) : StronglyMeasurable[ℱ (τ l)] (fun ω ↦ (b (E l ω)).ofLp i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      hcoeff.continuous_drift).comp_stronglyMeasurable (hE_sm l)
  have hbE_lp (i : Fin d) (l : ℕ) : MemLp (fun ω ↦ (b (E l ω)).ofLp i) 2 P :=
    memLp_drift_entry_of_memLp hcoeff (hE_sm l) (hE_lp l) i
  have hσE_sm (i : Fin d) (j : Fin m) (l : ℕ) :
      StronglyMeasurable[ℱ (τ l)] (fun ω ↦ σ (E l ω) i j) :=
    (hcoeff.continuous_diff_entry i j).comp_stronglyMeasurable (hE_sm l)
  have hσE_lp (i : Fin d) (j : Fin m) (l : ℕ) : MemLp (fun ω ↦ σ (E l ω) i j) 2 P :=
    memLp_diff_entry_of_memLp hcoeff (hE_sm l) (hE_lp l) i j
  let b_cut (i : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ := if u ≤ T then (b (X_pred u ω)).ofLp i else 0
  let σ_cut (i : Fin d) (j : Fin m) (u : ℝ≥0) (ω : Ω) : ℝ := if u ≤ T then σ (X u ω) i j else 0
  let b_sh (i : Fin d) : ℝ≥0 → Ω → ℝ := simpleHolding τ M (fun l ω ↦ (b (E l ω)).ofLp i)
  let σ_sh (i : Fin d) (j : Fin m) : ℝ≥0 → Ω → ℝ :=
    simpleHolding τ M (fun l ω ↦ σ (E l ω) i j)
  have hb_sh_bi (i : Fin d) : BrownianIntegrable ℱ P (b_sh i) :=
    brownianIntegrable_simpleHolding (fun l _ ↦ hbE_sm i l) (fun l _ ↦ hbE_lp i l)
  have hσ_sh_bi (i : Fin d) (j : Fin m) : BrownianIntegrable ℱ P (σ_sh i j) :=
    brownianIntegrable_simpleHolding (fun l _ ↦ hσE_sm i j l) (fun l _ ↦ hσE_lp i j l)
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    locallyBrownianIntegrable_of_adapted_continuous (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const)
  have hdiff_lp {n : ℕ} (hn : n ≤ M) (i : Fin d) :
      MemLp (fun ω ↦ (X (τ n) ω).ofLp i - (E n ω).ofLp i) 2 P :=
    ((hX_L2 (τ n) (gridTime_le_horizon T hn)).1.add (hE_lp n)).mono
      (((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
        (hX.stronglyAdapted (τ n))).mono (ℱ.le _)).sub
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
          (hE_sm n)).mono (ℱ.le _))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (abs_ofLp_le_norm (X (τ n) ω - E n ω) i).trans (norm_sub_le (X (τ n) ω) (E n ω)))
  have he_step : ∀ n ≤ M,
      e n ≤ A₀ / (M : ℝ) + (B₀ / (M : ℝ)) * ∑ l ∈ Finset.range n, e l := by
    intro n hn
    have hτnT : τ n ≤ T := gridTime_le_horizon T hn
    have hcoord_err (i : Fin d) :
        ∫ ω, ((X (τ n) ω).ofLp i - (E n ω).ofLp i) ^ 2 ∂P ≤
          K_m * ((T : ℝ) *
              ∫ p, (b_cut i p.1 p.2 - b_sh i p.1 p.2) ^ 2 ∂((timeMeasure (τ n)).prod P) +
            ∑ j : Fin m,
              ∫ p, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2
                ∂((timeMeasure (τ n)).prod P)) := by
      have hM_X (j : Fin m) :
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun u ω ↦ σ (X u ω) i j) (τ n) =ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) (τ n) := by
        let hWj := hB.coord_isFilteredPreBrownianReal j
        have h1 := (hWj.stoppedProcess_localItoIntegral_indist (hB_cont j)
          (hX.locallyBrownianIntegrable i j) (isStoppingTime_const ℱ T)).ae_eq_eval (τ n)
        have hite : (fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
            σ (X u ω') i j else 0) = σ_cut i j := by
          ext u ω'; exact if_congr WithTop.coe_le_coe rfl rfl
        rw [hite] at h1
        have h2 := (hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont j)
          (hσ_bi i j)).ae_eq_eval (τ n)
        filter_upwards [h1, h2] with ω hω1 hω2
        change hWj.localItoIntegral (fun u ω' ↦ σ (X u ω') i j) (τ n) ω =
          hWj.itoIntegral (σ_cut i j) (τ n) ω
        have hstop : stoppedProcess (hWj.localItoIntegral fun u ω' ↦ σ (X u ω') i j)
            (fun _ ↦ (T : WithTop ℝ≥0)) (τ n) ω =
            hWj.localItoIntegral (fun u ω' ↦ σ (X u ω') i j) (τ n) ω :=
          stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hτnT)
        rw [← hstop, hω1, hω2]
      have hM_E (j : Fin m) :
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_sh i j) (τ n) =ᵐ[P]
            fun ω ↦ ∑ l ∈ Finset.range n,
              σ (E l ω) i j * (B j (τ (l + 1)) ω - B j (τ l) ω) := by
        filter_upwards [((hB.coord_isFilteredPreBrownianReal j).itoIntegral_simpleHolding_indist
          (hB_cont j) hτ_mono (fun l _ ↦ hσE_sm i j l)
          (fun l _ ↦ hσE_lp i j l)).ae_eq_eval (τ n)] with ω hω
        exact hω.trans (simpleGains_apply_eq_sum hτ_mono hn (B j) ω)
      have hM_sub (j : Fin m) :
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j - σ_sh i j) (τ n) =ᵐ[P]
            fun ω ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) (τ n) ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_sh i j) (τ n) ω :=
        ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hB_cont j)
          (hσ_bi i j) (hσ_sh_bi i j)).ae_eq_eval (τ n)
      have hdiff_ae : (fun ω ↦ (X (τ n) ω).ofLp i - (E n ω).ofLp i) =ᵐ[P]
          fun ω ↦ (∫ u in Set.Ioc 0 (τ n), (b_cut i u ω - b_sh i u ω) ∂nnvolume) +
            ∑ j : Fin m,
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral
                (σ_cut i j - σ_sh i j) (τ n) ω := by
        have hM_all : ∀ᵐ ω ∂P, ∀ j : Fin m,
            (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun u ω' ↦ σ (X u ω') i j) (τ n) ω -
              (∑ l ∈ Finset.range n, σ (E l ω) i j * (B j (τ (l + 1)) ω - B j (τ l) ω)) =
            (hB.coord_isFilteredPreBrownianReal j).itoIntegral
              (σ_cut i j - σ_sh i j) (τ n) ω := by
          rw [ae_all_iff]; intro j
          filter_upwards [hM_X j, hM_E j, hM_sub j] with ω h1 h2 h3; rw [h1, ← h2, h3]
        filter_upwards [hX.ae_eq_setIntegral_Ioc hτnT i, hX_pred_ae,
          (hb_bi i).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
          (hb_sh_bi i).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
          hM_all] with ω hXe hXp hint_b hint_sh hMω
        rw [hXe, multiLocalItoIntegral_apply]
        have hE_sum : (E n ω).ofLp i = (X₀ ω).ofLp i +
            (∫ u in Set.Ioc 0 (τ n), b_sh i u ω ∂nnvolume) +
            ∑ j : Fin m, ∑ l ∈ Finset.range n,
              σ (E l ω) i j * (B j (τ (l + 1)) ω - B j (τ l) ω) := by
          have hsh_int : ∫ u in Set.Ioc 0 (τ n), b_sh i u ω ∂nnvolume =
              ∑ l ∈ Finset.range n, ((T : ℝ) / (M : ℝ)) * (b (E l ω)).ofLp i := by
            rw [← hτ0, setIntegral_Ioc_simpleHolding hτ_mono hn]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [gridTime_sub_coe T hM l]
          rw [hsh_int]
          exact ofLp_lipschitzMultidimEulerGrid_eq_add_sum b σ T M (X₀ ω) (fun j t ↦ B j t ω) n i
        have hb_eq : ∫ u in Set.Ioc 0 (τ n), (b (X u ω)).ofLp i ∂nnvolume =
            ∫ u in Set.Ioc 0 (τ n), b_cut i u ω ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
            have huT : u ≤ T := hu.2.trans hτnT
            simp only [b_cut, huT, ↓reduceIte, hXp u, min_eq_left huT]
        have hint1 : IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc 0 (τ n)) nnvolume := by
          simpa only [Pi.one_apply, mul_one] using hint_b (τ n)
        have hint2 : IntegrableOn (fun u ↦ b_sh i u ω) (Set.Ioc 0 (τ n)) nnvolume := by
          simpa only [Pi.one_apply, mul_one] using hint_sh (τ n)
        rw [hE_sum, hb_eq, integral_sub hint1 hint2]
        have hsum_eq :
            (∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun u ω' ↦ σ (X u ω') i j) (τ n) ω) -
            (∑ j : Fin m, ∑ l ∈ Finset.range n,
              σ (E l ω) i j * (B j (τ (l + 1)) ω - B j (τ l) ω)) =
            ∑ j : Fin m,
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral
                (σ_cut i j - σ_sh i j) (τ n) ω := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hMω j
        linarith
      have hb_diff_bi := brownianIntegrable_sub (hb_bi i) (hb_sh_bi i)
      obtain ⟨h_b_lp, hb_sq_le⟩ := memLp_and_integral_sq_integral_Ioc_le_general hb_diff_bi (τ n)
      have hM_diff_lp (j : Fin m) :
          MemLp ((hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (σ_cut i j - σ_sh i j) (τ n)) 2 P :=
        (hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hB_cont j)
          (brownianIntegrable_sub (hσ_bi i j) (hσ_sh_bi i j)) (τ n)
      have hsum_M_int : Integrable (fun ω ↦ ∑ j : Fin m,
          ((hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (σ_cut i j - σ_sh i j) (τ n) ω) ^ 2) P :=
        integrable_finsetSum Finset.univ fun j _ ↦ (hM_diff_lp j).integrable_sq
      calc ∫ ω, ((X (τ n) ω).ofLp i - (E n ω).ofLp i) ^ 2 ∂P
          ≤ ∫ ω, K_m * ((∫ u in Set.Ioc 0 (τ n), (b_cut i u ω - b_sh i u ω) ∂nnvolume) ^ 2 +
              ∑ j : Fin m, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral
                (σ_cut i j - σ_sh i j) (τ n) ω) ^ 2) ∂P :=
            integral_mono_ae (hdiff_lp hn i).integrable_sq
              ((h_b_lp.integrable_sq.add hsum_M_int).const_mul K_m)
              (hdiff_ae.mono fun ω hω ↦ by
                dsimp only at hω ⊢; rw [hω]; exact sq_add_finsetSum_le _ _)
        _ = K_m * ((∫ ω, (∫ u in Set.Ioc 0 (τ n), (b_cut i u ω - b_sh i u ω) ∂nnvolume) ^ 2 ∂P) +
              ∑ j : Fin m, ∫ ω, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral
                (σ_cut i j - σ_sh i j) (τ n) ω) ^ 2 ∂P) := by
            rw [integral_const_mul,
              integral_add (f := fun ω ↦ (∫ u in Set.Ioc 0 (τ n),
                  (b_cut i u ω - b_sh i u ω) ∂nnvolume) ^ 2)
                (g := fun ω ↦ ∑ j : Fin m, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral
                  (σ_cut i j - σ_sh i j) (τ n) ω) ^ 2)
                h_b_lp.integrable_sq hsum_M_int,
              integral_finsetSum Finset.univ fun j _ ↦ (hM_diff_lp j).integrable_sq]
        _ ≤ K_m * ((T : ℝ) * ∫ p, (b_cut i p.1 p.2 - b_sh i p.1 p.2) ^ 2
                ∂((timeMeasure (τ n)).prod P) +
              ∑ j : Fin m,
                ∫ p, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2
                  ∂((timeMeasure (τ n)).prod P)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact hb_sq_le.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hτnT)
                (integral_nonneg fun _ ↦ sq_nonneg _))
            · exact Finset.sum_le_sum fun j _ ↦
                ((hB.coord_isFilteredPreBrownianReal j).integral_sq_itoIntegral (hB_cont j)
                  (brownianIntegrable_sub (hσ_bi i j) (hσ_sh_bi i j)) (τ n)).le
    have hb_prod_int (i : Fin d) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2 - b_sh i p.1 p.2) ^ 2)
          ((timeMeasure (τ n)).prod P) :=
      ((brownianIntegrable_sub (hb_bi i) (hb_sh_bi i)).memLp_timeMeasure (τ n)).integrable_sq
    have hσ_prod_int (i : Fin d) (j : Fin m) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2)
          ((timeMeasure (τ n)).prod P) :=
      ((brownianIntegrable_sub (hσ_bi i j) (hσ_sh_bi i j)).memLp_timeMeasure (τ n)).integrable_sq
    have hstep_dom {l : ℕ} (hl : l < n) (g : ℝ≥0 → Ω → ℝ)
        (hg : Integrable (Function.uncurry g)
          ((nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))).prod P))
        (hpt : ∀ u ∈ Set.Ioc (τ l) (τ (l + 1)),
          ∀ᵐ ω ∂P, g u ω ≤ L ^ 2 * ‖X u ω - E l ω‖ ^ 2) :
        ∫ p, g p.1 p.2 ∂((nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))).prod P) ≤
          2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) * (C_inc * ((T : ℝ) / (M : ℝ)) + e l) := by
      have hlM : l < M := lt_of_lt_of_le hl hn
      have hll1 : τ l ≤ τ (l + 1) := hτ_mono hlM.le (Nat.succ_le_of_lt hlM) (Nat.le_succ l)
      have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      change ∫ p, Function.uncurry g p
        ∂((nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))).prod P) ≤ _
      rw [integral_prod (Function.uncurry g) hg]
      have hinner : ∀ u ∈ Set.Ioc (τ l) (τ (l + 1)),
          ∫ ω, g u ω ∂P ≤ 2 * L ^ 2 * (C_inc * ((T : ℝ) / (M : ℝ)) + e l) := by
        intro u hu
        have huT : u ≤ T := hu.2.trans (gridTime_le_horizon T (Nat.succ_le_of_lt hlM))
        have hτlT : τ l ≤ T := gridTime_le_horizon T hlM.le
        have hXu_El := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted u).mono (ℱ.le u))
          ((hE_sm l).mono (ℱ.le _)) (hX_L2 u huT).1 (hE_lp l)).integrable_sq
        have hXu_Xτl := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted u).mono (ℱ.le u))
          ((hX.stronglyAdapted (τ l)).mono (ℱ.le _))
          (hX_L2 u huT).1 (hX_L2 (τ l) hτlT).1).integrable_sq
        have hXτl_El := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted (τ l)).mono (ℱ.le _))
          ((hE_sm l).mono (ℱ.le _)) (hX_L2 (τ l) hτlT).1 (hE_lp l)).integrable_sq
        have hinc_u : ∫ ω, ‖X u ω - X (τ l) ω‖ ^ 2 ∂P ≤ C_inc * ((T : ℝ) / (M : ℝ)) := by
          have habs : |((u : ℝ) - (τ l : ℝ))| ≤ (T : ℝ) / (M : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1.le)),
              ← gridTime_sub_coe T hM l]
            exact sub_le_sub_right (NNReal.coe_le_coe.mpr hu.2) _
          exact (hX_inc (τ l) hτlT u huT).trans (mul_le_mul_of_nonneg_left habs hCinc0)
        by_cases hgi : Integrable (fun ω ↦ g u ω) P
        · calc ∫ ω, g u ω ∂P
              ≤ L ^ 2 * ∫ ω, ‖X u ω - E l ω‖ ^ 2 ∂P := by
                rw [← integral_const_mul]
                exact integral_mono_ae hgi (hXu_El.const_mul _) (hpt u hu)
            _ ≤ L ^ 2 * ∫ ω,
                  (2 * ‖X u ω - X (τ l) ω‖ ^ 2 + 2 * ‖X (τ l) ω - E l ω‖ ^ 2) ∂P :=
                mul_le_mul_of_nonneg_left (integral_mono hXu_El
                  ((hXu_Xτl.const_mul 2).add (hXτl_El.const_mul 2))
                  fun ω ↦ norm_sub_sq_le_two_add _ (X (τ l) ω) _) (sq_nonneg L)
            _ = 2 * L ^ 2 * ((∫ ω, ‖X u ω - X (τ l) ω‖ ^ 2 ∂P) + e l) := by
                rw [integral_add (hXu_Xτl.const_mul 2) (hXτl_El.const_mul 2),
                  integral_const_mul, integral_const_mul]; dsimp only [e]; ring
            _ ≤ 2 * L ^ 2 * (C_inc * ((T : ℝ) / (M : ℝ)) + e l) :=
                mul_le_mul_of_nonneg_left (add_le_add hinc_u le_rfl) (by positivity)
        · rw [integral_undef hgi]
          have : 0 ≤ e l := integral_nonneg fun _ ↦ sq_nonneg _
          positivity
      calc ∫ u, (∫ ω, g u ω ∂P) ∂(nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1))))
          ≤ ∫ _u, (2 * L ^ 2 * (C_inc * ((T : ℝ) / (M : ℝ)) + e l))
              ∂(nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))) :=
            integral_mono_ae hg.integral_prod_left (integrable_const _)
              ((ae_restrict_mem measurableSet_Ioc).mono hinner)
        _ = 2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) * (C_inc * ((T : ℝ) / (M : ℝ)) + e l) := by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
              nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hll1,
              gridTime_sub_coe T hM l]
            ring
    have hsum_step_bound (g : ℝ≥0 → Ω → ℝ)
        (hg : Integrable (Function.uncurry g) ((timeMeasure (τ n)).prod P))
        (hpt : ∀ l < n, ∀ u ∈ Set.Ioc (τ l) (τ (l + 1)),
          ∀ᵐ ω ∂P, g u ω ≤ L ^ 2 * ‖X u ω - E l ω‖ ^ 2) :
        ∫ p, g p.1 p.2 ∂((timeMeasure (τ n)).prod P) ≤
          2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) *
            ((n : ℝ) * C_inc * ((T : ℝ) / (M : ℝ)) + ∑ l ∈ Finset.range n, e l) := by
      rw [integral_timeMeasure_prod_eq_sum_steps hτ_mono hτ0 hn g hg]
      calc ∑ l ∈ Finset.range n,
              ∫ p, g p.1 p.2 ∂((nnvolume.restrict (Set.Ioc (τ l) (τ (l + 1)))).prod P)
          ≤ ∑ l ∈ Finset.range n,
              (2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) * (C_inc * ((T : ℝ) / (M : ℝ)) + e l)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hln := Finset.mem_range.mp hl
            have hlM := lt_of_lt_of_le hln hn
            refine hstep_dom hln g (hg.mono_measure (Measure.prod_mono (by
              rw [timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le
                (hτ_mono (Nat.succ_le_of_lt hlM) hn (Nat.succ_le_of_lt hln))) le_rfl) le_rfl))
              (hpt l hln)
        _ = 2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) *
              ((n : ℝ) * C_inc * ((T : ℝ) / (M : ℝ)) + ∑ l ∈ Finset.range n, e l) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]; ring
    have hb_sum_le :
        (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2 - b_sh i p.1 p.2) ^ 2
          ∂((timeMeasure (τ n)).prod P)) ≤
          2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) *
            ((n : ℝ) * C_inc * ((T : ℝ) / (M : ℝ)) + ∑ l ∈ Finset.range n, e l) := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hb_prod_int i]
      refine hsum_step_bound (fun u ω ↦ ∑ i : Fin d, (b_cut i u ω - b_sh i u ω) ^ 2)
        (integrable_finsetSum Finset.univ fun i _ ↦ hb_prod_int i) fun l hln u hu ↦ ?_
      have hlM := lt_of_lt_of_le hln hn
      have huT := hu.2.trans (gridTime_le_horizon T (Nat.succ_le_of_lt hlM))
      filter_upwards [hX_pred_ae] with ω hXp
      have hsum_eq :
          ∑ i : Fin d, (b_cut i u ω - b_sh i u ω) ^ 2 = ‖b (X u ω) - b (E l ω)‖ ^ 2 := by
        rw [euclideanSpace_norm_sq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [b_cut, b_sh, huT, ↓reduceIte, hXp u, min_eq_left huT,
            simpleHolding_of_mem_Ioc hτ_mono hlM hu ω, PiLp.sub_apply]
      rw [hsum_eq]
      have hlip := pow_le_pow_left₀ (norm_nonneg _) (hcoeff.drift_lipschitz (X u ω) (E l ω)) 2
      rwa [mul_pow] at hlip
    have hσ_sum_le :
        (∑ i : Fin d, ∑ j : Fin m,
          ∫ p, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2 ∂((timeMeasure (τ n)).prod P)) ≤
          2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) *
            ((n : ℝ) * C_inc * ((T : ℝ) / (M : ℝ)) + ∑ l ∈ Finset.range n, e l) := by
      have hinner (i : Fin d) :
          (∑ j : Fin m, ∫ p, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2
            ∂((timeMeasure (τ n)).prod P)) =
          ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2)
            ∂((timeMeasure (τ n)).prod P) :=
        (integral_finsetSum Finset.univ fun j _ ↦ hσ_prod_int i j).symm
      simp_rw [hinner]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hσ_prod_int i j]
      refine hsum_step_bound
        (fun u ω ↦ ∑ i : Fin d, ∑ j : Fin m, (σ_cut i j u ω - σ_sh i j u ω) ^ 2)
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hσ_prod_int i j) fun l hln u hu ↦
        .of_forall fun ω ↦ ?_
      have hlM := lt_of_lt_of_le hln hn
      have huT := hu.2.trans (gridTime_le_horizon T (Nat.succ_le_of_lt hlM))
      have hsum_eq : ∑ i : Fin d, ∑ j : Fin m, (σ_cut i j u ω - σ_sh i j u ω) ^ 2 =
          sdeFrobeniusSq (σ (X u ω) - σ (E l ω)) := by
        rw [sdeFrobeniusSq_def]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [σ_cut, σ_sh, huT, ↓reduceIte, simpleHolding_of_mem_Ioc hτ_mono hlM hu ω,
            Matrix.sub_apply]
      rw [hsum_eq]; exact hcoeff.diff_sdeFrobeniusSq_lipschitz (X u ω) (E l ω)
    have hn_div_M : (n : ℝ) * ((T : ℝ) / (M : ℝ)) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans_eq
        (mul_div_cancel₀ (T : ℝ) hMpos.ne')
    calc e n = ∑ i : Fin d, ∫ ω, ((X (τ n) ω).ofLp i - (E n ω).ofLp i) ^ 2 ∂P := by
          dsimp only [e]
          have hnorm : (fun ω ↦ ‖X (τ n) ω - E n ω‖ ^ 2) =
              fun ω ↦ ∑ i : Fin d, ((X (τ n) ω).ofLp i - (E n ω).ofLp i) ^ 2 :=
            funext fun ω ↦ by rw [euclideanSpace_norm_sq]; simp only [PiLp.sub_apply]
          rw [hnorm, integral_finsetSum Finset.univ fun i _ ↦ (hdiff_lp hn i).integrable_sq]
      _ ≤ ∑ i : Fin d, K_m * ((T : ℝ) * ∫ p, (b_cut i p.1 p.2 - b_sh i p.1 p.2) ^ 2
              ∂((timeMeasure (τ n)).prod P) +
            ∑ j : Fin m, ∫ p, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2
              ∂((timeMeasure (τ n)).prod P)) := Finset.sum_le_sum fun i _ ↦ hcoord_err i
      _ = K_m * ((T : ℝ) * (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2 - b_sh i p.1 p.2) ^ 2
              ∂((timeMeasure (τ n)).prod P)) +
            ∑ i : Fin d, ∑ j : Fin m, ∫ p, (σ_cut i j p.1 p.2 - σ_sh i j p.1 p.2) ^ 2
              ∂((timeMeasure (τ n)).prod P)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ K_m * ((T : ℝ) * (2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) *
              ((n : ℝ) * C_inc * ((T : ℝ) / (M : ℝ)) + ∑ l ∈ Finset.range n, e l)) +
            2 * L ^ 2 * ((T : ℝ) / (M : ℝ)) *
              ((n : ℝ) * C_inc * ((T : ℝ) / (M : ℝ)) + ∑ l ∈ Finset.range n, e l)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hb_sum_le T.coe_nonneg) hσ_sum_le) (by positivity)
      _ = (2 * K_m * K_T * L ^ 2 * ((T : ℝ) / (M : ℝ))) *
            (C_inc * ((n : ℝ) * ((T : ℝ) / (M : ℝ))) + ∑ l ∈ Finset.range n, e l) := by
          dsimp only [K_T]; ring
      _ ≤ (2 * K_m * K_T * L ^ 2 * ((T : ℝ) / (M : ℝ))) *
            (C_inc * (T : ℝ) + ∑ l ∈ Finset.range n, e l) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hn_div_M hCinc0) le_rfl) (by positivity)
      _ = A₀ / (M : ℝ) + (B₀ / (M : ℝ)) * ∑ l ∈ Finset.range n, e l := by
          dsimp only [A₀, B₀]; ring
  have hgron := discrete_gronwall_sum_bound (div_nonneg hA0 hMpos.le) (div_nonneg hB0 hMpos.le)
    he_step k hk
  rw [mul_div_cancel₀ B₀ hMpos.ne'] at hgron
  exact hgron.trans_eq (by dsimp only [C]; ring)

end EulerL2Convergence

end ProbabilityTheory
